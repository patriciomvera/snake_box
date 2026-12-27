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
private def s19163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95669054717996) (lf 57349) (lf 57349)) (node (lf 134702859460757) (lf 1098963530625744908) (lf 134702859460757) (lf 134702859460757)) (node (lf 1892547) (lf 8560036937906308562980) (lf 1892547) (lf 1892547)) (lf 3506479)) (node (node (lf 13624270987) (lf 139652339056726) (lf 13624270987) (lf 13624270987)) (node (lf 2072765) (lf 747687708499165220) (lf 2072765) (lf 2072765)) (lf 16040960235) (lf 3187075)) (node (node (lf 12416360585) (lf 900819985864507432) (lf 12416360585) (lf 12416360585)) (node (lf 128106595147913) (lf 1130531062973005892) (lf 128106595147913) (lf 128106595147913)) (lf 132507057856689) (lf 17046683715)) (node (node (lf 11068532865973856059404) (lf 9298113886230101524552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 999917328870719638) (lf 114361021562888) (lf 999917328870719638) (lf 999917328870719638)) (lf 1024123) (lf 95660598951952))) (node (node (node (lf 1597579) (lf 116559910174766) (lf 1597579) (lf 1597579)) (node (lf 7010591510958326464662) (lf 1044920335231418382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15638241477) (lf 101166210285606) (lf 15638241477) (lf 15638241477)) (lf 3342661)) (node (node (lf 2080514063) (lf 116553870016542) (lf 2080514063) (lf 2080514063)) (node (lf 17114325167) (lf 882796796832153638) (lf 17114325167) (lf 17114325167)) (lf 139104127639725) (lf 10938990608)) (node (node (lf 29140078370853) (lf 138546787385384) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249052438445024641036) (lf 13288824902) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 68727329169461) (lf 107213927219244)) (node (node (lf 8707709976289488437388) (lf 9372081013107238862932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 104576584825608356753915930) (lf 792724803277864972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1139548161054572732) (lf 1116988373152940048))) (node (node (node (lf 11074183301) (lf 116560447045686) (lf 11074183301) (lf 11074183301)) (node (lf 1515703) (lf 1130504671472320532) (lf 1515703) (lf 1515703)) (node (lf 16040927463) (lf 127557308907624) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 12013707411) (lf 1116988373152940062) (lf 12013707411) (lf 12013707411)) (node (lf 97926681115943860034904130) (lf 107763951951940) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1957999) (lf 1335336)) (node (node (lf 88859811120685952352403462) (lf 7896026214343152943150) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449665551) (lf 16846225512) (lf 7449665551) (lf 7449665551)) (lf 139104664330421) (lf 1135019269370642508)) (node (node (lf 8781442908838841073806) (lf 138000521560072) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810525) (lf 6789149494732342476814) (lf 1810525) (lf 1810525)) (lf 3318163) (lf 1117024657037197328))) (node (node (node (lf 10134610055) (lf 117661435084876) (lf 10134610055) (lf 10134610055)) (node (lf 2056381) (lf 747682760361295894) (lf 2056381) (lf 2056381)) (node (lf 108807456308923179341512744) (lf 130854232637496) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178861)) (node (node (lf 30238650327059) (lf 1117010363385823262) (lf 30238650327059) (lf 30238650327059)) (node (lf 1646665) (lf 114361558589496) (lf 1646665) (lf 1646665)) (lf 9372026984762366017710) (lf 14362001443)) (node (node (lf 57727112224777) (lf 1080962874132398132) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704818709) (lf 792711608869699592) (lf 5704818709) (lf 5704818709)) (lf 8121147509) (lf 13690830864)) (node (node (lf 12282388627) (lf 85221278924808) (lf 12282388627) (lf 12282388627)) (node (lf 1040479) (lf 1044949472289554446) (lf 1040479) (lf 1040479)) (lf 3277077) (lf 16643981342)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112161729380396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857885867424759956) (lf 698139315632504846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1925283) (lf 11812503588) (lf 1925283) (lf 1925283)) (lf 3178809)) (node (node (lf 24740152582149) (lf 17046683744) (lf 24740152582149) (lf 24740152582149)) (node (lf 1564735) (lf 1130512369127571492) (lf 1564735) (lf 1564735)) (lf 68726792478797) (lf 3416479)) (node (node (lf 1269907) (lf 954873077803057192) (lf 1269907) (lf 1269907)) (node (lf 128107132035209) (lf 1098986071620747332) (lf 128107132035209) (lf 128107132035209)) (lf 8892402629997261095088) (lf 107214061027358)) (node (node (lf 130304007577771) (lf 8855392030659290234956) (lf 130304007577771) (lf 130304007577771)) (node (lf 999917328870719638) (lf 8560117987306438590472) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056435) (lf 783720896249823248))) (node (node (node (lf 872488965) (lf 136351119769646) (lf 872488965) (lf 872488965)) (node (lf 855785096552431766) (lf 1098963530759962638) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15906676901) (lf 11141038118) (lf 15906676901) (lf 15906676901)) (lf 3293511)) (node (node (lf 9597698182) (lf 139646432772126) (lf 9597698182) (lf 9597698182)) (node (lf 1548465) (lf 138002669289510) (lf 1548465) (lf 1548465)) (lf 139104396091597) (lf 107214061027344)) (node (node (lf 125906229436549) (lf 810742497369554988) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724082829) (lf 138004548681836) (lf 114912724082829) (lf 114912724082829)) (lf 136905641320629) (lf 810743601377476654)) (node (node (lf 11142328850567594852390) (lf 9372062999808240975958) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2056413) (lf 828759097855115276) (lf 2056413) (lf 2056413)) (lf 14093884496544902529118) (lf 954863182198259728))) (node (node (node (lf 1006706695) (lf 136351656640566) (lf 1006706695) (lf 1006706695)) (node (lf 16711622837) (lf 1130512368053829652) (lf 16711622837) (lf 16711622837)) (node (lf 16040911015) (lf 127555160948840) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 7748434236364146507923) (lf 900818886352863262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111747289221) (lf 16846028976) (lf 117111747289221) (lf 117111747289221)) (lf 7449960495) (lf 11678277678)) (node (node (lf 1035927981531652258) (lf 9150485876150976970798) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1504262754990080014) (lf 16846258284) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 9298276040563618382004) (lf 963886881576763476)) (node (node (lf 11879702701) (lf 1130511267736879112) (lf 11879702701) (lf 11879702701)) (node (lf 8389369941) (lf 91268994875406) (lf 8389369941) (lf 8389369941)) (lf 3482023) (lf 1144052852273938448))) (node (node (node (lf 13356032135) (lf 138552156323916) (lf 13356032135) (lf 13356032135)) (node (lf 2056383) (lf 1130504671606538262) (lf 2056383) (lf 2056383)) (node (lf 136905372803303) (lf 13960249412) (lf 136905372803303) (lf 136905372803303)) (lf 3285391)) (node (node (lf 14429642899) (lf 138546787385374) (lf 14429642899) (lf 14429642899)) (node (lf 7047028807) (lf 1130533261190987832) (lf 7047028807) (lf 7047028807)) (lf 1144045712696983726) (lf 1335392)) (node (node (lf 3154485291) (lf 8855337975369133785142) (lf 3154485291) (lf 3154485291)) (node (lf 1098999269653364932) (lf 6125057697579801018376) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131113) (lf 16107044880)) (node (node (lf 31339638464533) (lf 1130481581190922252) (lf 31339638464533) (lf 31339638464533)) (node (lf 17047478486) (lf 130851414065166) (lf 17047478486) (lf 17047478486)) (lf 3408159) (lf 11677319208)))) (node (node (node (node (lf 1335429) (lf 131952938975276) (lf 1335429) (lf 1335429)) (node (lf 31339772698647) (lf 1130494775464869902) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315726437) (lf 127554355527716) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 94567463469188) (lf 138555109113976) (lf 94567463469188) (lf 94567463469188)) (node (lf 4228243487) (lf 90170356318244) (lf 4228243487) (lf 4228243487)) (lf 68727060930605) (lf 3359103)) (node (node (lf 10551960982613777399822) (lf 1117009263874179112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1044945627757707400) (lf 16845930564) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7986913395) (lf 100066497314856)) (node (node (lf 103915728511117) (lf 9298239989218691383372) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120967255) (lf 13959757832) (lf 8120967255) (lf 8120967255)) (lf 14020088513050675347516) (lf 1116987273641295888))) (node (node (node (lf 4630618117) (lf 112162266251316) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136309) (lf 698140415546802196) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892455) (lf 101166881882168) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 95667109314694) (lf 94564442800158) (lf 95667109314694) (lf 95667109314694)) (node (lf 581699) (lf 1071947981182058534) (lf 581699) (lf 581699)) (lf 139104127590573) (lf 117660831105040)) (node (node (lf 1026919682161262724) (lf 918828888426643500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323533) (lf 2056400) (lf 130306155323533) (lf 130306155323533)) (lf 139104933028069) (lf 107214464090164)) (node (node (lf 97318524510375) (lf 1130480481410842632) (lf 97318524510375) (lf 97318524510375)) (node (lf 2056415) (lf 13959790604) (lf 2056415) (lf 2056415)) (lf 140204511576254) (lf 954875276826345488))) (node (node (node (lf 1543626759) (lf 116561655005256) (lf 1543626759) (lf 1543626759)) (node (lf 516139) (lf 1130533258775068692) (lf 516139) (lf 516139)) (node (lf 66527500738633) (lf 16376004724) (lf 66527500738633) (lf 66527500738633)) (lf 3195235)) (node (node (lf 1243039680132456452) (lf 963870381587218462) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1630279) (lf 138005085290612) (lf 1630279) (lf 1630279)) (lf 140203907735787) (lf 13087703092)) (node (node (lf 31338833174565) (lf 963865984212058158) (lf 31338833174565) (lf 31338833174565)) (node (lf 16107839692) (lf 138004682162286) (lf 16107839692) (lf 16107839692)) (lf 69827109511283) (lf 1144052856904466556)) (node (node (lf 131953275027628) (lf 138002669043720) (lf 131953275027628) (lf 131953275027628)) (node (lf 16980353229) (lf 1071953477867782158) (lf 16980353229) (lf 16980353229)) (lf 3260681) (lf 12080021534))) (node (node (node (lf 9740205138888510980100) (lf 131955623329876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400987) (lf 1044920335768289302) (lf 1400987) (lf 1400987)) (node (lf 136904835899593) (lf 15570960488) (lf 136904835899593) (lf 136904835899593)) (lf 3482023)) (node (node (lf 963870385950048390) (lf 1144050653250650142) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4899512329) (lf 101165472596024) (lf 4899512329) (lf 4899512329)) (lf 202317723713640) (lf 16107044931)) (node (node (lf 11745452171) (lf 963870382258569270) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653250196) (lf 90169080578056) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 13872496543863466164280) (lf 2684600336)) (node (node (lf 93091568025198314593337364) (lf 1130494775330652172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 106994141370981130044981282) (lf 792724803948953622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407) (lf 13690830888)))) (node (node (node (node (lf 1335431) (lf 98967723868206) (lf 1335431) (lf 1335431)) (node (lf 93694038668630720082395158) (lf 882790748645785614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315693637) (lf 1044931881714122790) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 918828891447050372) (lf 98959536488478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564847) (lf 138000521805862) (lf 1564847) (lf 1564847)) (lf 110016382146554406048989228) (lf 3506559)) (node (node (lf 1368227) (lf 1135024762163740712) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 1130533262130511942) (lf 15772262603) (lf 15772262603)) (lf 68727597867123) (lf 139648916504616)) (node (node (lf 8707709976289488486564) (lf 9371909876321398472788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1549304248285167688) (lf 6789041407241773760524) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 139104664527069) (lf 918829986595848208))) (node (node (node (lf 13221568645) (lf 131953475846196) (lf 13221568645) (lf 13221568645)) (node (lf 1405189058262892584) (lf 1130494775867523092) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 7047274535) (lf 1044942877501489220) (lf 7047274535) (lf 7047274535)) (lf 3211609)) (node (node (lf 149534722342924) (lf 819750793317302302) (lf 149534722342924) (lf 149534722342924)) (node (lf 1630403) (lf 11141341222) (lf 1630403) (lf 1630403)) (lf 8855504637150434525356) (lf 139648916504592)) (node (node (lf 25841275035655) (lf 1135001672419639340) (lf 25841275035655) (lf 25841275035655)) (node (lf 8707800064226900869260) (lf 1130537662458789992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905641205941) (lf 1144014371850010678)) (node (node (lf 131403519221927) (lf 698140414741495816) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728667) (lf 792723703900438542) (lf 1728667) (lf 1728667)) (lf 3187075) (lf 1144026463994478608))) (node (node (node (lf 9597689991) (lf 136352864600136) (lf 9597689991) (lf 9597689991)) (node (lf 1564861) (lf 1130537656821645332) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 1098992670636671032) (lf 62129453998121) (lf 62129453998121)) (lf 3211625)) (node (node (lf 14295408773) (lf 963886874261880862) (lf 14295408773) (lf 14295408773)) (node (lf 118210990497927) (lf 882806692436803640) (lf 118210990497927) (lf 118210990497927)) (lf 140203907735727) (lf 13690830915)) (node (node (lf 57728185999399) (lf 9372062977818008420398) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309215443) (lf 1269878) (lf 16309215443) (lf 16309215443)) (lf 69826975031351) (lf 11677319184)) (node (node (lf 7717953587) (lf 1071941932593037320) (lf 7717953587) (lf 7717953587)) (node (lf 8523620447) (lf 8560117990604973473806) (lf 8523620447) (lf 8523620447)) (lf 3457297) (lf 14227767326))) (node (node (node (lf 109960357789828) (lf 14362083414) (lf 109960357789828) (lf 109960357789828)) (node (lf 8389107765) (lf 1130537656955863062) (lf 8389107765) (lf 8389107765)) (node (lf 1117020816129425608) (lf 1704054) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3252619)) (node (node (lf 1515671) (lf 1080959575597105192) (lf 1515671) (lf 1515671)) (node (lf 128106595147973) (lf 891820488761327684) (lf 128106595147973) (lf 128106595147973)) (lf 132507192074449) (lf 16644595832)) (node (node (lf 59926403915789) (lf 1144014369366736950) (lf 59926403915789) (lf 59926403915789)) (node (lf 7986667543) (lf 91268592222216) (lf 7986667543) (lf 7986667543)) (lf 16712106168) (lf 131948911771664)) (node (node (lf 134702322573461) (lf 114359612309516) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876163) (lf 96767090540566) (lf 1876163) (lf 1876163)) (lf 3391789) (lf 16107044904))))) (node (node (node (node (node (lf 155653) (lf 98967589650476) (lf 155653) (lf 155653)) (node (lf 134702322458773) (lf 1130537656284774412) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892515) (lf 91270471270436) (lf 1892515) (lf 1892515)) (lf 3391797)) (node (node (lf 7453250302387237781643) (lf 16107044960) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685058221) (lf 828752501791981604) (lf 12685058221) (lf 12685058221)) (lf 16040943787) (lf 3219847)) (node (node (lf 1515657) (lf 954863182198259752) (lf 1515657) (lf 1515657)) (node (lf 128107132035269) (lf 1130533261996294212) (lf 128107132035269) (lf 128107132035269)) (lf 132507057660081) (lf 17047249022)) (node (node (lf 11068532865973856010252) (lf 9371900862525073948744) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 122060220809366) (lf 1044931879700856840) (lf 122060220809366) (lf 122060220809366)) (lf 1040507) (lf 100059182333968))) (node (node (node (lf 1597587) (lf 117659421818926) (lf 1597587) (lf 1597587)) (node (lf 855785096552530086) (lf 1130531059349127182) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15638241445) (lf 13960003622) (lf 15638241445) (lf 15638241445)) (lf 3162439)) (node (node (lf 3154255887) (lf 6442778654) (lf 3154255887) (lf 3154255887)) (node (lf 1564857) (lf 1130511269750145062) (lf 1564857) (lf 1564857)) (lf 130307900154029) (lf 13086474256)) (node (node (lf 55528357437477) (lf 139646433230888) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124496039062568972) (lf 16845946950) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 112434528969722038816768052) (lf 1080958479508570156)) (node (node (lf 1433647) (lf 1135024762163822678) (lf 1433647) (lf 1433647)) (node (lf 1827037) (lf 6789149493632830849036) (lf 1827037) (lf 1827037)) (lf 1139548160517701820) (lf 1135002771930857488))) (node (node (node (lf 13221666949) (lf 117659958689846) (lf 13221666949) (lf 13221666949)) (node (lf 16711622839) (lf 882790749048438804) (lf 16711622839) (lf 16711622839)) (node (lf 15638257863) (lf 134154378674292) (lf 15638257863) (lf 15638257863)) (lf 3375457)) (node (node (lf 14161191059) (lf 1135002771930857502) (lf 14161191059) (lf 14161191059)) (node (lf 97926681079912863791333380) (lf 138001864065092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8523751535) (lf 1597480)) (node (node (lf 100617059360903) (lf 819750796135940142) (lf 100617059360903) (lf 100617059360903)) (node (lf 1504262754990112838) (lf 1130534364192292972) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 134705544077493) (lf 1144026468625399884)) (node (node (lf 8781505959783715651726) (lf 828747552714588168) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510321749) (lf 936839991487938574) (lf 6510321749) (lf 6510321749)) (lf 3326211) (lf 1135039055815114768))) (node (node (node (lf 11208351879) (lf 13690994764) (lf 11208351879) (lf 11208351879)) (node (lf 1564851) (lf 1130494776001740822) (lf 1564851) (lf 1564851)) (node (lf 108807751456828358694338600) (lf 134152767569976) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195245)) (node (node (lf 47832447049751) (lf 1144031961552699422) (lf 47832447049751) (lf 47832447049751)) (node (lf 4899528773) (lf 138002669436984) (lf 4899528773) (lf 4899528773)) (lf 1080995317913796782) (lf 14362001475)) (node (node (lf 57728185999369) (lf 1116991671688233012) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852433429) (lf 6789041405042750504968) (lf 7852433429) (lf 7852433429)) (lf 8121147497) (lf 14227767312)) (node (node (lf 16308953267) (lf 137997837058056) (lf 16308953267) (lf 16308953267)) (node (lf 778271) (lf 1071971070053826574) (lf 778271) (lf 778271)) (lf 3162391) (lf 16912449566)))) (node (node (node (node (lf 1106053) (lf 116559775957036) (lf 1106053) (lf 1106053)) (node (lf 9002839869819446395028) (lf 1130485979371716622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990851) (lf 8560118002699601379364) (lf 1990851) (lf 1990851)) (lf 3277113)) (node (node (lf 42334217707533) (lf 136355548954736) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228309039) (lf 1044925283906158628) (lf 4228309039) (lf 4228309039)) (lf 68726792478765) (lf 3441021)) (node (node (lf 1269899) (lf 1117002666804314152) (lf 1269899) (lf 1269899)) (node (lf 1044949476249747652) (lf 1130537660042870852) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1085498367919390896) (lf 98966985670686)) (node (node (lf 130303739125901) (lf 9371900864724097204300) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510272597) (lf 101164197019656) (lf 6510272597) (lf 6510272597)) (lf 2056427) (lf 819749693805658128))) (node (node (node (lf 1409359877) (lf 138550143057966) (lf 1409359877) (lf 1409359877)) (node (lf 855784546461073558) (lf 1130537656418992142) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16443547845) (lf 114361558761528) (lf 16443547845) (lf 16443547845)) (lf 3342663)) (node (node (lf 95667109314694) (lf 819749693805658142) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515697) (lf 1044926383417786406) (lf 1515697) (lf 1515697)) (lf 139104396091565) (lf 98966985670672)) (node (node (lf 810742502000967812) (lf 819749696624312364) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 138004682899566) (lf 130306155323589) (lf 130306155323589)) (lf 139104664576213) (lf 1135014320159031342)) (node (node (lf 11142328842320922066958) (lf 1135039055815114848) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1810587) (lf 114361021595660) (lf 1810587) (lf 1810587)) (lf 14093884496544902398014) (lf 963870381587218448))) (node (node (node (lf 1543577607) (lf 138550679928886) (lf 1543577607) (lf 1543577607)) (node (lf 16711622837) (lf 138002669142036) (lf 16711622837) (lf 16711622837)) (node (lf 15503777959) (lf 15570698344) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 1220629) (lf 98962489376798) (lf 1220629) (lf 1220629)) (node (lf 8412634141899923931268) (lf 127555161251944) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438291503) (lf 11677491246)) (node (node (lf 1035923583015338118) (lf 9371846805035894243374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178579145) (lf 1099009161364930670) (lf 132505178579145) (lf 132505178579145)) (lf 9150688575524852891828) (lf 1144030866671910996)) (node (node (lf 132503030849709) (lf 891797947497889800) (lf 132503030849709) (lf 132503030849709)) (node (lf 8389369933) (lf 828759097989333006) (lf 8389369933) (lf 8389369933)) (lf 3383707) (lf 327710))) (node (node (node (lf 7305658333200028598407) (lf 139651667968076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466539) (lf 882790749182656534) (lf 1466539) (lf 1466539)) (node (lf 132506789404873) (lf 13960265798) (lf 132506789404873) (lf 132506789404873)) (lf 3375473)) (node (node (lf 12282159239) (lf 139646433230878) (lf 12282159239) (lf 12282159239)) (node (lf 4899528713) (lf 1071957876786708536) (lf 4899528713) (lf 4899528713)) (lf 1974385) (lf 786499)) (node (node (lf 11745468587) (lf 9150485880549023481910) (lf 11745468587) (lf 11745468587)) (node (lf 990909030104334484) (lf 792723703497785352) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528306077753) (lf 16643981328)) (node (node (lf 64325255864357) (lf 698139315498287116) (lf 64325255864357) (lf 64325255864357)) (node (lf 193520556818524) (lf 134149948997646) (lf 193520556818524) (lf 193520556818524)) (lf 3440927) (lf 12080021544)))) (node (node (node (node (lf 1597573) (lf 136350985551916) (lf 1597573) (lf 1597573)) (node (lf 65424767508519) (lf 96767426281486) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852597349) (lf 129753378816036) (lf 7852597349) (lf 7852597349)) (lf 3522875)) (node (node (lf 112159649513604) (lf 139654620758136) (lf 112159649513604) (lf 112159649513604)) (node (lf 8523341871) (lf 11007123492) (lf 8523341871) (lf 8523341871)) (lf 62129722466349) (lf 3383707)) (node (node (lf 86441664369572064459407374) (lf 1135023662652096552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1044949476249747592) (lf 138002669551686) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16443662515) (lf 109962102112296)) (node (node (lf 130304007577741) (lf 9298276018015710412876) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510256201) (lf 127552476479496) (lf 6510256201) (lf 6510256201)) (lf 14020088513050675216444) (lf 1144008871808172048))) (node (node (node (lf 4630683653) (lf 116560312827956) (lf 4630683653) (lf 4630683653)) (node (lf 66524279136297) (lf 1130485979774369812) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449944167) (lf 12349472824) (lf 7449944167) (lf 7449944167)) (lf 3359055)) (node (node (lf 9346855575561) (lf 1080958476085461022) (lf 9346855575561) (lf 9346855575561)) (node (lf 614467) (lf 1098969578946330662) (lf 614467) (lf 614467)) (lf 139104127393965) (lf 10939531280)) (node (node (lf 8412526040113556504708) (lf 963864884700430380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 1130533264412213352) (lf 130305886822541) (lf 130305886822541)) (lf 139104933028053) (lf 1144013272338382900)) (node (node (lf 131403519221931) (lf 698136016694919176) (lf 131403519221931) (lf 131403519221931)) (node (lf 1826971) (lf 129751768203276) (lf 1826971) (lf 1826971)) (lf 1148555359906676926) (lf 1080976068271767568))) (node (node (node (lf 2617434119) (lf 117661166649416) (lf 2617434119) (lf 2617434119)) (node (lf 516123) (lf 1071941933398343700) (lf 516123) (lf 516123)) (node (lf 57731139051561) (lf 1441910) (lf 57731139051561) (lf 57731139051561)) (lf 3228003)) (node (node (lf 12147925139) (lf 100062001020958) (lf 12147925139) (lf 12147925139)) (node (lf 5839069255) (lf 16845766774) (lf 5839069255) (lf 5839069255)) (lf 132507192090799) (lf 12215148598)) (node (node (lf 22542605918217) (lf 9150548926545760272430) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107839688) (lf 16846274670) (lf 16107839688) (lf 16107839688)) (lf 69827109511255) (lf 245776)) (node (node (lf 1466419) (lf 1044920334828765192) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 11812323342) (lf 1826911) (lf 1826911)) (lf 3293449) (lf 12214255646))) (node (node (node (lf 9740205152082650513412) (lf 136353669906516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2056363) (lf 1130531059885998102) (lf 2056363) (lf 2056363)) (node (lf 136905372803273) (lf 15839395948) (lf 136905372803273) (lf 136905372803273)) (lf 3195253)) (node (node (lf 1237141) (lf 1144052852273938462) (lf 1237141) (lf 1237141)) (node (lf 57729259970569) (lf 138001058283576) (lf 57729259970569) (lf 57729259970569)) (lf 202317723697256) (lf 16107724912)) (node (node (lf 15772016811) (lf 1080963973644025910) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 792724803009429512) (lf 1761367) (lf 1761367)) (lf 136905641238713) (lf 95660598870032)) (node (node (lf 101716973740197) (lf 1130504670935449612) (lf 101716973740197) (lf 101716973740197)) (node (lf 1892581) (lf 91269531746326) (lf 1892581) (lf 1892581)) (lf 3260711) (lf 14227767336)))) (node (node (node (node (lf 1597575) (lf 100067235512366) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407855654) (lf 1130511268139532302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852564549) (lf 96768164282406) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 112161729912964) (lf 100059182333982) (lf 112161729912964) (lf 112161729912964)) (node (lf 2089151) (lf 828753594659684379) (lf 2089151) (lf 2089151)) (lf 139104396091627) (lf 3539327)) (node (node (lf 1400995) (lf 1144031961552699432) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 1071965573368102982) (lf 13758980235) (lf 13758980235)) (lf 68727329415221) (lf 139646432993320)) (node (node (lf 8707655931444491223180) (lf 9150666041026793046100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 778333) (lf 6125057699778824273932) (lf 778333) (lf 778333)) (lf 139104664527037) (lf 954858784151683088))) (node (node (node (lf 10000375941) (lf 136351522422836) (lf 10000375941) (lf 10000375941)) (node (lf 12416639157) (lf 96767426330644) (lf 12416639157) (lf 12416639157)) (node (lf 7986798663) (lf 114362498285638) (lf 7986798663) (lf 7986798663)) (lf 3277145)) (node (node (lf 149534722342920) (lf 963865983540641822) (lf 149534722342920) (lf 149534722342920)) (node (lf 1663171) (lf 16845684774) (lf 1663171) (lf 1663171)) (lf 9298240007368015970476) (lf 1335326)) (node (node (lf 56628003282983) (lf 9372062976718496792620) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707854109071898132620) (lf 127553751662696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905641074869) (lf 954873085252239432)) (node (node (lf 131403519221903) (lf 738675560167014408) (lf 131403519221903) (lf 131403519221903)) (node (lf 2056395) (lf 8560027918612425900046) (lf 2056395) (lf 2056395)) (lf 3260675) (lf 1080980466318344208))) (node (node (node (lf 10134560903) (lf 138551887888456) (lf 10134560903) (lf 10134560903)) (node (lf 1548467) (lf 85222084231188) (lf 1548467) (lf 1548467)) (node (lf 66527500509225) (lf 13960151096) (lf 66527500509225) (lf 66527500509225)) (lf 3228009)) (node (node (lf 14295670933) (lf 1117009263874179102) (lf 14295670933) (lf 14295670933)) (node (lf 1035937878814244998) (lf 1130511270958104632) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140203773485231) (lf 13691805772)) (node (node (lf 57727112241161) (lf 7822239241346715402292) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134419) (lf 5239505895649074839560) (lf 14430134419) (lf 14430134419)) (lf 113038991888536552793096246) (lf 12080021520)) (node (node (lf 12282405043) (lf 1130534357481406472) (lf 12282405043) (lf 12282405043)) (node (lf 6510338079) (lf 8707691943194918322190) (lf 6510338079) (lf 6510338079)) (lf 3522833) (lf 14362001438))) (node (node (node (lf 1006739467) (lf 131955757547606) (lf 1006739467) (lf 1006739467)) (node (lf 8389107757) (lf 85222218448918) (lf 8389107757) (lf 8389107757)) (node (lf 1117024664621465800) (lf 130857453863016) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3277175)) (node (node (lf 12416376969) (lf 1116988373152940072) (lf 12416376969) (lf 12416376969)) (node (lf 110514274869385) (lf 1130512371275055172) (lf 110514274869385) (lf 110514274869385)) (lf 132507192074417) (lf 16912769148)) (node (node (lf 11068316684945203691532) (lf 7822338331533634011208) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65426781003847) (lf 828759097586679816) (lf 65426781003847) (lf 65426781003847)) (lf 136905574121656) (lf 136347495153680)) (node (node (lf 101716973625493) (lf 1044920335097200652) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876131) (lf 13959872534) (lf 1876131) (lf 1876131)) (lf 3457325) (lf 16643981352))))) (node (node (node (node (node (lf 155655) (lf 100067101294636) (lf 155655) (lf 155655)) (node (lf 6936804533563976614036) (lf 85221547360268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1990891) (lf 828759099465728036) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 1155085) (lf 16643981408) (lf 1155085) (lf 1155085)) (node (lf 16980091061) (lf 882795697320525860) (lf 16980091061) (lf 16980091061)) (lf 9224444023324234301610) (lf 3375485)) (node (node (lf 101165137297544) (lf 100062001020968) (lf 101165137297544) (lf 101165137297544)) (node (lf 114912455598217) (lf 1071964473856475204) (lf 114912455598217) (lf 114912455598217)) (lf 132506789224625) (lf 94568939094046)) (node (node (lf 97318390292645) (lf 9150548940839411433544) (lf 97318390292645) (lf 97318390292645)) (node (lf 118211594469526) (lf 1098975075229401096) (lf 118211594469526) (lf 118211594469526)) (lf 2072827) (lf 6442778640))) (node (node (node (lf 7158066364012550996100) (lf 11677728814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855785096552530070) (lf 1071941932995690510) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 16443613413) (lf 127554489745446) (lf 16443613413) (lf 16443613413)) (lf 3211591)) (node (node (lf 3154370575) (lf 131948911853598) (lf 3154370575) (lf 3154370575)) (node (lf 1564849) (lf 891803996086911014) (lf 1564849) (lf 1564849)) (lf 139104396091621) (lf 10939072528)) (node (node (lf 55528894341157) (lf 1117024657037197352) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124504285601153036) (lf 127557308735592) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104933028083) (lf 1135014320024813612)) (node (node (lf 61026049777679) (lf 9150666042126304673878) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810643) (lf 8560036924712169029644) (lf 1810643) (lf 1810643)) (lf 9335178535360133824700) (lf 1144009971319816208))) (node (node (node (lf 13221798021) (lf 12214599734) (lf 13221798021) (lf 13221798021)) (node (lf 16711622839) (lf 1130511268542185492) (lf 16711622839) (lf 16711622839)) (node (lf 15638257831) (lf 1704112) (lf 15638257831) (lf 15638257831)) (lf 3408225)) (node (node (lf 12013723795) (lf 1144009971319816222) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115941660810297348) (lf 108863463579718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826572574767) (lf 11544059948)) (node (node (lf 127005875364007) (lf 900815589428756526) (lf 127005875364007) (lf 127005875364007)) (node (lf 1504253957554880526) (lf 1130537662727225452) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 9298276040563618513108) (lf 963886874261880867)) (node (node (lf 8781505959783715618958) (lf 1130504670667014152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510321741) (lf 8560036925811680657422) (lf 6510321741) (lf 6510321741)) (lf 3416479) (lf 1144046255204073488))) (node (node (node (lf 13355835527) (lf 131955086458956) (lf 13355835527) (lf 13355835527)) (node (lf 1564843) (lf 96767426347030) (lf 1564843) (lf 1564843)) (node (lf 108807751488355205487591464) (lf 8560181070686570725444) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244397)) (node (node (lf 10256777044238822162438) (lf 131948912312350) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729259987013) (lf 1044936279022436408) (lf 57729259987013) (lf 57729259987013)) (lf 1144046262788374702) (lf 14362894422)) (node (node (lf 10920940888539839889416) (lf 1144013269855109172) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 64327135043605) (lf 936826796945555464) (lf 64327135043605) (lf 64327135043605)) (lf 66528440295481) (lf 14362001424)) (node (node (lf 8929043885775664726162) (lf 10402988040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8523603999) (lf 13959806990) (lf 8523603999) (lf 8523603999)) (lf 3277079) (lf 17046683678)))) (node (node (node (node (lf 1138821) (lf 117659287601196) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424645268) (lf 738675560569667598) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990819) (lf 101166076067876) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 112711552835723) (lf 138554572243056) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228309023) (lf 1071946881670430756) (lf 4228309023) (lf 4228309023)) (lf 62129722662957) (lf 3473789)) (node (node (lf 10551960965571011592206) (lf 1135017065582231592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 936859236700815496) (lf 107762542362692) (lf 936859236700815496) (lf 936859236700815496)) (lf 1085498367650955440) (lf 117660831105054)) (node (node (lf 97318390243469) (lf 8855401037858544992332) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120885333) (lf 107761266884616) (lf 8120885333) (lf 8120885333)) (lf 2072701) (lf 918828887084204048))) (node (node (node (lf 2483101701) (lf 139649654702126) (lf 2483101701) (lf 2483101701)) (node (lf 1515577) (lf 10403037198) (lf 1515577) (lf 1515577)) (node (lf 16443547813) (lf 1044936280431722552) (lf 16443547813) (lf 16443547813)) (lf 3391821)) (node (node (lf 11678113930) (lf 954857684640038942) (lf 11678113930) (lf 11678113930)) (node (lf 104466222612656) (lf 1130531060959739942) (lf 104466222612656) (lf 104466222612656)) (lf 132507057627309) (lf 100066497314832)) (node (node (lf 1026919682631049378) (lf 9371765739143089799212) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724033677) (lf 138005085552756) (lf 114912724033677) (lf 114912724033677)) (lf 139104664576181) (lf 1144009973803499566)) (node (node (lf 11142328850567594852366) (lf 1144052852273938528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827027) (lf 11812306956) (lf 1827027) (lf 1827027)) (lf 14093884496544365527102) (lf 1116992771199516688))) (node (node (node (lf 2617319431) (lf 139650191573046) (lf 2617319431) (lf 2617319431)) (node (lf 2039993) (lf 1044920335634071572) (lf 2039993) (lf 2039993)) (node (lf 1908841) (lf 15839133804) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 1243039680132456466) (lf 1144013269854748702) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 8412670170696942895236) (lf 138004279984232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927727) (lf 13087653934)) (node (node (lf 1035927981061849222) (lf 8855355985369596788782) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027423944) (lf 1130537662861443182) (lf 14027423944) (lf 14027423944)) (lf 9298262528114529304756) (lf 1080981565829988387)) (node (node (lf 16174686383) (lf 1130512367248523272) (lf 16174686383) (lf 16174686383)) (node (lf 14832804045) (lf 114361021612046) (lf 14832804045) (lf 14832804045)) (lf 3178761) (lf 11543085086))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (node (lf 1466523) (lf 1130511268676403222) (lf 1466523) (lf 1466523)) (node (lf 136904835915977) (lf 127556637229126) (lf 136904835915977) (lf 136904835915977)) (lf 3408241)) (node (node (lf 14429642887) (lf 1117024657037197342) (lf 14429642887) (lf 14429642887)) (node (lf 57729259986953) (lf 1130534360702631992) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281) (lf 1597536)) (node (node (lf 11611234443) (lf 8855355989767643299894) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269653364884) (lf 6789140484234552836104) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121131065) (lf 16912449552)) (node (node (lf 64325255864341) (lf 1130484879725854732) (lf 64325255864341) (lf 64325255864341)) (node (lf 843877) (lf 1098975076034707476) (lf 843877) (lf 843877)) (lf 3473695) (lf 12214255656)))) (node (node (node (node (lf 1138823) (lf 138550008840236) (lf 1138823) (lf 1138823)) (node (lf 65424767508503) (lf 138000521609230) (lf 65424767508503) (lf 65424767508503)) (node (lf 7047258181) (lf 828759099599945766) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 918828891447050372) (lf 139654889193596) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523341855) (lf 16845668388) (lf 8523341855) (lf 8523341855)) (lf 68726792429613) (lf 3441023)) (node (node (lf 319523) (lf 117654187327528) (lf 319523) (lf 319523)) (node (lf 1044949476249731208) (lf 1044943975603830854) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1126034063570387122) (lf 116553870016547)) (node (node (lf 130303739076749) (lf 9150548947436481200212) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967253) (lf 6051171644292049518604) (lf 8120967253) (lf 8120967253)) (lf 14020088513050138345532) (lf 810743593928343568))) (node (node (node (lf 9463472261) (lf 117659824472116) (lf 9463472261) (lf 9463472261)) (node (lf 66524279119913) (lf 738675560972320788) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986815079) (lf 891820490170613828) (lf 7986815079) (lf 7986815079)) (lf 3457359)) (node (node (lf 1224988445433233416) (lf 1144008871808172062) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 680003) (lf 1130537658029604902) (lf 680003) (lf 680003)) (lf 9298240007368016167116) (lf 13087014928)) (node (node (lf 1368103) (lf 1080958476085887020) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 1071984265065775208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104933028021) (lf 963870386754863158)) (node (node (lf 105015240155303) (lf 698139315229851656) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728715) (lf 6124994650483552600078) (lf 1728715) (lf 1728715)) (lf 1148555359906676926) (lf 1117004865827602448))) (node (node (node (lf 4764917767) (lf 13422559304) (lf 4764917767) (lf 4764917767)) (node (lf 417835) (lf 1130534358286712852) (lf 417835) (lf 417835)) (node (lf 66528037642313) (lf 108863999754296) (lf 66528037642313) (lf 66528037642313)) (lf 3309923)) (node (node (lf 14295408787) (lf 109957605818398) (lf 14295408787) (lf 14295408787)) (node (lf 98531217821732469624815622) (lf 1441947) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140203907735783) (lf 13422362691)) (node (node (lf 57727112241189) (lf 1116988373153349678) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430150867) (lf 138005084815476) (lf 14430150867) (lf 14430150867)) (lf 69827109511223) (lf 327696)) (node (node (lf 3691421747) (lf 1130531058946473992) (lf 3691421747) (lf 3691421747)) (node (lf 6510338135) (lf 7231952417295469838350) (lf 6510338135) (lf 6510338135)) (lf 3326217) (lf 13422362654))) (node (node (node (lf 13490004103) (lf 138552693194836) (lf 13490004103) (lf 13490004103)) (node (lf 9224227824150015983770) (lf 1130533258909286422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1117024664621465828) (lf 15973613678) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277173)) (node (node (lf 10134659209) (lf 900815587817930792) (lf 10134659209) (lf 10134659209)) (node (lf 7047028745) (lf 12349300792) (lf 7047028745) (lf 7047028745)) (lf 132507192107241) (lf 16644333688)) (node (node (lf 8633859947400709554314) (lf 1116992771199860790) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7986667591) (lf 6789149491433807593480) (lf 7986667591) (lf 7986667591)) (lf 16712106216) (lf 98959536406544)) (node (node (lf 99517816152213) (lf 882790748511567884) (lf 99517816152213) (lf 99517816152213)) (node (lf 1925349) (lf 828759098526203926) (lf 1925349) (lf 1925349)) (lf 3424553) (lf 14362001448)))) (node (node (node (node (lf 1204363) (lf 109962840309806) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855638) (lf 1130512367651176462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906709733) (lf 11812519974) (lf 15906709733) (lf 15906709733)) (lf 3260741)) (node (node (lf 1171471) (lf 109955994943518) (lf 1171471) (lf 1171471)) (node (lf 12819292335) (lf 828753601303609382) (lf 12819292335) (lf 12819292335)) (lf 132507057873069) (lf 1335312)) (node (node (lf 1466531) (lf 131948912312360) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 1130537660177088582) (lf 1679437) (lf 1679437)) (lf 68727597867093) (lf 918841537910636588)) (node (node (lf 8707709976289488486540) (lf 9298239993616737894484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 761931) (lf 792723703766220812) (lf 761931) (lf 761931)) (lf 1139548161054703836) (lf 95663954444304))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (node (lf 12416639157) (lf 138000521658388) (lf 12416639157) (lf 12416639157)) (node (lf 7986798631) (lf 1044943977013116998) (lf 7986798631) (lf 7986798631)) (lf 3359067)) (node (node (lf 149534722326536) (lf 95663954444318) (lf 149534722326536) (lf 149534722326536)) (node (lf 1728707) (lf 101166882185272) (lf 1728707) (lf 1728707)) (lf 9298226494919463764140) (lf 548894)) (node (node (lf 88859811084653856798556166) (lf 810743596881182766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 138004279509096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664461525) (lf 963880284506996808)) (node (node (lf 7010555477762724118670) (lf 747682759421771784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663131) (lf 90169483231246) (lf 1663131) (lf 1663131)) (lf 3285391) (lf 1135023662652096528))) (node (node (node (lf 11208302727) (lf 139651399532616) (lf 11208302727) (lf 11208302727)) (node (lf 1548459) (lf 16845537300) (lf 1548459) (lf 1548459)) (node (lf 108807751488355205487820872) (lf 127555697705016) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260777)) (node (node (lf 117110136283269) (lf 1144030862041055262) (lf 117110136283269) (lf 117110136283269)) (node (lf 8486466154191170060422) (lf 891813891691561016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203773452463) (lf 14227767363)) (node (node (lf 31338833158153) (lf 819754094670823476) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (lf 2039929) (lf 12214255632)) (node (node (lf 12148170899) (lf 1098963530357309448) (lf 12148170899) (lf 12148170899)) (node (lf 8523604055) (lf 828740404681048078) (lf 8523604055) (lf 8523604055)) (lf 3178773) (lf 786462))) (node (node (node (lf 9597722763) (lf 136353804124246) (lf 9597722763) (lf 9597722763)) (node (lf 1548469) (lf 137998776582166) (lf 1548469) (lf 1548469)) (node (lf 1117024664621449416) (lf 15838658668) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424633)) (node (node (lf 1220745) (lf 1144009971319816232) (lf 1220745) (lf 1220745)) (node (lf 128107132035271) (lf 138002669535300) (lf 128107132035271) (lf 128107132035271)) (lf 132507191877809) (lf 16912449603)) (node (node (lf 11068532865973856059428) (lf 7896161336625625464904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 65426780905495) (lf 882802293115224072) (lf 65426780905495) (lf 65426780905495)) (lf 16712007864) (lf 138546786844688)) (node (node (lf 134702591025317) (lf 1071941932861472780) (lf 134702591025317) (lf 134702591025317)) (node (lf 1925351) (lf 792724804888477732) (lf 1925351) (lf 1925351)) (lf 3359023) (lf 16912449576))))) (node (node (node (node (node (lf 548871) (lf 109962706092076) (lf 548871) (lf 548871)) (node (lf 9002857885867424759972) (lf 10403020812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1925315) (lf 1044931881579905060) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 24740152582155) (lf 16912449632) (lf 24740152582155) (lf 24740152582155)) (node (lf 16980091053) (lf 891802896575283236) (lf 16980091053) (lf 16980091053)) (lf 1941613) (lf 3391869)) (node (node (lf 253979) (lf 1144014369366392872) (lf 253979) (lf 253979)) (node (lf 128106595131529) (lf 1130534361507938372) (lf 128106595131529) (lf 128106595131529)) (lf 1085498367919587504) (lf 95668450738206)) (node (node (lf 97318390292621) (lf 9372026963314640552008) (lf 97318390292621) (lf 97318390292621)) (node (lf 122060220711062) (lf 11812274184) (lf 122060220711062) (lf 122060220711062)) (lf 2089211) (lf 139646432772112))) (node (node (node (lf 1089541) (lf 131953073193006) (lf 1089541) (lf 1089541)) (node (lf 828762948696850582) (lf 1130534357884059662) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15906676933) (lf 129753513033766) (lf 15906676933) (lf 15906676933)) (lf 3260743)) (node (node (lf 95667109314694) (lf 136347495235614) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548473) (lf 1130512369261789222) (lf 1548473) (lf 1548473)) (lf 132507057823917) (lf 94568939094032)) (node (node (lf 99517413499013) (lf 783720899605282860) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124504285601103884) (lf 138004280246376) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 136905641320661) (lf 1144008874291871788)) (node (node (lf 11142112669538808283150) (lf 9372026971011221946454) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1810635) (lf 91268860657676) (lf 1810635) (lf 1810635)) (lf 2089087) (lf 1144013269854748688))) (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (node (lf 1515701) (lf 891797948303196180) (lf 1515701) (lf 1515701)) (node (lf 16040911047) (lf 1099005864239333480) (lf 16040911047) (lf 16040911047)) (lf 3473761)) (node (node (lf 14161436819) (lf 819754091852234782) (lf 14161436819) (lf 14161436819)) (node (lf 117111747322053) (lf 138001998282822) (lf 117111747322053) (lf 117111747322053)) (lf 7584210991) (lf 13087637548)) (node (node (lf 819750800901554310) (lf 8855337970971087274030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1504262754990112782) (lf 15838961772) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 9298276040563618513076) (lf 963886879429279828)) (node (node (lf 8781505959233624260750) (lf 882790748243132424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8389402717) (lf 747675611388231694) (lf 8389402717) (lf 8389402717)) (lf 3449251) (lf 1144050653250650128))) (node (node (node (lf 11208417415) (lf 136353133035596) (lf 11208417415) (lf 11208417415)) (node (lf 1564827) (lf 828747553654112278) (lf 1564827) (lf 1564827)) (node (lf 108807751488355205353373736) (lf 108864805060676) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260781)) (node (node (lf 12282159251) (lf 136347495694366) (lf 12282159251) (lf 12282159251)) (node (lf 40136939708425) (lf 1130531062167699512) (lf 40136939708425) (lf 40136939708425)) (lf 1144046262788341934) (lf 786467)) (node (node (lf 1400875) (lf 7822320307239519846454) (lf 1400875) (lf 1400875)) (node (lf 134704470204565) (lf 78074452492296) (lf 134704470204565) (lf 134704470204565)) (lf 8121147449) (lf 786448)) (node (node (lf 1482805) (lf 16845438984) (lf 1482805) (lf 1482805)) (node (lf 17114587351) (lf 127552879132686) (lf 17114587351) (lf 17114587351)) (lf 3359007) (lf 11543085096)))) (node (node (node (node (lf 1204357) (lf 11543511084) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 747682759824424974) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 13959987236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473723)) (node (node (lf 112711552835717) (lf 139654083887216) (lf 112711552835717) (lf 112711552835717)) (node (lf 8523341879) (lf 1098968479434702884) (lf 8523341879) (lf 8523341879)) (lf 68727060930637) (lf 3506557)) (node (node (lf 10551960982613777399830) (lf 963886874261880872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560226109437932765320) (lf 138001863589956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1085497268139327664) (lf 138551552344094)) (node (node (lf 130304007577765) (lf 9150666036628746534988) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510272585) (lf 108860778528776) (lf 6510272585) (lf 6510272585)) (lf 14020088513050675347548) (lf 1080958476085461008))) (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (node (lf 31339772813353) (lf 16845488142) (lf 31339772813353) (lf 31339772813353)) (node (lf 15369543845) (lf 1098979475960266808) (lf 15369543845) (lf 15369543845)) (lf 3457357)) (node (node (lf 11678113926) (lf 963864884028997662) (lf 11678113926) (lf 11678113926)) (node (lf 565315) (lf 1130533259983028262) (lf 565315) (lf 565315)) (lf 139104127590605) (lf 112163272884240)) (node (node (lf 1026915284114751620) (lf 7822320301741961707564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 16846028918) (lf 121510062301325) (lf 121510062301325)) (lf 134706483601589) (lf 954870335466537012)) (node (node (lf 11142328850567594819598) (lf 698134917183275016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1827019) (lf 828739305169420300) (lf 1827019) (lf 1827019)) (lf 140204511707326) (lf 1144014369366392848))) (node (node (node (lf 4764803079) (lf 112163608428616) (lf 4764803079) (lf 4764803079)) (node (lf 499755) (lf 1130531059751780372) (lf 499755) (lf 499755)) (node (lf 62129454227529) (lf 15973351534) (lf 62129454227529) (lf 62129454227529)) (lf 3162467)) (node (node (lf 10182981059645083369476) (lf 900819985864507422) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412670172895966150788) (lf 138004682637422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8523735087) (lf 12080930868)) (node (node (lf 8486322024707295297670) (lf 9150539919346505515054) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955422757064) (lf 130852286546030) (lf 131955422757064) (lf 131955422757064)) (lf 9298276040562678857908) (lf 138551552344160)) (node (node (lf 16174686381) (lf 114359612276744) (lf 16174686381) (lf 16174686381)) (node (lf 16980353237) (lf 1044931880103510030) (lf 16980353237) (lf 16980353237)) (lf 3211529) (lf 11677319198))) (node (node (node (lf 40134926016521) (lf 14227865684) (lf 40134926016521) (lf 40134926016521)) (node (lf 2056371) (lf 1130512368188047382) (lf 2056371) (lf 2056371)) (node (lf 136905372803301) (lf 1099005866386817128) (lf 136905372803301) (lf 136905372803301)) (lf 3457393)) (node (node (lf 14429905047) (lf 1144046255204073502) (lf 14429905047) (lf 14429905047)) (node (lf 7047028805) (lf 1130537659237564472) (lf 7047028805) (lf 7047028805)) (lf 202317723713644) (lf 16107462768)) (node (node (lf 15772000427) (lf 9150539923744552026166) (lf 15772000427) (lf 15772000427)) (node (lf 1098995421161226388) (lf 8560027915313891016712) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121032761) (lf 17046683664)) (node (node (lf 93091568025198314593337380) (lf 738675560435449868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 942147) (lf 13959856148) (lf 942147) (lf 942147)) (lf 3490079) (lf 13422362664)))) (node (node (node (node (lf 1204359) (lf 139649520484396) (lf 1204359) (lf 1204359)) (node (lf 65424633159703) (lf 828747553117241358) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852630117) (lf 114361021808678) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 112161729912970) (lf 95660598951966) (lf 112161729912970) (lf 112161729912970)) (node (lf 1564855) (lf 96768164585510) (lf 1564855) (lf 1564855)) (lf 68726792233005) (lf 3473791)) (node (node (lf 1351843) (lf 1117010363385823272) (lf 1351843) (lf 1351843)) (node (lf 630859) (lf 1130531063107223622) (lf 630859) (lf 630859)) (lf 2007157) (lf 138551552344104)) (node (node (lf 6936768500368374268044) (lf 9298122900026426048596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8120967241) (lf 6124958620587021942796) (lf 8120967241) (lf 8120967241)) (lf 114852565098911132447113276) (lf 819750793317302288))) (node (node (node (lf 11074084997) (lf 12080382004) (lf 11074084997) (lf 11074084997)) (node (lf 11511308765289750364200) (lf 747682760227078164) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7047274567) (lf 114362364067908) (lf 7047274567) (lf 7047274567)) (lf 3178841)) (node (node (lf 1224988445433233416) (lf 810743593928343582) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1614019) (lf 137999850324006) (lf 1614019) (lf 1614019)) (lf 9298240007368016167084) (lf 138551552344080)) (node (node (lf 30239724216359) (lf 1116987273641721900) (lf 30239724216359) (lf 30239724216359)) (node (lf 8117504253868195217548) (lf 1099005862830047336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641205973) (lf 963877534855512118)) (node (node (lf 97318524477583) (lf 1130484879457419272) (lf 97318524477583) (lf 97318524477583)) (node (lf 2056403) (lf 6125057700878335901710) (lf 2056403) (lf 2056403)) (lf 3162371) (lf 1135019264605519888))) (node (node (node (lf 4765048839) (lf 131954818023496) (lf 4765048839) (lf 4765048839)) (node (lf 94905178124558540946620442) (lf 1098963531162615828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66528037642281) (lf 1044949475108126776) (lf 66528037642281) (lf 66528037642281)) (lf 3178857)) (node (node (lf 12147925125) (lf 1117002666804314142) (lf 12147925125) (lf 12147925125)) (node (lf 127008023060679) (lf 2056368) (lf 127008023060679) (lf 127008023060679)) (lf 132507192058031) (lf 13423370312)) (node (node (lf 31338833174537) (lf 1135002771931267118) (lf 31338833174537) (lf 31338833174537)) (node (lf 16309199059) (lf 16846323828) (lf 16309199059) (lf 16309199059)) (lf 66528440148023) (lf 11543085072)) (node (node (lf 3557187603) (lf 1130533257969762312) (lf 3557187603) (lf 3557187603)) (node (lf 794719) (lf 936849887092736014) (lf 794719) (lf 794719)) (lf 3375377) (lf 13690830878))) (node (node (node (lf 13490004101) (lf 139652204838996) (lf 13490004101) (lf 13490004101)) (node (lf 4094074925) (lf 1098963531296833558) (lf 4094074925) (lf 4094074925)) (node (lf 1080992019110461640) (lf 16376266868) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309941)) (node (node (lf 1237129) (lf 95663954444328) (lf 1237129) (lf 1237129)) (node (lf 114912455614661) (lf 16845832248) (lf 114912455614661) (lf 114912455614661)) (lf 132507192107185) (lf 16643981379)) (node (node (lf 1417261) (lf 1135007169977778230) (lf 1417261) (lf 1417261)) (node (lf 5839052823) (lf 8560036922513145774088) (lf 5839052823) (lf 5839052823)) (lf 136905574121656) (lf 116553869934608)) (node (node (lf 134702322573477) (lf 1130512367516958732) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990885) (lf 114361021677590) (lf 1990885) (lf 1990885)) (lf 3375405) (lf 786472)))) (node (node (node (node (lf 1335435) (lf 112161863598126) (lf 1335435) (lf 1335435)) (node (lf 101717107859607) (lf 114359612325902) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443580645) (lf 8560118003799113007142) (lf 16443580645) (lf 16443580645)) (lf 3293509)) (node (node (lf 25840603766799) (lf 112155286634526) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325175) (lf 1130504672680280102) (lf 17114325175) (lf 17114325175)) (lf 139104127639757) (lf 1597456)) (node (node (lf 1351717) (lf 136347495694376) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 138001997807686) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867061) (lf 94568939520044)) (node (node (lf 8707709974640019669132) (lf 9372062998708729348180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 778315) (lf 90169349013516) (lf 778315) (lf 778315)) (lf 1139548161054703804) (lf 1080959575597105168))) (node (node (node (lf 13221601413) (lf 139650057355316) (lf 13221601413) (lf 13221601413)) (node (lf 136901614297269) (lf 828747553519894548) (lf 136901614297269) (lf 136901614297269)) (node (lf 6912794663) (lf 13288996934) (lf 6912794663) (lf 6912794663)) (lf 3391835)) (node (node (lf 1543675923) (lf 1080959575597105182) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 138001058758712) (lf 1613893) (lf 1613893)) (lf 9298240007367613317292) (lf 1597470)) (node (node (lf 88859811120682653817520134) (lf 7527091332868290822190) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898083468) (lf 15570526312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664461493) (lf 1135017070347386952)) (node (node (lf 8781505959783715651750) (lf 1130494775062216712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9224371956932425629850) (lf 792724803412082702) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293443) (lf 1144030862041055248))) (node (node (node (lf 13355786375) (lf 116561923440716) (lf 13355786375) (lf 13355786375)) (node (lf 1548443) (lf 738675561106538518) (lf 1548443) (lf 1548443)) (node (lf 108807751488355205487820840) (lf 129754720993336) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309929)) (node (node (lf 1237015) (lf 117654187327518) (lf 1237015) (lf 1237015)) (node (lf 1035945575395639430) (lf 1130512370469748792) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1144046262788374758) (lf 14228676692)) (node (node (lf 57728185999397) (lf 963869282746941492) (lf 57728185999397) (lf 57728185999397)) (node (lf 7852433477) (lf 6124958618387998687240) (lf 7852433477) (lf 7852433477)) (lf 66528440393833) (lf 13422362640)) (node (node (lf 16308936883) (lf 1130537656016338952) (lf 16308936883) (lf 16308936883)) (node (lf 6376054815) (lf 101164599672846) (lf 6376054815) (lf 6376054815)) (lf 3195157) (lf 16107044894))) (node (node (node (lf 11476770955) (lf 138552827412566) (lf 11476770955) (lf 11476770955)) (node (lf 1548461) (lf 16845553686) (lf 1548461) (lf 1548461)) (lf 7449976939) (lf 3449251)) (node (node (lf 1515669) (lf 954862082686615592) (lf 1515669) (lf 1515669)) (node (lf 114912455614601) (lf 1044942876092203076) (lf 114912455614601) (lf 114912455614601)) (lf 132507057856721) (lf 16913031292)) (node (node (lf 11068532857727317475340) (lf 9150539933640156676168) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122060220809414) (lf 891809492369981448) (lf 122060220809414) (lf 122060220809414)) (lf 136905574121656) (lf 139646432690192)) (node (node (lf 103915996881045) (lf 1130534357749841932) (lf 103915996881045) (lf 103915996881045)) (node (lf 1990887) (lf 6789149506826970382372) (lf 1990887) (lf 1990887)) (lf 3457327) (lf 17046683688))))))
set_option maxRecDepth 524288 in
private def p19163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176a318c64b0c91185632586308b8718542e145d58c2a17522dfc6410b7d18a632086288c5f19c431745d98ce21762302c67f0c0917d633f85f48c1f1a2430745bb8d1216ea316c6890c590e8634983a08c7b19a433d45b78d0216da1f8c65507e1184632983f0874318f41d0460f8c7e0e8212bc61104ad183630782568b77183412b40098b7600222dbc5b7001116fe2df80088b87170c004461f85d6187a099c11702650d5e2c483568b4716142d14ce787c6339a0a6c0670299032608480c88a2b162428a4175823605d22d8c5870b61052608c81488263045c098412d822e04b2097c117025d0b3e15b82ce890b162c24245a18b0a16822cfc5850b3d16762c2859c85bb0ae416e41e5823a0792095c117025516962c285a485970adc1654d1180ce344268cc0631a31350614f8ce8829f01a40a74cc9856e332264bc3d1192d34fe19682ca82970094200814a9a7b0d541bf4d3185de34c269dc1f904e9068602e8119036e052a0cdc19b04ba068269cc4ed08b934161778d049a6f00cc6824d3580be111c16d4cf399e61182699c3e719a934c601986091946341221ec1590aca10f467984629a0b0abc20a8d049a5f00bc0394d2b856234aa162c2af058904fe08a813e98df104c2b48c6e995f04646574d2d805601ca695c37705a932be10f8cae9a53019416f4d2780d232da692c3cd06d9336e1ec8cda8d07110427d84768cc71a0c3314d2388360d9429145f182ae084c2f8843c819f02fc1b08033019d34861b183989a3f107424084f509710dc608c8cae86df0dbc1d28370859b0adc1664d1d876a0ebc1bf45e38d02178a21ec1150879346e23f849881cb02fc0724d19836e289a68bc4010806009230dc61b0d06173c03946518d06186c1c3461f809e343a2e0c50108e9166e341865107e1062625a84b90b3606220c3c5c10c3d01fe01d807f030e024267dc115009a10f621e8cfa9a2b0abc01782c489c712042714d13805e0e1a688c4450299343e158843b06ea0b52686c1b9144d06460c8818704e9342e20884629a1310142744387855e106c1af82c4870b0e141d68386997b01a465e4d0786aa0e0a682c3610589174e637804f0cbe01cc114c6410ba5089e1138263045117962a281df0975083633485e48417083412d820a995f01a4657454f87520e8c14f85b08a93045c01e812a897f028405188968977153c1fb854887eb12fc1fa84ba9a0716041e5808b19c6125c0c0868d0bf719c42fd4c6f886e118a099c42f0265315e14e82209887310c6378c4318ad31be2b68c6e97c7028c2638be2992306b42c18c9098b3022c4314c438ade15a462c4c4180fa029a04ac07d01290c9e14c83268d37310c2b48c408c271a6c12b86170c25181e33f86069a0301f4049435786ae145267fc6250ce71a0c3394cd780fa02a2624ccd7189133f608d816d004933ee109813e99f3006420746758cd219d267bc1db04e933d608c8449081d33ce27386568c47188c34085cc99e305ac0de4c8d8b02323233ec44108e9171e2e3867c85870abc1614cef8d02188a480c213120116462c0859099db160413c85908313062413a4609882a0bbc23145f1846e17c43408608813715042d04097812e003404d4ceb879a0b1c19b4ce98b0e0f9c2d84ce7820e0a44052811099cb14f4295840e99c709ec24b8594864f05ac0e481c286470c8c1ce83268b67161c14d85b28b470f442d14ce1898631d266fc117006e10b40fe813099bb161c2d883ad0a29336e1f585ad19b3320c3214ca7800e00046534c49985a159c6244cd78ade158c6184cd5854216d22e8ccc50ba1053608c821f0299334e122857c99a30a7c2d74ccf8896333608c814a9997141417e847a994b0c0c2be4a27823211140a5463b83b6088a2dec5bd0c760e6233bc8670116204a2dac5870b69182e334860a800b00140008ca48bbf1a0c2ef45c18b8219da512ca27144a0efa664c42f008a0b2a0a3c119028d32960678ca50731331e17e844305b5020e0858082836b06d40d88274994f0e6465382c4998b19a431d42db85720b6a65fc447089606fa65ec2b9197d179e65e85e6998713040e14cc18b9217b22e5c5cb0bcd324e08c814c8b1f16042c74635992618d265fc44b05b518ce3198cbd8d26190a65dc3cd06d50b7e15c82de997332b41f54cb78572112c16f414f8232112c0a74cb58d2618ca33cc61d0bc319a42f046658cf21992652cca50bbd32ce2c285a299631a0c30d4caf889605322e4c5c90c6917e634485f88b97172c32183ea995b322c3224cab84fe326a654c399194f186c652c6830c7116be2c385ae9947186c34186589943042c0544c9f8a3e09e42c946918d2213ba23ec16b037d11ee23d83f308f91a1e1f983f509bd171634384910b8a19b427946918d221a4c335466f8b9219ba2d4c58307c2130c2d44c9d8236047413a4c9b82d6067264cc25d037d325e2c282870966169264ac45709e1180e3448602990f0aec15e83be89cf1a042f844e589ca0ff4273464f8142321a056c0ad002a02ba2dcc5b90c9e0fc2648cc910b59324e338869699231a5c2ffc6710bfd17f634985fc991f0d541b64c8d89de16543368c8b8d121a1a643c583190d322634985e6990f0f8c08384c3052a16b40888c858d3217be32585ee99071a4c3484c8187ae0faa63fc3190669) (ReplayFast.packedGroup 6 0x285c02880e49bdf002c01b806d02be297c51a89c7082a15bc1778ca906e60ddc65b8a869bd7097c1368205149a2b9454581e915fe29341d583b906d637561b088329597040c084825f075609b41dc810b1baa29345728acb1c160814545815103d22aac08c805d1bd6009457f836b06c21cba6eacdd515a937b618580789bab040c084810b1c1637540af8155153a046402e8deb1bde00926eac3bd02120ecc1d583b90216297c51a8a8302b22a0408c805d1bd600941b58a85057237541b08ded0d01382e01b8dbe9c13140420e84b89acb140420e8d649b7f063c6df4e07872a1f82702c5670b79380e16883109aeb10b46ba4e01838e07426f9c109021604640348024816306dc0584d119a2211141d983b900d237ca6ffc1fb06d937f61f281109bf710440ad84608163042c03180b09bf301a46674df787660ee46fac069089632bc6f9c38305bd2cd65468161166927e650f89f90166273a6f8c24705593796224826704da37941124abd883a11da45dc0a31175250654b8a6504ce09b455e822104222346468809f12810b2e2138039060a0b2a6f7c2b907660eac1dc80fd01ee040c1b58a3f0702299c56c8add06c237b61bb87489bd7042408582b7007200926f4cb051ad62bac1b28dd7169535ae5468aeb1ad6294a6f3c5250a29379608c841d04da0ee424084f5081e15cc28a4dd984be09b422284751b2237646498535008208fc1044de3805a00a44f74de18026103a6efc5b109bd0b5602782d4843f087c0788caf06fd0b2e19582ca9bbb055c0394d178212042c68b46238c46187a6edc31f05e60b0a4e3c9c7008a00e44dd49c7938e00dc5424dd98212042c097811707f2009204dc3cf050a026a2dec3750b7a343a6ebc1fd0259375615e82b9070131fe08d81190379037606e853b06dd060e1a584a907a20d54163818306d231fc6724dd3894a126c207453f8a5a14fc2074c9182d2028c14984cf1921365e254833c8c9b0a3c6cb45db8bb61932127c06f0179060e23582d7061505fe0c1824f02fd37466418db68bcb17941024dcf889a15ea0e2c2a119d107060e282650381335626c8cd49b9b133c0d642558a3e09ec24885910d161a3430285fb04a930be61784b51809372e1e3863e8ca705a432940c986b603225d9c08b176537261408cb29b8f018c0a34dc581de08926e1c29507ca16b26e0c3e70b6536fe214812e8c27160c2aa81d50c2616aa661c09d1985180630081ac9b7b30246268dbb885204b2300c5ef0c010956090817d04aa07ba6d5c12d085a10a42d24d9787b2365a320c3cb0c8136a626c8cd0864b0c5c1924c578286315a253c5bf07e11276253849d081d19b61ee8da88c1b0f846d544ef84f214842c9439f8c5a13bc1cf860d0cd936e614f85b09b6f0f8c14a8daa9b6b13142d642cd884e0b326d9c0db06d936c609a821a82270a341ef80e30aae044c10e8daf8c0e17aa2e3c4490291166e2cd86248ae315542d585c70ae136b60a98c189b57130c2d64da98aa616aa6d3c197198310a4098469188ae13ca202c3550701062e0c5827503ca0fdc202462d8d2216b2306c62d06490d1e66083468353075409b860d0bfe06a26d2c2950b56321408846358c6a0d0a6d1c4cf0b593686645863e9b3f16b431a83469b3b09940cc451d879214742c94d9987c236626cdc4971119171e2e386948ab315642d54d99851e365e2aa85aa8c2b185434744b5885a04b2202c40509693656020812a9b27037c1124d91884604b26c7c12d02560fcc0058ccc9b1b022c04f81111b1702e46c4c5d90bd932a61b0803319520b126c3c4231b0b00dc09740c3818600926c1c5ff0c1934862b48d2098df13e4186436586ca31ba6c0c02b05e2356a6b9c42f1ae535ae0208d6a9aff144c0f24d7d885e01141674d7b83ca0fdc0984d79836e07426bbc0410406358a6bac1fd026135ce02282cc9ae3328c1614d6f836e31026b6c1a51a95108621083030c9700fc3254d6b884635a60fd81309acf036c1044319863212126b2c44308ed188e31180709ac710b40984d6183b60a741124c8f81b6323a6afc0e901913576211812e9ab70d841624d59885e04c26abc42f025d35560c6812e9aa734ac1bb85bd8b7a189a6a8c0370255002601982af017e00240674d4f80720c1c03c4d4d837602aa6a5c43902b604f219fc04d02b634b219cc339074e0cfa284c4ad0a1134ae02a8d2a9a9314942074d478a220e1c2ad863d0c3935160ed82049a8705cc2074d3f9946117269bc53b06d11a1e343867c89eb110420e84f508e9340e1b0839899c70ddc0724c9f888e0b7a637c41b05892a2601a80788ce319c4602446780ba19a2232c46707da1192467c05d00f11a4e44e88cf0466235a344c98501c625aa18dc31b01051a065438a89077d19fe20e84f508ed19ee20a84608ce3301c0ac8bfc8cd306e42248ccc8013178400442dd88960b7232ac56f1a6106262128188815f018405745d385da174a21ec439087917c602685f08ca709ec681464b856e34fa324c2e918dd170620e85c08c831604671409b8b0a026a088c1070221165e2c0859685830abc1604113820e044a087c107021d0436083810c828304540a042d585620b5209ec115027916ae2c185aa8c7f160464f45938b02164a2cac5810b2916b62c185ac8c2f0bbc69b45db8c2e)) (q (ReplayFast.packedGroup 6 0x65617f8a88830f104469c413d96c22f3c0ad8bbe825b2ee45df815316c1038614981ac817f042c05389f8816333cc09e407b8a661682038c06101e101a600d8cf880a71054161403f85ee00fa021ccb90b2900fe1958cc88013002456a4039807a014a004cb470012010c01c8735007e130401c818f1b7e002c280827104ce3284700403f8a020ecc133803f090211046ef403f8072010c20e8ab1119e2d3c0a981571b7e063c0168aeb1ad6009c0968b051bae079c1788b4b1bd214442b081868073010c1de83ab04da01c40708039057201a417c82fd1be63444575815d151a00f419b8940807301c40708b1b007209b401f83bd01620eac1d983b9144a0b84021807b1bc602fa070c4450cd206e400d80671bca052205fc04913fa2d3c059862280f71074280844508ea09b417080b1077a0ecc1d583b91b7e063c020802d001604b46868c93047e289458d8b4f14a62c14575804906c23812038c3b3088a0ee4038806906e20b7c077838280e32c840588070807f064c0ca8097007e0cc41864071868228b2028c0411b7d00b60228dbe80132d1c01c8307005a047c2148dbf031e01046eb8027008a04b40f3800900a2271c4e989b513ba10541778d5b0ad2187433a8d230a222782028c05100e203e4538407182b603e4530405180a2293459b8aff083602fa028c15b05ea28dc559807b154100265a3802d0852063c09681e7060e375c6df804500820dbc013803d023e00e41d983b9043e02c41c1805100e200245108a091452286417a807b80f6344a038ca7114d628c453d807114ed0026004837916762c3452d8415017f360403dc679019d0026370807b14b60024502407b80920dbc05f8a4d14ae290c4f582f5086a158c689835f1a8e0abc03d862111b203842e140bf801227ec50089f500e30bd42b18d130a22061a004c049016601ec0048aff16120bd469085d100e101461d983b90706009c4e389b5135e26e44d989e1055e033c1b080bf00f601441bc85dd0e8a16da016c02d008700e44f2402d860e00e4358821f0e5e010c0168069162a018c3a38341166a012e27b84e2805b0c1c01c86b1043e1cbc0218a8b005a012c1d983b916760e0c12f82cd0b9a01c417082eb05ba2c52166ccef0c3e32dc58a425f860e00e4358821f0e5e010c12f8747016627ec59281930662025a10fc10907660ee4033821e8087058401c86b1060e010c0058669166a0b346fb8a86859b0d0412f8a0c8087012c0b080390d620c1c1b98043146a00ac15b82f502320ef408483b307560ee40858df3004a1a0403184370e8e34ac31585d500e202cc0ca89ee8087109c15b82f502320ef408483b307560ee408580431be600943408067086e297c1bb8d2b0c4e33141b382cd059e0cac189436786ba0d9c1cc8569151d0dce0b086b1150a0dcc07f8a3486e7058430b83610c3218746778cc515220bd430f8563150e0e64657837914bd0c1e01c83730bc60c1c39b45e39386178c4e9437380721a0c08f8dbf031e0104005866912ce140c6bc897d138e26cc4e189b513b2274c20a856f05de32a41b98341196e272a4becb3f02c62bd2341c68313a626f40ac89c292cf273c5708163164925060c784290a0237641fa419582160652467cab102a62a3239aca9302a62ae2358c7350d62274a0c3c1871a451d1e51081611419138e22481b909c51cbe538816114bd1a0e341872e8e6f2b940b08a82860f058c18347358e6a2aac0a98a8a8e6b056c0b08a808e5f2b940ad8a9c8d6326f40aa89ba8d07058c0ab8aaa8bc7057c0b189ba860f274c0ae8a8a84db14042228abc84bf042c0db80a6832b064c048405388520654097403981ee03f42f18039020604241d983b90216014c3418309060e0c041c087350232017401287370d620ee41d5836b020628c4535836114ca097c136872e8e6f0ee41d5836b0206097c1368a4715f20d84562872f9c161cdc10281e90e5d1ac61dc83ab06d6042c084805d023200941bb87490d621c343a38d190142287a3a3ca3b06c22b0239bce0b181d1cd61d983b90702040c133826d0442259c3a3821102a21cdc1bb80750e691cde1de83b307560ee45628e0b0d011cd6084810b0e6a1cdc012474787720eac1b58109021628dc552874715411a0e081803900a61074467807900b2017c4a08a0f154a2a5c3418341156125064b383b307720e04081826d04ce0884138821102a225f40de8ac514260ddc4a087aa92fb10747058683150e28341a08a8c92cf29840a88a651c16297a029c053147e299c08483b307560ee4085830706020dac56c838115ba1d1e1b083770e921d1c03a802480a7299c1d983b900f2017c1c08add06ee014c1658ae080a728fc1d583b906d62b641b082e312f900e6081803915aa140450b896714ce28fc56c8a9d00a60d8403b8d6508f62b742ae82e30b7a2bc250bcad50a021074222807708ed259e1dc83ab00720dac56a825f04da040c01b820500da0ef41d982670442285c52f8a351502271c1b0821100ee35944b382e30d01285e1dc83ab06d6054451b8aa103d237522f1c103159600dc2f18a1715ca2a2c0a88aaa942f285c0af81591501285e54181551539178e01b80391bd637bc5338a3f00162b542338aeb086600e456c80271a0a0bbc30c8cef0bc634ac56e8ccf06e232dc0db820f06e6) (ReplayFast.packedGroup 6 0x2b144228acb17b22d8c5e0815b0fed2b1627d85ae958328240e889e5104a26d4422813717822f0c2828ac4804f01c4216812f006e00f4006800b014e009c21381471412074456085030a0220944da884515962f5a560c55d028e28240e884eb104a26d44228ac115962f6c5ec8b9916c62f545e0841108720bcc22e8ad9863e35c2560c147141207442828ac117ad2b2e3fb8ac5826e2f140b18b5e9583051c50481d10a0a26d45e187f702ae2d9255ec297028e029c1528a0893cb248c48288a3097e279448f4a09904a2994504890511a6027c503439f852613141cf4aa19542301c6d68b8295432a840ad816117f90f861f08d9e95770a3417c465b8cca196a559c0eb18ad2ac60598b7a955736741564aa5970e30740a98c0895432dac0aa8b72953b100420384de951b0a6454644e18892138254bc44508e92836255850680e301c414c807105462832548c8831112209452f87dc941b01c414b8a97026a2a440a48dc712ce111414b89b5141a1fda54bc071052e2a5c422452986b214a40ef4a9795221fdc60e813710492a5607b838495230a940384a3b9476370a547c0a1017501c6123828300e22a360e482ac94b70a5452d4a8b83b60882038c24700e1291e5238b8694d7270455f8163159928365b08a0d02c62f3a532cb73177e02cc5d04a07977e2d840ab8bca80e301c414182ac93cb15542e04955897e027c4aa88d3026e08cc60a4071855629940ed80710449247651689e50166281a038c07114ca24740ed8067144e333407b8a6a950f2bdc5a0815f152929ae14180f3040a049c0c28d1704ea2bdc5a08a1982c6279a48ec1db026a073c14188f7123a12fc451829114be248c2c38d41143217b42ff81af034e13040b38a6b0b65299603881cf0292171c4b38dc7088a2994540c9b5142129962d78a8494232d9c5f3816317bd01c631d807092e319f42d74951950e250a038c1cf0fee2a2c67480711286254445e828d01c60f7c08785ed0bb202b44da8bdf15022f22038cce90b0e25c40388a1111a6027c532407195720a0c07b8b7900e229ea4b8cce9026e234c4b8809f0e6e17b42ec80ad15022f7a545ca8b151a2092545c0f7151e2a2c4124a8f96f229ec0c68ba701662992546ca87151628465f98c21042a30a2507ca11141e09d2038c18d030a2e9c13a80b303ba01c45e44a8b826e2a1a544c3df052a0c4c0718a3a950f25cc469897914bf0a4452f4a8591ee247448288a312460a2c52f4a8393ce055c55d4a8182ae02ea0fac1f504e929ee6108b7902ba300a53bc4c10b69287e04f89b9098a287c2f64a71813e0a3453885ed0bfe131c0d74a71813e04441e985b094d70ecc13a4a5b82d606f423e809d0982296c6fe4a678b8e16ba532c0ad1791298602e8c9294bf13144dc8a5b990a370a0a7c14f028e019c1c248d591aa25da52bc5fb0bd9294e06f810e949b12ac1574a47975a02cc5e94a438a76036c1054a3f8a9e1682472c8bd098e2392030c06100b2041250cca1911ed251625485a292431bb429f48d5924204dc4ab45df87c2368a068c945013e2352066c3710709000e2ef80d10006033251dcc85021d28de6c9810e93b304744ec4a359b86330c6fe4a3184c60812514c58b02de09d24dcc3e513712896239857a9443016403c4a1f8bfe06ba46fca1710490b4e46a82d311bd286645187371229285e3ee873710f1284e14881108c2b308c5fd821118b50c963208615064928365e58dc718291cde04f82910e6d282609b87f6940b1514104449784160f2e213836e864b0f2c24b8324938705ac4e14a01844a088c4fec44913f7019c66649f5814222c20efc1df0a2927be1038209008204ba4f5c425083a15fa29cc4710a71278628b853b0b2627761e4886e93b3077401245398a7215da341c3cd058e1a0c1b449d3826e2efa300cce7052218024e1c1bf1386070a4e7cc9d1a8609d24e5c03d1ab9271e05689b50279270e0318c92937b02b44da8bd293770adc15c830a9373027c088495592aa027c47341f3850607ca4dac0a3014222f24d9c351188926be09b8c1c92fb0c54185805f05bd259e02e8146928302841f1811083e706640f98274919f13742074747898213c2192c08b0649060624b81808e8b05bc18c473787be044239ac4db06311cbe0b784848dc300f46aa46b181c60f7c0874683876a0cd2340c0db06dd0606045818089af05ac0cc44d389a6135c2074679852236322b8c28f0ae1188e2c18cda85bb0a6416e426785ca099a10fc2f5043d188621c8dfa8bc701346ee45dd852636d20c3c433030d174614f8dc48b9f0f8464845c387a2365a12ac23504a917061f28da4867f0bd419f45b7809a35b2019c0331ab50d9e1f2836686270a3c18942af850a0aba2d5c0631add065602f81948ab310b46eb44ef879213ba271c2f11a250d960198364886b108c09841f9888a1702060c1f90181109e0228d5682670114099438d853616c21c1cdb719b232021b9c3c507d50d9e14a85aa86270f742ac43078a760db217cc1111b1202ea16ec1cd19320ab216ac3db0b060fac66d864309823224193809d02210b3e66c85aa859b14ec6d942af8a6a167a138c4b30b4509b615084d90b5d099e0178415086e01cc2e985cf0b9a32c467782c5071a0b52060c0c11afd097e0268d4a843f105468985691a7d))) (q (q (ReplayFast.packedGroup 6 0x240c8858714ce09d428980c11afe031c062854d003a005c053838d136a04141d1836b00760b2c5eb8be102b22f0a0c8c02712a206440a38825026e239c04f83bd045e2a7c5e08275014e00746bf43bd804e259452f89608323254401380171afe09d40c883bd026e01646e38a7a832324f41178af6816b02fc4908085004e06444a18c41016923564bb88d511d229c44d540b59242299c042884519d226d405a88de9287250c57f88bc8a6f14dc20741918b0e005c6bf8add032124865428951104a248409b8dc71882016453d4921804e25444128137077a051c473809f178214761178836877b254401380171afe24844b38149088a2a0205fc027031a358c0228037031e0034007800b028e029c6bf80bf0a3a161c13a83ab077a0cf228eca85004e254428e8921826e239c04f8a0e91cf232c467c22f1841147649e822f15ee247413a40bf828e14742c3827506a202fa28ec51d150914664ab89ad0526146228ec951104a04dc4da8a0e806b0994144829b054a00d4548451992ae23544d688e9143e26aa25fc19d0332034601e8d62807703f46a7836a806b009c01a84ad033a06640478d62806b009c01a89e5104a00ec006800b028e029c4aa8a09006e281a01dcd63032e34040498015028e25545044035804e00d40cb819d1ac600340058037028e029c532851d0a3213fc3fb815902ae2e0a01ac085119e00340058035007a00ec0a380a70332239c23984ff020a037c06888f71146241449184bf016a0f9408740d1940e03440378b80919f009c6808d63119e15f2473caa10fed233e0cc84ff136a2f32335c01f0022024a2d9c2bd056e0da228ecba915622f2a038c4db119d009e1238027053214741428585164a0ab403881db15ba06d411140718a3a0a14592866b00e22b9408e8b3b124216841d183d10b6625cc1a88d1f0afe310c47389749243009c28e8b3f169613744904b4b804e2d1e14c85ae967f0a6426d85ae9677009c28e8299166f37241d185b095cb14742c28285004e0a6459282ad15ba09d40d985ae95bb0ecc2d84acb8042004c0484a8b87ca0a5408745a5850a15041e785a491cf2bfc47349e181fa08124eec2951bf919ae01382990a3a0a140e68df0840b2c3401b82048b23019c0e3451d8a3a221a297c15916f114760138add039a277411d827d053a076c3ee89e1110a14742c38d411596220c24887f710f2115c00483df014213cc0da866b1516322406f810c8a3b01c44428027053a076c444880f0c76129413d81b90d0a14bc28e859093c3009c14e81db00e22b9459b8027053a01c44f0880e966f18ec0dc8cd093bb2b740138247053207344ee888715962b844228883092222143fb823308ae317c62e841d12e12cd64b88423083e082a4eec887159621143ee827b146e17a46458883092215e428b89dc964b009c56e81cd15c32b843ee4add848e2b7255dc3e301422aea58dc4c1013a07022dac35504330b1c65d41c387ce16d20dfcdaf0431018e0e181bf00c6335a58ac0a918fd2c3610283c1025d2c2621484b68b23082406d886e8a5f09ec0ed80270a2e221437488890dda1f7431d84a5028a1a14320851d0b22218c43784870a8614bc20781730631278613d81db13c21a142528888960b0d541e682c706d12bfe0508d8b146d2be66448a3695e30a6413e82ac95c32224327888295bb09f40138a7785320ab251bc28d128127be0e181bd0892324a4b9cc59101d14665c08bcd01662eaa013c247004d13de28c85b8894b0f9414a8c89146d0f06102842d0411095e12b89b8877329dc4b9439f82d229da12bc5ef04ad0606103842913dd014604f85c0804f01c402882850302009c14d83b8804f014401382850b420f44431818111060f042cf8487104a2224038880f01160e7a0c0c02700a20a142d083a30b3e06040288027050a167c2528071101e16841e888630116025c44484f70a021fdc4f781db108a15dc442855504662eba27bc051004e0a142d083d100e2203c156826315ca2b720c0cac509ee16ca03fc1350445014613e88870b0201c4407827b104a05a40138ae11112161c14d8ac50fba26d46738601020e0a440d685e9098216ec2fb85b303a606041d183af0766081c104827510c6109c028807f06792b86412829300e2203c0b487dd137217b42ff8ae08bbf0a4c2ef4aeb82d205ea572c2070412035c6ae857e95c30a4c0518dcc804f009c13e8acb104a2b843ee8169013e220c53bc4c70c0106b61488c890bfa04440d683d314ed2b864a289b50fba218c673808b1b152b7604b8297110a2114431808b15ba08cc3fb4add854a2ea24eec5970a762772565c071101d2b1614d82ac958303cc1024abd82be3062504cbb917962b040a88967177d009e5048297004e09f455e4ac196c22f2c0ae8bb891d70a4414988ea941302b45044a1196ea2da40af8b769413009c4da8825108a1fdc5048149088a259c5084a09826e28245e08b5f01ee2ed410a8bc6957b076c10280f3044902d62f685d9016a1fdc504c137178205745db43b983a20ab2013c027085a01c4097800d0016080c01b803d157a07dc213827d1412088c66683ff07fa15140ba8a2704ea0ee41d5836a944f0edc1d4836a9413088c513857c804f10b4038812f001a002c0538037007a2af40a38a0903a2009c56089b5104a) (ReplayFast.packedGroup 6 0xecc26e84db0b42372413a85fb08490b4e2d883a30b4104b60258ae1053600d413f82ad0fee009c2c384a70482040c09684b1031605ac2d883b304ea0b4c4f78017001635ea169c2d3193610a40988333801a002c05442d3807a335c098801707ee07920c5ca67138d04b60258ae1053600d413f82ad020603e412084a70fee009c2c385b10b5e0ecc1f3812d02d613740cc819704ea13d455083711926005c6bf818b06620ccc4be8c3b17ee1a6c5c08c3705ce1a24169412d95c2299c4da80ad025912c62118970894f012c570829b006a09fc316404b855600d4570804b031e0a6c59b88de83d7054460740a780d2008405341b39aea10b46f0411383ca09d2025cae1006a0a6c3fb88df009607245338271015a06cc4da8351022506ce01a88df04e206ca0f4c4b10a62167a0d9c9b506a22f5a025c27115c20724668854f1b9226d405683510096063c5eb8113981e05445e140bf83d607a45f6403595c20a6c01a8281004e1fdc472851303660ab411680f90206093420e8aa106e2221460480bf125222c449589f503aa044c1c28932817f1fdc09080be883b0a6c1408971083e10742cf41b395c2074414d80350502161c2d785b103660e8c1d98dc90b42327425382748a272b8414d80350502144c2a5c2410559144e15585ea884b10942898ce50a9517ae57081d1006a0a0414d858719a216c42a781b9076637242d08223193a129e21285130dda01c2063c28d018d00d605f88870fee00d4126888311ce2b8414d84a7126e147c22b8c510bd6312a253c24d094d24e608387dc926b0f3c1b449218a76359a475c299039218b2474c2931371239e1558034894f1fdc44284a7110d239625a8dbb0b3d237e01a87f691ab0a042fac2970be9234e140807a834b069460e474f86b20dfa390c28d052a25e22ddc16904ee16ea2cbc2790b2d07c61ff8d0883a717a430181f080ff17a42f685bb0bfe074c03f81a684e30a1c138471f850e14942d046e9803e006458a45fb8e9e17ec143827481030204345c3cd067a1a2c19d46b1811a067a346c01f0032029a345c2c706a518b612682ac8c270a1c25984bf192d181625584bf0b3d07be0ea81ee8c03100c20484de8bf7102c01181e4803b079400e800f01250b2e6448c83059517de2998c968beb090c156407b879e01ea2e1c1e10449168e254859c82cf15540b341bd9912320c4ee8dc3013a06f2264c2b705762b2c2e143e587a213220dec4c1038d059e147823103aa041c1f283670b82184c34a809d02ce181c6d881bc899b121c6e444c9895e0ef6298859c87730f442d185a1093e12bc6a442558886103a128c5330b3906b600580aa82f706640b2c03d086903162938356806b221c0bd80c5006a0a5c013825103920aa40b281ad017e1ba437688830772095444241ad926a24a438f8721077206b42fb89368773161c66885b103660ecc13a81e300e215e420f857c82cb1f7405f82791106203c444849104aa04841f28295110a0ef40bf817d02ce05944ee85e919160ee20b2c09d016618b426081c7026a0ee434585f502ca11342be43bd8bf61a341dcc51919d909460bd8035052e0ab413f8027106e220c4078121092236f20bdc0c5039a00d46198da902f506b64948235126d05ee0e68297004e20dc3ee83b911120ab413f880f024203842f685d9014202ec037816310aa289423984b5180d038614a8940818b038401a80c512ae26ac474809f14be26b46a089a30e6e17b42ec85ff151e13340ab81ab09823342062c0e1006a0a5c1de8279104a220c3ee8a5f111203140bd8884818b20946a08a170bda17fc2ec87dd136a06b466881d3098206ac05684c90bd217b430185ff035604d411380f70af22d8c28b80c4835f055c0d5c1af04a206aa2fbc51f08ae318c62e85eb883e25c2266c0ad17bd132e07782271bf20e121dec027127a232c04f83bd1a82257c39b83df0bda172466884cb098202b45ee83750691132e0138d4112be1cdc2f685ff0bb20a4404f8cd1098206bc264c157151d129e12a8882835b2804668417b99ce131c2f6866f1929038644389bd039e00d414b8581006a009c41b88250dd61b9c40789b50fba09e40908169020e0a4407088891a8206b450b85f70bd217b4300817b02fa16ec2ff84c9099a0224043849503b2075c25381a681c30a440838169024209e42c089b90bd217b42fc85bb0bfe05ec0be81d903ae03840d38089010e125424584cb094f04e4253451d84320ed467545198a2e15e21dcc837046a221201ac0350fed02d61a98c0e806b00d415480b518650b2e14a8a34843b0a3435840358fee221c01a80b5017e318c28f8579110906a60b08c5c832301146ac40c781c60f7c10e8daf021d03160a981ee806b1fdc01a88448183073453b4035804e00d425a80bf045e03140608938818b145c05f822f03aa09e440787dd02420a344a081ef0c0a17aa060c121181902fe0138836816b009c28e8844807731545ef834118c100d65468035055a00ec3fb8167039e02d453380bf11aa255a05fc167039e209405f88d3013e0ee205fc167039e02b409b828b0b0202fc13c822f15362f040d4809f11c902fe09b80271196027c5e440b58a32254441288eb026e1f742c08107013e0ef40d3827903aa360a01dc035055a073c05f80b5033e1fdc2128487004e)) (q (ReplayFast.packedGroup 6 0x10d2115c05905c208ac23d805d13960634171842115910b8e023800714a501761dd83a900ba109c19b84ff067908ae023800702820644529414187520edc183405d84e60eec13083a9095a0cec282819c80b30164023800713aa0bac58b4059808e001c17a82e91399011e0038037008e10d40c88059146a2c5a02cc007008e064401b843505c628d45804047800e0b84023805907de113c66440599592011e003804700b22c5c2b28ac680b3114c02d800714de01745538059143a09a41378141045a056410882210f06028444d404785d2011a0a0c00705c20ea41db8a35148635cc66f8dfe808f114c02c805b00ba011c003845f0aca2ab4539822b0346114421f8211028217cc10680fd19c6293a115ca73155a288c13483b104de0edc123822b167a0e24573837d042623443d5456585c214141a9445f88a6016422f8acd08822b3c1a08a1488bf114c00d858b0b12045c509840f08460b8c5804453806e0b8403c43ef95fa0b8c589400785c20fbc02f800688a3040c573444f87760ea401689b906750fbe17a82ef812a2d0211bc47f09da126209fcb29005a2b2201fcb030a062b0a003c2ef012a0b844ea89c9084e06446648d73000e114c2088413089e11444eb89df095a14ec492400793a208dc1f782ef1392284c22389db022e10bc4f1894b137e0b846b9835d086206440f38427012a275413982610b0e00fc3258a65033a1984333866314e2139c33a8659000e116c0ac8523138a07f44ef4007800e04fc22f85550e3508de08b82ef139210bc4a589bf022a284c22389db13c610c40c881e705c2011404a89d513a200fc53289d70cce199423f860b0c2214444ef8d75138a15940ac8213046d2996509844713b6332418e842702ee10bc04a89d504e6098401f864b033a275c5388d1a85df0bbc04a82f113aa0b8402f4095822e108c04a465189fa137a232cabf15a215ac23286510cb128362c5858709d613b426f8ace92c3137c5a1494b8b16162415c8960891315bc57742c189120b0212ac5890b0a09522afc5690c1110e62b48b0a858b2c742af8b1e831710e40268ac3005e10540c58ad114f615a4231418b882a16242c281fd085a15340c5835d0aba0b146518a0c84ab07f40c540958b16162415c8254807b00f40c680948a07140c532461b8c363452014c029005627b24a3c94b0986251a53dc65f04520bca53bc0290822376a161c31f058529962c5858514c929c62c5858509d613b44eb8a65831e2c22179c2f31a5d294e52989c905d62bea529c2e305e22732521c2e915bd28ee2b1856f15e528d617482ef15f5289607b8a72943f2b7c02b8a9e942f2aa402b8b129427162c2c48117056e10bc2074a11882a104c5854a0f850216822a3c05d0a8d092612480c08ab7123c021443b86ea10ec2ad4a0d8872118a504c1fb0a9102c621c80b0898b13143114a07813e27ba1cfc0a5073d281613d8491008527be1ed83c7022103460fe80d093cb27944f78b8e94032e441758c6a93eb29ec0ab815116e127be1788c6693cb0b8c1758b8c938f054460e49bd97ca0d0463a49b9831a109a4dac18d13950ed61da83a706d126b60e48954859f0f6416749ab879a0da24d4cc5f18260544613495584fe2aaa4a8c24d14491a5e6e784f2895312a412842ed87861d8c4aa88d30ed60bb43b7838d07ce267a176c75312aa25444cc89a90ed2130c1cd839d1b6e1a5c2e4834305a20bb41c249a992aa0f0c3b188d313471dac4cfc3910ec9266614089448633127c18c4347814a0d1a176c6990bde0a541ec8a5285cf0b9c17982ed1869264e11f863a90bf073c5064267809e099a0f4c28703d11cd60b9873485ab0a5416a45b38ac2351a021c3c700850376430838b10bd030e29d85b301ba34dc061836e92fb09ec2c9497981de0e121e5c0db0a760f2c4be473d87b20f6c454473b92f21cf41c5873a92fb092c5214979871e0e4c3a4414b8232052a4bbce070fb11a36069868c92e72e040a98c1691c70f641ed83d511c525c604f8a1292cb236449483db052a28ea29bc53707d52586225840e85cf30e41738c3c92bf2e0c5be82e516fd0b3e16783ea92af056c54c4955878e1db24a8c3c50ec1250e6b9818d06711a361ad868c926f20741cb882892671fbc1cb87fa883f2e040ab8c16840f107c211820691c30f141e1885e91b7155442148d991b60e441ca88d891b7236c1c588e0925324a41c88395133124a64d4838b133d239e1ed85cb0219237e1fd840909791a6e2148d848d1b07746af4689878e0f144344203884e0dac10183688bf70f1c1e188748bd70f6c65c405f80be151e01b80788a6f179c08745138ea6022c3eb44f589ea14dc289815502c2284229bc4f502c60564508451396da056c5ff44f589ea144c0a8815d1421144e60f8153171113d66058c0102ae2dba266c4cd182a30640b18b72899b13345c1815916f513360ad8157185912c6081820a894f0f1c1e28992884b0ffc1f9854482230fac2f3811087ef0f0450243b38a4e14da128c3cf04a106b62138dbb0a920ce2004c3ab099a00220a1c121181103ae0758143044d062e2168546825b2f7c2b68bea814f2f9c2b78bde80971a34053840e801b00340d6403580961fdc013803515c2161c14d827f055a04b42c6824d0482040c20e818b02d61ba42d885af0746) (q (ReplayFast.packedGroup 6 0x185c30c8cef1a5603ec53c405786be0d844ef810114b100de019800104ce10dc003803706be0d8457789df14b215bc07a860914f2195c6778d2a806f00cc50883b707520da421b800100720b4400382610b0a09bc484871512260c4401b805701ea082409888ff08520684577865514b1068621b82b10c9215a428d86590cae34c42dc8cb10582294202bc2d107620edc1c0890f06ee29a42b7857f122100ce000803905a2001c1d883a9076e2c0402b836916720d7c48483110066068407a838114e60ddc48741a195ce2ce4130826f149e033e10481ed11fd015e01c8b0100020b440038d77007e289c52783611212015c188400180722d04000855d0ad2158c5aa803f885a0d3a000c001000e00fc4e4815b15462b0c20b8503160e2c0c0c38657015f33bc02cc61f161d00fe01f843700720b4400083110b1216140578059018710b46bb81fd144e153202cc0590a062b5a02ccad7076e0ea41b4843700720b440008311000e161c02c8b4513ae0d7c0ad821f13062abc20b84c3168501661db83a906d200e400082d1062210dc06180cf00b2277a067c00707760ea42c2835f1302033c248848f125e0cec4bd40cf843e279a061c41713ce001c0618b4d030e19646588a770682280c2d58a2a818710dc10f84eb09da0cd45a940af94d62714281815b022a2a7c0578aef043e13ac276833515d902be00383bb075210b46bb86e1144e290419e80af13e500fe01c82d100020c4400383bb075208b40b1856f14d627241158503007e10b46bb86e1144e26dc19e89b1015f0d8418f897a807f272411682d106220ea41db836913be0d7c2bd897e800300e40038037000210b46bb834f19be04bc2ae8057007e10540618a4102b228e451e850308ce06345288a5513da061c0188ad8807f001c01c80011aee10b41a78cdf00ae10dc2ae8adb007e05645518ac308ce2c1c0c3865719de34ac1a08a6d143606dc05740c38002337c57b8007007200dc0008d77085a0d3c6b181e700ae10542ae84370c2e32c432c845d09d60d8409783bb075200145698503031a0cf41a840578aba2c04527836101ee29cc1bb8d5307da32a2002c375000a3812000c039000e0ea41db836900022c0459c8033144a2b9c2b6841b06ee32a407e8a4e80670d7c20d82d1000e0ec42c283b70202293c019861d0bc2331407d838114e60ddc68180cf0a3e265a000c007086e28440008b0b00ae34ac53c80fb0002001c21b8a111616015c6958aef02b215bc55a8ad10a06119c5a281a11699015e00386250c5232c432f803314b2040457781590ade2ad4568850308ce2d140c38b4c808f298c0ac8a688003011c508800706fa00041af8b0f14da03ec02b4001808e0df401c80c30832000407d8a6c80030dd42b48007073218e431b8cb119de0e1c0008d0e883303ec53e40c387620b441db837f0ad20ea41b4857b018626540ac8375156d0e66003839886fb0ec416883b706fe15a421b83a906d200e400383771a56189c31e837d06be15d44ca437d961e2a8c28882170875011e2b48437000e011c69586270c7a0df41af8363161e2914288843b041e08545308adb07e60ba21bec0071aa5011e5088569000e011c07d8a7d14da0d7c1ba8ca70b79011e01c857b06fa011a061c3b105a20edc1bf8af301862b6a023c04715a50df601c857b07620b441db837f0ad20ea41b4850308ce0df40d08b51160e030e1ba80c28343284401b800704c209bc0c384ed068211fc32c8663083203d4104813102560fcc0bb818d034212644f4831f14351066134826f044a282c0db8966882f13f419a43ef8446055c480405795462b6c02b843c8677063419e43358b16161c0dc84e0845708ac4eb42e9808235a208acae902c6275a034cb330a062b3202cc15b156900e6174842300720164034834f008f0edc1d4836907620b441bf8ac3008e2b42061c35f132901a61d882d1076e0dfc211858b0b120ea408b846d081e01a40108013086a030c56183750e920d841af8a3d1aee2b4202ccad30073016421182b1075216141db85030a0a0cd433e8475152e10c419d834f06d20df423f8039082e0fbc5878b55156e0d7c27181151336267427b8618882f106420b8b0a87df11fc1d882d1076e0dfc218858705620dd430f89a5134e1d34314855107e10df61db83a906d20ec4168837f168a2c0c0238c7c80730edc1d48423069e0da402c85030a0a19f423a833b08622a5c01c82b108fe0df45858aa3161e105c08a861f0a22166a1bec37d16ad0e260ab8cfa86fb16142c3835f0986262c24789a0869f16242c28d77144e151219dc007160e2d0c5a8802f0832187c3128cb1070e00cc5a68d7714a90cd601c85050a060ba402c84230b1616241d48585022e11b420780690042004c0978435031a030c379833509860cec1a786db00421614247871704960df44ff89f30cd2055c4f8437d863e02cc5838d4d14350d3e35b848f0d5d0cee2c5858712c10cd62c285870e861d443a5848f16060d841af8a511aee2d12183cb111a262d5a174cad70a0a00e41a742e3898e133c4c3422b8a06270202cc9e706120d4c2828ad6808f0d7c2b083751329001e1708007008e01646648a52807300e41dd83a90a0626d419e4059808e001c17080591ae6294a01cc3bb07520cdc01c833480b308ac02c804101b6) (ReplayFast.packedGroup 6 0x6440148ae303fa2cb42b08b2e8053159c59740058002064421785890b0a00a46bb81fd000a15742a2802b1992192c01c805d007d00ae0008029032207f457b8001060600c4002c001007a00ac17b8004805700040168ad6800b00dc002802b0002064401481fd1aee145c5098431084e05dc21782b7000e162c139858904c20ec42c28587076e01146be831d065a06741bf8047022a058c0ac8411137e33d44ed8a71030e196c68d404783ce1fcc0278055122a24642fd804680ab0e2c0138784809f246c1c58922808f0f641f586450472322c305858f0cba342a022c1e706ba14ec3fd816300a900f601b8005005600a40008191000e35cc29d8a19121500de002802b0002064401481fd008a001c1d88269075209bc1db83050a8e017c03c8d73059a016c48584050442011c4c2896b01c61a4a002c0010322011400383b107520edc0028305007a01e46b982cd00b610144c28b2306ee29fa002c02b0002064401481fd03ce284c2178007022e001401b8095129627540278aac806f273458b8303006d00160008191005207f46bb858904c2161413780051ae632941fb404f8be22cf2002c02b000206440148d7703ce001c1ae853b009e0c0c52780051679013e01580011426001c4858b41088a2a0a015c001032200a40fe8a13000e013c4e2802b15ce02542228303006e2bcc50f8d7306ba16f2027c001032200a40fe8a1308620114003830500be01e46b98adf00b60d746a98a68805700040c8802903fa10bc0038117138a00ac56f894b05ee2a7c6b9815b0a76242a015c0291aee00040c881fd14822714015842f056e001c2c58589009e2bcc30f85bd0c5618a41ae85d50cbe35f419f807306562a7c08a8cf5030e2bb202ac9b7139a00144f140318ade2d02014c0010322109c0bb8055085e0ba41d483b706da35cc18283031afa0c74196832b16820bdc15b800700d2279c014858b0b12015c5a28b1d0822174c0ad8ab519ea00c45a64057849629741b1887280ab000402a8d7306062d04000842700aa35f4196827304c20cac0ce8d7306960bdc1818305085e0adc2c5858907620edc02b89df138a27342b5805902b226fc67a89db0af60dfc4f18a7106ea269202cc9df138a15ac02c4057800201546b9830305ee2bdc0b1805700b30ec41db857b06fe244448b838b123d015e2b5848880ab00040c8826104de359a029cd7d089e2b22026c5111a1e33fc291403f828211ea01ec00105f6017a01cca3b168100c60c3865b046d00060008031164500de56f826904de111458f83ef154d00c61778b11166200c40008b230072279a018c03100022c8a018c031166200fc208803716a6162c2c3844709d2137c01e81a309d6015c4ab800715320134058403780622cc401b8b53007b162c2c384470ca100de15c8031166200fc003858b0b12045c01b8431081e10b4226806d14d600bc5068464806f11340368a6b007e001c01b8cb10cb2312468540378572162c2c48117159e111c271840f085a2b42018cb31007e1044226800709da10cc02c8037015e00c456189c1157e29ac01780c308c232c432f8229043e185c2f1805515a100c659880af006e0164219803f09da279c0618cb1019e00fc2088007022e03940b184610cae197c273822900622c2c216894b161e0e2455140318822001c0188007005e014c18e81630c2e178c179804900aa280c01e8a2a80ab045c2168d7700a9039656d8aef0c2e35dc52040cf966200fc01b80af00b2279c061800701c9030e21984ed0822001c08b865908c211743108163153e252c216856915dd02be01b8059086600fc2768411000e02bc32c86571962139c06780c300ae03d44e489df00620d944d880fb136d03d60618cb1007e104400380f50b6e2a8c55a803106ca27c451c80fb831a282207ac03f1962030c00380e508222ad407a81a304bd030e2c48585018503d65858a2b006201946208a0281cb32c428b8306819f001c4e080571532056c0c540af807e1044003845d0aba0954034c5630ad22d5201bc059086600fc27684110002001c57d8ac7139a00dc0348cb10cb211742ae8255058901a6003803113ee06340688549163a07ec1b28a48806f00bc21984ed0822001c56f81630cf61964658803100a627dc18e803680b3000401c8b2280af0ec41db8df480ab252c51c403f800200fc58c8503158d00fe04a80690572162c2c48117007e111c2078429169100fe56b850316062d0c219803913ae00bc02a8b03000e015c5a28d77007e29442ae8d3080af0e1c651855e80ab140c01c89d7005e001c2c58589022e04540ad8aaf08960dc40a681b3041e29d45a28c7d06f216ca01cc2ff00bd00de0c6809680030004598403180620b0a019c473137500060008033086e00dc6bb803f0aba00e46988a5c807300dc21685890b0a35dc513854d03fa00cc21b8007148a2b6c01c8a6d00aa0ddc6958627041a039410a8b0e807300dc6bb80070002291407b89c9009e34b405785cc806f00cc21b800100720b440038a11006e10e458584630cae33bc6958a6d00ae0d8c52280f500b2272202bcb0b076e0ea41b4800704c209bc484831101ea291407d80cf15b500de1db83a906d200cc21b800100720b440038267006e015c48483110202068432485690cae34c46778d2b01f628ca0d0c43714b2))))) (q (q (q (ReplayFast.packedGroup 6 0x76c11e820882e705cc18c422989ba2d1a05bc3170bb218bc2e480b706420d1403682bf1c05088607085e71901087e1ed8970842b0b1c4b442139912339a108c34719cd083e10a8211183507ee5fc821317e1070601a86b283670a1c38f81e91966128402641a5888219fa0c3c07b04a2096c12c8cdd0b5e13540804013802627620c1c013076505de00983b880e3004c03841758026273a0a5c013093904fe00984d28203004c6e940fb8026060a04ec0130a7d02660098cfc80af004c672404d8026103a012c013004900e613e80fa80630b8c4a340298bbe32146734023847a3582009c69f0062004c01181c90099008e36680290dda004c01c80568027004c37c4021847618ea00dc2930989004e011801b0026008404e80990295027609f8031013a1574014840708020fe4205804b02020aac23a8221014d040609f8031013a1b3401481010de5043e14d81fa82031004203840b07f204fc018809d0096131c1108bd081572f4c0d28c4e813b0a640e4847c8053026437680290d7e1a7c38186cd11d217bc34c85de813300c409f801b004202a4193404d806209fc2fa813f08020a644e1404787b20faa018c6ed08020fe4018804d078e040436186ff133211d402386f2809b1a7c35f804d0dda026410786f281331bb41ed83eb0c86322402688e90d9a02640e686f281330a6464489dd013a04fc200801b059607041358c9304821292026c6c3006210041fc84eb08ea011e09f82b90036008437c845718f631b4054834117cd00c637680390e0600c435f86ed11a605dc1ec83eb0c86322415c8295021e037c1c2804c806f058c0af8b70806719c40c38151157900c637680390066026401b80ab039a00c201bc0330dda00e404c824d027e100400d8c9305ba00c6023803700621adc39f834b043d02ae019824d04560a5c2fa825b1b8a2b54376803901320fa464380ab079a0d2c39d40ab827e101c1fc84bd0a0e011c01884730e7d026637686f30e060f640ba4095820e160c14a825680af1bcc35f8a5f0e0500ce04a81b30dda025456582bb00ae33ac01986de812b015c15b82b9061602ac15b82b9061a361c607840707f212e400982b7004231cc04c809504522ec2055c2b90036004c15b80ab1bda0c3a055c4070156382462240ab827e142c0e68021003602ac09f82b9046f26f4635422d8526133c05183e0845708ac09f82b9145e2c8c1a08b528457006c01080a8845305e438e419984e60662110c2210d5202843844221814a028c35141a192e6303a0c3cc1502aa30b209fc6ed030e04fc26081a0843f1cac3a087250cf21c3a0c3c187041f00a4381420d851e188a0c5c121173904fe0c3813f030e00a438184c10dfe0f1c0c541fd971a07f45c74033872a00cc37c41fd85ca2e4a0ccc0010331061e376801b0042061c34f8a9d0b0e00e437c81fd0d7e02a40508a2d0722321c1f386e483fb1be437683cd072a1b7a0c3c3510dda2a7401c818700ad07ee14082ac80ab072402a41b3880e0fe415d82b715960cdc19c83d1096d0686080818b8c460a5435f418788020fe415c82b708ea0c2a0bac6c7140a1bfa089c1750225013602686e507161b7a01cc187009a1b7c01c838b0dc9061e01886fe82ef0f0c36f40b1848a02c20a0c62f0c8d04fe13884c8827b322410e412f9b421912014c69f0d7e0f5c010801b015210041fc80130052073c0e6812f199a1b0c0e680a1027a0be414886cc827b01b409e8bc30556141427a413d82a6056c6078505177500a600d80210152028413686c308020fe415c801b056e333409f8ac5049a040c0988029027904fe200801b199a0fe4009827f054e04bc5dc8bcb02a22efa098c29b0b5d04566738317068d04061e286da81f728c415640f58a761a02072c2870956167a067c3cf018f12ac6e440c38956135a058c1db053e0892057c1d50462155c063409598d20c7c5d84073852e0882018c6ed07f2004c01881e70262093413c803700e61a7c35f8a05008600fc3638487135a1b32039c057049a1bcc02ec4730af900c602386d70062093404a86ed0de61a7c01b86bf007e28143668a8d0d8d00c615c82b708e60c44018806d078e093404a80c1006e0fac3218c8900ba01cc35f409584fa1b42039c24d01821b34034c09f05220be202ec6a319ce1aa201bc3d307b60f5401b405b853e264a02cc1c91955015e02386d680ab0a646784047808e0b8400d801300f1014e17582f505e23192027c3e7077d013629982b7057a24d2023c2b70572279201cc3e7007101161ed828d0a6d00fe1488a06807b09f4124403985720af41bf403785720af41bf870c80631ad40138730805b0c24282847a80570fcc1fe84b8805311e4637867c800f0b9c4af400584f612441e385948007000c4528455114d000e22c845b11d90006000800500060d740294003800a00c457180011426001c0018b27012a11140144003800a00c457180011426001c0018b2b088e1124014cb13142e38145974003800a2b24002802b1aee292c01480010322079c003802d1652061c0018658805700140148001142606440f38007165a104c0158b2b006e061c09f4037800a00040c881e700522cb420986590ce6148c2888b2e806300140008191085e0ea41db81fd05d20db4029402b888e11245898a17009a2cba014c0050002) (ReplayFast.packedGroup 6 0x704072432394ae23a20a0c141064505fe1ca886c824b1234092817e86730f14430433785d221fa195c21f1912190c1ed837285eb10ac2f242c985920dba174c32b10f20ba419b83c70eca0fac3218c8904da1f6c440829505e90cde1e98cd511c50bce12680c085d321e419c82f3058a0f1c3ed85eb05d10bce43c8337067102fe17980be86730f5c43d8a0510190cde1268260825f04bc64043359902179c51b432b90f21d9441183c706430bdc3ed431f90fa236c440431d87b61f6a18cc843106a08bc3fa419183220cf2182cbc917be0c140ab830916cd0c3e05088ba860f058c297430597be2f240ac8be685f72184045880c85ef0f6c2e5821e85eb25043ed40bf817e0fc2179c0bf0b7d0afe13f82be85e30f24290859685df073c562411984f60462174c2e910f90bae13c855a85530aa42c942e98c7e20d2173c295020e160c474809f02d201fa172cd51170d0b8e090807885bb073c31642cd878e0b3216dc291014a27ba166ccb90c81010609584b500810b160e4824715e10afe0e785f481f711a407d42b5879e015c2ce42b39b720eb40f1854f19a2135426880fb077a01320f1c1e31bcd068629a81a08563092c29d857882ab0f3c2d0859d04b612bc668835700e102fe375815507860f1c36e86fd11a61bdc0aa83c30dba0e5c36a83c70dfa0f1436c83910dc602fc378839b032e1af43808295058906f616381bc82ab0f5c1f58643196a0ac426081550dee0e44159415587ae0fac3218cb5056213040aa82b38dc60acc6e0870085670f5c1f58643056a0acc2c182bf074105561eb83eb059a1bc41c586dd02aa0afe08386bc82ab191432182b50566183c15f85810e02055437e42cd859a130426184c70e022d1c36542cd990218cc158c2b105660f5c1a142c585620acc26186350b590b0e1eb83448583093402e42bf856a0acc2c183dd074104062928100857b0de41b342b783b608f42e842a98a2e1654243868284df0a1429a8a3e84bf028c05088be845b31745c981571849061e0c3839d045907060b581cb097d06f6239834b062906ce1f583d907b623c41ca88dc830f0a4c2678622808f0f140234183970e055c60e417781f20e12003c007056d0556003818682a7001c0d94151800e060a0a5c00702ed01c60038070827f001c0a54101800e04fa07dc007020102fe00380fa813b001c04e4057800e015a026c0070099009601280078d82001c05f411b86ea30fa08cc491078e323208bc9f5184230340a98b8a80970544612401198ba30840aa8c0c800f00440e682bd0382004408c811b00961bbc00386b90d420a940e481bd0d4e1a14002400780961bbc003801108120fec08c81170556072425b86c113521244137412d87b22812048c3db1409012e08c8117055202440258a93025a2ae2025c2ab15ea097a008c69d081a0fec204840300960a941548011145a28bc64e42bd800e1bea15dc3c71901097e15282a904bd0106213804106dd0ae61b8837e856f0a040bb41278a1a12042874013824e004a0f0c1e101910a9e0e58c9a805f00bc30d429f83220ce2147c3e7051d061e2998186851f03bc683427380022a1a130c27f1519008614b8020833309840cc426989461d12133c2ff1a6908e60c789428427092c49041c5878a1fc411c811d000e0714254821301f624ca109c2130fe9071610987f5023a09c43f387f90c9e0e7c3ff81c50fd108e61e187f284270f0c3f9821307221fea109c8d30239065e14d8ce8823b0f1c3fe40c38426190a048c11b023a161c14d8274803f0a1c06140118146028438340078b0a00441438197054a09a400340118022007c0488238817f046408b8aa5020602fa12bc0ff06d508e62c28281000e0a940cbcc9d00121b02003c11b022e0a040cb8006842f0914265420f848a099a0fdc63119010686125857882f3277458d8dc281570f442d140199916372a003c0ab0032001c12c811d022e05e41238ac082f304641238179034207ec5fa41a1842e083c60a41799862083c5fc40ab8032001c14b80ab0e2102fe08c81171812271c61940ab8156045c60440ab815605441238c328157046460e40198d76001c14c82970536006439987270e721cb438c8119022e04dc0908bfc803302ac00382970d9e1b4c2c18107000e0a240ea80bf0bd223a400c86a6817f001c14485bb0d8902ae00382990d9102a626080aa8033075408385830b7617a4474869c800f2b5c08d811d000e0a0411c40078d8a001c00c8bad022e01ce0bc8c088033004400f8090800f2b5464e800704fa1a9415386ab0032045c35380f7024201cc3568079845e303200cc27d0d4a0a9c355811702321a9c0908b6b180a055c5fe400795aa3274204840307f6004400c8c4d096e237c05484ff06560d2c16d80790232045c55080070e2502a662680a9017d04b60a886c0817f046408b81a10d8102a615388df08120fec25b8011003201e400f809104fa0fec20680fd0a3a15344a8801f0032045c05486e9025a095c60780bf185504b609686f484df006400f80a90c021c9c3828723098602845f440738232047403942698022007c04882710cd5099e077822684bf2bdc64e40c38396030a12bc70b013e1ca212ac541191d09461a8835306060cf2124c64f0fc502ee05d85db07d508e656a82748127005400580928457)) (q (ReplayFast.packedGroup 6 0x1dc03a810301ee03f41a080c9055900c60098011003a024c01884ad03262a52018c0111889004e056801d002612b40088031148e3114197832d06960ec41aa825706d626ac6bb8954805b05242e384450a0d004e0568011003a09c4018827f148e3114047808d06520cbc19e805106a6053c025834102120d6c346804f00d603542da40118132073c00e82710062004c056807700ea0d0434680e9055602cc07e835b00da16d40f085fb190212ec4b386470bb202f404280a705fe00b41c0801107460ebc0c840a797de316c30a8c7703da0d8c4ad40138132073c00e8271006202b415580a701660a940e7827f03d208b408b8ccb0002063c0c2818d0846247423a827507fe071407780ed01d2347400981e48167065c1db40a7839e02cc15280a6816702cc5c8819b18b5029e67483b68133073c049c353006211ec00e827118e202b45f2825f023a115c22c80a312910076018801d1b8205ec0b780ad04fe0cf40ca814f0126040c04c84ab10be0c2428540998d12054404c8be50612029a049c27f02f60cf4018801d1b8205bc0a780ad188a291c0498189018e217c1d283a3198e0dfa0c4c68917a602660c483d901520fac3218c83014202620b7c0ad06a205ba0cac34d188905ee05681cf06a2007415281c302df2f9412f8ce10311049e0e28474810700dc5c9401d815a067c00e819709ca13e4622401d84fe067c00e8103055a03dc14d84e5024e0e1200ec27f033e0cf42e384c1003a0ab42668ac5051206540bd401d833e020c56a8197054607c4123827f067a03e41c2844709d204fc0b78a29003a06720ccc19904fe07cc156412784ce111c0934151870e129c0a8419f839e020e272829b0471004e0418013033d08e667484e4844f0ccc02c41fd828a089a0f5c3c5044107a66fc8979029d013e2c3804e838b0b5c1c2419b831a0eea035c5fb00d632020cac3c5038a227a0a8c22102a102661c388b91b322312035c6451916190c64485fb013201aa0c9c19500be066a0b2c1c50f95047608e816508aa23d444e82db1219059647d82f7114d054647882f712b101ae03588288133087c1c383891b96061c479406b905618fc40c404b85b201aa018c27f11d609fc0258099049a0ab41328031149a1812018c09904e2012c13f824d055a09940cb835109ca15f40a8846d006105460f48153074e15e42928599068d02660258099049a064c0a8846f08e609fc156826509fe13e41a68955033a0d5c2948164832709342be41898142028c462417b8526188c47e415982f60672019c57f099a00cc03b8d628133012c13f824d015a065c27282ad04ca098c2fa8159029e0edc0c482690afa07f4294830f077e12fc04c8331148d06261a880990afa0c0411b415986a605460258c448133107c615404b832e073c02584e5055615f404c846d02a615e41d385250b321cbc0fe4099839e15f41388351015a07a42c284770af20ff42218535070a02646e48193054a03dc10b80e91afe27e40c44099874a0e8c1bf404b8132073c0cb84e5009605640a8835308da0f220a8c197039e1394025826902b2026415585790a4e05440fe803188862a54018404b8d12012a04cc5fb039e065c272827f076e012c1348159089a07ac1a982fd03fa1d3c1d183af07a60e141f580df0c8e0ecc33784f3090e09440c6808f013107ae0e7819709ca09a40ac82ab042e053c0f581fd0a520efc08b818f031a0a7a0f5c239184607ac62d4159855615f2025c197039e0edc05684e506a20ef45f283eb04be0d8415586470146085c62d866f029e0ee4611844d02ae13cc5c8848f01ee185449f40118022012c0ac815f180508b611683071716056c61043b998b6308c1dc815918e10f26582826902a1012e0258c10806328040184059839205ac13f8da700b10efe1808a948767097c47383b3117d0ef61ec83db0fc90eee0ae8c0e876f1cf408e83b707d60bdc32188f91ba223f21dcc689076e0bdc3f4436184be2f8c1b0429385ee22a4054c2930151049e286812709d102a60548622876f22a444b801b11490ece0c388ee841f334c239820e816f320405b86468187030c6404255879e09521abc4ad04d2141c234804c869f036c2da4345868a0d5c1a743b187620e4c1cb8872876321441ca8858875322441cb885a87431dac1ca876287370e544484399872a20ea1c4c8cd030e22da1c3c8f1030e23021becdcb06db32b415d436590760e5c417409981d203b402880990d610d061a0808d004904461ed811086c30284461435786be0e541ab435f80521e6a1acc7ad072a1ea21abc0290f41083e4bc8cbd041d0d3e3e383950f7d0d1e242804c868b1ddc1ca877a86830d04012419199820642183c307045900c6272803118e907d600081f483fb11b4238804c80a7014c0fe40b397222f940598bb08683026418d430f86b21452011c0ef00450146076805085a30b441c240c984c60322153c137119d034626c8d3280a303a4012401f866e0a0418784ab01ca0cfc02882a70182034400f433f839e0cf614b854a80a30c3c19f833d00a21d9219fc337063f031c1d1838c80a322043ed8823063e014219ec337061e0cee07281cf09560a04526862d04ca12fa187c33704e20c3c0e489b2861f0cdc13883510eca0c3c0568be482eb05140ba407b850e01ea0e0c2870956) (q (ReplayFast.packedGroup 6 0x11602280a106b100ae2c28c93088a06d401b81f70b42167c1e8802a80430a642c281db045605341e0852d004200241064021899a2b540ba400b8002161413e810b0016036c04c805300c206cc3218c891906088c1b387fb0aaa0e54481400b8002042c09881050042002c12a80df00a601840d980450c86241c6448a8a80c30594176405391420e54453400b81be09f40058b0d0532026c0ee806109822592010c10504fa076c5598d4501de109c0a6805305be05140104001821600040d4808301b6035c07981c5019a0cdc49488d907160e44544896e810706a4098800104fa0414033808306aa125c2a180c9022e08b410184750746110c69e40c986aa0ae454b83a3040600da033c00b161a07140ee806701e1020e13e8083020a06a414c810b02620ab400080d3037e03b40dc8117045a108c34384750192071a0dcc3710372324c222831106a608da0dfc177066d06a609881be80c3002c0788b0d04d60182041c42705ea082a01bc03701062e2a01bc0370352303201bc15d006e3042069c1b706660712000c27d02620534000809904e606fa000c29d055a05340ed8d45020a00040778337037e08b40da8d2716b20dd4590405380a60c443f7409983b62acc04c80d28217004c08580d7026206fc11281e50389042e09881bf044a0a84085422584fa0a84156413184fa0302030c0610b21042e0f28b350459004e14c81310b62137426d83a30025026608580988193109406442239152241c51b87868403080469d421781b6125a106c1b5045908261e38890840f0e2c3b141ff97f60de463c41f584421e2a0f9c4c3041907c601987e283db21dc544884083d30f5418e41e583722d1a0f0ccbf1a51013e625804f170d07161168d5d022d046e08d8c52837f1ff43fc80330fcd023e0df808f02e20cdc4cc876506720c820dfc01f02e2023c3ed819590f60e7c406408f811e05c40cc8011032a026c0cfc1a112ed06563a987cd0ca61f8a047c08f02e2067c0cb819b13320f6c0df8971191217bc32186990bbe0542047c19f02e2023c061868904aa2382047c171033e0654047834f015a0d4c0528be4811f00440474195833e05c40cb8255032a030a0e1c3950ed5070617b876c811f17ec17b808e837f00e43b7419f833e05c2002c5c50009067e0cb8753030e1f920cdc02910d506661e280c2832b0f0c014887683270f1c3f1417f90e20e4c42b41719032038e0b880e302fd06460ed821282ff05fc3e783c70eb20884416418f87860e0a071c171032e038c17482b10301038e071818d9056234c41040e38f9e065c071882b04de206a071c3c301c6208a0c4c38b003d06161e3822082ff06844154171905205c41c8801e82e305fc40081710f9e0f6c2c682cd103e0e4419b834f126d060e1c8833682ff20ac0bf818512a60e2c0c141858722208a0c1c09b129d06061c5882082ff09540b8882881b3293406c40e381c601120bdc83d1006281441c4179822e3644116408f8eda1d5c047876882ef0e2c1c8887282e70e440bf416d82da0c6a0b8c395104105be1e3883c82c30f144334159878621ca0aac3910ed5054615d8894829f36ec6c8850681cf039c2e1400f83aa04dc10e80e3037d002e007800b01e1052e458814b1195053611d81db040e2a5c010413f827e0554257852b00e233420a5c121114504fe39a82b509ba334209dc2a107ca08a40a5825b027601c40b9804c8277149466e413987be21e208ec121120902fe09c813b017d034e06980d7004904666dc8cd1048a0eb41d184dd09b6078c026853113d6167208ac469027e0562084c121173d03961938063044d031e0b58299039e09fc06384ab01ca0eac0cc84be81fb0c54221830c81ef115c3a340b184be1e7a02dccd100b627f405840e984fe0bba06cc2850a6a0abc11f81db03010356141853505a502660b88098819309ac12e82088167160c18b84c30b5218341a1837b04a6183a054c3130fa5029e2be8225044611a44fd40198032191204ecc8319122a2c0bc80df0199026614e8cf68127124c348408f898e046203bc4931b3501ae1ed811480bf1a2446988e080b30aac08b405587ae0dca028c1ff03e9012e06c82c880670f5c5024031949a070200fc011003d004e142809d0b410046009801104fe00c40e780ad0066091c562833d0ede053c176806a807300a43ac403380620144008803305da033c0cb83d707d6190c3228c89191600e40254051806600c41aa8011032e0144056827f039e18b4131821304ca0afc12682ed00b2017c02a805d01ee03f403b84ad097e349203bc34d015218543cb405f8f4a1e9c3d782a70f0d00e601c80290f421e8c6e5879480731dec3ba8dcb0ef900ce0088197068a00c4019824700ba00c40e78033048e0144008819700b2015407e803901ee017c1c2406b81521d62032c27f039e18b41328604806700440cb8345032e00c40e780110ede1d4c13f833d029e093402c835f07261d7c23980328097012c3d240598f021e1c0148770806300441768197006101560c18c3280a3085c0a7403180621dbc0148752809f0584604404b99ce1dfa00dc3c5003500c63cf8773003b0e0c3d240118022004e00982c5003a01941998cd700b100760bb8260802709840e4827f064e0154224814d067a0332008c0ad003a00c4008801304fe) (ReplayFast.packedGroup 6 0x1f2a011c7e1000e234c0c9824d0af2145c04140038fbe07c43ef800711a61f8400181970045000e00387e507b200043e888d30fc20f3c00180410f96048401b8457046a303c181802306aa0da428b853d0ae2049c07787d28007019c0018045032e0cda036c3970fa901161ea804480cf001c001819711a61f84011c3910fb5000e3ef8023000e00044698281079e11ec6d5806700061f4401087ca80cf232444e88d7006f115c010c1211821001e010800710150086003803700420f0c1c58337032e026c3ab4021872a001c4098007006e008414082f30eae0f0c17b88008043001c010819707162032010c007004200da024c79307061e3a01bc7cd000f019c00380010fb2012403680370bf621cc419812f10e900de4cc88e1006e2664470828110e621dc14a82f7059e20842aa81cd067a2102036c00700ce01b4439819702e5019e00380670ec61f6403885fb10ea061443b8037806e0bdc075407187b601c2033c0070b1a0a04024806713320bcc3ec88e105ee0632033c049000e1f6404e819700cd027600380490fb201b41ed858d10e221b404e8c890c860fac02f813b073e063204ec58d043e08740c68119108101b600380490fb2019e43b864f10e101263b180078092019c003836d09dd001e00380490735019e0008398809302a416080070092001c033806d07b60f0c11080de80db001c02480670ede0f0c1c1876880cf001c0118049832e0e2c19b4023877a0112003c00701520f0c0118049072a0b041ed828100ce0bdc41483eb039a0344321833d013a224a024c3950152001c160876a804702a4003839505821f82003c395004601241ed83c307d6191c2ec82f70002001c1cc882900b30a0447287fb01422a3c0908143177a01b40db80588093001c70340238386001e0548023009209341408007053618b40e88197049a000409d811906a2316c1c58318800f0f0c140800111ca04146078351000e11b42be410584420412024c0010fa202a4126828100021f2c472812105c6303c3e9804912f20bf466940238ed21d4c1c58765032e0f0c01140bd85ee2072054c39307160f0c3af8853032e1f54110885c812720f43ad87d1030a20fa028c7e501521f6a024c0510fb500be0458493012604a405e80b9024a0124017412982820dca066c2950142250464085ed073a172406641178696303a002c45900090416082883e8223066c40f410b8002200c41882cd1079041609087fe81fb322464182bd151503ae6d4882081cf00043e84025848a03ac14e80e7004903ee04b8bb1072203c633b876a81db0e4443340df902e223c502889481b70e4444940d791a6212a066c2d10585016e3b685cf105501461c587d88003016c0f380510002023c1c583cb0fb1016e066805100b60f2c2fd405b81ae079c0288001011e0e2c02d83cb006e1d8a06bc0db019a079c028824b0002023c071827d01ae076c14b8213071621d443b876304f60b9a06bc05103ce0004047838b01ad036e0f3800100a2023c1c583cb1015035e1e581ec81a726242ee898a819b0684028c0510fc2079c0008391011d03261c887e080a301440f38001011e038c1c882090522002c3b54051848e01442a0821680a3079c0008177011d01163f18a050fbd004e448839110fd000600983cb000100f6641864d03ea24b2010c811031e205a009c021033e0084009800104960a1429a85a1074a167c2bb81df01f5004e009803d10ee21c43278762807b004c01083c3000200f4447829500161da201ec3c307b60fac323866f0a6a092c15784870d2d008e1c1876e8027004c010c02300421d5a011c0210ea6008c01e80508047008c2fd8045111a0e0c44a4045804200ae01987688047008413681970eca0e2c3de80330f750086022802b0bf6092c011880b07160e4c40688070042026e1108816804700ac1ed8023019a026c066824b07b617ec15b8021019228140bf40cd8bf603446d48337071600da011c02b07b600f4011809b866e0e2c038c871140a21d2011c02b007a17ec01180c907b62814110888e80770614447402b8bf6000401588ad007a0e2c45988af032e008c45a81f3115500ae000824b007a1f8c01587df025a1f92015c7d907160e4c19b87d5004314a4699853900e1000600080210056036c2d285410d3612c2015c3a1000200842c28285005625dc01d800100421614142802b12ee01b41ca8abb1081019e0b9817710f900ee0ac803a8057076c11e802a804300843b6805101b6008412384970a2e019c3a983db05da026665c897c80cf00843ab40518742008602280db00a202641238021092e145c04d833700ce0ea4064834f0d11032619a884a80cf0f1c033409b87220824448897d0d0a04f4424409980a2011406d8247092e145c0c980838fc6019e4be81fb0d1d01463e6802100a101861c8881280a30144029c3c710290146005828d100901164bb80210bf600dc1ca803b80160a34424403780160a344204021848e09f4010800080570264102402183b62782000c2470001002e0508110800309f400085850016008406b8299055a00240e281b100a2080401b81f90b3d008608280df0262002c000827d05320084156809b0012019c076802b038a045c1168129084e11ec33e8475088603f4116847b01a60c1401d8977008a0f0c0ac82331081)))) (q (q (ReplayFast.packedGroup 6 0x2943ba400f80aa00cc01580390082065c001824d003e00dc05683510092003c3a94055806600ac01c841d00820d440568c7117ca015405280a30ea5015641484570fd1013e00f8002808302b41a88be504be02c43d981990ef100ce017802b800600ac020817104f20f1c008833707aa00e41c587590f9e209c410803307d6010c1c786450c8e121c40e80a11916176416380b90b26021428b804e808300ac1e3800300220cdc1ea803900820fac17b86430c8e1f7c2fe866f0146131c05d84f10356056c3e5405387d6190c2fe82f71132028c26380bb035e2f7a020c2db0ea500ae41580410fc600ac0e04041911a00e601c8003049a03a201cc04100720c7c00140418002091c074403984da02b401c81710536000c0e7804114ce014c3ba8899007a231a029c83d007e1d6a01cc0030022010419b8391007220a2027c3b50d15012602487cf0fa61f2c11780a317ad0126469804901ba131c0354037848633446dc83a3006e37240d2857c809316341c5818c807700ec086400f8eca1d643ae800f0ea9011613f82dc808309fc19f403d8146274a01dc377069100e63fd87e11092003e1178291001d00de669854f08da054a015c4c7073a00aa019c82b05d6207a017c271000500ae1f1821080470f6c09c402182e224f200cc1e7011d002e046816c800f0a6c3164005850e1812001c003000a1f341ed8023000e2054000880304f20fac3228c8b0c7e164c4098517049a15e2003c0030016065c406800711a6000c030400b80420a0400388d3000600140118817003200ac005878d005201543c48643007a0904060400b852a008c005402b902e0a54011800b0091008e1e288088043000c3e640198f22088449d4005800600044018005102a00641be88128033000c002881500a609340018001100609e415d8645191614642c940058006001c3ab89991022234c3e6864f102e065c030880c8007008400183db005616341e380050046042c00c83ea80470f6c1668866800b001c0028023069600ac13d83c705521a3c318800307b60faa015c0230042000c000802f0066224441e86890eda0bdc415802b112a03440c14033800e025c01080010066065c0208037133e00e41c882fb02121fd201cc391106900de01b883a806700140118007079e372424d82810b4214f4295804d08d600840018001006600e401d8277008a013c0f58110809f0a0414c81cd0182059c19e81030ab2013c3f6404587b621ac1e2808b014202da01dc83f03d620c201cc2810ede1d6c01c8277053207340b3833d0eb900ce3b5889302c20882017c0230042000c0008999112200bc44a8197030500be4cc883d112200ae13b876d00b603841c88299039a059c64483371096190c02e40238056008c2c680210006001c000802f0ed220e444583911b960cdc342828f191228dc423402f8066008a015c0030046024401d87688047008c017876d00560fd404b886900ee2eca015c007004600bc000883d00420014001876d04ee2244009828f0b6a2c1442580cb0a2e00aa017c021032e0114017888b072221ea022c09706a203ec5d882fb0ec900be003800500420f3c5078517071a0eb40cb800300020864065802f008a0e4441a819504ee00ac411813f1085011641d839f105204fc02c884915f2175a017c0211345008e0018023111a2254327876c80470004003835d000600141708021004600bc022876903d62192022c023000e00041ae8003000a0b840108045005f0f6c3b78893107e223c43583730c8a191c2fc85d90cde00ba011c0210006008c02b876911160e4405080e110f6170464485550c86211c02ec0ef0199015e0118003008b193c17683828047001c1408005058e0f3c010800300021dbc449883f111e09dc1cf882d004622041aa85b5160a095c06580f30a2e00ac42681fd00ae127c659402b846207540e98a368047036c010c24d000a01740018023049a001c46983db000205ec01080df00560f1c022402b91a622344698197066e0a6c12680a1073e20ac015862d17a609740f0811a8057234c3fe804102420b8c5de80d703763342010c0030046061400388d300060084011c24d000a017400388d300561db2002c00100460014417806706fa2162002c06700460f1c00183db00020fac32286471916176403480050c7e1fec0378a8e800b008c1e380030002019c1ed80050b1a0fac3228c8b00d20bdc13d85950c8e176404987eb02e2136412781cd029e01ca034c75b0c7e1daa033c023078e000c1ed824d008b15e428b80988047001400180230ebe216c4cc8097109e0f1404580bd039a2eb2011c0230752001400083650502266400088e5072e00de04b87fb01e20422011c001000e000c00283db11a609343b68579107a1ff425a812100de302403481cd10550086327888c800b000400380210b1a001400183db140a01143fc4021800e0004010882f0fde215c42d88d305020f3c23d88591b5600da010c0070002008c033847b00820e5c44587fb08b20082033c023000e000446987fd008b010409080b48047000c1ed8007000205ec4698364800b20e441e87eb000a20ba001c003000e01143f180e70046000402087cb00ce048408b40678ea60c943eb4045800e000c4cc8513012e039c1e78281000236ac022402380da008a022cb9f0242) (ReplayFast.packedGroup 6 0xec2c684eb000602ac4a28573003a096c12c80a68073009404b8039175500ee2c684eb19a6000a016c58d09d6000c27c8cd2803b14c4080401785020cf200ac01b002200fc0578026801f0094005827f039e0cf4012800f0066006c14d826d015a299c00f803d0031003e2d384eb04fe073c19e8003000e002401f801b004e09341798045003e098c13288e90bd2180c6458015001e00a200ac01104f2073c29082f1090e255408f81ef045e0062007c57d018a0452004c55d004a001c01f801b00660044028805303aa08c41b385c10d2a027c303801f0042086c14c8167026a09dc52d803480070124012801d00b6000c25581cf018e00b400d8019135e007a001c035000e000c01c80970502239400c818b0021000e00c80070b0a0a040e6802111ca002415582a50006051c0a48015002e0ffc1fe8112800700e404b8003173604dc00d4003801e027c001813717462e5c0ae815f046600345ae8ba5007611cc51040038006011a02dc01d00b3266402440518036009c2aa803280970284051804a8073013c028803880af09ec091849502f90146012808b0055013e045803480870734005403b808608bc01d40218042073401bc00b00490086028803700ae001c15580211b1e35440bc402180ae013c0288037009602840038021024202b45de4057839e002c0284055800e0092000c0011271014e000872080a300043ce404f8002249a025c001117901260008886808f00044ae4043800225d2020c00110f100fe00087dc807700044b14039800224c201bc00111ed00d6000880e80670004444402f80021b9a015c00110c500a6000886e804f0004442402580021d9a00fc00110490076000888280370004422401980021fda009c00110a900460008836801f00040a5400b800200d2003c001004d000e000811d125500060018001058a0062001c0070032000c027800b04fe0bcc1c8883a800f002c0018019000e003c1e382d50fa1003e007800b107a234c009883a801f003c2c6800707b2002c419818902f5003e005883d000e002c41980190036002c1ec83c310720fac3218c83009e191465a80b31061001e0058007107d002e027838f000600a400f8019001e00bc019802b04f20a640e4827f05e60f1c02783d50032000c0b5801107d6190c322801d1916164c2ca8517090e012c00580248057000c00880190eda216c0158249111900ce017804f0716000c00c85fb05aa1f62017c04f07aa0064001816b000e1dbc44a83c704f2010c1f58299039209fc2438643033a1f946448cb500c60284260803a80570b1c0e581bd08e60d2c03a8509193e0c2a007c04f071e0f540018029003e0064344800f005609fc17983eb0c8603f43eb82eb0fbd00ae027838f001e21a4023864301fa1f8a007c689009e0f54003885d112a09e400783eb0c8a322c2c9851712a100a600f804f0722001c44888930576190c07e87e0803f0a0400c8299000607243168029009e0e4400f804f10922a243f04029809e0e4400c80030392235400f8019039223540b587e105aa184c0b0401f800e224a00ec019000e320c165805080370a04001816b192e12cc0e484be801f001c2c6800f066e0f5443582eb111d006600d80190f9d006e00d818700321d4a00dc01d0033006400f801b00660614415401b803e0064014821f1912190c00381508033000c00d80cf0031006e00d8181009d006e00f801b0bf60bda00fc02f0eb1006e00c89990032000c00f801b0056038c1c88065105100ae007832b01b9006e00c8003003e0cec0aa40198032006c00e81870f9d007600387e480371d4c00cc3db0036000414180e300320a44015801d043e0cac2f7869907160e3c01b8a890cda00e401f888b042603d40ed8214807f0e2c438403980020a0c003896d01a606444c74037800e223a015c01b01c6006401b8a5f05ee00fc1e18039005500de00c80010506010401b8a8907221d740c8876a8083081c00c401b8036209c020864f00390106019801b803a061c00e801b05ee00fc1e1804f00730e4401c8007000622542fb88928073001c43b401d805e1e7c1768007003900be17680c28037006c01780330072193c4a64039801e208c02380fd0c8500ce003882c805f003c01f821f0bde1a6404f832b07b6001c0158a5f0b8226444c685530716000c4c7807b01a500ae195800710d5006e1ed802b003605c43cf82eb0f31006e3b0802b07b600bc00d8040805f001c3dc87a705d61f12015c7590056003c3b2802f0066234c01b804100360e2c3d84037800e1dba019c0070f8e1f0400d87b4805f001c3e487c300361eda015c00f133d002e005807d0101004e1c8804e801f004400140078006003c0e48039058a001c00f827106a2043c07c81fe800f000c00781c904fe001c0078013000600e4008833707aa05bc1f586470cde0a6c41c883b006e03dc3f54013801e00e4009802f06a2000c0e48c44802700ac0078039000609fc008801f03920f54003803301da0bac009403782d607240724033803e0e44445402b800609fc00781c9000e007c0648003001e098413f81c9067a0a6c003801f072208242d88003003e0e2c1c8838f01fe0f541d683eb0c86322410e896b043225ba007c055032e003c0b8802b00720a6c019805f000603540f480ad06a201041268be500a6)) (q (ReplayFast.packedGroup 4 0x124000800f004a00b400780350032090402a80110242050c00a81331b2a12d4290836f00510006007800d0002009c02a80110a3e00d402a8011003204841208014800b003400b4001804a00140248581057e00c401a8243052e083c1608001007e010401180a1003a007c0b4829100fe1cda00ec03f004a36a40198019052a004c17c4015981236446a884b5185e2e140b18c468013015400a802700820344004400d804a008400681690079003601c803b0032003401080430002090414b82790b0200f4017803f0522027c00e80331a82008c03f8970803b027c1488279003a02544ee8089010e07640eb85e90bda17e42ff805702fa069c24580be801b0064021803b03ce00ac0e781cd001a0aac03c801a801b06b46a8812b06960034009804b16cd010e00c803b024200f60e7803480770154008403980b200ae0e7802b007200640278097039a02b40258b95009602b404b80551b1e35441558b9716b6055c5cc40398032073c003803502420042018c27b0069004e0378012805b010c0e8401d86462baa002c4eb0b1a000c121800511aa14042be400599a611bc234801d009a23540028dc9039a0a9412183a7014e09ac242401d8a4a078c1d2859c800b1634275802d00060acc06c803b08d213ec00e80390062001424184e8803b) (q (ReplayFast.packedGroup 1 0xb0400c812100260b946044003807e000400d801f0516001c00881d5020e00140018581001e00d42dd85e9146d0016275800a8003000400280368003) (ReplayFast.packedGroup 0 0x12800f0006000400280090015001600580350006068c01080070022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19163 : (runProg 6 (evenMask 217) (s19163,get4 s19163 0) p19163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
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
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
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
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5088 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1352,Z6090,Z1352,Z1352⟩,⟨(R u113 Z2513 113),Z7495,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3542⟩,⟨⟨(R u65 Z233 65),(R (R Z5182 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6350,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R u113 Z2708 113),Z3866⟩,⟨⟨(R u76 Z605 76),(R Z5353 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1854,Z6548,Z1854,Z1854⟩,Z2879,(R (R Z4187 u14 14) u78 78)⟩,⟨⟨(R Z1119 u24 24),Z5772,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2237 u108 108),(R (R Z6821 u24 24) u40 40),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4785 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5108 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1407,Z6146,Z1407,Z1407⟩,⟨(R u113 Z2551 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩,⟨⟨(R u39 Z309 39),(R (R Z5201 u79 79) u84 84),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1594 93),Z6410,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2769,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨Z894,(R (R Z5410 u84 84) u112 112),Z894,Z894⟩,⟨(R Z1946 u40 40),(R (R Z6598 u64 64) u128 128),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2965,(R Z4352 u112 112)⟩,⟨⟨Z1147,Z5852,Z1147,Z1147⟩,⟨(R u45 Z2312 45),(R Z6959 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3207 u128 128),(R Z4823 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5131 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u76 Z1445 76) 96),Z6192,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u113 Z2602 113),(R (R Z7661 u24 24) u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3756⟩,⟨⟨(R u65 Z440 65),(R Z5232 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1733,(R Z6454 u24 24),Z1733,Z1733⟩,Z2787,(R (R (R Z4126 u14 14) u78 78) u84 84)⟩,⟨⟨Z962,Z5526,Z962,Z962⟩,⟨(R u39 Z1996 39),(R (R Z6672 u64 64) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2991,Z4616⟩,⟨⟨Z1197,(R Z5984 u24 24),Z1197,Z1197⟩,⟨Z2329,Z7096,Z2329,Z2329⟩,Z3326,(R Z4898 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5159 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1488 93),Z6242,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2651,(R (R Z7729 u64 64) u128 128),Z2651,Z2651⟩,Z3810⟩,⟨⟨Z524,(R Z5300 u79 79),Z524,Z524⟩,⟨Z1818,(R Z6502 u40 40),Z1818,Z1818⟩,Z2835,(R (R Z4165 u14 14) u78 78)⟩,⟨⟨Z1005,(R Z5643 u112 112),Z1005,Z1005⟩,⟨(R u44 Z2151 44),(R Z6736 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u44 Z3055 44),(R (R (R Z4759 u14 14) u72 72) u78 78)⟩,⟨⟨(R u93 Z1292 93),(R Z6022 u123 123),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7146 u40 40),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3417,(R (R (R Z5070 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5093 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1356,Z6102,Z1356,Z1356⟩,⟨(R u113 Z2517 113),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3581⟩,⟨⟨Z259,(R (R (R Z5186 u14 14) u78 78) u112 112),Z259,Z259⟩,⟨Z1553,Z6368,Z1553,Z1553⟩,Z2742,Z3875⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5375 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1863,Z6558,Z1863,Z1863⟩,Z2889,(R Z4200 u79 79)⟩,⟨⟨Z1125,Z5798,Z1125,Z1125⟩,⟨(R Z2241 u123 123),Z6833,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5112 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1411 u123 123),Z6158,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u113 Z2555 113),(R (R (R Z7632 u64 64) u123 123) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3649⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z5207 u79 79) u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z6420 u40 40),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,Z2774,(R Z3996 u72 72)⟩,⟨⟨Z929,(R Z5438 u112 112),Z929,Z929⟩,⟨Z1954,(R Z6612 u40 40),Z1954,Z1954⟩,Z2976,Z4370⟩,⟨⟨(R Z1170 u24 24),Z5861,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2316 109),(R Z6971 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3232 u64 64),(R Z4842 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5135 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1452 96),Z6200,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2614 113),(R (R Z7676 u24 24) u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3762⟩,⟨⟨Z455,(R Z5237 u79 79),Z455,Z455⟩,⟨Z1756,(R (R Z6464 u24 24) u40 40),Z1756,Z1756⟩,(R u39 Z2803 39),(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R Z984 u84 84),Z5548,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z6688 u64 64) u128 128),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,Z2995,Z4652⟩,⟨⟨(R u96 Z1229 96),Z5992,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u45 Z2335 45),(R (R Z7106 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3335,(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5163 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1492 93),Z6252,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2659,(R (R (R Z7747 u40 40) u64 64) u128 128),Z2659,Z2659⟩,Z3823⟩,⟨⟨(R u76 Z542 76),(R (R Z5305 u79 79) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u44 Z1826 44),Z6516,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2839 u103 103),(R (R (R Z4170 u14 14) u78 78) u112 112)⟩,⟨⟨(R u29 Z1044 29),Z5668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2183 u108 108),Z6793,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u44 Z3066 44),(R (R (R Z4764 u14 14) u72 72) u78 78)⟩,⟨⟨Z1321,Z6032,Z1321,Z1321⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R Z7169 u64 64) u128 128),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3462,(R (R (R Z5074 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5098 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1368,Z6120,Z1368,Z1368⟩,⟨(R u49 Z2523 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5190 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1567 29),(R Z6394 u123 123),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2749,Z3880⟩,⟨⟨(R Z748 u16 16),(R Z5400 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1868 u108 108),(R (R Z6568 u64 64) u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u49 Z2895 49),(R Z4266 u84 84)⟩,⟨⟨Z1135,Z5812,Z1135,Z1135⟩,⟨(R u44 Z2248 44),(R (R (R Z6862 u40 40) u64 64) u128 128),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R Z3180 u64 64),(R Z4810 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5118 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1417,Z6170,Z1417,Z1417⟩,⟨Z2575,(R (R Z7641 u24 24) u123 123),Z2575,Z2575⟩,Z3677⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5217 u79 79) u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2778,(R Z4028 u72 72)⟩,⟨⟨(R Z933 u84 84),(R Z5476 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1966,(R (R (R Z6628 u40 40) u64 64) u128 128),Z1966,Z1966⟩,Z2983,(R Z4452 u112 112)⟩,⟨⟨Z1175,Z5956,Z1175,Z1175⟩,⟨(R u109 Z2320 109),(R (R (R Z7015 u40 40) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3260 u123 123) u128 128),(R Z4869 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5150 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1474 29),Z6216,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2642,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2642,Z2642⟩,Z3767⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z5252 u79 79),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1765,(R Z6484 u24 24),Z1765,Z1765⟩,Z2815,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨Z991,(R Z5572 u112 112),Z991,Z991⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z6696 u123 123),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z3000,Z4732⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R Z6000 u40 40),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2363 109),(R Z7114 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3355,(R (R (R Z5060 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5174 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1496 93),Z6270,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2668,(R (R (R Z7807 u40 40) u64 64) u128 128),Z2668,Z2668⟩,Z3830⟩,⟨⟨(R Z564 u79 79),(R Z5311 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u44 Z1833 44),(R Z6526 u123 123),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4175 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R Z5693 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2188 u108 108),(R (R Z6805 u64 64) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3074 u64 64),(R (R (R Z4768 u72 72) u79 79) u84 84)⟩,⟨⟨Z1330,Z6052,Z1330,Z1330⟩,⟨(R u49 Z2505 49),(R Z7320 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3498,(R (R (R Z5079 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5102 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1381,Z6130,Z1381,Z1381⟩,⟨(R u49 Z2528 49),(R Z7572 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩,⟨⟨(R Z298 u78 78),(R (R Z5195 u79 79) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6404 u24 24),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,Z2757,Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5406 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1905 109),Z6584,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2947,(R Z4310 u84 84)⟩,⟨⟨Z1143,Z5842,Z1143,Z1143⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6890,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3201,(R Z4817 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5123 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1439 u12 12) u32 32),Z6184,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u49 Z2579 49),(R Z7646 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3726⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z5223 u79 79),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6446 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2783,(R Z4046 u72 72)⟩,⟨⟨Z942,(R Z5501 u112 112),Z942,Z942⟩,⟨Z1973,Z6664,Z1973,Z1973⟩,Z2987,Z4510⟩,⟨⟨Z1181,Z5966,Z1181,Z1181⟩,⟨(R u109 Z2324 109),(R Z7083 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318,(R Z4875 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5154 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1484 93),Z6224,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2647,(R Z7709 u40 40),Z2647,Z2647⟩,Z3794⟩,⟨⟨(R u76 Z500 76),(R Z5292 u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1800,Z6494,Z1800,Z1800⟩,Z2822,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨Z998,Z5585,Z998,Z998⟩,⟨(R u109 Z2121 109),(R (R (R Z6710 u64 64) u123 123) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3018,(R (R (R Z4754 u14 14) u72 72) u78 78)⟩,⟨⟨(R u29 Z1261 29),Z6014,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2385 45),Z7122,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3395,(R (R (R Z5066 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z5178 u14 14) u78 78) u112 112),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1507 29),Z6284,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2678 u84 84),(R (R (R (R Z7817 u40 40) u64 64) u123 123) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5336 u84 84),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1847,Z6534,Z1847,Z1847⟩,Z2872,(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z1114,(R Z5701 u112 112),Z1114,Z1114⟩,⟨(R u44 Z2199 44),(R (R Z6817 u64 64) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R Z4780 u72 72) u79 79)⟩,⟨⟨Z1343,(R Z6070 u40 40),Z1343,Z1343⟩,⟨(R u113 Z2509 113),(R (R Z7341 u24 24) u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3528,(R (R (R Z5084 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5089 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1353,Z6092,Z1353,Z1353⟩,⟨(R u113 Z2514 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩,⟨⟨Z244,(R (R (R Z5183 u14 14) u78 78) u112 112),Z244,Z244⟩,⟨(R u93 Z1531 93),Z6358,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2720 113),Z3868⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5356 u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1856,Z6552,Z1856,Z1856⟩,Z2882,(R (R Z4188 u14 14) u78 78)⟩,⟨⟨(R Z1121 u24 24),Z5773,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z6823 u24 24),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4787 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5109 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1408 u123 123),Z6148,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u113 Z2552 113),(R (R (R Z7611 u40 40) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3642⟩,⟨⟨(R u39 Z310 39),(R (R (R Z5203 u79 79) u84 84) u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6412,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,Z2770,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨Z896,(R (R Z5411 u84 84) u112 112),Z896,Z896⟩,⟨(R Z1947 u40 40),(R (R Z6600 u64 64) u128 128),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2970,Z4354⟩,⟨⟨Z1148,(R Z5855 u112 112),Z1148,Z1148⟩,⟨(R u109 Z2313 109),Z6960,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3208 u128 128),(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5132 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1446 96),Z6194,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2604 113),(R (R Z7664 u24 24) u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3758⟩,⟨⟨(R u65 Z441 65),(R Z5233 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1735,(R Z6456 u24 24),Z1735,Z1735⟩,(R u39 Z2795 39),(R (R (R Z4128 u14 14) u78 78) u84 84)⟩,⟨⟨Z979,(R Z5527 u112 112),Z979,Z979⟩,⟨(R (R u39 Z1998 39) u40 40),Z6676,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2992,Z4620⟩,⟨⟨Z1198,Z5986,Z1198,Z1198⟩,⟨(R u45 Z2330 45),(R Z7099 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3327,(R Z4899 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1489 93),Z6244,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2652,(R (R Z7731 u64 64) u128 128),Z2652,Z2652⟩,Z3811⟩,⟨⟨Z531,(R Z5302 u79 79),Z531,Z531⟩,⟨(R u44 Z1820 44),(R Z6504 u40 40),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2836 u103 103),(R (R Z4167 u14 14) u78 78)⟩,⟨⟨Z1009,(R Z5644 u112 112),Z1009,Z1009⟩,⟨(R u44 Z2152 44),Z6737,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u44 Z3060 44),(R (R (R Z4761 u14 14) u72 72) u78 78)⟩,⟨⟨(R u93 Z1293 93),(R Z6024 u123 123),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7148 u40 40),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3422,(R (R (R Z5071 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5095 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1357,Z6108,Z1357,Z1357⟩,⟨(R u113 Z2518 113),Z7516,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3585⟩,⟨⟨Z263,(R (R Z5187 u14 14) u78 78),Z263,Z263⟩,⟨(R u29 Z1564 29),Z6378,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2743,Z3876⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5379 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1865 u108 108),Z6560,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2890 u128 128),(R Z4202 u79 79)⟩,⟨⟨Z1131,Z5801,Z1131,Z1131⟩,⟨(R u44 Z2243 44),(R (R Z6838 u64 64) u128 128),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5113 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1412 u123 123),Z6160,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u113 Z2556 113),(R (R Z7635 u24 24) u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3651⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5210 u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6426,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,Z2775,(R Z3998 u72 72)⟩,⟨⟨(R Z930 u84 84),(R Z5449 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1962,(R Z6616 u40 40),Z1962,Z1962⟩,Z2978,Z4416⟩,⟨⟨(R Z1171 u24 24),(R Z5864 u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2317 109),(R (R Z6974 u24 24) u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3234 u64 64),(R Z4843 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5136 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u76 Z1455 76),(R Z6204 u40 40),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u113 Z2617 113),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩,⟨⟨Z459,(R (R Z5242 u79 79) u112 112),Z459,Z459⟩,⟨Z1761,(R Z6470 u24 24),Z1761,Z1761⟩,Z2805,(R (R Z4135 u14 14) u78 78)⟩,⟨⟨(R Z985 u84 84),Z5550,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2068,Z6690,Z2068,Z2068⟩,Z2996,Z4672⟩,⟨⟨Z1231,Z5994,Z1231,Z1231⟩,⟨(R u45 Z2337 45),(R Z7107 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3341,(R (R (R (R Z5057 u14 14) u78 78) u79 79) u84 84)⟩⟩,⟨⟨⟨Z139,(R (R Z5164 u14 14) u78 78),Z139,Z139⟩,⟨(R u93 Z1493 93),Z6254,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2660,(R (R (R Z7775 u40 40) u64 64) u128 128),Z2660,Z2660⟩,Z3826⟩,⟨⟨(R u76 Z546 76),(R (R Z5306 u79 79) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u44 Z1827 44),Z6518,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2840,(R (R (R Z4171 u14 14) u78 78) u112 112)⟩,⟨⟨(R u93 Z1070 93),Z5669,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2184 u108 108),(R Z6794 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3067,(R (R (R Z4765 u14 14) u72 72) u78 78)⟩,⟨⟨Z1322,Z6034,Z1322,Z1322⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7171 u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3463,(R (R (R Z5075 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5099 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1369,(R Z6122 u24 24),Z1369,Z1369⟩,⟨(R u49 Z2524 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3596⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5191 u14 14) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1568 29),(R (R Z6398 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2750,Z3881⟩,⟨⟨Z750,(R Z5401 u84 84),Z750,Z750⟩,⟨(R Z1869 u108 108),(R Z6572 u40 40),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2928 113),(R Z4274 u84 84)⟩,⟨⟨Z1137,Z5814,Z1137,Z1137⟩,⟨(R u44 Z2253 44),(R (R Z6873 u64 64) u128 128),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R Z3181 u64 64),(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5120 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1422,Z6172,Z1422,Z1422⟩,⟨(R u49 Z2576 49),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩,⟨⟨Z354,(R Z5218 u79 79),Z354,Z354⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2780,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z934,(R Z5494 u112 112),Z934,Z934⟩,⟨Z1969,Z6656,Z1969,Z1969⟩,Z2984,Z4466⟩,⟨⟨Z1178,Z5958,Z1178,Z1178⟩,⟨(R u109 Z2321 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3261 u128 128),(R Z4872 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5151 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1475 29),Z6218,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2644,(R (R (R (R Z7687 u24 24) u64 64) u123 123) u128 128),Z2644,Z2644⟩,Z3769⟩,⟨⟨(R u76 Z488 76),(R (R Z5253 u79 79) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u39 Z1770 39),(R (R Z6488 u24 24) u123 123),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2817,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z992,Z5574,Z992,Z992⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R Z6700 u64 64) u128 128),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3005,(R (R (R (R Z4751 u14 14) u72 72) u78 78) u79 79)⟩,⟨⟨Z1254,Z6006,Z1254,Z1254⟩,⟨Z2382,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2382,Z2382⟩,Z3357,(R (R (R Z5061 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5175 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1497 93),Z6272,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2671,(R (R (R Z7811 u40 40) u64 64) u128 128),Z2671,Z2671⟩,Z3843⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5312 u79 79),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1834,(R Z6528 u123 123),Z1834,Z1834⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4176 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R Z5698 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2189,(R Z6806 u24 24),Z2189,Z2189⟩,Z3093,(R (R Z4770 u72 72) u79 79)⟩,⟨⟨Z1335,Z6060,Z1335,Z1335⟩,⟨(R u113 Z2506 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3503,(R (R (R Z5081 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5103 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1382,Z6132,Z1382,Z1382⟩,⟨(R u49 Z2530 49),(R (R Z7576 u24 24) u123 123),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5196 u79 79) u84 84),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6405,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,Z2762,Z3886⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5407 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1906 109),Z6586,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2953,(R Z4311 u84 84)⟩,⟨⟨Z1144,Z5847,Z1144,Z1144⟩,⟨(R u45 Z2297 45),Z6946,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3202,(R Z4819 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5124 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1440 96),(R Z6186 u24 24),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u49 Z2589 49),(R (R Z7652 u24 24) u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3729⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z5229 u79 79),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6448 u64 64) u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2784,(R (R (R Z4122 u14 14) u78 78) u79 79)⟩,⟨⟨Z943,Z5507,Z943,Z943⟩,⟨Z1974,(R Z6666 u123 123),Z1974,Z1974⟩,Z2988,Z4564⟩,⟨⟨Z1184,Z5974,Z1184,Z1184⟩,⟨(R u109 Z2325 109),Z7089,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3323,(R Z4885 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5155 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1485 93),(R Z6226 u123 123),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2648,(R (R (R Z7711 u40 40) u64 64) u128 128),Z2648,Z2648⟩,Z3795⟩,⟨⟨(R u76 Z501 76),(R Z5295 u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1814 u103 103),Z6496,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2828,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z999,Z5591,Z999,Z999⟩,⟨(R u109 Z2122 109),Z6713,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3023,(R (R (R Z4755 u14 14) u72 72) u78 78)⟩,⟨⟨(R u93 Z1281 93),Z6016,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2386 45),Z7123,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3399,(R (R (R Z5067 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5179 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1509 29),(R Z6286 u123 123),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2679 u84 84),(R (R Z7839 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3855⟩,⟨⟨(R u76 Z599 76),(R Z5337 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1848,Z6536,Z1848,Z1848⟩,Z2873,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R Z1116 u24 24),Z5754,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2203,(R Z6818 u24 24),Z2203,Z2203⟩,(R (R Z3102 u108 108) u123 123),(R (R Z4781 u72 72) u79 79)⟩,⟨⟨Z1347,Z6078,Z1347,Z1347⟩,⟨(R u113 Z2510 113),(R (R (R Z7376 u40 40) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531,(R (R (R Z5085 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5090 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1354,(R Z6094 u123 123),Z1354,Z1354⟩,⟨(R u113 Z2515 113),(R Z7501 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩,⟨⟨Z247,(R (R (R Z5184 u14 14) u78 78) u112 112),Z247,Z247⟩,⟨(R u93 Z1533 93),Z6362,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2731,Z3873⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5358 u84 84) u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1857,Z6554,Z1857,Z1857⟩,Z2885,(R Z4194 u79 79)⟩,⟨⟨Z1122,Z5776,Z1122,Z1122⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z6826 u24 24),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,(R u109 (R u93 Z3141 93) 109),(R (R (R Z4794 u72 72) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5110 u14 14) u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1409 u123 123),Z6154,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u113 Z2553 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3644⟩,⟨⟨(R u39 Z320 39),(R (R Z5204 u79 79) u84 84),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6414,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,Z2771,(R (R Z3986 u72 72) u84 84)⟩,⟨⟨Z901,(R Z5412 u84 84),Z901,Z901⟩,⟨(R Z1948 u40 40),(R Z6606 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2973,Z4364⟩,⟨⟨Z1167,Z5857,Z1167,Z1167⟩,⟨(R u109 Z2314 109),Z6965,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3209,(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z1449 76),Z6196,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7666 u24 24) u40 40) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3759⟩,⟨⟨(R u65 Z446 65),(R Z5234 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1736,(R Z6458 u24 24),Z1736,Z1736⟩,Z2796,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z980,(R Z5546 u112 112),Z980,Z980⟩,⟨(R (R u39 Z1999 39) u40 40),Z6680,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,Z2993,Z4649⟩,⟨⟨Z1199,Z5988,Z1199,Z1199⟩,⟨(R u45 Z2331 45),Z7101,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3331,(R Z4900 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5161 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1490 93),(R Z6246 u24 24),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2653,Z7735,Z2653,Z2653⟩,Z3813⟩,⟨⟨(R Z536 u12 12),(R (R Z5303 u79 79) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1821,Z6510,Z1821,Z1821⟩,(R Z2837 u103 103),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R Z1012 u24 24),(R Z5646 u112 112),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z2156,(R Z6740 u40 40),Z2156,Z2156⟩,Z3061,(R (R (R Z4762 u14 14) u72 72) u78 78)⟩,⟨⟨Z1304,(R (R Z6026 u64 64) u128 128),Z1304,Z1304⟩,⟨(R u45 Z2398 45),(R (R (R Z7151 u40 40) u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3427,(R (R (R Z5072 u14 14) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5096 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1359,Z6114,Z1359,Z1359⟩,⟨(R u113 Z2519 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩,⟨⟨Z283,(R (R Z5188 u14 14) u78 78),Z283,Z283⟩,⟨(R u29 Z1565 29),Z6386,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2747,Z3877⟩,⟨⟨(R Z746 u16 16),(R Z5380 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1866 u108 108),(R Z6562 u123 123),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2891 u128 128),(R Z4232 u79 79)⟩,⟨⟨Z1133,Z5803,Z1133,Z1133⟩,⟨(R u44 Z2245 44),(R (R Z6847 u64 64) u128 128),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3158,(R Z4804 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5114 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1413,(R (R Z6166 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u113 Z2557 113),(R Z7637 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5215 u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6428,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2776,(R Z4002 u72 72)⟩,⟨⟨(R Z931 u84 84),Z5453,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1963,(R Z6620 u40 40),Z1963,Z1963⟩,Z2979,Z4418⟩,⟨⟨(R Z1172 u24 24),(R Z5868 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2318 109),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3235 u64 64),(R Z4846 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5137 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 (R u76 Z1458 76) 96),Z6210,(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨Z2628,(R (R (R Z7681 u24 24) u64 64) u128 128),Z2628,Z2628⟩,Z3764⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z5246 u79 79),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1762,(R Z6472 u24 24),Z1762,Z1762⟩,(R u39 Z2806 39),(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R Z986 u84 84),Z5555,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6692,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z2997,Z4677⟩,⟨⟨(R u96 Z1236 96),Z5996,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u109 Z2360 109),(R (R Z7110 u24 24) u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3351,(R (R (R Z5058 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z5172 u14 14) u78 78),Z141,Z141⟩,⟨(R u93 Z1494 93),Z6256,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2662,(R (R Z7786 u64 64) u128 128),Z2662,Z2662⟩,Z3827⟩,⟨⟨(R u76 Z547 76),(R Z5307 u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1828,Z6520,Z1828,Z1828⟩,Z2841,(R (R (R Z4172 u14 14) u78 78) u112 112)⟩,⟨⟨(R u93 Z1076 93),Z5676,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2185 u108 108),Z6795,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u44 Z3068 44),(R (R (R Z4766 u14 14) u72 72) u78 78)⟩,⟨⟨Z1323,Z6036,Z1323,Z1323⟩,⟨(R u49 Z2490 49),(R Z7235 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3464,(R (R (R Z5076 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5100 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1370,(R Z6124 u24 24),Z1370,Z1370⟩,⟨(R u49 Z2525 49),(R Z7567 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩,⟨⟨(R Z296 u72 72),(R (R Z5192 u14 14) u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1569 29),(R (R Z6400 u64 64) u128 128),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2752,Z3883⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5403 u84 84) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1870 u108 108),Z6578,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2942 u123 123),(R Z4285 u84 84)⟩,⟨⟨Z1140,Z5840,Z1140,Z1140⟩,⟨(R u44 Z2254 44),Z6887,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3182 u64 64),(R Z4813 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5121 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1428,Z6178,Z1428,Z1428⟩,⟨(R u49 Z2577 49),(R Z7643 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3684⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5221 u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6440,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2781,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z936,(R Z5499 u112 112),Z936,Z936⟩,⟨Z1971,Z6658,Z1971,Z1971⟩,Z2985,Z4490⟩,⟨⟨Z1179,Z5962,Z1179,Z1179⟩,⟨(R u109 Z2322 109),Z7055,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3263 u123 123),(R Z4873 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1477 29),Z6220,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2645,(R (R Z7704 u64 64) u128 128),Z2645,Z2645⟩,Z3773⟩,⟨⟨(R u76 Z489 76),(R (R Z5272 u79 79) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1789,(R (R (R Z6490 u24 24) u64 64) u128 128),Z1789,Z1789⟩,Z2818,(R (R Z4151 u14 14) u78 78)⟩,⟨⟨Z993,(R Z5578 u112 112),Z993,Z993⟩,⟨(R u109 Z2110 109),(R Z6704 u123 123),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3006,(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84)⟩,⟨⟨(R u29 Z1255 29),Z6008,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2383 45),Z7118,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3359,(R (R (R Z5063 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5176 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1499 93),Z6276,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2676 u84 84),(R (R (R Z7814 u40 40) u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3847⟩,⟨⟨(R u76 Z593 76),(R Z5330 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u44 Z1838 44),(R (R Z6530 u64 64) u128 128),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2867,(R (R Z4178 u14 14) u78 78)⟩,⟨⟨Z1091,(R Z5699 u112 112),Z1091,Z1091⟩,⟨(R u44 Z2197 44),Z6807,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R Z4771 u72 72) u79 79)⟩,⟨⟨Z1341,Z6062,Z1341,Z1341⟩,⟨(R u113 Z2507 113),(R Z7332 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3510,(R (R (R Z5082 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5105 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1383,Z6136,Z1383,Z1383⟩,⟨(R u113 Z2549 113),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3637⟩,⟨⟨Z300,(R (R Z5198 u79 79) u84 84),Z300,Z300⟩,⟨(R u93 Z1590 93),Z6406,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2764,(R (R (R Z3978 u14 14) u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5408 u84 84) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1924,Z6592,Z1924,Z1924⟩,Z2958,Z4336⟩,⟨⟨Z1145,Z5848,Z1145,Z1145⟩,⟨(R u45 Z2299 45),(R Z6947 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3205 u128 128),(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5125 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z1442 76),(R Z6188 u24 24),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2590 49),(R Z7654 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3733⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5230 u79 79) u112 112),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6450 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2785,(R (R (R Z4123 u14 14) u78 78) u79 79)⟩,⟨⟨Z959,(R Z5516 u112 112),Z959,Z959⟩,⟨Z1975,(R Z6668 u123 123),Z1975,Z1975⟩,Z2989,Z4568⟩,⟨⟨Z1195,Z5978,Z1195,Z1195⟩,⟨(R u109 Z2326 109),(R (R Z7094 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3324,(R Z4887 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5156 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1486 93),(R (R Z6232 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2649,(R (R Z7722 u64 64) u128 128),Z2649,Z2649⟩,Z3797⟩,⟨⟨Z505,(R Z5297 u79 79),Z505,Z505⟩,⟨Z1815,Z6498,Z1815,Z1815⟩,Z2831,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨Z1003,(R Z5593 u112 112),Z1003,Z1003⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,Z3052,(R (R (R Z4756 u14 14) u72 72) u78 78)⟩,⟨⟨(R u93 Z1286 93),Z6018,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2394 45),(R Z7126 u123 123),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3412,(R (R (R (R Z5068 u14 14) u78 78) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5180 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6288 u123 123),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R Z2680 u84 84),(R (R (R Z7848 u64 64) u123 123) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3860⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5339 u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1850,(R Z6540 u40 40),Z1850,Z1850⟩,Z2876,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨(R Z1117 u24 24),Z5768,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2209,(R Z6819 u24 24),Z2209,Z2209⟩,(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R Z4782 u72 72) u79 79)⟩,⟨⟨Z1348,Z6086,Z1348,Z1348⟩,⟨(R u113 Z2511 113),(R Z7489 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3536,(R (R (R Z5086 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5092 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1355,(R (R Z6098 u64 64) u128 128),Z1355,Z1355⟩,⟨(R u113 Z2516 113),(R Z7506 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨Z250,(R (R (R Z5185 u14 14) u78 78) u112 112),Z250,Z250⟩,⟨(R u93 Z1535 93),Z6366,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2734,Z3874⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5362 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1860,Z6556,Z1860,Z1860⟩,(R Z2888 u128 128),(R Z4198 u79 79)⟩,⟨⟨Z1124,Z5785,Z1124,Z1124⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R (R Z6828 u24 24) u64 64) u128 128),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4798 u72 72) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5111 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1410 u123 123),Z6156,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u113 Z2554 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3647⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5205 u79 79) u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6416,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,Z2773,(R Z3990 u72 72)⟩,⟨⟨Z926,(R Z5426 u112 112),Z926,Z926⟩,⟨(R Z1950 u40 40),(R Z6608 u40 40),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2975,Z4366⟩,⟨⟨(R Z1169 u24 24),Z5859,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2315 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211,(R Z4837 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5134 u14 14) u78 78),Z88,Z88⟩,⟨(R u96 (R u76 Z1451 76) 96),Z6198,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u113 Z2613 113),(R Z7675 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3761⟩,⟨⟨(R u65 Z452 65),(R Z5235 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1749,(R Z6460 u24 24),Z1749,Z1749⟩,(R u39 Z2797 39),(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R Z983 u84 84),Z5547,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z6686 u64 64) u128 128),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z2994,Z4650⟩,⟨⟨Z1200,Z5990,Z1200,Z1200⟩,⟨(R u45 Z2332 45),(R Z7105 u123 123),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3333,(R Z4902 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5162 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1491 93),Z6250,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2654,(R (R Z7740 u64 64) u128 128),Z2654,Z2654⟩,Z3814⟩,⟨⟨(R u76 Z541 76),(R (R Z5304 u79 79) u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1822,Z6512,Z1822,Z1822⟩,(R Z2838 u103 103),(R (R (R Z4169 u14 14) u78 78) u112 112)⟩,⟨⟨Z1042,Z5665,Z1042,Z1042⟩,⟨Z2182,(R (R Z6747 u64 64) u128 128),Z2182,Z2182⟩,(R u44 Z3062 44),(R (R (R (R Z4763 u14 14) u72 72) u78 78) u112 112)⟩,⟨⟨Z1307,(R (R Z6028 u64 64) u128 128),Z1307,Z1307⟩,⟨(R u109 Z2420 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3460,(R (R (R Z5073 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5097 u14 14) u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1360,Z6118,Z1360,Z1360⟩,⟨(R u113 Z2521 113),(R (R (R Z7545 u40 40) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3594⟩,⟨⟨Z292,(R (R Z5189 u14 14) u78 78),Z292,Z292⟩,⟨(R u29 Z1566 29),Z6390,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2748,Z3878⟩,⟨⟨(R Z747 u16 16),(R Z5397 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1867,(R Z6564 u123 123),Z1867,Z1867⟩,(R Z2892 u128 128),(R Z4248 u79 79)⟩,⟨⟨Z1134,Z5811,Z1134,Z1134⟩,⟨(R u44 Z2247 44),(R (R Z6855 u64 64) u128 128),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R Z3179 u64 64),(R Z4809 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5117 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1415,(R (R Z6168 u64 64) u128 128),Z1415,Z1415⟩,⟨(R u113 Z2558 113),(R Z7640 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z5216 u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2777,(R Z4016 u72 72)⟩,⟨⟨(R Z932 u84 84),Z5466,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1965,(R (R Z6624 u40 40) u123 123),Z1965,Z1965⟩,Z2982,Z4444⟩,⟨⟨(R Z1173 u24 24),Z5954,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2319 109),(R Z6990 u123 123),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3259 u123 123) u128 128),(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5148 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1470 29),Z6212,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2640,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2640,Z2640⟩,Z3765⟩,⟨⟨(R Z483 u12 12),(R Z5248 u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1763,(R Z6480 u24 24),Z1763,Z1763⟩,(R u39 Z2807 39),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨Z988,Z5569,Z988,Z988⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6694 u123 123),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2998,(R Z4704 u112 112)⟩,⟨⟨(R u96 Z1242 96),(R Z5998 u40 40),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u109 Z2361 109),(R Z7112 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3352,(R (R (R Z5059 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5173 u14 14) u78 78) u112 112),Z160,Z160⟩,⟨(R u93 Z1495 93),Z6260,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2665,(R Z7805 u40 40),Z2665,Z2665⟩,Z3829⟩,⟨⟨(R u76 Z548 76),(R Z5309 u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u44 Z1832 44),Z6524,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4174 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),Z5690,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2186 u108 108),Z6800,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u44 Z3072 44),(R (R (R Z4767 u14 14) u72 72) u78 78)⟩,⟨⟨Z1329,Z6046,Z1329,Z1329⟩,⟨(R u49 Z2502 49),(R (R (R Z7271 u40 40) u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3465,(R (R (R Z5078 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5101 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1380,Z6126,Z1380,Z1380⟩,⟨(R u49 Z2527 49),(R (R Z7570 u24 24) u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5194 u79 79) u84 84),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6402 u24 24),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,Z2754,Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5405 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6580,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2946,(R Z4308 u84 84)⟩,⟨⟨Z1142,Z5841,Z1142,Z1142⟩,⟨(R u44 Z2259 44),Z6888,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3183,(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1437 u12 12),Z6182,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2578 49),(R (R Z7644 u24 24) u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3725⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5222 u79 79),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6444 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2782,(R Z4044 u72 72)⟩,⟨⟨Z941,(R Z5500 u112 112),Z941,Z941⟩,⟨Z1972,Z6662,Z1972,Z1972⟩,Z2986,Z4492⟩,⟨⟨Z1180,Z5964,Z1180,Z1180⟩,⟨(R u109 Z2323 109),Z7082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317,(R Z4874 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5153 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1483 29),Z6222,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2646,(R Z7706 u40 40),Z2646,Z2646⟩,Z3793⟩,⟨⟨(R u76 Z499 76),(R Z5274 u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1799,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1799,Z1799⟩,Z2820,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z997,(R Z5579 u112 112),Z997,Z997⟩,⟨(R u109 Z2115 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3009,(R (R (R Z4753 u14 14) u72 72) u78 78)⟩,⟨⟨(R u29 Z1260 29),Z6012,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7120 u40 40),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3392,(R (R (R Z5064 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5177 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1505 29),Z6282,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2677 u84 84),(R (R (R Z7816 u40 40) u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3848⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5335 u84 84) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1845,(R (R Z6532 u64 64) u128 128),Z1845,Z1845⟩,Z2870,(R (R Z4179 u14 14) u78 78)⟩,⟨⟨Z1095,(R Z5700 u112 112),Z1095,Z1095⟩,⟨(R u44 Z2198 44),Z6812,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3100 u123 123) u128 128),(R (R Z4777 u72 72) u79 79)⟩,⟨⟨Z1342,Z6068,Z1342,Z1342⟩,⟨(R u113 Z2508 113),(R (R Z7335 u24 24) u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3527,(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5106 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1394,(R Z6138 u40 40),Z1394,Z1394⟩,⟨(R u113 Z2550 113),Z7582,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩,⟨⟨Z308,(R (R Z5199 u79 79) u84 84),Z308,Z308⟩,⟨(R u93 Z1592 93),Z6408,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2768,(R (R (R Z3980 u14 14) u72 72) u78 78)⟩,⟨⟨Z883,(R (R Z5409 u84 84) u112 112),Z883,Z883⟩,⟨Z1943,(R Z6596 u123 123),Z1943,Z1943⟩,Z2959,(R Z4350 u112 112)⟩,⟨⟨Z1146,Z5851,Z1146,Z1146⟩,⟨(R u45 Z2303 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3206 u128 128),(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5126 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1443,Z6190,Z1443,Z1443⟩,⟨(R u49 Z2591 49),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3735⟩,⟨⟨(R u1 Z408 1),(R Z5231 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1712,(R Z6452 u24 24),Z1712,Z1712⟩,Z2786,(R (R (R Z4124 u14 14) u78 78) u79 79)⟩,⟨⟨Z960,Z5523,Z960,Z960⟩,⟨Z1976,(R (R Z6670 u64 64) u128 128),Z1976,Z1976⟩,Z2990,Z4584⟩,⟨⟨Z1196,Z5980,Z1196,Z1196⟩,⟨(R u109 Z2328 109),(R Z7095 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3325,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5158 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1487 93),Z6238,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2650,(R (R Z7726 u64 64) u128 128),Z2650,Z2650⟩,Z3799⟩,⟨⟨Z512,(R (R Z5298 u79 79) u112 112),Z512,Z512⟩,⟨(R Z1817 u103 103),Z6500,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2834 u103 103),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z1004,(R Z5638 u112 112),Z1004,Z1004⟩,⟨(R u44 Z2150 44),Z6735,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3054,(R (R (R Z4758 u14 14) u72 72) u78 78)⟩,⟨⟨(R u93 Z1287 93),Z6020,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2395 45),(R (R Z7127 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3413,(R (R (R Z5069 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5181 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z6292 u64 64) u128 128),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u49 Z2682 49),Z3861⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5345 u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1851,Z6546,Z1851,Z1851⟩,Z2878,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨(R Z1118 u24 24),Z5771,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z6820 u24 24),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,(R (R Z3104 u108 108) u128 128),(R (R Z4783 u72 72) u79 79)⟩,⟨⟨Z1350,Z6088,Z1350,Z1350⟩,⟨(R u113 Z2512 113),Z7490,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3540,(R (R (R Z5087 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19163 ok19163)
