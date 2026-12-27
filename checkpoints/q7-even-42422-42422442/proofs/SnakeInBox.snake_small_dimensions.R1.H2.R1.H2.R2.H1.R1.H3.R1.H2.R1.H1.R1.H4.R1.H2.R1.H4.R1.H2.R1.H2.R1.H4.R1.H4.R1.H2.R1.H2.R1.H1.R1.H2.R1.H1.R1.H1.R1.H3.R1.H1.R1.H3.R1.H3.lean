import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s36625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 9002983966861419020308) (lf 57349)) (node (lf 15369412773) (lf 14362001475) (lf 15369412773) (lf 15369412773)) (node (lf 47834057990151) (lf 13690847308) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 1130512371275055172) (lf 7047274535) (lf 7047274535))) (node (node (lf 7305658333200028598407) (lf 3375473) (lf 9076870023447705403414) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 1179726) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791076940) (lf 1098963530357309448) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1957999) (lf 1130538761970434152) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908614) (lf 89620667285532) (lf 1098969576328527910) (lf 783713206245908614)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 828747553519894548) (lf 53332287348821) (lf 53332287348821)) (node (lf 65428660084791) (lf 7969822176946659196936) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5972877321) (lf 1080959579020197934) (lf 1044942872669454404) (lf 5972877321)) (node (lf 8389107765) (lf 138550008840236) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 882796796832153638) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 9002749776382260445198) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3490125) (lf 7305649325995941199894) (lf 1204363)) (node (lf 15503515783) (lf 783712106733486108) (lf 15503515783) (lf 15503515783)) (node (lf 15638143113) (lf 9298167936022699835476) (lf 15638143113) (lf 15638143113)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3219847) (lf 891802890870849572) (lf 11476787339)) (node (lf 1071952929991475342) (lf 711654508266242076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 891797947766325260) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946225) (lf 1130538762775740532) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 810737553727979550) (lf 101160438923312) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 100066161770526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 140747891441684) (lf 761939) (lf 761939)) (node (lf 7047159865) (lf 1107960283043332104) (lf 7047159865) (lf 7047159865))) (node (node (lf 221195) (lf 13087703092) (lf 1071975465952673872) (lf 221195)) (node (lf 4362592303) (lf 117659421818926) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 1107976778201088038) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375389) (lf 675621311187435540) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 1098960780235505686) (lf 9463472261)) (node (lf 127554490237064) (lf 810742500590780460) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928820162629) (lf 130852286586990) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 140750777180230) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 107213927612460) (lf 7969876235535350530084) (lf 112709673787525)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 698140415144149006) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663541480) (lf 9076464691784659927048) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 954862087519248530) (lf 10940039198) (lf 17180524592) (lf 954862087519248530)) (node (lf 12416639157) (lf 9298122870339612098590) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1130531059885998102) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 1153002877862707212) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302559) (lf 1135012670153392192) (lf 9076897081329353392216) (lf 1302559)) (node (lf 141300197744825) (lf 9298167918430513791028) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 138004279394352) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 1153011674492731412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1044917583902015510) (lf 1543626759)) (node (lf 59926672416781) (lf 1135006071808557108) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 882790748243132424) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 138005219033168) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863667727) (lf 138548129792067) (lf 1107975676206120996) (lf 43433863667727)) (node (lf 134702322573461) (lf 8265096193911231774748) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 972862741193359374) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852433461) (lf 8781388844198808289288) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782210711) (lf 1008900885470511148) (lf 1153029269094957112) (lf 118209782210711)) (node (lf 1564843) (lf 7527091331768779194412) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 90165322481691) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 9003074034455920082956) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 794689) (lf 13691543628) (lf 794689) (lf 794689)) (node (lf 1728707) (lf 9298077853035035983936) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 101165472284728) (lf 7852564517) (lf 7852564517)) (node (lf 3375413) (lf 8707691946493453205524) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 8781713109969049321492) (lf 90119)) (node (lf 8412526040113556504708) (lf 1135030264486920288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 117661435084876) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 972885282054144068) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731907719) (lf 3482023) (lf 747687701318516772) (lf 9731907719)) (node (lf 34637770711055) (lf 1008923973939626070) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 140747891343368) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143666798638) (lf 1099008061853302892) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 79724123619464) (lf 1008895937198424092) (lf 972868784883367974) (lf 79724123619464)) (node (lf 65424633159703) (lf 7084333437505344225310) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 1130512368053829652) (lf 6510288983) (lf 6510288983)) (node (lf 135805928128694) (lf 7305793433487435923464) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 729109) (lf 11677491246) (lf 9076770969544670511172) (lf 729109)) (node (lf 12953559221) (lf 8855256906177794457646) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 91269867634726) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 78070694674446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3490127) (lf 1153011674626949142) (lf 1597587)) (node (lf 12416508069) (lf 1008892088102420508) (lf 12416508069) (lf 12416508069)) (node (lf 1044953874094915720) (lf 138552693194836) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175145191) (lf 138001997496390) (lf 16175145191) (lf 16175145191))) (node (node (lf 42333143932939) (lf 3441021) (lf 1062939679261065252) (lf 42333143932939)) (node (lf 62125695688749) (lf 9297870667660967264284) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 1044920335097200652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 6051198663690790535176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704491029) (lf 918841536971112478) (lf 1107986671322202160) (lf 5704491029)) (node (lf 1515577) (lf 7896071241543333707806) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 85222217875478) (lf 778315) (lf 778315)) (node (lf 13872483031964266987576) (lf 8781623031379431981064) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1269899) (lf 12214362166) (lf 140753058463824) (lf 1269899)) (node (lf 4228243487) (lf 7084369478396991160372) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 101165472088112) (lf 827427) (lf 827427)) (node (lf 3359007) (lf 8707538824106122330132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 828744800177422358) (lf 10000375941)) (node (lf 3154485291) (lf 954857688666898476) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 1130484879457419272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 118755510911056) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 95118293049477) (lf 105564056191040) (lf 9076680879959936892964) (lf 95118293049477)) (node (lf 1482805) (lf 7822284264148849655836) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 738668412469018638) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 111830139851395719213236274) (lf 6789077433839769534472) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 878297596391964716) (lf 1062977062656868400) (lf 1237015)) (node (lf 499763) (lf 131951999451166) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403)) (node (lf 141304224719069) (lf 738667310071709708) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 855771350710796430) (lf 13087801408) (lf 9003074085033454960744) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 138550545711156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 130850138996784) (lf 1990851) (lf 1990851)) (node (lf 3440941) (lf 828743699055116308) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 140747555340310) (lf 4764917767)) (node (lf 95119232770189) (lf 12214992950) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 74772159619080) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823917) (lf 1130533263338471512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593105864873598982) (lf 734173611149213724) (lf 9002983975657512042532) (lf 9961593105864873598982)) (node (lf 101716973625493) (lf 8855401011470265925660) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1071941932995690510) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664576181) (lf 8707610875103090622472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419851410) (lf 1135001675037114412) (lf 1071957873766563896) (lf 963870386419851410)) (node (lf 1466523) (lf 8855301941074556616748) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1062939682415673380) (lf 15101305037) (lf 15101305037)) (node (lf 141303352131776) (lf 6051207674188580175886) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1351843) (lf 117653516173379) (lf 1351843) (lf 1351843)) (node (lf 11953940561512599404548) (lf 8855392024062220468288) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241477) (lf 1044936279022436408) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 1153029266679037972) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 9076870022348193775636) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1135039058432458864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15637995717) (lf 14227767374) (lf 15637995717) (lf 15637995717)) (node (lf 15638257863) (lf 1130531062973005892) (lf 15638257863) (lf 15638257863))) (node (node (lf 1122437) (lf 3252619) (lf 747687703466000420) (lf 1122437)) (node (lf 131403384971431) (lf 15033565280) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 698140415009931276) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 1108015258960576620) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731932296) (lf 1134996726765027356) (lf 8781623047872106397734) (lf 9731932296)) (node (lf 101717107957927) (lf 95668115193886) (lf 101717107957927) (lf 101717107957927)) (node (lf 729173) (lf 1044920335634071572) (lf 729173) (lf 729173)) (node (lf 7986913385) (lf 891787498379329544) (lf 7986913385) (lf 7986913385))) (node (node (lf 466953) (lf 918833290969448500) (lf 1062958370958999622) (lf 466953)) (node (lf 12685058221) (lf 8855355985369596788782) (lf 12685058221) (lf 12685058221)) (node (lf 6510288977) (lf 1044926383417786406) (lf 6510288977) (lf 6510288977)) (node (lf 3522827) (lf 7969885230639977381902) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1153012774138593302) (lf 1409359877)) (node (lf 15637880999) (lf 819742003264143390) (lf 15637880999) (lf 15637880999)) (node (lf 5302214667) (lf 9298240000213807661152) (lf 5302214667) (lf 5302214667)) (node (lf 1925227) (lf 1062958374113345606) (lf 1925227) (lf 1925227))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 140748494602276) (lf 9887797121270128132100)) (node (lf 1369155862660497452) (lf 94568469331996) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762974726248130400518164) (lf 1071941932861472780) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510992464) (lf 7231790284410349322248) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108525670547) (lf 954870333990141982) (lf 972886377069330480) (lf 117108525670547)) (node (lf 4362543159) (lf 105563719991326) (lf 4362543159) (lf 4362543159)) (node (lf 614427) (lf 882790749182656534) (lf 614427) (lf 614427)) (node (lf 1007731) (lf 8781713103371979554824) (lf 1007731) (lf 1007731))) (node (node (lf 103914386137229) (lf 105564055650368) (lf 140753326932048) (lf 103914386137229)) (node (lf 12819292335) (lf 105565196386356) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 138001863180336) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 1153003977911222292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 1153022669743390742) (lf 13221666949)) (node (lf 15772000427) (lf 11543904300) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 747682759421771784) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 129749620490267) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6346382602072256233604) (lf 112163273441356) (lf 8560181053094384680996) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 105563585773596) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 828747553117241358) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 8781325793804024987656) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 864785690951942188) (lf 1071986461069115440) (lf 30238650327059)) (node (lf 417835) (lf 783720898397323308) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 140754333909014) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131196) (lf 1098955282677366796) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 253981) (lf 954875284275494988) (lf 1153055660595642472) (lf 253981)) (node (lf 1597507) (lf 12214452278) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 138005084799024) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 972858889278455828) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 8707908120375079010326) (lf 11208302727)) (node (lf 846771849111306380) (lf 12886081600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465414) (lf 972862740790706184) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 1130538760896692312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387271) (lf 783715955829489692) (lf 9003056033251550101540) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 123155772080156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1130538755930636302) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 74772159791112) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 188437) (lf 810743601377476654) (lf 8781695115361749106744) (lf 188437)) (node (lf 2056347) (lf 8855355984270085161004) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 1130537657895387172) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 738668407435853838) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 639043) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 8855401031261475225664) (lf 13758931077) (lf 13758931077)) (node (lf 15906676901) (lf 1071957876786708536) (lf 15906676901) (lf 15906676901)) (node (lf 3522871) (lf 1153030366190682132) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1153056754470141972) (lf 1138823)) (node (lf 11745419399) (lf 16912449603) (lf 11745419399) (lf 11745419399)) (node (lf 15637995657) (lf 16912449614) (lf 15637995657) (lf 15637995657)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 80396297311661228071944203) (lf 3449251) (lf 9002758795676143108132) (lf 80396297311661228071944203)) (node (lf 131403384938639) (lf 6641539521041959993372) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 85221546786828) (lf 1744981) (lf 1744981)) (node (lf 131407344877742) (lf 1108016360619688046) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 13087506460) (lf 1153051258119880742) (lf 14161191059)) (node (lf 101717107859607) (lf 9297969747952281223198) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 1071941933398343700) (lf 15101272279) (lf 15101272279)) (node (lf 7986683961) (lf 972852292208951304) (lf 7986683961) (lf 7986683961))) (node (node (lf 10330573028832359645192) (lf 1080962877555081268) (lf 1153055658313941062) (lf 10330573028832359645192)) (node (lf 16980091053) (lf 11677581358) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 1071947981182058534) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244303) (lf 9076770939857856561166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 972859988790083606) (lf 4630618117)) (node (lf 15637717129) (lf 1080950781652107294) (lf 15637717129) (lf 15637717129)) (node (lf 1679437) (lf 90170356359204) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 1098987171132375110) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95118293049483) (lf 86871082819614) (lf 7969822192339821985828) (lf 95118293049483)) (node (lf 7717969971) (lf 7822230220953321111580) (lf 7717969971) (lf 7717969971)) (node (lf 121510599237781) (lf 1107970729880502284) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419363561) (lf 8559955857719852957704) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136348821) (lf 1008913529518686238) (lf 127550328799280) (lf 117110136348821)) (node (lf 4362543157) (lf 963857187447881758) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 85222218137622) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 9076870015751124008968) (lf 2056427) (lf 2056427))) (node (node (lf 990878240020267148) (lf 1008911880586788928) (lf 140753863868496) (lf 990878240020267148)) (node (lf 1581121) (lf 12080234548) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 16844980272) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 7969732111551181389844) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 891795194960723990) (lf 1006706695)) (node (lf 1417261) (lf 11678122030) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 74775045472264) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 138004682096720) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980775231620) (lf 123156242235488) (lf 1044925280483409956) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 112160655638556) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 891797947900542990) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 738665108900970504) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 94568939372588) (lf 1099009158747635760) (lf 118208171532435)) (node (lf 1548459) (lf 8855247897879028072492) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 828752501791981604) (lf 8389402717) (lf 8389402717)) (node (lf 141304224686305) (lf 1062926485121794060) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 794655) (lf 1080976073842098252) (lf 1153055660864077932) (lf 794655)) (node (lf 680003) (lf 117659958689846) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 882806692436803640) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 1098959680723877908) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 8781713111068560949270) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 1135019265948090444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 1062934733338279944) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 1130534363923857512) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6420178585566483398790) (lf 819744752848519196) (lf 9076861023945032040484) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 6420241643651337650206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 747682760227078164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041811574325428) (lf 1071931485487235080) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 188425) (lf 918841538044854318) (lf 9076897063737167347768) (lf 188425)) (node (lf 4362575917) (lf 116559775957036) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 91269867372582) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 738668409583337486) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 1135023667417153620) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 9298239982621621616704) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1130538758749208632) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 1098959680724140052) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 8707908119275567382548) (lf 90117)) (node (lf 15369281669) (lf 14362894422) (lf 15369281669) (lf 15369281669)) (node (lf 12027664488512300269574) (lf 8855392030659290234956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927751) (lf 107762542051396) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122313) (lf 3408241) (lf 1153052356557783062) (lf 1122313)) (node (lf 61026184060967) (lf 963886878154211412) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513271052884099148) (lf 1130537656016338952) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129856700463) (lf 140753058881640) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783713206178758790) (lf 107212853329948) (lf 140748628820006) (lf 783713206178758790)) (node (lf 65424767508503) (lf 8855211861385427648542) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 882790749048438804) (lf 5973401685) (lf 5973401685)) (node (lf 135805995245751) (lf 8707691939896383438856) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5973155863) (lf 1080971124630487086) (lf 1062957271447371844) (lf 5973155863)) (node (lf 4094009373) (lf 98967723868206) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1130511269750145062) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 9076536752677232869390) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3359055) (lf 738672807629848598) (lf 1335435)) (node (lf 100617059360903) (lf 810733704497758236) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557845958852) (lf 123159530176596) (lf 127557845958852) (lf 127557845958852)) (node (lf 7584161895) (lf 140750642962500) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624270987) (lf 3375485) (lf 90165322580004) (lf 13624270987)) (node (lf 1071961176664260750) (lf 7895918118056491204636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 85221547048972) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856913489) (lf 140753998405750) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 864777994370547742) (lf 972878680487821360) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7527136360068471586846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 738675561106538518) (lf 761931) (lf 761931)) (node (lf 1693418338862825560) (lf 140746615816200) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1286299) (lf 954863182198366262) (lf 1108004263508508752) (lf 1286299)) (node (lf 4362592287) (lf 123156980039726) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 1130538757541249062) (lf 140752589652184) (lf 140752589652184)) (node (lf 3440925) (lf 6789077440436839301140) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 1107967979624464406) (lf 10000343173)) (node (lf 127555698213000) (lf 819749699845537836) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535388872717) (lf 698134917183275016) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 140754334302278) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293082253) (lf 95668451541038) (lf 8707745998485074772004) (lf 95118293082253)) (node (lf 16308953267) (lf 100066027552796) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 1130485979371716622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663525096) (lf 1153002877594271752) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 954862087049461892) (lf 10603749406) (lf 1062968266563715120) (lf 954862087049461892)) (node (lf 12953526455) (lf 117658348077086) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 1062934734277804054) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 9076473701182937939980) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2080563215) (lf 1135012667535679552) (lf 1153055659521900632) (lf 2080563215)) (node (lf 141300197728441) (lf 123157382692916) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 129752774836272) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 747678907372978196) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 1062931982679932950) (lf 2617368583)) (node (lf 59926403915789) (lf 12080775220) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 1130511267736879112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 1044953871208480856) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448981879698046982) (lf 1335440) (lf 140748494864420) (lf 9961448981879698046982)) (node (lf 103916265447589) (lf 8855392004271011168284) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 1044920335231418382) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 1153011673687425032) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 1008913530458210348) (lf 9076689898154307928120) (lf 118209782145159)) (node (lf 1564827) (lf 8855256905078282829868) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 90168208523300) (lf 6241755165) (lf 6241755165)) (node (lf 141304157569216) (lf 9076861010750892507148) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 303139) (lf 13690830915) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 138001057972280) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 9002839851673342902292) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 9003074038853966594068) (lf 548871)) (node (lf 1368103) (lf 15033720928) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 123158993305676) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 972885279906660420) (lf 6912794663) (lf 6912794663))) (node (node (lf 1122439) (lf 3506545) (lf 6789149506826970382372) (lf 1122439)) (node (lf 61026049777679) (lf 1080981567977685078) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 140754333794312) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143398363182) (lf 1130537662727225452) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 79724123619464) (lf 1008913529384468508) (lf 1062940778772955174) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 783713201815928862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729175) (lf 85222083919892) (lf 729175) (lf 729175)) (node (lf 1112522164304265398) (lf 882780299124572168) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825377289) (lf 13087653934) (lf 9003074065242245660740) (lf 3825377289)) (node (lf 12953559213) (lf 100067235512366) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 137999850012710) (lf 15101321375) (lf 15101321375)) (node (lf 3358987) (lf 972855590743572494) (lf 3358987) (lf 3358987)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 747680004737122326) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 10470162460) (lf 11208532105) (lf 11208532105)) (node (lf 127557845958792) (lf 123159664394326) (lf 127557845958792) (lf 127557845958792)) (node (lf 1908967) (lf 1130522267014070342) (lf 1908967) (lf 1908967))) (node (node (lf 42333143932933) (lf 3473789) (lf 1071946878650023972) (lf 42333143932933)) (node (lf 62126769446959) (lf 86871887822876) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 1130531059214909452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 6124985639985762959368) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704687637) (lf 89620801503262) (lf 1098986069003108400) (lf 5704687637)) (node (lf 35737953558581) (lf 8265006123018195828766) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 82471626866710) (lf 680011) (lf 680011)) (node (lf 1693418338057388088) (lf 9076770936559321677832) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1286173) (lf 13087719478) (lf 1071986461069115472) (lf 1286173)) (node (lf 12953575607) (lf 100067638165556) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 101163324604464) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 8781325800401094754324) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 7969822184643240591382) (lf 11074117765)) (node (lf 3154468875) (lf 1008900884195442732) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 698140414741495816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930661) (lf 138003205521488) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112710479093893) (lf 105562780491840) (lf 1153029267752779812) (lf 112710479093893)) (node (lf 64324987412517) (lf 7896071240443822080028) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 747682759824424974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 675614716265152520) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 810742501865848876) (lf 1071984262045827120) (lf 3691241495)) (node (lf 499739) (lf 138549069316126) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 1130537656955863062) (lf 1728667) (lf 1728667)) (node (lf 141304224719037) (lf 8707601870102859120652) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999886538786652302) (lf 112161125417036) (lf 9076861061328427384936) (lf 999886538786652302)) (node (lf 140750441922748) (lf 8265006136212335362102) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 138004682096688) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 882786895388868628) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 8781623039076013375510) (lf 4765048839)) (node (lf 130303739125901) (lf 105562780581952) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806735) (lf 85221278613512) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091597) (lf 1071975468972752984) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 87420906365067) (lf 878288799225069596) (lf 9076770951952484466724) (lf 87420906365067)) (node (lf 134702591025317) (lf 9298122869240100470812) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1130534357884059662) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461525) (lf 828737101985349640) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870385950048390) (lf 11544059948) (lf 1107986671322398776) (lf 963870385950048390)) (node (lf 2056371) (lf 105564659515436) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 1130533259848810532) (lf 16980386013) (lf 16980386013)) (node (lf 1157563658807279808) (lf 9076473702282449567758) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1368227) (lf 123156241842254) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 9298113881832055013440) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 1130531062167699512) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 891794095449096212) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1153052356423565332) (lf 1204357)) (node (lf 10847144912192639614982) (lf 16107462768) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13356277897) (lf 14362001486) (lf 13356277897) (lf 13356277897)) (node (lf 15638257831) (lf 1062957274601717828) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187977) (lf 3375481) (lf 7969741127546529169444) (lf 1187977)) (node (lf 131403384971407) (lf 1135039057157390448) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 738675560435449868) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 1130538762238869612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 9076770953051996094502) (lf 1204243)) (node (lf 101717107957911) (lf 7084360459103108497438) (lf 101717107957911) (lf 101717107957911)) (node (lf 794713) (lf 1130531059751780372) (lf 794713) (lf 794713)) (node (lf 7986913337) (lf 7969885227341442498568) (lf 7986913337) (lf 7986913337))) (node (node (lf 729097) (lf 918841538447507508) (lf 9076770970644182138950) (lf 729097)) (node (lf 12685058205) (lf 112161863598126) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 1130531060959739942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 972855590743834638) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 828744798566744086) (lf 2483101701)) (node (lf 15637733513) (lf 864777999537930270) (lf 15637733513) (lf 15637733513)) (node (lf 15772262603) (lf 131956428636256) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720907) (lf 89620667826204) (lf 7231952429390097743908) (lf 86321394720907)) (node (lf 1369155863667154990) (lf 8264925057125391384604) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 119311307530437) (lf 1130534357749841932) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312605488510795824) (lf 7305577260705321746440) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136283283) (lf 963877533244899358) (lf 1071965570347876400) (lf 117110136283283)) (node (lf 4362543159) (lf 8855355976573503766558) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 1130511268676403222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007723) (lf 9003074032256896827400) (lf 1007723) (lf 1007723))) (node (node (lf 121506572181645) (lf 107215269249088) (lf 1099009158747635792) (lf 121506572181645)) (node (lf 12819292319) (lf 8855355988668131672116) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 108862053597232) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 738671705970737172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 882787995705966614) (lf 13221798021)) (node (lf 11745452171) (lf 918829991159496750) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 1130494775062216712) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 129752774836304) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7526974222789667537028) (lf 10939924558) (lf 9002902910864219226148) (lf 7526974222789667537028)) (node (lf 93089501971846011145191444) (lf 918820091125661724) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 1130504671069667342) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 9002686722688942260232) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832446984211) (lf 878307491996762156) (lf 1099008059235991600) (lf 47832446984211)) (node (lf 94905178124558540946620442) (lf 95669054717996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 747687708499165220) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 1153029266142167052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362330141) (lf 1008918477656555596) (lf 9076870070726705397868) (lf 4362330141)) (node (lf 565315) (lf 116560447045686) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 135250333057072) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 1044916484390125588) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 8781695096670051434518) (lf 13355786375)) (node (lf 1062952877763674276) (lf 112159850348620) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 1130522262853320712) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 1062977065811017832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938927759) (lf 878297595318222876) (lf 9076843009546522525732) (lf 96217938927759)) (node (lf 9002857885867424759972) (lf 9298239962830412316700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 698140415546802196) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980596) (lf 972852292208689160) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1543675913) (lf 864786796906020910) (lf 8781713129760258621496) (lf 1543675913)) (node (lf 9224227824150015983770) (lf 112161729380396) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1107975678689460260) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 6789140487533087719438) (lf 3219847) (lf 3219847))) (node (node (lf 29140078338053) (lf 1597518) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369674949) (lf 117660629778496) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 1130534360702631992) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 972858889278717972) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 6125057705276382412822) (lf 1204359)) (node (lf 15503581351) (lf 16913031292) (lf 15503581351) (lf 15503581351)) (node (lf 15638143173) (lf 8855401042256591503444) (lf 15638143173) (lf 15638143173)) (node (lf 16577781959) (lf 1098986071620747332) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3473785) (lf 9076545771971115532324) (lf 9597722763)) (node (lf 131404458745999) (lf 6715326497336932417564) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 137998104920076) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 1130538762373087342) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 774708756708950046) (lf 1153052357631524902) (lf 12013723795)) (node (lf 135802102669479) (lf 98966650126366) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 1130534358286712852) (lf 15101272277) (lf 15101272277)) (node (lf 7852597337) (lf 1044909887320621064) (lf 7852597337) (lf 7852597337))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 1153056757825585222) (lf 1269787)) (node (lf 16980091037) (lf 8855392014166615818286) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095064) (lf 1130534359494672422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408153) (lf 9076861011850404134926) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 1044917583901753366) (lf 2483200005)) (node (lf 15637880969) (lf 1134993977180651550) (lf 15637880969) (lf 15637880969)) (node (lf 44535388921925) (lf 10402881584) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 1130537660177088582) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093899) (lf 107212988088350) (lf 8560118002699601379364) (lf 112710479093899)) (node (lf 12282405043) (lf 8264952078723155656732) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771141) (lf 1130538755796418572) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 8707529810309797806088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136283269) (lf 1080971123556745246) (lf 129749620490288) (lf 117110136283269)) (node (lf 466997) (lf 10603839518) (lf 466997) (lf 466997)) (node (lf 2056413) (lf 137998776270870) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 1153052355618258952) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873428) (lf 1008913531800387648) (lf 9076861052532334362712) (lf 990895282651873428)) (node (lf 4362575921) (lf 8265096207105371308084) (lf 4362575921) (lf 4362575921)) (node (lf 1925351) (lf 118757658394672) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 8560027921910960783380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 9076689879462610255894) (lf 1543577607)) (node (lf 26941055131685) (lf 864790094165835828) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 137997836484616) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091627) (lf 134150821412944) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7527046286980976582788) (lf 131952335257712) (lf 1062939679261327396) (lf 7527046286980976582788)) (node (lf 101716973740181) (lf 1080949679992717340) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 1130512367651176462) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 64329148440629) (lf 738665111048454152) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118209782145171) (lf 107213927071788) (lf 1108016358136594480) (lf 118209782145171)) (node (lf 1548443) (lf 9297969755648862617644) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 882795697320525860) (lf 6241820749) (lf 6241820749)) (node (lf 141304224686273) (lf 1071933684510752780) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6510092319) (lf 1135019267223158860) (lf 1153056760375722092) (lf 6510092319)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1130511270958104632) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 140747420860436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 9003074039953478221846) (lf 11208417415)) (node (lf 1062952877763625100) (lf 13691387980) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843434573) (lf 1130533257969762312) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 1099005862830047336) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 711647915559436422) (lf 864776894858919964) (lf 1153055656032239652) (lf 711647915559436422)) (node (lf 9002857885867424645268) (lf 6641602572536254922782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1130494775867523092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 1107960283043069960) (lf 2023543) (lf 2023543))) (node (node (lf 466967) (lf 95668451000366) (lf 1153055657374416952) (lf 466967)) (node (lf 8389140541) (lf 117659287601196) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 137999849750566) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 7969732108252646506510) (lf 3514795) (lf 3514795))) (node (node (lf 12148121765) (lf 14228414548) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 131954281152576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 140749837656120) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 140747421122580) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 8781695095570539806740) (lf 286725)) (node (lf 99517413499013) (lf 1080987066810892384) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 9298113888429124780108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927719) (lf 138001863278660) (lf 7449927719) (lf 7449927719))) (node (node (lf 145136138895364) (lf 3441009) (lf 9076897045045469675542) (lf 145136138895364)) (node (lf 61026184060943) (lf 1135023663994601556) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271053890756686) (lf 1107970729612066824) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 61030076637231) (lf 1071986464089030764) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 79724190736521) (lf 954870333855924252) (lf 7969822193439333613606) (lf 79724190736521)) (node (lf 30239992635415) (lf 9297933719155262193694) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 1130511268542185492) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259798) (lf 8781478916191355863048) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 172041) (lf 1135014320159031342) (lf 1071964470836330564) (lf 172041)) (node (lf 8389107757) (lf 819750794927980590) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 891803996086911014) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 7969741115451901263886) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3408207) (lf 8560027923010472411158) (lf 1597579)) (node (lf 127005875364007) (lf 85771571281948) (lf 127005875364007) (lf 127005875364007)) (node (lf 118760544960648) (lf 9298239993616737894484) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584161893) (lf 140754334285892) (lf 7584161893) (lf 7584161893))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 972867685371478052) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 8264852999531353325596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 137998105182220) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 140754334695542) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946329107) (lf 878307491057238046) (lf 1044936275599491120) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 864777995108745246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 747682760361295894) (lf 761883) (lf 761883)) (node (lf 1693418338862825528) (lf 8560262102494514708488) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1302683) (lf 1008906383028650038) (lf 1062977062656868432) (lf 1302683)) (node (lf 4228309039) (lf 131953073193006) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 140748629696550) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 675621313334919188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3473751) (lf 140747555078166) (lf 11074084997)) (node (lf 127555698196616) (lf 918828891647868972) (lf 127555698196616) (lf 127555698196616)) (node (lf 59928820162573) (lf 698136016694919176) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 118753162035227) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479126669) (lf 107214061830190) (lf 8781532974780047196196) (lf 112710479126669)) (node (lf 16308920467) (lf 7527136358968959959068) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 738668406630473742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 6051207670890045292552) (lf 1990771) (lf 1990771))) (node (node (lf 7822230220957683957892) (lf 13087522846) (lf 1071975465952673840) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 123155906297886) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 1130533258909286422) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 1153003977374351372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86441664369572064459407374) (lf 12886237248) (lf 1153056759033544792) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 9298239976024551850036) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 138004547862576) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 8707610881700160389140) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 1071939182068891670) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 918834389206007862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097415308) (lf 891797947497889800) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 1130531064315183192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961593097067773902854) (lf 1179715) (lf 8560262117887677497380) (lf 9961593097067773902854)) (node (lf 103916265447573) (lf 9298113862040845713436) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 1130531059349127182) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676543674628493180980) (lf 747672308155727880) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 819742003734659206) (lf 1080958479508570156) (lf 1044936275599687736) (lf 819742003734659206)) (node (lf 2056383) (lf 100067101294636) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 972867689868099620) (lf 8389369885) (lf 8389369885)) (node (lf 141304157438144) (lf 1153051256375050252) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 11953940565911115702338) (lf 12885540928) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906709733) (lf 972878684984377400) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 9076626827968315326484) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 9076861015148939018260) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 15033172035) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575395639430) (lf 131955086458956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 1130522266879852612) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 3424627) (lf 7231871364596804927524) (lf 9731907717)) (node (lf 91277957943850287122169870) (lf 14362476630) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309199059) (lf 698136016963354636) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 1108015258624950299) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731948684) (lf 1080953531236483100) (lf 1107976775717748774) (lf 9731948684)) (node (lf 93696104703966975552176150) (lf 8264925058224903012382) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 972862741596012564) (lf 6510288981) (lf 6510288981)) (node (lf 135805122822326) (lf 8707745983091911983112) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5972860937) (lf 864790095440904244) (lf 9076861041537218084932) (lf 5972860937)) (node (lf 12953559197) (lf 8265006131814288850990) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 972868789379727398) (lf 14967038111) (lf 14967038111)) (node (lf 3391755) (lf 140747018207246) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1089541) (lf 3178833) (lf 747680006884605974) (lf 1089541)) (node (lf 15637733541) (lf 774706006990356510) (lf 15637733541) (lf 15637733541)) (node (lf 127557845942408) (lf 131955757547606) (lf 127557845942408) (lf 127557845942408)) (node (lf 1908965) (lf 1044943975603830854) (lf 1908965) (lf 1908965))) (node (node (lf 42334217805837) (lf 3506557) (lf 1098968476816900132) (lf 42334217805837)) (node (lf 62126769446957) (lf 7527046286976412385308) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974708232082422267924) (lf 1062934733606715404) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722499121) (lf 666607514862911496) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801187861) (lf 86866653634590) (lf 140750642249776) (lf 46732801187861)) (node (lf 3825655861) (lf 8855301933377975222302) (lf 3825655861) (lf 3825655861)) (node (lf 1007699) (lf 137998776008726) (lf 1007699) (lf 1007699)) (node (lf 1693417238545760312) (lf 8707908112678497615880) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1946329101) (lf 918839888039215168) (lf 1099008059235991632) (lf 1946329101)) (node (lf 12953575599) (lf 7822284277342989189172) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 138001057775664) (lf 843843) (lf 843843)) (node (lf 3440927) (lf 9002686729286012026900) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 8781478923887937257494) (lf 13221601413)) (node (lf 11745468587) (lf 1080958478233501740) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 1130485978969063432) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722662989) (lf 127553751547984) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112711552835717) (lf 112159850332195) (lf 891802891542118436) (lf 112711552835717)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 1130494775464869902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662547) (lf 7969669054559328321544) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838725143) (lf 819749701120606252) (lf 1099005860212703280) (lf 5838725143)) (node (lf 516147) (lf 6715398563727063498796) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1107967979960582166) (lf 2056395) (lf 2056395)) (node (lf 141304224653533) (lf 9002749775282748817420) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459926) (lf 112163272900684) (lf 1153051262549065832) (lf 999903581552459926)) (node (lf 140750441922744) (lf 105565330604086) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 134148203610139) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506477) (lf 891794094777827348) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9076770944255903072278) (lf 9597689991)) (node (lf 130303739076749) (lf 954868683783176256) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 74775045734408) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104396091565) (lf 1130534362850115672) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96216999387275) (lf 774708756574732316) (lf 8707908128071660404772) (lf 96216999387275)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 1098963530759962638) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 882780298319101960) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386419851398) (lf 11543273516) (lf 8781623057767711047736) (lf 963870386419851398)) (node (lf 1400987) (lf 918828887218683948) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 1071946881670430756) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 1153003977508569102) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 131954482479182) (lf 1400995) (lf 1400995)) (node (lf 14295867589) (lf 116561118134336) (lf 14295867589) (lf 14295867589)) (node (lf 16443613413) (lf 1062950677531951160) (lf 16443613413) (lf 16443613413)) (node (lf 3473719) (lf 9002902902068126203924) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 9076897043945958047764) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 16107044931) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143175) (lf 15033172046) (lf 15638143175) (lf 15638143175)) (node (lf 16577847527) (lf 1130533261996294212) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3408249) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 105015105872015) (lf 16107307120) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309182611) (lf 1130493675819008012) (lf 16309182611) (lf 16309182611)) (node (lf 131957436268718) (lf 1099009161364930670) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10134659219) (lf 10940022812) (lf 9003074048749571244070) (lf 10134659219)) (node (lf 105015777091751) (lf 7822230222052832739358) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509781) (lf 1062934734143586324) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986815065) (lf 8707754990291166740488) (lf 7986815065) (lf 7986815065))) (node (node (lf 729145) (lf 954862087988478004) (lf 9076861042636729712710) (lf 729145)) (node (lf 16980091061) (lf 954858784151945262) (lf 16980091061) (lf 16980091061)) (node (lf 141302345490649) (lf 1062940781927301158) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244301) (lf 8560262105793049591822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 891795194289455126) (lf 4630585349)) (node (lf 12416491657) (lf 918821195066474526) (lf 12416491657) (lf 12416491657)) (node (lf 13758980235) (lf 138553498501216) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 1071965573368102982) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743115) (lf 107212853870620) (lf 7305739405685070168100) (lf 95117487743115)) (node (lf 1369155863667154988) (lf 95667980976156) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 119311307530389) (lf 1098963530625744908) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107241) (lf 666607517010395144) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 1008895937332641822) (lf 140750776483888) (lf 99516339626117)) (node (lf 466999) (lf 9298077834343338311710) (lf 466999) (lf 466999)) (node (lf 1827037) (lf 891797948437413910) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 9076861008551869251592) (lf 2072827) (lf 2072827))) (node (node (lf 121508719730829) (lf 954868679756505152) (lf 1108016358136594512) (lf 121508719730829)) (node (lf 12819226783) (lf 9298077846437966217268) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 138001997414448) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 7305649324896429572116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 9076680872263355498518) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 95667175931950) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 74770012135432) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 138004547862608) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 13087408206) (lf 9076689887159191650340) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 8855355975473992138780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 882790748645785614) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 9076473698983914684424) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 918828892922937388) (lf 1108015258624950320) (lf 47832447049751)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 90170355744804) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513899808129212) (lf 972854491232206860) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509813789) (lf 1008918479804039244) (lf 1153052362329145452) (lf 6509813789)) (node (lf 581699) (lf 8265105215404137693238) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 138005219033136) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 1062930883168043028) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134610055) (lf 3457387) (lf 9076843001849941131286) (lf 10134610055)) (node (lf 1062944631225090188) (lf 1008918476381487180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 1044920334828765192) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 1130533264412213352) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 1153049058962374692) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 131951865233436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1130485979774369812) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513849524) (lf 1044909887320358920) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3825393685) (lf 878307492130979886) (lf 9003074058645175894072) (lf 3825393685)) (node (lf 1548349) (lf 1080958476085739564) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 140748495478820) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 7231862345302922264590) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 1008922877850550356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14295801989) (lf 8855446067257749012544) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 1098979474550980664) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 1062930883168305172) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 738672805482364950) (lf 1335431)) (node (lf 12282290311) (lf 711654512695427100) (lf 12282290311) (lf 12282290311)) (node (lf 14564237449) (lf 117661971955796) (lf 14564237449) (lf 14564237449)) (node (lf 16577781927) (lf 1130537660042870852) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3506553) (lf 828752495148138532) (lf 11476770955)) (node (lf 855780147877691534) (lf 7084261378811794538524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 828747552983023628) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 140753461534830) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 774706001822973982) (lf 1153055656166457382) (lf 14161207443)) (node (lf 135802102669463) (lf 7084369466302363254814) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687700) (lf 1130537656821645332) (lf 123159866687700) (lf 123159866687700)) (node (lf 7852597305) (lf 1062924286098538504) (lf 7852597305) (lf 7852597305))) (node (node (lf 237595) (lf 12080930868) (lf 1044953867785797712) (lf 237595)) (node (lf 1564735) (lf 116559910174766) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1098969578946330662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424537) (lf 1153052356020912142) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 1062931982679670806) (lf 4630683653)) (node (lf 101166211170440) (lf 10604380190) (lf 101166211170440) (lf 101166211170440)) (node (lf 59928551710789) (lf 10402881616) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 1107994370387132486) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 94568939913260) (lf 7305793448880598712356) (lf 86321394720901)) (node (lf 12148170899) (lf 9297969746852769595420) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 140747891376140) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990184) (lf 8781316786604770230280) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810733704834072708) (lf 1134996726899245086) (lf 130849266335792) (lf 810733704834072708)) (node (lf 532537) (lf 9298113863140357341214) (lf 532537) (lf 532537)) (node (lf 1810587) (lf 1130522263792844822) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 8707529812508821061644) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 990895282651873420) (lf 1080969474624847936) (lf 9076870059731589120088) (lf 990895282651873420)) (node (lf 4362543153) (lf 116560312827956) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 138003205521456) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 8707601874500905631764) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 1153030366324899862) (lf 2617319431)) (node (lf 26941055082509) (lf 918833289694380084) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 828747552714588168) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057873101) (lf 138005084799056) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 131954482741360) (lf 1071946878650286116) (lf 1171471)) (node (lf 134702591025331) (lf 10469621788) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 85221681266702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 7969732104954111623176) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488007) (lf 954857689941966892) (lf 140753461166128) (lf 100615985488007)) (node (lf 2056381) (lf 98967589650476) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 891802896575283236) (lf 8389369941) (lf 8389369941)) (node (lf 141304224555201) (lf 140746884251660) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532509) (lf 1135019264605519939) (lf 1153055660998295662) (lf 532509)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 891813891691561016) (lf 7315693605) (lf 7315693605)) (node (lf 3309873) (lf 828743700665794580) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355901063) (lf 3162479) (lf 9076861016248450646038) (lf 13355901063)) (node (lf 1433647) (lf 117657408553038) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1071941932593037320) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298226494919463764140) (lf 1130537662458789992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783705509597364358) (lf 878307490923020316) (lf 828753594659766310) (lf 783705509597364358)) (node (lf 1499191) (lf 7084324430306089467934) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 85222083657748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 140746615554056) (lf 7986798679) (lf 7986798679))) (node (node (lf 729111) (lf 107214061289518) (lf 1153056756886061112) (lf 729111)) (node (lf 4094074925) (lf 123156845821996) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 828753601303609382) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 8560027918612425900046) (lf 3547567) (lf 3547567))) (node (node (lf 11611185285) (lf 14227767363) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 140754334187576) (lf 7986815079) (lf 7986815079)) (node (lf 3522875) (lf 8560262109091584475156) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 9003056024455457079316) (lf 548869)) (node (lf 125905692565637) (lf 1135030262339436640) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504384708614) (lf 116561923440716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 972885277557686299) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907719) (lf 3457393) (lf 1153056754604359702) (lf 9731907719)) (node (lf 25841409253391) (lf 14228258900) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271053890756684) (lf 1130538755527983112) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 110620845065368920025317422) (lf 1130534364192292972) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 79724123619464) (lf 963877533110681628) (lf 9076626837863919976486) (lf 79724123619464)) (node (lf 34638307581975) (lf 94568603549726) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288983) (lf 891797948303196180) (lf 6510288983) (lf 6510288983)) (node (lf 135805928259766) (lf 9002839845076273135624) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 466965) (lf 11678277678) (lf 140750642348100) (lf 466965)) (node (lf 8389107741) (lf 7896026214343152943150) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 1130512369261789222) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 1153012773601722382) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3457359) (lf 9076536757075279380502) (lf 1335443)) (node (lf 8486322024707295297670) (lf 954848892573876252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556637982856) (lf 131955623329876) (lf 127556637982856) (lf 127556637982856)) (node (lf 1621357445551800420) (lf 108862053679174) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1155085) (lf 3416479) (lf 1044925280483147812) (lf 1155085)) (node (lf 35737416622125) (lf 8855148809891132719132) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 972862741059141644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 5534689829625983565832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3557007381) (lf 918821190502998046) (lf 1071957873766367280) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 7822284265248361283614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 1130494776001740822) (lf 778323) (lf 778323)) (node (lf 1693418338862694456) (lf 8707836055084459556872) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269907) (lf 12215148598) (lf 1071984262045827152) (lf 1269907)) (node (lf 4228309023) (lf 138550143057966) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 140754334040102) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 7969669061156398088212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 7305739397988488773654) (lf 13221568645)) (node (lf 1400875) (lf 94567664304172) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 698139315229851656) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 118757658394704) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 98966986424372) (lf 9002893903664964468772) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 864776895597117468) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 738675560569667598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 675614714117668872) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519248516) (lf 783720904101576748) (lf 1108004263508508720) (lf 954862087519248516)) (node (lf 105565532897460) (lf 9298239963929923944478) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 738667307924226060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 105014031999119) (lf 12885450816) (lf 8781713156148537688168) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 131953475846196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 130852286480432) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 9002758786880050085908) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 1107967979624726550) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 100065222443062) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806791) (lf 1130512367248523272) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091621) (lf 1062968269717995608) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961593105863866925062) (lf 1597584) (lf 8781623046772594769956) (lf 9961593105863866925062)) (node (lf 134702859493557) (lf 116558702215196) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881991) (lf 1062934733740933134) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576213) (lf 747672310303211528) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963857191810515078) (lf 1080971124496269356) (lf 1062950674377605176) (lf 963857191810515078)) (node (lf 1466539) (lf 7527136367765052981292) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1044925283906158628) (lf 15101305045) (lf 15101305045)) (node (lf 1157563658807279808) (lf 6051198666989325418510) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 417827) (lf 116553870327875) (lf 417827) (lf 417827)) (node (lf 11953868503918561476612) (lf 8265096213702441074752) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443580645) (lf 1130522266074546232) (lf 16443580645) (lf 16443580645)) (node (lf 3506485) (lf 9002893894868871446548) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1153051256911921172) (lf 1106053)) (node (lf 10847144912193109418018) (lf 15033983072) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14564253893) (lf 138552156323916) (lf 14564253893) (lf 14564253893)) (node (lf 16577798375) (lf 1044942876092203076) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907717) (lf 3195253) (lf 7305658340891777351716) (lf 9731907717)) (node (lf 96218744414351) (lf 1135030261064368224) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 698139315498287116) (lf 14295916691) (lf 14295916691)) (node (lf 131957436268774) (lf 1108015261108060268) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9731948680) (lf 1080971123422527516) (lf 140748629082150) (lf 9731948680)) (node (lf 93696104730989123407757334) (lf 8855220868584682405918) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 1130522263658627092) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 8781532959386884407304) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5973155861) (lf 864790088998453300) (lf 1153051260133146692) (lf 5973155861)) (node (lf 16980123837) (lf 105564793733166) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1130522264866586662) (lf 1843297) (lf 1843297)) (node (lf 3440907) (lf 9076626824669780443150) (lf 3440907) (lf 3440907)))) (node (node (node (lf 872488965) (lf 3211601) (lf 7969741119849947774998) (lf 872488965)) (node (lf 12416508041) (lf 783713206245113886) (lf 12416508041) (lf 12416508041)) (node (lf 5302231115) (lf 138552827412566) (lf 5302231115) (lf 5302231115)) (node (lf 1974505) (lf 1130531063107223622) (lf 1974505) (lf 1974505))) (node (node (lf 9887652997285959254020) (lf 3539325) (lf 1107975676205858852) (lf 9887652997285959254020)) (node (lf 1369129474381430828) (lf 8855211860285916020764) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726246480931749908) (lf 1130533258238197772) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129454063665) (lf 6789068426640514777096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 954849988058832926) (lf 108857020432432) (lf 99516339626131)) (node (lf 3825655861) (lf 9298023791147809767454) (lf 3825655861) (lf 3825655861)) (node (lf 679963) (lf 1130504671606538262) (lf 679963) (lf 679963)) (node (lf 1024123) (lf 8781695088973470040072) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663780156267462668) (lf 918839882200670272) (lf 1108015258624950352) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 9298023803242437673012) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 107762541953072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 9076473705580984451092) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 9076626829067826954262) (lf 11074183301)) (node (lf 11611234443) (lf 1135001673762045996) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 738675560167014408) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 138004279394384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 112161125957708) (lf 7969885242734605287460) (lf 112711552966797)) (node (lf 64325255864357) (lf 8855301932278463594524) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 85221681004558) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 8707538817509052563464) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 864785697394393132) (lf 140753058463792) (lf 5838921751)) (node (lf 516139) (lf 7527055302971760164908) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1130538756467507222) (lf 1663131) (lf 1663131)) (node (lf 139104127525053) (lf 76971183046668) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552459918) (lf 954875276826345539) (lf 1153052362060709992) (lf 999903581552459918)) (node (lf 140750441906360) (lf 112162400469046) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 134150821412912) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 81369229557780) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 1153040261929697302) (lf 10134560903)) (node (lf 130304812884109) (lf 963875883037933632) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 137997836746760) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 1130537661385048152) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365063) (lf 878296495806578716) (lf 8781695104366632828964) (lf 87420906365063)) (node (lf 134702322458773) (lf 8855446047466539712540) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 1107970730014720014) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664330421) (lf 891787497708060680) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551422750854) (lf 13087637548) (lf 1153040264211398712) (lf 7896026205551422750854)) (node (lf 2056363) (lf 7822338316140471222316) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1098968479434702884) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 6125057700878335901710) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 138551552344142) (lf 1466531) (lf 1466531)) (node (lf 15369609413) (lf 8265105220901695832128) (lf 15369609413) (lf 15369609413)) (node (lf 15906676933) (lf 1130533261190987832) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 9076689878363098628116) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1153055654958497812) (lf 1597573)) (node (lf 12282355879) (lf 16912769148) (lf 12282355879) (lf 12282355879)) (node (lf 14564253833) (lf 16107044942) (lf 14564253833) (lf 14564253833)) (node (lf 16040911047) (lf 1071964473856475204) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3424633) (lf 8781397866791225835556) (lf 2885804043)) (node (lf 131404458746023) (lf 16912613500) (lf 131404458746023) (lf 131404458746023)) (node (lf 8929188018558074372242) (lf 747682759690207244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131957436235950) (lf 1130537662861443182) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013707411) (lf 10469531676) (lf 9076861025044543668262) (lf 12013707411)) (node (lf 105015777091735) (lf 8264952079822667284510) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384981) (lf 1130533258775068692) (lf 14564384981) (lf 14564384981)) (node (lf 7986815033) (lf 9076689871766028861448) (lf 7986815033) (lf 7986815033))) (node (node (lf 5973155849) (lf 1008905283517022260) (lf 1153051260267364422) (lf 5973155849)) (node (lf 12684992669) (lf 963865983540903982) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474265) (lf 1130533259983028262) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162383) (lf 8781623034677966864398) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 82468741185558) (lf 2483134469)) (node (lf 15637880997) (lf 86871082909726) (lf 15637880997) (lf 15637880997)) (node (lf 1053954476615417994) (lf 138554572243056) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742763) (lf 1130534361642156102) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 89620802043934) (lf 828752496758816804) (lf 112709673787531)) (node (lf 3691421747) (lf 7084360458003596869660) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 1130537656284774412) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363565) (lf 7969660047360073564168) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108525670533) (lf 1008893184392585246) (lf 118753162035248) (lf 117108525670533)) (node (lf 4362543157) (lf 112160789856286) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130512368188047382) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 1153051256106614792) (lf 2056435) (lf 2056435))) (node (node (lf 846763051944411276) (lf 954870336271843392) (lf 140753461166160) (lf 846763051944411276)) (node (lf 864796144030826654) (lf 112162266251316) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 10402529328) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 738671708118220820) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1153029266813255702) (lf 1105927)) (node (lf 8633859947400709554314) (lf 963865987433283630) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 85221278351368) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 130852286480464) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7527046286980976582794) (lf 116557896908867) (lf 972867685371740196) (lf 7527046286980976582794)) (node (lf 93091568025198314593222676) (lf 9298077833243826683932) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 1130511268139532302) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 1153003977105915912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 918841537910636588) (lf 140753326932016) (lf 100615985488019)) (node (lf 1548467) (lf 7822230229749414133804) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 137999715532836) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 1044912086343876620) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 532511) (lf 1080976071694614604) (lf 9076897092324469669996) (lf 532511)) (node (lf 614467) (lf 8855401025763917086774) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 17181138992) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 1071938082557001748) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 1153049058022850582) (lf 11208351879)) (node (lf 1062952877763674252) (lf 1080976070419546188) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644899552838074382) (lf 1130531058946473992) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 1071984265065775208) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 878300893853155356) (lf 9003074047650059616292) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 138548935098396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 738675560972320788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1103514964915290292) (lf 1062924286098276360) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5972877333) (lf 918829992434565166) (lf 9076861034940148318264) (lf 5972877333)) (node (lf 4362575925) (lf 11543363628) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 140754334023716) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 7305649321597894688782) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 1135023665269669972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543813) (lf 123158187999296) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 1130537659237564472) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 1071938082557263892) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 7231862349700968775702) (lf 1597575)) (node (lf 15503646887) (lf 774704907478728732) (lf 15503646887) (lf 15503646887)) (node (lf 15637979273) (lf 8855446078252865290324) (lf 15637979273) (lf 15637979273)) (node (lf 15503777959) (lf 1107993270875504708) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3187075) (lf 882795691481890852) (lf 13624254603)) (node (lf 1071961176664260774) (lf 7526983236581629083676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 882790748511567884) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 140754334629998) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161436819) (lf 878296495940796446) (lf 1153056755678101542) (lf 14161436819)) (node (lf 135801968320663) (lf 8855256897381701435422) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1130538756333289492) (lf 778333) (lf 778333)) (node (lf 7852466233) (lf 1071931485487497224) (lf 7852466233) (lf 7852466233))) (node (node (lf 253979) (lf 12080144436) (lf 1062968266563715152) (lf 253979)) (node (lf 4362592311) (lf 9298122879135705120814) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 1130537658029604902) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522841) (lf 1153056754067488782) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 1071939182068629526) (lf 4630814725)) (node (lf 127555698213028) (lf 783720902826508332) (lf 127555698213028) (lf 127555698213028)) (node (lf 42336231399437) (lf 129752774959212) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 94567664214060) (lf 882795692287361060) (lf 95117487743109)) (node (lf 16308936883) (lf 98966515908636) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771093) (lf 698139315632504846) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753663541484) (lf 9002677715489687502856) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 954848892909928580) (lf 1134993975838007326) (lf 135247849717808) (lf 954848892909928580)) (node (lf 106115288719541) (lf 116558836432926) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1044920335768289302) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347516) (lf 9002677717688710758412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8117414155484147122316) (lf 1080971125838446656) (lf 1153052360986968152) (lf 8117414155484147122316)) (node (lf 11806208975238779568176) (lf 117659824472116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 127553751547952) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 9002749779680795328532) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 972859988790345750) (lf 4764803079)) (node (lf 59926672416805) (lf 954862086713409588) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 1130504670667014152) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873069) (lf 135250333057104) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863536651) (lf 138549405024380) (lf 1098968476817162276) (lf 43433863536651)) (node (lf 134702322573477) (lf 7896161312436369653788) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511405016791359471638) (lf 137998239399950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 8707601867903835865096) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532423) (lf 954870334929666092) (lf 140753863868464) (lf 118208171532423)) (node (lf 1564851) (lf 7084369473998944649260) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1130512369127571492) (lf 6241820701) (lf 6241820701)) (node (lf 141303419248833) (lf 9076770938758344933388) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 794653) (lf 1135019269370642508) (lf 1153056760509939822) (lf 794653)) (node (lf 1663171) (lf 138550679928886) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1130512370469748792) (lf 7852564549) (lf 7852564549)) (node (lf 3326257) (lf 7969822183543728963604) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13356032135) (lf 3244399) (lf 1153051257046138902) (lf 13356032135)) (node (lf 26941189349415) (lf 131951059927118) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 1130534357481406472) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 1108013062084804712) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206245908618) (lf 918841536836894748) (lf 972868784883105830) (lf 783713206245908618)) (node (lf 31339772698647) (lf 7527046288075924013086) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 137998641790996) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 828737103596027912) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825393673) (lf 1008901984982138926) (lf 972885277557784644) (lf 3825393673)) (node (lf 4094074909) (lf 131952938975276) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 1130504672680280102) (lf 6510338127) (lf 6510338127)) (node (lf 3383707) (lf 8781388847497343172622) (lf 3383707) (lf 3383707))) (node (node (lf 12148056197) (lf 14228676692) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 1080976068271784012) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 891820488761327684) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 8781623037976501747732) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435a9a8c28304214d3e33b934d8b861bc29a5c3d30bbe12741f5534988363b6c9a3c19721ad4d1636585f30b994d0e24f83eaa6830c2499c533f8e421c6c85b82ed21bd4cf630384d9080d4cee42a8786a6170104082930aa50f078c943533983ca0bea99bc1e50502084407193358f7e1e664488798a667004c0078164a663003c0b342fb8c02019c10942f785f60d5c17b532f8ace05b62c4859a82d305b400d8168a65b045409e532b8ace1be628d859a8deb1be42da86f48cff008405d88628cf719fc2d9867aa65315ac3ac859e8f9722243e54beb8dbe1b845f553278372045443153258ec61682991c24905194c862fb8208914b0c7c18e823e8f9f0a3445288a70f9d4c7e31d8690a63b15ac3b1531b87660ed4113531987620c8298bc5cb00554c5608a8166a62717bc22c867ea6231ffc43941f783c600dc13181f6a61f04540a1530d813603f2985c09b01a94c2608a809b00554c1e39a8764a60b484c37b470d8d961bda384c7090b7a1c32981d13b227a1a7489c51fd834a47f42a852f782624bda980c1eb25ff187411352fd875a491297dc36104e5168e1ed85670ad20fea2d0c5a30a6a16823fec353100e1ff297cc3db0be60fec2b984c103754bde2b981baa5eb1c1c382831f09f106f60d181bca5e70eb434852f18b16166a977c09b01a54bb60d481a301a5223e450888ea5d7026c07d52e985b604f2973c1ed049e00aa95cc05f25714b968f4813ca5c70c0410952e1875a0f1296fc27d0d254b7600e85cca5b7182c96cc3d508094b5e30b868ea5ab0f540358406a5a70aec1b952d180d64ad2967c35b06da09c2966c1eb0c321732965c6950f014b2608e84e5092d4b1e3c08084a58b0a0452a4a61a58a298436e8a5ea58b1b7c3708a84a58702143d9c7b3258322843c147db91221f6a95fc62704224af634a886a8faf227c3eb52b5a5524ad404252bba53a20b295cc3d5080a4ade0428813256b227c3c052b38036008407d52b18e223982957c24d05394ab625392ab915220e644c8838a3db1cbc8f646d18b9a1cdc3688550a5530f540f287bb1026084c37f8406a54f0e841df489791521c9c3bbc777112d4a961bd873ea547156439e52a187a60fa294fc7b1253b227c409529b8a7a153c22e529983c607da39fc72f0e7d4a5e0c2817903223e8a94ac29d0d251cf6397873ca52708643495291a51a312c947c171188d4a360c2817919e54a2694486b70bda1d1c3b0921325191b3639b86cca51b146c37852898d6e17b43a386770cea1d8c3b0838b0ad24a242cd826b0a861514080921323e6483437982dd06e54a2e1e985d507d14a263b1838b0202484c8f9920d049a1bcc17582708d9b1b342a85287859a175c01d81f881b7045409f40d781ae004406d52858ade0fb422e46eb8dd61b9c2e65283870a19543a141cd834a07323d6c5610c9e47b23aad22d0f590f3e2ba8754828f1cd43a987550d9617b42e641418282004c0a343cd879e0d541e652818042006c2c680fa8ee700343b98770a4ff190421b440d80fa10323cec8990f3910361ee84f50c36103293ec5d703ed49ee25f851ca4f30c7c92e52778c3649d6365831d0e15441e1618372a20b441438a9106a4e71c8438b9112a4e30aec191526f80a2050a936c02102cd49ae1ca8399041148be0d1922ea4d304540b5526787b607a4029802aa4cb17bc22a83faa4c70934138487d913e21f2930cceb19d21542407c855101d497e45087b2a4bb1b2c385525b85920d1a92cc11706e5495e08a87b9809e0bbc0a147758eea1ee2052c1a9014948be2a8835d037d1ea691787a8a4ab185c30f829ea4a707f401552518c761a3a927c1eb044d493608d8164a49704540b247a58ada1e92924c137026200aa923c5c30de5491612682a2a487186c920c3dd081948fe1ee861f081948a60d19228a47b07ac30f8226a4770e341e5479591221e5291cc38f0795489e0d19226904722c44114879912221e291bc6cb0de148d62b5839524671cd43aa52319142202a005c00b0002176c32c83e910f22244406483f90ae209e458883e8ef31de441347c7914e1f1a917c8b11145211e4308846a45b1ddc421522b908e21843f7521d83464872914c577244f0e340de5225901e21543db52238716481a8f1c57723c51e8e3f288990f4548762bc921ca443202c450886ca43f06940d480fa8e471cb41808722a43b0e6c0de521b8dbe0e043a052198c7619da90bc7e5113222a290ac24d053d484e2de85c30d1d48462d885b30d1d483e3bd88aca3ef185438348878ef2221a1c1c38323ed48361c583c4a4070dfc901520b819606f2904c1ed03de0dca903c24d04ed481639a83990ce61d5a34bc72f0d2d1dfe3bf87e90615480e39785650dbe1d023eac39f0fa948068fa83bea3ff07ec1c88270a3fb04740e647e3914e1f8a8fdc3df07c215428fcc503091212aa8fbc5650ca21d0a8fad1eb1001218e0de81b90726050a3eac2b706151a5e2b287408d2b227c3dd41018d2a16ec34b40ff81fe0064080477d8efa1f523b7c76f10c616ba3e8c8890fa147ce1d68762a3e3045401541cf834a073a8f7c48b098d47b63598743110647ae45388a48f5f21843d745238a4611d28f4c34523cf0e241e251e5872209ca8f1c1a3019e1e961cb81bc8ef71dec3d241bb834606ea8f0c43308b5) (ReplayFast.packedGroup 6 0xc749bf53cf913e1eec99c53cd8d964e3e2f9938ea7970bf438453c983223b6a9e3c0050bfe0f5420384cf278d4e66002869b0d561a949cc90daa78f001438e871721be43849e2c6cb2787187438253c182f23b6a9dfc035277b21c43c3c8550f0e02129ddc005081e42fc2ea85fd0c4e1c4434d86ab0d4a438c86f90db21ba4ee62f693b78c761d1c33a53118f124c4431353b5a6221e229d6c6ab0c4d4e863c382b110aa1f7225ac4b50aa14e4e2b784c690ef228443b4797913e1e5a43fc89110fd4df613085db088e4e4a9a4c7d705614366081827d05611fce01081028ee307949d0422791621fcc1a94005a1b2089c00280731db601f481184150ee1001611390d9000a01bc9d69022a68f107485f4005a1b2089c9a38edb276a4244866860b269200148514f7987220be2002c0751ef2015c9bd87bb113e1e04042937d000a435a9bdc1e526f54d269a48edaa76b3b6c03d9348a72b0c6c3845347a19a4e5403890910c1642dc037902307aa015c9a35395a72a3b6a9d9c5e50c761ad433c53b18c0611bc96c53af85fe18d2266c6cb0e0d1326264853709994db6035936ca7530e2c1384227844e3b6c86c823b27514eb6210817d21ad4eae0b88fb6a75342dc210819521ad4e9e96c93a581ce1e6440b53a38ae606e29a3c2ff0842435c2699347080d4e8610882b30faf1f5c3dd539f8b6a1c129cec3ab06420d5c1e2539b85fe084a9cbc2ed05cb12fc37b42db85ca0b6c1b9536da6da16a4971c1e525c54e4e3198658a70b16fc2e0802aa6c70c4c1b9535584fa03f29a9c3d506124cf49a3c6350b534d8c40c445788ae11442a84227a1b216a411352b580be4db23c6c6cf06e516a62d29355256a16a49a3909100ba1e329a3d385268e4ad62d290cd00be4ad4866935300be4d549be8085272e42449c990a2a733494486e539784624e560c890b6a72716a42d2878710aa1f04108827d050643749c8c6b5263d4ad6309860f212243849a9937d25694d5686d85db26a9219645088650b5d4e3e26082ed0ded4d5e0c28fb6a69305e481147718302435a362c02101b1089e86c82270d8a1dc48709349216e08c484881e500ba18243c6c78d0f0e21543e0821126ae09f430890a305064c7c86e538783ca0174971c60925c54d2620a90d70ee21c648704771882a435c9c3909100ba1e343c188a110164e3c85b93490ee14e3e2f2871f21c6437c9c48499082242fc9c5c3d3006a0faa9abc6b527153d2635a860d0d251c0635a92508d8b436411390cd0e0242dc118909126ae182c0f2805f1e92084413e83d5010a4ae43c187890f0222843ff889f10ca206c95490e10c1e4ddc2e186c50b5e1a1486e93738d6a1a4a7a4c05f07aa1f0c3dd87ff113e206c3c08407010a142c9be90d68e03017c1ea819721ae4df404287830f121e1c3c088a10ffe215444f886510361f04380909103ca182c96d863504224aa417e90e10c1e4ddc36285af0d0a437435a93728e03017c0cb90d726fa02143c188a110164df41ea85e51e92106c85f83eb07d2126421c870121c21c4c86f90e30e8e4d369a686748e031c040bf818b20463edc9c6c4ef24d11c0618f8700a7131b2c3a386f09e931aec8714227a1b2436c113841521ae4e1c848805d268e42dc3c687831142202c9c48411217e0f4c01a83eb07d24d2c24f93490932111c86f8fb721c23d24176830900924c3c811538ba1ba0a0c851534987a64d223c6c78d01094e2602e81e50f061e1c450885510161f0410985ad0c12438420890bf269300d41f5934b093e4d2486f82ed1f6d4e1e9a39385846242da9c0c25506e54b06960880aa6f300d49a55349806a0fac9a5849921be179c3865347882a4d1a3c6c0350ee3104485f4227a1b6436486683d500be4d4c9be80850f121e1c3ff885510361f0411382fd0c6a42440c890b706360c64870933d20451c060bf90228c6f1b2c382463583ca182c109422780be4df404287890ffe206c1ea8083044e408c99e90e126f242443059382844f1e1c42a87dd0f0622844058781113e089c85b86350e0208c484846358f0e21543e087890ffe206c3c188a10ee221941ea8d610c1e4e0427790910e1605ac0f2860b25b61b1401081130b5e101c10890a3001a18cc31a86370b0609f41408f7908ea03f44128111114e029c3c68098844f0f549bf90e10c0e4aa484890a3077a184c0f590a3044e09f415982af0ca64d241f490bea6f3184c8719379270a180c86e86b924254e161ea9383a6d6101a9c0c31f26ff13bc384537d806a4df2380d0e10c1607941ea87830f121e1c45087ff10aa219440d87c1080e084c108870104fa16bc318863321ba183434c537d883642fa9bdc28104214de61ea870b23ee133c86e8603080d4dde1ea81e50c16084c20382fd099e1c2a9bac27d02054dce30581e507aa47dc38485c3099e1a44203827d26e320649b18210a6df012406d536d87aa181c2688406a6d7133c3845369a46220529b3c00f00364d9625f82ed02854d8e42a87c0a6c3150422d535f83ca084c9a0821105fa438413e861523ee170c348535d806a0fa29adc6150e1e170c34c535989ca1542003d29d10d5001603d909100fa433430580751ef2000c0008005000e0a0499b821103821f0c3ff881b080e133c2688169063a43829abc03526ab42fc20d93538326)) (q (ReplayFast.packedGroup 6 0x17449d6489f8c064dc244cc63b251122469399104911b01ec9c6488980b24f6243ac6a126f921a602e937a90cf0f6c9a2486180d64d4a42fc3d52679215603593ae90a7045c974485183c649f2426c72f25051f562bb920a8e8b1cbc3a241f583c607d20fcc1e303f106be0ce81ae87cb0f4c1f243e787a60f9a195c32b0fa907160cf81c4842b079410a420d83ca0832203c3d5080d08460f28210841f079410743838e5e0e0a403c72f24351d06397874088070f5420147438e5e1d0a3b6c8070ed91fc640387f08f4f201c3d3479f900e1e7a3fcc8610ff120ee430885e9053218441d482190c220a23ffc86110411f7e3ff87de8f131ffc3c4481990aa206231cc8890c71207e444881e8d93226436447e591321f923fbc8a70fed1e3e453878e903b229c40e47fb91621fea3c5c8b10f151fa645887e890632244418479391421e4a006c89f00191b2644686c88c7321d431c45af90d216ba425c8670b5d14ce42885328ff7212c29947f990a614ca3fbc84d0a650d4e3fd83528feb1fdc1a947918ff20d4a3c7c7f506a502663c780988f171e2c04c476d8f220262006c76d001948163a385ed269d438e305806b21c311a496c50df83464e8a86ec0652761436e2b692f0a1af1454997463580d618d2866c1eb263542fe0f4932083ef17740fb50b787c24b22851c06b25b542461ef927e879f1cd41e75023875a48327dbc1e924d5210e1ed92648f4b068c3d24121834e048236bc7370dad095e0f68256886f0f7c21b41b7834606da0dcc1a3037106fe0d181be841307a410443fb87b60fea3a9c7350ea51d4639a8750858f07bc163449787c2125a0e5c1a5039507260d281c88eaf1cd43ab4697870e1a5a3ddc07f2479084e2ba9204800f01940358f6e800b0014866800700d6424476d8213045e1eea409c29902011eee3dd90b6800b3b6c002841721ad1f0e34d868e893703ac01542fb8b4e1a1a002c213000a1c8438a871b216e438486f827b89ea49da109c005042642dc76d902304f601a48668417093509ee109881284eb09d41ac827a84273b6c11790232122019c00380050c02079476d8413217e175410990a310160bec86e87c30c2e1ffc4214213a046424403380070426435c17e830921c2186c9e04d618a660d4c9f788528427019c109481384264d721f5c26f06e50fa601e934284273b6c20b8007800e433476d8005042642dc1f490d70e2a1c6c87090df045e0c7436593f921210fa68518007042642dc4098fb7268e001486685ff07aa3b6c1f590e10e22438c86f841d217e00f46b0909110164aa486e889f101221ac1f493ad0c4e10e486d869b2771358e31d86749ac3084c9b243eb842642dc9bf80068427001c0a48005219a17fc76d8d631ac21c8438b833521ae4d1c20e90bf0f764244109863507d63eda3ddc0050e421eec86b4007a0464eac8519023219a0014003909126a6438495f85cf0ba617549a390df217e435c26086cb267e1bda95fd0cd000a4d4c87085ff07aa202c86e8615257e1ffc3e18635029e101c40c885510e24d7a003cedb000e08bc85b4007800a43342ff872121ae4f1c0039347000a1c7438b93ad21be438487190db097e4d5a9e3d0cd278e4d969b290b6a7df21843fd538d822a4ff29c4c2c902854d961178edaa6bf00142ff880b0c4e437434d861526be4afc439c7ff0f85204e76d8043000a01bc08a936521be1c44870831d2719084e9a380050bfe0f5438e871721be438487184bf0d964d5c86d821320464e6c3e187ff103621cc2038627099e1a749fb90dc84274d1c76d80050bfe01bc08a84ef04264fdc44f90dd10d64fba3ddc71721c218742779388842707941ea87bb1026084c20393ff85fa133c0b553fd863e05aa9fdc43508c14d1e76d80050baa4d1a9fcc00523ee4374851938383ca17fc1ea828304221f0c3ff881b27054fde30a8704a7330bf49b552bf800a17fc421c8732731202e0f282830d4a4afa24dc72121ad0fae01e83d50f7a1f0c45087ff1016206c1f54405807a0f54436886b1142227c405881307d70fa41f58407080a128c24d8583085e14cc42184dca7eb001c3135399a732189a33fc5770cfd4fce42c8837914e20da9f8c7470de54fbe34e8626a6870f4c2ea9342a7770f549dd53ed8c3a0c6c92e535da6ba435a9f5c07d247d4fa63668551023a125a9f3c07f247d4f9608c8550a7c70f4c1f553e183ca084a9cdc1e50c024e6a9efc39506e54f7618e8708a6e307949d8828b26e14f6e9e59338a7130c7c9c452ff80f607ac18f92fe9db73b6c8515389800a1c7438586cb21bd4d5e2f693889db73b6c0c99356a793014401553c1800a1c6c26690dea6bb4d7400253bb89a6101a9aec721216d4d460f29350a6af3b6c9ae9356909f14cc421c8431132213a9aed3c121ae3b6c9e490b726ba13b4811805b000a13ac87085fd0e22103c28b90df21c642fc17685d5277e1bd431387470d56436a9aed0d7279242dc9e08edb000a05e4811807d022a05ac17e8319063a424487081e50c02017410987bd0f8622843ff880b10e6001420793bb217e10e41e985d526b94f66300937aa7af027c2a853d580f249029e9c5d50bf61a9431353c1a782435a9e8c03101094f0676d93572782408c9e490b7000a188408a8427097a01440a182ed21be4dfc38890e0a6ff) (ReplayFast.packedGroup 6 0x1841199093212a107485c90b32176407c44690f30c0e1c4c96c90f1102e20c47dd8485217a43d444c90ec9f77163c28e84bf1f7542ce03284690bfe1abc96c8817253a21fc435934f0c4e42cc2d385d30e2e430486390c927fa431285cd0a7213e42742ff87170e3a4b64a08929d28254256032800508d20ff40f584232172439485287170e3a17fc35790eb21d24b6430e886727fa205c31890e710fe4302849c0610c6e019400284690a2642549a29092a1874aec96c50c1850a1a1a85ec46921de4cfc9a190dca16b13041fd488d911a3eee0c38fbaa1370a1452a5095846608bc0ca90ba8e3316ec33a463780c21c6484a8637045e42d438b871d21aa4f1486950978c863ed604e82568c6f018420b861f0c6e08bc85c46378e2e1c74875863721d11c660308fb5211e434411890b50e3e1c6486993c121a93ed60308621211e08bc7da5095a12a434421090cea12b105c20c90e4a1271c84117909ca11f0184038923ea11b0ebc1e5508ba75a4c9a812d32b0a7e1312810c4c30285407e0bd9024a0371c5c38e940f1f053ed69d190d09f0311049454f7fa1464aec2404f75893e0f9a53ec4d314f93dbe1ac81bc9ecf17bc1fd4cc980de4c52662c31302d52a26033939a95070bb426140e98c2e4902030c0050126018421084190c5e18ac11d80e91ede422c844908f21261c7c38c84692132426c9fe90970d4e29fa074c00501d23dcc7bd8f770e3e1c647c08f830d964ff43859283265d03a6002806301d2433c97490a481d3001407488a5216a1c7c38c90d32782407a074d0a1213a4db438f9277203d01860458093000a08fc0308f7d212a429c14088a521a2105c209940915062a2430490f30e123df403182fd271a03a2544d095114a4344a04938d26692a0e541860927ba43ca541d0e5266a07040b39315023a1444289850b15062a242b384c4914b018c9744061847e001445280611ede3dc403386010d5e33147bb88611f0633247bd841d1eea4d3c435869527b5332627f871b08463e049e681771ecd331620b84131ef63dd438a871b0baa3e0c7c0880b27fa3dfa030c005047e22940308cc51992422484786af08d217fc96c8817253a20c4435908d09093326002860119923ed49ae86af0f821a5440c886b21c64d3c867841d21793ed6850846910c24cf49e5901e9993001427f87150e36108c80f927726ba1f0440c90e321a64f340bb8fb4998b105c2098cc521261c5438d909b2132186c31b4cc58c02430430087150e365044662935d0d2a21ac9a786272192431c86585cf0ba2186c92e86cb21860d049f84cc58c02427c85790ad269e186c92e886b05fa4f3a452c23f0116001480d88a5199233147b48f6f1ee23ddc30086af000e40847bd841d1eea17549a7886b0d2a4a7431a840705fa1bfc93484051ecd408638a871b1f063e0418e93fd247a3dfa452c005047e406c81088a52112423c357846900ca17fc96c9273253a21ac846d34f211a10742899320914b001430088a526ca11a493e90a1219e4d7420e8695217a504e435934ea6cb001445280630c02022c9b282fd24d205a40e09335214242947d990e3113e107440a929d2156427c918886b0baa00f49a793e30d521294a06d0b12152226485653658c024f8499e869524fa433c435841d269e42f2452c6010e2a1c6c45281690382407c93b933508d2503293bc063214242b444f93fd2155407e03190d525d242ba452c2fd114a4354234933ca037022c20b84132036407c7b48f7b0e2a1c6c7c192771f01406e80d90930e2a1c6c84d92772131407e300901f2183429486092bda6ba1abc95e501f8c02018c38a871b203e1754a08862710da21ac918869507d24d749f08fb326ca4072a08c6a30d5e42ac85793fd2159407e80f90c924ee431aa07d3fd1f01503638490d4a81718ec433540988d6490430b90eea80f0bf40b55405a69e1c847ba841d1ef5500e95d8482a80304cc090532780724c9a9fec6cb27ed4fe62ef93e28b534f842d48406a637053c2035021a04211a498d532f85fa4cf2074d32f01d14fbe2a0859ea7d30e340dd53d9875e072298dd01b00c6408498d901ca78f0af40904b85972e05545c253c18c1e18da9dcc2c102414ec62d292a0a75f00e42ff932726d34da420353ad906220329d5c58b03954e8e39090b49abf35746af8550a71b070c812538388864a829bed2a10b4a4b629bbd221269d4af695e934ea6e34d3c2ea803d10da48c49f1536585fa49a2939d2731efa3ddc7b786af2686428a939d273090a20b434a929d26ca43448519094a6cb4d74847800726bf17fc96c535d80c64f629a9c601042149ce93e86af212a182c99a927326794d3e2ea8626a68f06ec06c53458bfe1abc96c9343a576121299ac0630502084499a80e8a67f1abc35390eea67b428c99bc5a90c694cbe99a820ca64f110c9455321800e3dec85290932637182c140927fa4fe428a876c6af0d5a43b297ac0b300554ba6871860b050249fa96dd21327ed4b463af83cca593162c0e752bf8c1a4942954c56d072606f2944c56d03714a0e23484671efd49fe40d8873042149f685086af21a149ce0e0926b85fa05a2932c06b26ed48f60359382a43747ec9f4520b8c3a4bd2882c60725a122c60319336914f068c99347ad8e5e1eb2431c1a310c5202e300880a9143))) (q (q (ReplayFast.packedGroup 6 0x3e6c04d80790056045483e805b010a4cec43893cb235e1a8c9a78627231a174c9aa91d6a797205479a804b080a46541ee81e927823e6c03c809b0056045483e805b26a202143c086950d12472c07e827d26a605fc88b93c5845245da9e0c04b26a2455440a8f3500b2474c34491cb0bf61a9414280850f0a4cec3ed887105624d3c3138259231a174c85f82ef23ad4d4634491cb23a646bc3519351278210148ca88151e6a00d48c6803321f246bc018900d23a611ac7cd809b00f2499c08a907d102a3cd401a918d03024e2620791baa6a3474c2029195102a3cd401a918d006643e48d78031201a4e242358f9b013601e4933817926a14e2634491cb005a205479a803321f200d48c68031201a4d548eb85d3080a46548e985fb0d46189c4378831090a103c2c891baa6ab17dc26082ef07f6031c1044405902a3cd402f91d30d12472c2fd8e8d1d224d540268049231a40342ea93890c4e4dc424f817308094e2634491cb2712474a9e0c6bd14fd4d569aa91aea74b189c9c4c6a522a942ee26090baa6ab205479a805f23a61a248e585fb0d46119c910935525b2173c2ea85d30062205c8c691d7201a20c4260848308720fea9aac8151e6a474c34491cb0bf64d52910c5fb0d46119c9104689a3a61a248ca91552712445c80d91aea713474c34491950c06205479a822d21f200cc95c8467235d4d169f192a10ab6122493bc44b103e14ca344c8151e6a1a2402e9315222d1a26344932f20191a2640a8f350d1200d4208918c8d1345548e98689235e01e41ee88151e6a02143c187810f0a48c434a87db10624c8488b81eb268a3d8c04d804924ee00ac9a8c11520f94d16208918d26fa08b487c52778292474c8aa9321222e07ac34480790c220f7404d804924ee493c01582c104620c948668102a64318149a85277809245548e98689235e1a9c7498e8f04fa0ac41598259077249dc1de917726420a549a253218362012404d807907ba48240158117025e0dcc1478327068d49de04d91af01b210e4243859126411a268aa91d3102a3cd47cd868922ee49dc34a93890462445a93bc68922ee49dc40a8f3500b24b1a93bc8151e6a00cc11b90f88d13205479a8689006a463420d9276a7131814434468b859e4e22344c8151e6a01648aa93a30f02474c14293a510fa46bc35386890b561a2a9d2d1d308d646ba9d1c815010a3cd29cdc439271b178c95053898bc207e29bec5e327054dde3019365805e4d5623392b8a68b445c3028210a67b064c8dd53358c0a017414592cb810a4b2c108532f902a3cd40c69321882a46ea98ac8151e6a08c420a917724ef065c8dd4f838d5e189a40ac81508423e0a910d3f525b1434695092210c4d3e0e8e591af102a10748c69155262a1abc9a78f7310d63d8c20b919521a2445c85e8f9b00da041404d8f82a1a345543578f731ec64d3c435929d24ee4b6403290d0a62b205498a91cb0bfe105c8ca531588422052974c03704ba4a6295ec03d059a07e293cc06705fe4f8293bd1550d5e17fc23490d19f36434411590f8a47b031c22f50bba17646ea40ac093102943be92f886d0c4d43b62349344a1ab14fc2cd50c9807e178c93982cd218b20443ba81f8902b46ec8aa927721f243548dd90ef2192465493b90c5239643e440a85e324f1205686291cb21f248f420f8815231a045401f900d24e620443ba81f9059a43b291ed0c5239643e4164923ca50701ac3059350a4e7127c9f1523d80de4554119841f222e46bc8c6806b0c16229401f8f9b03f248f43d8481580de49cc3de88150466445c035860b0c6a4ffc203527d859a45da939d23124e649e620f918ca4e700fc9f18499093e050c80650c5a1f249cc86250d5805a011c021804121aa4632939c5d70bfe01bc8aa822f222e01ac8d786af114a49cc3135277a37608e48e58721046a45da939cf9b10d648f694e908f099e101a864d1bb22aa43240168047008a010c020918d21f243568068f63093e097487a50c9a1de46ec8648f9b07ba01bc8aa90d5222e104c20c918d239646bc2ea86010d5e189c7b9886d1ec648c404d90d107d243e480681e923e14356117917708324352864d1bb01ba10648e590c9222e08bc86250f58bc64a6491293e2a1e71abc8d750efa0fa05f48dd50ed847645da874c38b078a0d8413b50c988264322873c1f921f1435639091caa1a712fc0a150d1807e175c313886d2462497c95092990872096498550cb8e4246ea864d1af231a3e6c85e9154a18b1c848bb50c1807e4f8c0fc8499271142f630092bca1771c6c8eb50b9881e46348d786a3269d11963f5830a88bf117c29c8464a11f1a547c186350042501a80dc60b00d60a0c233927e9eeb00f47ba4f838c1601ac34a8f7da6aa08427bbc2990c32493a24dc11509364c527b9d377264d12e624a86d3024112d625c84b49ed301a49dd46378c3a49e2030c00500c218dc8478f771f063da40348233045e3df47b98f710bfe1abca02886b253a4b6480d92829f0718dc8478f7700c20014119822f1efa3dcc7b885ff0d5e0ef4a02886f0fb60acc13e92ff0e2e3e0a859c26b0c7e3ed284ac3ab078d424e01c8443090620bc4169231253a4df280fc06521ba0a149d24fbb8d5e1a8c855429185220dca44cc2550b9918de030822f0c6d2236a0192d88c6f001431b806508d2) (ReplayFast.packedGroup 6 0x45dc11482eb222e42fc30093e104b20bf415a83b9068d0b9618a90f9009e039485d919500f2101430b924123963a4c74790f322ee1c8438e91bb23b6475c20784e70a2e17d417787b905ca42e401085c3086e507c22f50f3862a43e402791cb102a3cd411482e9222e455430090f310d621bc43886950fb64cec9a993e104fa0bf41a383b928424e8c01a9422a1e7472c18a90f90452445c30091552176465487991cb062a43e440a8f35269e189c8c685d3081e475c8dd84c10f7204540c0907ca847463485f8259056950867cd8404a833045c16350bb902a3cd4a0c802d006a00c4017918d201a3d8c18a90f90bee472ca1190bb05d2508285dc4bd2175508e18a90f90bee472c8bb871d23ae0bbc2609421a822507e10480cf028150668e585ff27461e0434a929d2832101aa0ec0771eed1fce03a87f302dd506e9338426a833133c18a90f9102a3cd4a0c941b20fa50741148532a83b445c31a82fd24d24f02a0dc8151e6a05fc0a791770c6a08a488b541981ca01dc03a911720fa053c31a54178bae00cc3c1878124be1a5442881f926a60df412493f8a81300cc9619412862b205479a8315232a017c8e5915521e64fd218ac1f101ca101440a861700f24904a048f63013609141208f770532503c18a8103282b16340e6540f9eee0a640b08102a813472c20280e500f2205479a803303e24554a09824504821edc7bb933b0632021402d907ca80f039403c84050c2e490440a8f35032e05fc8dd84ed20f94fe6300805d26a64f8415b87d1874a1e4614687d10f214f7630085d71f054e26197830aa457012c0885091894a4fe27cdc69b020114ce0c89176852311d43bc853281cb205479a8f9b00b203948c68035010a1e0434a8291222e48ac9c488151e6a3e6c02c80e5231a00d4042878324be48c48488291222e169430092a1239610e411b90f9253209648aa92e91ec601243a58021021e03529c4d40722ed1f161c683c4851305443b940e58522445c40a8f351f3601647468e9127124f148dd841b2396039487c8033010a0a1e2eb80330c0201643c1878124be1a5442881f911124d4c9f082b706fa0a1c1448799844e1f1413340e58522445c84893c52376106c8e58601097a205479a8f9b00b250442078439232a46bc8718469102e4ae47bf87990006076407253c5902a064c79a538f859205029c4c291222e205479a9389239618047cd93650f021a544349154a7133e6c40a8f35005e0a4488b8411232a182c9ee532f88d24ae2939c03124e548ae9bd9154a1970b340fa5091a01a42448e590cb22a9439e2769240a1c348ac26e50cb8522445c40a8f3500623e6c02c90c18f0e4d72848d155102a3cd40188291222e3e6c02c932f232a182c43487878f0e1f02446c7b303f10a4614891cb280e08c48bb474b8bc64302271c58d039d0a5e36782c68523205479a8291231a00d420286190e96465403f85d51f360164042878324624a8421c93e30932497c3108e931d1e46bc2218f632482424421684e309da41f40b982970366403214bc8151e6a05cc0bf900d22ee050411482c921cd0a463a5919505224e2420288151e6a1c8438d917723ae0a5c909938e8e9745547cd888d2376432c8c690f30e95432e2ff88151e6a3e6c01a93dc911b205479a85ff1f36016487093c48523205479a8f9b00b21a6ca04940f052246549fa90f9045245dc865874b902a3cd402c93f521f217fc3a58439235e11a4446474b902a3cd4a0884bd235e4034234803125710a46a0793890522503ca0a8f63009a205479a871b23ae17cc1fd84c1052f06348064291880a1864a078621102a3cd47498e8f0d860fb41f7840f23764f143c1925f0e421c6c8bb91d7045243e401985d703f20b2437a86f70e96170c3678699052e0a429e2c8151e6a02140198197278a43e2a0ad40f22aa205479a802f010a1e0c92f941321f208a48bb87212711504e2eb92e8a82317dc02983faa81f1a6c40a8f35231a00d42ea80850f064cec918925f10e24f8c950934f087217fc8ca91af28064c9c7b15403880a186403f91db231a1754310940f21f208a48bb87212376205479a924109da500aa07c40500fe126440a8f35231a00d430c8e931d1e07e416486e123ae1bd43a4842d2482138c848c09f2121502620291cb0d72476aa03c81503223cd2a02d24109da432aa01c17f20f943863c0929d21c14ffe3ed82b0a7eb17fc01993f18bae4d529eed2b908d246ba9edc25706e5474e3218256a1c343848d750b9897e1bd43a4855109c61b3408c84968d13170c2d986f6880b474c34491cb080a3d8c85c90f922aa4f3e2eb85fb0d4a43bc9745365805e4cf602c8084a1734f3c8dd933d267621c42028f6323a61a248e585fb102a3cd48d79365217246529e7d33d0f021a548e988151e6a4f3c88b805d264245529e7c68923961c849e2533d880a3d8c8e98689239617ec40a8f35279e017c8ca91af0d463dcc8c6840f26794f3e40a8f35080a3d8c9e5c02f01094e9601785fb0d464d56988808489c7139c2718550a6a310e495044058d12472c9aa90f90bae474c2fd840526a24cec43893a4880b10148ca88151e6a016c02e907d222e064c8dd84ed27d54d469a893a2a6ab4d549e0d00d102a061479a5355809607a49a88405232a0f748e98689239617ec40a8f352782)) (q (ReplayFast.packedGroup 6 0x8cca4f8c78918323041ee8e3110a21edc049933b18f2528602f8084a93b14f42a783db08c6526c29e854f07b6118c12f8957293a327c2208ca2a93b0f6ca4e549f80be1d2aa4dc3dd07b6526c1308957293b111c2228e02a937069c0d18c9f1942324c2ed8229045608b464e8c43195200d435585ff0c4e21b491893e30932062c09f8c8ea93332c465685d106b60db413b8c99034e0d8c0d48c97053e0a0ca4a825f192607a401583dd1942525e035880aa92b069c0d48949128e00aaa49c25f19255246022804f1886323c0c582291939523e317824103d200ac10185cca91b1ce43208550a9174874024945ea91305640af802aa90f122c28b84c4843f087c120548585de0a92a41c3db07be116aa40c557286551fe333865b0b991bb637486ed0b9905861d9858d02c20732a3ec57d17e551ee2de85b10ded51e621684250c224902a3bc3b302ba0722a3ac5b10b7619f435e54658e5e5192a39c55d0dc61d1495591f8a8e318f421b546f810e043aa36c39b0ea518c62b08631287150de2bc9436a8bf15e4a2f47c986721f22a34c379054e51a2a35c35906aa49f610c927c854b17d410442a1854a0d84150484d8aae43e442654698492099aa33c4890ff51fe63fc884ca8cb1fe43a154638bd60822a30c0c52439517e1cd81baa8bb03140dc54558ad65152a2dc3ad053d51662ac8806a8af124c090477d871e48ca334c66911510a36070828d0efa11d2a2ac75d2465514e2b08742a8a30bb4379544f863201ec925544d912e1a5aa24c0a72891483ea1c920f035d204e2b38812a897112c2948592a893048c0db5447842e0a7aa22c6150d21510e2aa850d0b2551062fa85f10ead50fe06292288a5f0b543f087e7044e20a429784aaa87b1434255543b84920aa413354398caa15843a25437873648caa16c56110991f26370834f86f250b440083bf069e0d3413382d50fca1f22a16c7c70fc650b2a1ac123095150ce217844aa863122428184dca85f16242cf542d84ce0d4416a4669907212aa32fc6690cbe1732a15c5ed0ce950a6449872aa62b1b7c98a54238dba508c951542786860f12a12c2b7065e476aa11c8a9115a20e441d84ab0a4e164a88bc399222d50862b4859aa81f02fc05a802aa80f07ec11e54058a8211823fcc7f911590cae37f832aa40348043a05403843a0c829efc2b70dc6476a3d1c55d0e4e1e8c3a053c58c9e4f061df91f50e854e8e0638110a62b0adc8edc38123b5445e2b59116a60b15b40dd51f1872e47c297dc48f024149f6078829c907b1e9c41e51178eb2445a90bc7590b4147c62b68532a3b70b543f288a90e81475e0fd91bb23971d1c13951bb83f60bca8d7c38b1d194656061921ca31b030c0db5177885e11d28aac0770055445e3369232a1f322b441d8592a1e7031c13b50d38aba201a85dc6dd0e7942e664181791a9541f61c78e8c906b0ed441a500da42e0b527b1d2fb07893cd62ae86dd0e813a4e36e86969d2304e40dd4af38caa2bca746c3ad079535862b693e897ff053c1854adb8a7e130a42ac2b7044d204e2c48812906b03cc96448158ace1672409c5150b391ee607982a28efb1df441547258e4a1e8e3bb88a88f170cec5e347298ffe22b236dc8a90eee1cb2364c4370aa118c6455881f089514ce06181bc89cf09c4128867489af0eac19f91e685af1e8c16b44af842e0a7221dc6551ec910162b69226862b2dd45ff80ad15b50c1e2b681bc860b178c97442e5822a012486941b3809205140d181b30aa109fe03a91f081330b9404c841b278a46ea12dc60b0421054e37b86f105764f7a072c7fb106a12ba04cd155102a3cd48c6803507a60b943178315080a183407280dd1d1a3a44273919504b601dc03a911720fa0794305878b0f061e04918925f0d2a4a7442a86350422428c203917702a60c1413e827f09ae08dc3b9869321f210c431891af0bc621949be93e303f21b6c364809884b746342739195102a3cd401a82e50c5e0c5407284051d1a3a4429990f90bc61ca483e878b0f061e04918925f0d2a4a7495093e3253207e42ad837d04b646bc21d8813222e182c31a90a3080e0c1c15b8583091235823c5c31527451ca607288151e6a0c548c680350a6643e42f1874b1ec6026c2739195080a1ca4a0784cf222e182c95b84068e974b0c97447298a6643e48c684e7102a109405385e309ce465440a8f35006a0c5417280850f061e0492f8695253207e412d872902d60bf43a586350092445c806823124f91d2e40a8f35006a0c54042878324be48c43a593c08e530b948d788151e6a00d42f19231254210ec92f81f909fe078c1e983150c42039406e8e8d022604543b9900d0f160b3484888930e5114ce40a8f3505ca08dc29944e7902a3cd401a82e5062a10549d187832462497c27390f9046e501c8bb44e7902a3cd401a91bb2696475c172862f0c5a10142f181f927c60b2424c9304862b0b9440a8f3500ba017c88b931523290b9620288151e6a472c18a90f905ca015c02d805d00be41f488b919504521864a02917685cb455485d919523960b9480691af102a3cd401893a3267621c43c1925f24621abc273840f231a175495093e3264e4d3c21c8f630c02500c88b44e7a3960b9480691af0d5e0c5487c88151e6a00c49d187850fb61e0434a91bb085a1c6c390805323ae) (q (ReplayFast.packedGroup 6 0x1f6243ac6a104c20ac43ec887724be21d40fb887b00a6011c627487b98c201146ad47d78a9e14f46588c7d04c2011c2318e17088e0234522400b86da0d8c070829f04fa02ac016800b29261f5c2ee92990f6a1f6c15886a10d5a395a005c36d06c6038414f80ab06b609dc2a781a70a7a06a49338463009e06a40d3926704fa00b4005887b169d2d8618c933290f71a840d481a724ce02143c1878524621f6c43d4b4f9962385c130844703fe085c1148b5516c20cbc6f8487b85620984319cc9f0bb65274950400b80b6017c0d481a724ce069443d800b02ce05943198319123f341c0c58ddc8c67016c0058229123e13b40c581971a19002e35086331922002c698491f8d4218cc64e8dd900170984223800a90f734640c582291be11f5ea498c931ada1a8415887d910ee21d46ad805119ee19660d381a5031605cc6ac8d2306320592070c0ab01c2524c43d86a1123e19646278b4f0fae354a5a7c0e1123e196462780ab10f61a84a49802d169e493c98882311ab252443c287db077a0ad2a48c02d0a9e151429e854b010a017c0cb8d5f082a3592988c02d189e09146b383191a46016c04285fb0ba21a849884b4f8bf2187c3098d5d1ace017c2e893548cb3196405580e110f6524c35081f70f6a21e43ed895310ea247c0d481a5169e040c66a4b4fa92602ac02881a9034a040c1ad836d04ee068c65f8107035a287a32cc91f06b60db413b80ab01c221eca49802d1926310c2ee92990f621a5432c8c9700ba4c8232cc6330d42324c2ee802d25321ed443c865924be21b44c18ca90462527464e8c9306b60da40288c8f05e20b345ae49838bf6189a48fc0ab01c221eca49891f1926177402386a10c6600b44c19298923f14f42a780ab008e118c1ad836d04ee038443d86a10c66524c48f85dd03ee260e3da8879293a19624a9c2850561247e02381a9034a356c2238b4f050a023407c8cc690f735b42ee8cb103ee1edc407887b008e014463e88f3830a3462460c10324c121ee658802d1c2e111c95040e181560d6c1b682770a9e069c0d1853d0352499c027846301c2385c6588d19088e09840d68aac81c302ac350804f008a06a40d39267005a0384130887b18c2340c4608d810faf0a0c302805d05621f5c10848c18352069c93382290316376243dc4470bb610fe43a887b03a7203c95040e18d4218cc0228c4301c2524464b40e183520694141860500ba08443df887f0d0e040c646846b194502ae1ad836d04ee153c0d383630a7a06a405580e103d207c493394a10056118c0e9843f04c2526c6588c9729320a7c3508283195218bc4c1443f87ba14f42a7846306da068c1b18cad1d0a384c718843f053e36541418979015a23ca21fc603007208ac1168c791ce6017c04286a5276a4d3a0e9c35b06da09dc07081a9034e07a401585b70412068c1b181a5123e23bc8f481d312a50386055835b06da09dc0d38363035252bc21f949312aa038414f81eb00560f6ca4e83db195a529470940e1a926069c0d49495296a03847428d69050600dc6ca81eb00562304a518e7281c352540d481a50206069c0d494b303d600ac1ed80e0a96b52540d481a519620a140818c8ca92752d4a498cac887f52bc055835b06da09dc2a781a706c614f40d4846307b600ac0f5829f296252cca4a94b5087e32b2a5ac25d04c235a2a59d4b3050a0a046cc54b38a9e151429e854b19960a0c93054b18352069408154af81560d6c1b682770a9e069c1b1853d035206946e18c991b8e3554a57826308c60f6c01581eb053e35e4a4a828b0206333a055c35b06da09dc2a7853d0156370c64c94a108c252be6aa826312aa11146db54a19932370c2a781a70a7a06a40f492670056118c6d783dd088e176c01c8db311a24a84049881118ae1e24a5054ad9b020a0466a443f992e3234649828104be5252055c43f0a9e069c29e81a90156097c1308c9303d2499c015846307ba3284a4e8ca3139a1ab423489d9191a487ca55c0930c5e109a965c1a9034a040c13e92ca815710fc1ad836d04ee153c29e80ab08c652744aac1a7035225544ab802aa93b52742228441193d527665184471c0503860d2895b12ae247c0708cd5088e3232055c43f06b60db413b949d0a9e069c29e81a907b6499c015895908c22554a5480ab291f024c45e40ab834623b42e385c10b96069c0d4948f12ca193423d8ca318d6001471380ab293d10fe1ad836d04ee52740d381a9195a10fc01581e91ad209744ac835b06da09dc2a7853d295611844aa54ab8b8e17042e581a7035222f4049948f12ca11ec72954a98826104412054a78126090221fc35b06da09dca4e8d95195a1a040d481a507b60f747098e310072182c035843f1ad209742f19299294e1ec221fcd9507ba38c4035860b07b6384c01c81a9034a10fc739823918f202143c094a78d2a4dec4a4c21126ea339a21fcd9507ba38c4035860b07b6384c01c8c3f06da066c0d183630baa529c407881927c64a8499392d9080e156c21f84890b061fdc412847501ba0a0414e88f3015a2522a53c60b10e23e0c729549d8a9e069c29e81a903d6186401583db07ba1714231949d195a384c7188039294e35a4115822d18f239cc02f85ff0baa021499d88710f86189aa53c3db1c2609744ab94a58886394aa51c3db1c26178c01c83dd1c62) (ReplayFast.packedGroup 6 0x1c36016805300a2355467e81f905920b443868dce83ab497c918802d09324f8c6d780531aaa07540fc5311a67621c43c19231005a17f4313869b0e22373c6eb9311093212ec9f18daea6231d1c1b6835b240a1bd4963c20504e13a3e3c1925f246200b47478daf0baa4f8c24c92c70e2e374a963c71d1b9e4d5c6eb4e8f80a601446aa928719f93a260d381a500be017402d8db31af234a4276816f063e0c646e987171b511f5e058802d1932002c0d285cf0bde17c42f68daf1aaa373c7478c5700aa3a2424c93e310221e243ba868b1b52021402e805b0fad3a266aa81a31d121edc7b4d38f03f13a264078e889d1f373c6aa8daf06b614f41b4854b008633f426582f9094a0b440468a5e816302c46dd4e85834e06a42e4931683ab12f425d8cfd05a2373a058c00b006e36fc0d481a7016200ac2dc85c706b60db40f4827103d635e430081d503d207ac20e824083ab36dc64c854f0a7a36bc22e8f730d3619e2058cdb7006e36fc64c800b0a9e0db41ad81a30a7a06941ed83dd0b6e17146d7845d088623fc494842701621a6c33c86751bae09c43a38dcf046a1c746d440b1a64e2034418844303aa121a01bcc990016153c0d3853d035202c401b802b07b636bc6db845d08863a146dd842102222342742c3db1b5e17142f2853d0a9613fc6eb86bb0cea1d1c6e784c3093a274201bc0371b7632642a7853d1b6e106c6d7845d0886278201bcc9903d2355401b835b06da09c42e381eb001617943178679253652a420f8db318ae017c74292c69d134df46db4e8583d635e4035860b034e069434a929d1ed2101c69484cf02de300e17e863494bb069c0d493848f2b0a7c08144458b7619f2058c7951b7602c46d78c99088a315c6db8a5d169f063467e4a5d805a06940278d5526fa20443c48085032e060402e8da90faf34a4a278d78888b02c46d78043008a32646db929b088611123cac0b1001632641b6835b0f2a010c0278c5704e229743eb8dc694bb17942a7853d0d6a18ec45fc45d0cf11e56058800b0bca1e5435a863b08424a6c02a887583fa19e23cacc991b8e1e540228c570faf36dc9bb84151b651e56058842100a911166aa8cfd06b60da4046823b1b520bc41668a5c8163106c43a40ab834e06940b3400b8156002c6e18c990fae36bc0298d5504c6011c62b802d03ee1ed43db8795267636dc22280b10012021243ac04718ae014467e818d1b751f5e0058c991b8602ac3eb82631aaa013c67e8045030a315a3ebc53d0a9e0f8c231800b1932370c22380ab06b60db413b8875008a013c62b8cfd0fae062c6d447d78fae33f41758b4f16a91f5e67e83e30a7a152c6e784cb0fad21d60058c991b8602ac0168d55088e176c0fb81d383a61eda005c0ab06b60db413b854f0a7a002c656887508c6384c45f8c79008a524c0478e531293110c52248bf801602ac43a8e13195a00b46018d69009e25247398e89117e3a3c74248bfa9620a6445f8d949d1f1a942fd8f731ca53a2600580ab10ea384c0168cad180635a402789491ce6339c9b2878324624c9c72949499c26300c6b48d151d121e0c3c092310d2a4c44a438e311d1e06a40d2860b10d22522a43c4151a2a384c73394a51ee94c4602e8e8f845a3652744c18d010a399c02f84151c61300e18287b7101e4df47294875995a014ca49804718f2014c6b480511a2a00b41fb83f510ea1e0c3c0925f253a4a640fa94130bc20b247398e890822106c7188e67256a1bdc3658e8e90eb02140c6805f1cce103c71840a98346300c5b7400b81560d6c1b682770a9e14f400580a904c221d40238463011e52745224c0382522ab250fc095016121d6055800b06b60db413b80a904c20d6c1b682770a9e14f42308c6b0c67111443a40a9805a153c29e8c43008e01140218463193e524c64980a9195252742108c8f193e14f42a58ca7098a127c5b740a990a21edc4078f811945002e00580ab015218cc6508c031952287c3558617005a069c0d49267009e323c64f85d119463e04918886d0c4e06342fe9241194e13ac65c4c03801602a43198ca10c2e02ac2a781a70a7a06a42308ca30d5a287c933804f193e52746479241082a521c653849f197a1ae46014a1f8152328c3568083015600b41ad836d04ee068ca498c930bba4c443da87db056a0ac413e94b10216077450f4633815202ac016805f010a1e0c918925f0c66324c2ee93108c6700b40d381a924ce18ca988d4932532324a960c05f035206940818299192e049630592ca81530494130808301560d6c1b682770a9e14f423092c1088a527472680530d5600140f194130f621ed43ed82b104fa52c40858cdd00b202a2960c54f0a7a1184130808306b60db413b8874917f017430092ca90eb04445224125815600b443a85dd293e00b496040a9805a068c5228a1f117e1114a4e80a900a200340928d0aa583177497487b50f2a09843a5800901621114a4e84111c4d21d613080ab06b60db413b854f034e14f40d4887524ce013c0ff823708c652745aa8b4f067634025a7c1a3024e2ab243ac26106b60db413b854f0a7a21d423080050d5a18bc5b8487ba54221de960808490eb111400247d7894a2dba070c1a9034a0a64081400b86da038413e80ab06b609dc005802d0fae1a8443a8c43008e011464f94931926176c158929924be))))) (q (q (q (ReplayFast.packedGroup 6 0x2e46623835b06d208c462e82f1059a2d6445fc6bb191121d69c2800b0bca0f742a781a70a7a06a45c8863b0d6a22fc0f492670056117443a48bf80164e145c886b50c7617942a7836d06b614f41388411117d2e467ba8c5118d64e1401b836d06c60a7c63e82830d4e10446358c430a9e14f422e8c61088618bc5c84f75806e4e1400585e507ba153c1b681a706b614f40d48f75192e01749fa845d25be02143c0869526425144658548780a2342a7bac037270a002c2f283dd0a9e0db40d3835b0a7a06a49fa845d1eea514631d86b50cf209c40f492529eeb00bc1ee81a703524df40f4802b009e514402e80850f061e0491886952642395c70b8d1908863dd420a8e6aa8a34df40d481a707ba07a4015804f289f33e40c684151b194df6017944f1b1236046a99225860a48949be544f805e017404287830f02497c34a93211ada0c1470b53f588224e160a38037034e06a46548c751c9a36449c28e0f24ce09029c2c05d005e110c04287830f0248c434a92a10b4a21a4108938519c54ede02e878726414e3e0d381a3009e0ba409e5317992e36646c28f6919954c4614f94b0a5bf00bc01a8c9ea48f491c33b52b58c064ae2747c5e30e9537d6019802f192535d634a886919c5338602f92b7256932e673593d31c110fe634a8888828f00dc6fa83f9028e329c65186af25be4c5c64985d700664c4499d88710c4e17e42fe8e8f1971051e670944f0a9e14f40d481a719c2499c22e800b0be207a40a383dd005635d431d8874a70b09f4a584d758352069c67092670c4210b401b83f91bea33846ba86af27e935d60d481a724ce391c72b8e030d4a4eda670c0371bea0fe46ba949328a2504c9e78ce10f6e4e1499d86af271e395aa28c0371bea35d4a4983f91aca00143579451290e35b2a28c037000a0fe46b28df51aea524c9c7878324624c9ca284d75805e06a40d285ff00be4ae4a04800526ee52620a3c0371bea0fe400581a9034a1a6c0a3802f1aea513ca4985ff00be407c95c800508ce52662348d6d198e4b2c08182991aa5524e310854f0a8a14f42a58d5f28124f3c02e805900b638d46c28cd91a6a3ddc18c8244a92337fc80f8d5aa89f18840d381a9283535d66fa800b006e0fe40a38621034e06a46ba8ce11aca499c2164ce1a8124f3c02e80591cd636340708ce09aeb002c01b83f91bea051c34d93851aea513c6b68005290f17ec7b99451881e356aa27c00b006e37d41fc81471aea1a6c9fac3dd034e06a40f492670056013c9db8d0327db02c40b98d30a76f0f749f6886d24624edc9938173016234e29f6d3d3269e17e42fe8e8f1d3135d634d938507ba00bc0d381a90c761adc30b938f0f064cec91888711aea07a42f89267276e17347119327269e42442fe8e5b0d96397a9dbc1a7035207a4933802b009e342c9938d02a71f00bc9b2808500ba016c0588d2501c233029c2c25d282650243da805900b61f6c158827d016252c466041478d36329c65192df07ba4c5c64985d700664c443c1933b2462497c43881f927ba325c0f58147081e327a0a3c69b0592324c01985d706b614f49f193d3269e12643708cb10bf217f465a863b0d6e32e40a386f4a623021402d9310a62f4b7c1ee81a7035207a4015804f191e05cc988c0b119214b7e0d381a919424b7c2ff805f24ce327c01a93bd269d4b7e6498ca1203f017c9fa4f69812a3a76237901e9beb37d463083f918e2310c01b8c6b0d5e3a747b94ea38d6e18549284e9d8bf217f42ff8c8518ca3a3e27592409beb310c01b800b06da069c1ad81a924ce09c4627825d279e31f431d8df51d131adc6444e3d89d64fb26fac5ef07b6069c0d4867918d61abc4b28dd787e200aa1fcc03700160db40d3835b0352375c1fc8c4318c217bc9338271189e4f3c63e863b0e36320464487470d6e19da65ec61724a10fe601b84ff0016069c0d487210e361c5471e926719720fe465a8df51ade50249e7805d00b23a546ce8ced06363dda65cccb91ae650249e7805d00b23a646d080e119dd0fe60d481a724ce0f6c7449357197a35d4a0493cf00ba0fe2744c4c11d1e3a246fd4e8f89821b2c0d481a724ce17bc1ad83690e8e1bcc1788e89834e06940c0818d19e60c740b24e3d8a7a152c6ec8e1b1c46387c2f693570d961d1ca2884c49c7338e430c86151b4138e674c861d1b31375e1f1862109fe10b2541d2df04211f5e3eb92511d291f5e2f683f91d324edc75143f98bda1b2c9ab8e9d1b4a04ee31d92cc80ab38f472093571c7100de01b8dbf00aa04ec3908da88277015401b8dbf034e069409d8165063a3a2209dc0551a5204ec1fc84ff0e1a05dc67e470d834e068c29e854b027e2a0c09e43f99a5200dc6df80550e2a374c0bb8cfd279a1c6c6e7413b9a52015401b8dbf00161f5c6bc860103aa13fc1b6835b0a7a152c38a8dd30e1a189c34d871b1b9e375c2f686cb0e8e4d5c379813b05d6131413883f90cf51c36386886c8faf08bc3eb4e898e2a374a3ebc7d71a511c36918870d0faf060462b470d808e010c6d783e919f902c60d381a509da059a02ac0b1012200dc6df80b103aa1f5c0168dbb0016315c74480851d1e01546d441d58baa175c6d780531aa901563c1925f246200b49888dd303aa1c346d78055009e33f48488dcf0d960bac37b4055805a068c6aa8f6900a9) (ReplayFast.packedGroup 6 0xac0228271000a097451f4009806e0db41b181a9034a21d40048e270152395c057829f1b12040c141810b19ba11bc52a40af801231ac43a8e2700be0c5401b8ca3028e2dc40d381a903d602bc00282311bc2049401583db1d1e380a092c05f04ba02143a587830bc6497c70190cb290d02be01b814710ea08b45b840a9801618ec01b814710ea2dc435a860d0d2600246358e2700be0c541b6836301520a740928d888153002c01b814710ea2dc41b6835b015208b413840a9a766375c94d400985f60c540548037028e21d45b8800b025a0024057844319422dbc25040af9bfe017c23384691c2e335431d86b50c1a1a4c14c81251b01002605482fb062a04b423d80370872051c43a8b710016153c1b681a706b615141b1853d0a9606a40d283db24ce09c49d984a1105a357c71a825d12a611ac3ec87dd19b21e4c92f933b020607d4042829f001207ac057802b024e0144683482d8a9e151429e854b0352069402f846708d235b4930825d0206021413e93a0894335646504315834e06a46fa926725bd04b617d8875025a328401b800b028e2dc495c85f90c061c04658412d85f602a421c8037028e21d45b8800b08860c546ff8a1f006e051c43a8b710152110c18a84a105f637fc005882d0d6a04b2416c35b06da09c40f481a7035227b492944a1801600dc34d86a7257e385a18ac2fb005e00dc0548439028e21d45b8800b06da069c1ad81a30352499c13893b30c5e0c543538d6d1c6a017c95c85a50e950bee0548439006e051c43a8b7100160db40d3835b0352310c632844318c2499c1388c4f2766097463e86a708ce22fc5ba40a9801600dc0a3887516e2069c0d480a918861284627926718c20bec3cac60d0e010bee63280390352069463e86a708ce180c7b48e47188a20bc4168103246221f413e82fb254112861ad836d03e209c40548c43006e0974005814710ea2dc42a781a703461284623879527664a6c0289285027d1e5663281a7035231f42338b6d12b2256c9e4929a89430d6c1b681f104e2310c01b825d10ea31940a38b7100160d8c0d481a50246128463e86a708ce291c5c88795021512861ad836d03e209c4621803704ba002c0a3887516e217942a781a7035218ec35a93b30cee4a6c1ed928508360fc4638802b12ba128464487471901254e0d481a50d4e254c158937519b102a601b814710ea2dc40548993194135662338cb09327017c01b81a70352264c649926725be327c04287830f0a48c441892a11c8e169465892b916df11a49608c8c9327017c005803706da0d6c0f8803304e202143c187810f0a48c494e8831271a327c7238cb12766375c64b90e30c164b2c64640a9806e051c43a8b710016153c1b6835b0a7a00bc4c981f1244a09c4054845d1bfe287e9d9812da6ee385a054cd59006e264c1ad836d03e209c443a81a3143e2ab45228955021601441fa8b6f015204b46834a1f87b60d6c1b681f104e2069c0d483f10056044445e412d805e06a40d2805f26ee1d2c04285a50f06497c0fa8103259604b467c8d19042e3dda4c9c037028e21d45b8800b0a9e0db41ad85450a7a152c4c982711abe017c0179377010a35b43c093b3253a4a6c6eb8dfa9327356401780370016051c43a8b710a9e069c29e81a924ce11746be822d046e36146ee805d010a1e0c3c087850f261a543ed8a1f2642264a6bec02f00be4adc02f854f0a7a06a40d3926708ba35640178037028e21d45b8800b1afa02149bb87830f0a1e4c3ed8a1f132708b40f481a70352230431d86b50c1a4ecc34981fd03f609f4015899306720aba6bec02f1af923062a7836d0a8a0d8c29e854b0352069414f88c09c8f1a9c23384829afb017c11682371afa438c30592cb19a137ee02f90d89ab337ec3c0929d0d2a1e0c01b825d04b200bc005814710ea2dc46ac8e4726ee398c6b693b32536375c86ccd5321c6182c9658cc69baf0f6c0d381a903d6375a731d37724620964017854f034e151429e854b0352499c22e93b31c2e4a842d292b908d24984965822d1b31391e12e82590a9e069c29e81a91aba499c22e93b31c6a4c841168d849ab300dc0a388751ab22dc26fdc03704ba051c43a8b712796356602f805d1b0a08b46ae4b71834e06a46548b7104ba35625b8cca918ea393471681a703522dc46acd41b1acd2dc65b8805f005e06a40d29377010a1d2c73b87830b4a1e4c50f8ce32596040c14c8d9096e3017c01781a7035206942218e0f24ce359c12e80850e961e142d287db257211a423d90d919c521d60a381a703520f7443a81eb00562dc463a8d5900a23444207818d1cc5356601b814710ea2dc46548c751c9a383c0d481a707ba07ac015802d244a359c0278d11085a48fc27681731a7d2dc643a800b06da0d6c2f28b710c761ad411682710cf2104494d4b7190ea08c400593f516e21aec6ac4b71a7ea2dc46acc1911bf52dc69fa841516e232740cb8ca696e34fd420a8b711bc2065c7234b71a7ea10542a7853d0822117443a9385006e0db41ad84431ab239ac353822d04e2359412e8b709ab3110c01b8d590d4e065c6f84d59801600dc1b6835b045a09c45b8867b04ba1d1c6ac871f1add4fd620a854f0a7a104422e800b10ea0db41ad8c5d18e222fc644871f190208b43a382710cf54e166ec81971c113dd668681971a01)) (q (ReplayFast.packedGroup 6 0x1a54108820d01c616b40a8800c944b18049f84a2193d6287e56381d7154127ae0ee81d1164926c61408a52894311a4250499380da002a4bec079296125ee007810292bb4eb495049538ba2189a4a4c077020524ae6db8e572642362243ac565070e1d0a416cdb708ce36ca401c1a5022203fa3ecc1f70f9711ac2348e3483b724ac4d881db13d51e4e3e588028c6711ac65844a1944a291c0568a7283ef153c2a2853d0a963374930846719b1070e6a1803782fe37b2004c00700ae315c6218009188a01dc01b81c318f209842508633000e0024622807718a201d4625803703ee08dc62e82ff1886315c0e18c7904c20d6c1b6827706d20d8c1908a4301e22d345b182ab078a2d7a0fbc00718ae00246228077006e070c02b8c7918860984250807918ca31443058c4f03ee1ec434a821104fa0404319c6b9191112866288c5718fa1a8416641c398ae070c2508c7d0d4e31aa250c03703861a6c95f41c3806e001c0048c4500f2319403b8c5100ea312c6218c570a8a0d8c1b4854b09420974627823718ba0c8417f86330d6a070c63884f909a62f5a319cc5118ae0db41b18c7d053e0a0c45f8b88894300dc0038009188a01d4625807718a201e46328c5700ae15142a582cd18fa183435a863b038631c427c84d3151603c49b942cd85064d2499041c398d600dc0038009188a01d4625807718a201e46328c4318ae153c29e88612036321463e860f0d6a18ec20d8c6108ba110c53b80f10d2500de0038009188a01e4632807718a2182c03a8c4b1886315c02b801d18ea00dc1418c7d18d61abc4308f73190a318430a81c30c76219c64085d31f0621ac34a929d0c6a4e6420341c398d6315c621854f06da0d6c29e827718f211841308632806f311403b8c5718ea090c622807718a2015c03c8c650c1608443df87db038631e43de925f2826313c2f880751896003c01b825904120ba49474037988a01dc628805700f2319430582110f7e1f6c15886af18d50026003800918ca01f46258c5700fe3144140836301ba0db414e80368387098435582b08013001c004807b189603740d28c6b021611a40e18a36806f03740d28107038628ba004c0dd18ae0db41b18c51053a0a040d181a5020e28840e88a2e800f00240038793006e08cc72640378012001c0f580470f26380c2ea8ca30016128431d854f0a7a117401b836d034e0d6c0d4822f045609c43ec800525d2497c43682cd00560f742db8e270cf217fc34d934e859b00146f0835b06d2010c0468d0b05e20b3452047938012001c0f58047006e069c0d48793046608ac43a882d1c1e359c221803904ba24e62f181d383a64a62416c54f0a8a14f42a586af105a4c9c7b988110bfe1dd4a098d5e905b37fc6ad85ff2826175c87747938012001c0f58047193e00dc119822f045632a464e8c93012200fc2ea81a7034606a401583dd194217fc7c1886d2462497c9f181f9250e12641648145191d1286004800703d6011c01b81a7034620b4117822b0942324c6548cb1193e327401f85d727a621b4918925f27c607e494384990592323c0218144894300dc004800703d6011c416822b129225742508793127202a2250c54f006e0024003853d03d6011c22e882d06b60db41158271129225740058953011a1284523495d83d6069c0d4887587ba21d24a4cca31cae39349e780048f6b504c9ff87b4894312844a489559bfe119c70b4953834e06a401589550b6e171433e867912b61b0423c875912c524e612e84431ace35b48458e46905b002411980068fb3328c12e80048f271f6464f42fb825651ca003c2fb000d02a62a785450a7a152c650825d1abd001e1ad836d105a09c40548009006e002c1b1829d0f26001ca59812510fa097449494130f6e203c49c9327295924e6a4780469253338c1408d9090fb354c1408cc6824b18ec7a44007806e1e4c1b1836d053a001c1ad882d04e200240d18125128e23c412e80ad1aba25dc209929a824b00240928047834e06a41ed80470055049605480070012153c0d3853d035211740928875812200aa3c9c36306da0a740038009006e328464b8c8d05020f740d381a9012221f401540078152002401b836d034e0d8c0d4879305f60a740038c97191a11a4140897b14aa0234015400786c60db417d829d0a9e1e4c1ad882d04e202a400480370a7a24e422e8875088624a4003825d1293023c4a440079aa6001c663860b08d2025414093a69253069c0d4802b12aa24a44e5493986c60db414e81a70352011c52e802b0b8e21f434c94b29253097448dc469198d21f604988c290eb356c66a8d8104ba11a41408b508fbb0db41b193108f270bec3c947d984ba356a3c9c5c506b60db44168271001616dc2a7853d07b6117433c869b015200dc1b1829d0f261f64a5993b30fb920b60548009006e002c2a7836d034e0d8c29e81a903d2499c022845d14ba00ac09282fb053a1e4c3ec94b3263e1a6c35a87dd8fba332c6c0846900ca424a3eec60b050233547b98ce28fb325e44be844308d233523c9cc97191a0c56234828112f90bee00481f58126487a0a3c90b03a224e2096c1d111f904961ee81a3034a32846ff844311fe074449440a98152024c00440af8346069448d81d111d902a690f8d891946002401b836d034e0d6c1b181a9053a337414088c51186) (q (ReplayFast.packedGroup 6 0xbc04292b90f061e0499d9231253a21c443381f700ae01ec660885f19de333c2ff800b0be2007c340863b0fae4b345298f8290cf001c03d846908de34e43ebc5ff00ae101c267801d10be1f5c1058e390016380c72b8e5f0c76219c72d871d272a37823ebc20b1c7217fc005801f0baa4d3c95093e30d3610e424c87d7045228fa3ebce3900161c743eb4a3f8d3649446f849598bfe32344ac8781253a4b642348ca2810302040178c99191a325c4528ca28103020c00380810bfe015c0d280850f021a5494e8407099e28fc665926b0c6928fe2ff800700ae02143c08695257211a46db85ff257211a49ae8d88860b001c02b8dbf1952338c01780850f021a541828d3f00f636443058868860b002c6df8ce31952001c7b48e77008e020c0a480810c320c1413e8e83123718ec35b8690860b015c01780850f021e5c04a8a3f01cd02a6023800700ae0db41b18df5010a1e0c92f80a9060a086414e40a99c5a36cc05488511ab90c1600380830482088402b8df5008e02143c0929d060a17fc95c891b1486407c51794090d4a32c248dc083001618ec349869b203e246c76d4305800e020c120822100f6015c6fa800b010a1e0494e878324be00746df8d671952338c69f83050e963da442f8e0f0bc239dc73f8a47a81639ea521ccc721ba35b2517cdb3199e36fc6e385fb125311bc95c4047800e020c03f804704810fe66c88d9927a63602023c083000e01fc1b1807906da0a740858a4300f201f403f805707f232a469f8ce31b2224a402343f980ae01fc03e8079001a069452394b3145e29542058a5707f2053466043f992b211ac3c083f91b31003666e8d39194636244ac802f012a0a040064a47803a002c31d85f1003e185c2e6807900fa01fc02b86af148e332c6608c8d0c0200bc042878126761a5443893410c4e33bc529c5d30d9633b2523c07d00fe25643c0869526ba05e46924959a6ca2562521c363000e01e41b6807f053a01f400e800b1af2333c6df8c991a5236dc300802f266a4d946e387830f024cec31d861724621a544389327268236bc6e988671b9e174c313869b0d2128fe2348e4c93974c5c6bc499389821c6c6b7495982f23242480c619263d233e08280068fe70a2c2378b85161516b60078041000d12861ad853d0cf619e42f68752862b069c0d485c50b8e00aa005c00b1ca5011e0179365012a00360068780806f0db41ad81a30352034c06b804b04e5002e023800b195a00dc1b6835b04e6024c0714047808e00dc0058cad06da0d6c139810f01c509e60d381a903d601fc01541c3809203620a8c5e3007e4b0c94c40479b8600dc0058cad0a9e0db40d3835b034614f40d48273008e038c0828c7902a201e40e180d90056116c0f58d9500ba00dc6b48033010a104499d8e7310e24f720e1c037001632b41b6835b04e6038c0828c790092061468a4151806e002c656836d06b609cc071810518f2011c0d381a91c6205446ca81eb00ee00ac0268049084e34540c582311bd905460058cad06da00dc1ad827301c6041463c8d690066153c0d1853d035201ac30592cb010a003c3c0933b01b21a5494e887108b609e49ee8e7281c7153c0d1853d0352035c068804d08b5011e0d1853d0352005ca4180d8806f002c656854f034e14f40d481e9009600dc6ca804724ce00ac709845b07ba4bb4718806b0c16038c0828c79006a4b2a071c00b195a06a402581a7008e370c0f4802b07ba38c401b8d9506da0d8c673829d0629011e0238d4302a2370a023c0471c6200dc6ca836d06c605240e18ce708d2370c14e80e32589070e036817918f105460238e31006e365403a88a519cd038e06e80890101011e02b80371b2a01cc03c807d18f2339c6a180471c2600d46e18281217a021473987810d2a083417f82371bd9011e03e8d4300e631e420781811ccd00de023807100f631e46a18229006d011e0058cad009607a40d381a924ce00ac1ee822b045a109a005c0a7008e339c250815101c631e40238ce7014e16b4739800b00ea08dc0e145ad81c631e4017805d010a1e0494e86950f0648c40a8804719ce069c0d48601264e4f84709926700f201d4718931b1a8505460718c79005e011c61f819b1ad2054473985d70b5a365402e93a5010a5024a0b45ad808e339c0538077001505460238ce7014e0544250cd9500ee001a0a8cd6902a2384c0718c7900ba00bc0238ce7010a1e0434a929d04f30694208841b1c62399c30586352776101c10882fd1a86133c13e87f282a3038c63c802f244a370a071c04719ce029c4c940478a9e14f40538461034e06a40718c79008e11a471883dd00e6104c7098443012200ac04988ce808f038c63c854f0a7a029c23085450a96011c039806f1c62350c0a88e130112107427c8a7d1ccd0546221808914e5011e0718c790a9e14f40538461034e068c0d480471c26110c4e58150808f029c1b681a706b6068c0d4804724ce24044e58279015a25620a8c9cd15a600ac02181ad1a29038e06e854f0a7a029c230836d06b6068c04180e3000e09dc085807f094238c2071c09500b236540718d43005e4d943c0800d0502370a071cd95005e01649b287830f0248c494e90e31c62054434a93e105fa038a0a8c5a50c0239cc20893831c25038e3c0929d034e06948718e3100fa0592006c1e50f2e) (ReplayFast.packedGroup 6 0x20c00581a3035202c4001802d006a00cc39840038162000c07c831f00ae01e46db82871b110c7e07c80b11b1201746db860125960a1e8608cdc81f3011c00183dd04f2012405881851a1502c6001804701f21a1c007804d0092012c14383f90d5e0c7c07087890baa02c49e9934f1ada34642fe818b1d3237c418d930104fa196440688110fb61dd415981f90772496a32cd3d321220fa474a8e3d197102c600781a510da21c4918925f26764f8c042805b0cb233cc5b080b11ee919663b786588f1306946ad8d030bae385c2fd862710da497c94381731bb22d84698431f8d5e0134025804907ba002c18f8d5b1a0633542eb8059010a1e0c99d925f10e207e431382d10bfa17ec70d8e1f1112385a18fc6af009601241ee80830016068c18f928b0872043c06b82590f121e0c99d925f10e221449e9934f19ee17f484888c08f13021402c8185197d0c7e0d2881124621e244368085269e016402d85fd198233bc18f9332918335b46b98d6f111318ec36585ed25990fe634380470092061467e4287808e1a1c024800f01f2000c143808500ba016c67c8d25016206346c64287808e1a1c0258049009a005407c8003014e4cec438888907f2017414343f9a67621c43c1923107ba002c6bc8d8107f233e4357863b0c2e42449a78d9d0bfa17b46d086cb0b990a1e2eb878324be07e4428837d267621c43c0869503364f74512935318761a8c124828727f122266ad8d551aa6175435786010c4d1a1e07c800307ba011c00581a7035209e4343843908b225644c980850f061e049188695147e4a2c6ad8d8103d2222401580791181264e0d381a900ae017401581e91aa5256600183dd04f2020c0f882408d0f000c1ee8279008e020c00581a30352075606c826d048103e600183dd008e020c00581a3035200b401a8033006209e407c85ef08b20fec06c840f04da35944c98cf681f3356c68185f104da082417482428007011c041800b000618ec0ea80f9005a00d401980310d0e068c0d480d904da356c67b85ef07f612f4215473192b203641368eda81f3294c07c80a70016068c0d48e2700be02143c1923124be295c06c825904da21443988a2e94af10e4945895894a703e45298783010a017c02e805900b633646c28d35283a0c640c88ddc94a7497c4aa80830016153c0d185450a7a152c0d485ef08b20fec06c842b0976096413688511abe35bc02f85ff0ba602149da8f8292ab020c21340f9801618ec007804d0096294c4aa8439018203e4918928b1bfe25646ad86af203d294e025804d001e029c2a785450a7a152c12c80bf01f248c492f88511abe1cc46ad40f981f21e0c04240f98352069402f805d00b2361466c829901f125560258049009a029c0d289550f06021402f805d00b6341c6c28d3503162d846ee49558016497c4aa8d032922356c34d85d703f219e416885ed1c35255692f92310baa4f8c3988d071aba1dbe09581f88e6317541e9819b00be17fc04292b90f024cec94e8871080e294c39887331872078c3b741d58016068c0d48db300be17fc43380850f064cec918925f10e2255451f80d9009a01240ea8daf19fa189c9f190910d3612646e79205094128fe21c8459251636ba4aac00b04b209b44288d5490cf068c0d4886690ff003c90f45a790a24a7c96c4003808e069c0d181a50b4e07ac43f800312aa38d42fd86a5147e4f4c2ea886d10e248c499d93e3010a126402b805b1a6a059418c8ddd03164dbc6834a3f8016069c0d48dff07b60134015880300ae4fc24aac0a70016066c0d181a900be17fc95c80850f061e0499d923124be4a744388407147e310452b8a531c2e255422c885114fb096406c4a538b0617fc2ea8f8314a64a8252bcc410b0617fc053819b009a012c70b8d6d0baa4e347c18a53885e4d1251fc00b0d4a119c9e9901f145e01340259490945f25640d181a901b209b4002495988b2380a001c1eb0016069c0d48001005a000c01a80330062255435288031d3a230403b802b07b65244681826d290a386c2e992211c05200e2a781a30a8a14f42a581a91abe200c6ff4955834606a470b88031ad923060d181a919aa200c663487f8b4e011c00581a3035236cc6e385ff0f2e28bc433c02d10cd1e5e6d981eb00ee0c140d381a9005a00d401583db1b5d169e023800b034606a43cb805d0c02169c6d98dc7113e333c3e5882d2572219e01a80331b5e3554401c4590faf09b406c47cb80ba003c01692ca8b4f1e5c02e8047014e066c2d38c410f96003c016804b010a35b414388c08f97169c71a80830016068c0d48e570d5e407c6b6826d01b21a1e22c84268b4f180402e800b034606a414186a52642202c16687bf0f82169c2ea825910fe4cec3438085005a036422c89551c051e5e0238083001635e46c28d9900be1a9480f8d530be209b4025824304120bac6ce8d890ba64882182c82d25710206003836d06c601dc14f808081cf34a442f8dd28153174c3134047800e011c03b80830482001c023807500ee020c121938f252102060418802808f011c0038057010238b46d98cd9194202549b287810d2a1e5c9ae8d850152039c14283051c6902a666c8db319424d943c0869526ba36140548305800e002c30c8219263e1adc72040a999b21f2c71340818152011c0038057060a17fc040807b12b2)))) (q (q (ReplayFast.packedGroup 6 0x4b7c6fa8c8f083608dc6538c9d060a0514177819a860b000c0588081005e00c464792df0836329c6fa8237193a13040cdc71f196902c60018081006600d40588d5b0836064c6b240b18016000c0238081006a068c0d4826d046e036422c81911bb10206386808100be0ff40558047000602c4116819b010a1e0494e8a43060a07dc3ec90dd1cad0c1602f80850f0648c400581a303524ae44aa860304b2036421c8459271a385a0cdc22d03d6029c02f81a70352069403b8e850056040c1ed80850f024a740cd874b2572100c30184cf0609066e02f80850f024a743c192310336395c61e8e03000a180c9c685e32572101c217846d26891d2e02f80850f024a740d481a703d600ac1ed8e8507fa020c0d18467084a0c1428b813f11e50c160d381a5060a3a6442f8d47042e05ba182c6130e0902c602f830501621f7403a808525721e0434a892b08ce05e46a340b1860a0ff495c81f70fb202c46c4470d80061834428470ba4a2002a380c01f25b9020600580030f2a0202073c60d0c761ad41b68363252a183435a863b2526001a040c05f010a1e0494e86950156000c04080e70e0216943018cb10e9608b452147018a9e151429e854b25721c0493084691cad1c06233846f19b90c16301860b1b31039e1fe89cb2966096a070c00b034606a406980d10872096413689391aa902ae6db80470e1a36cc001882d083636bc01a80ab0c1e039c52e40ab800620b420d8daf006a1c346d980ab01c2333c03b8d790c16214418240e1806a36dc005870d1b66000c23492b90c061c046e340ab800620b4055841b1b5e00d46db800b008e1c346d9805f06da0d8c7428315010a1e0434a929d24ca35e40708ccf21ba11a46e384030d6a1a4c26784af0e1503863868db301c2371c30187968157000c416841b1b5e00d43868db31ba6181c0558305860a371a055c70d1b66017c005882d1b6e000c20d8daf006a039c0558dd30c0e18ec35a92b908d21a4c14c8cce8157374c30381a7034a35e44308d290156133c203816510360bf4439863481cf374c303805f010a4ae43c08469253a333c03a80e6905b36dc005870d1b66000c0418dbb084a20b464c93770f2a371a416c3db0016011c3868db300be000c2f28083034606a4433845901b209641368d55010a33843c187811ba6497c94e860f253216942f093bb2572101c6e78d29105a133c3658dc724ea18ec966823c8e1b000c48f870d00fa2222386c3dd008e09e400181a7035200ac20884150e1922260c08d288e6310e453e470d83d2020c11e8dbb0e1a2d3a023c00f000e01240238cfd009635540268daf00061cc46d98889046236a4864891f882a36ea444c0470e6236cc0078007009a36bc0258d550bc6012467e802d000635e402e80850f0648c420a92731b7521a630887008e63003c0038049008e33f4005800300be062c6d482310f2a35e46e387dd113e333a023c00f000e01240168003008e1cc443488890462247c4ac818b001e001c024802d1a3224a465f49599be23344494c603125125563c1878124be4a7496c85a50c064a646b648898e62003c00380490352069444481029183119c95a4889842e069c0d28165251921a600187310c262146380800a8e631cc4023800b00061e540078d85005a36643ee86031252332a398c0470016000c3ca87308f97182c93f4731841600b400787dd0162336466e901b19d102c602e820b010a1e0434a929d264224ac8718e34808f003c00380030162105402e861100960124026802d001e002c023873119ee02140a887830f0209649188695271a4c8421c93b31a311cc602e804b005a002c04287830f0248c434a93210e6249cc9508d651cd610e40a8825927651cc6025800b0b4a178c1088d6d04fa4e42143c5e506b60da436586f70e0e0d041784047808e340a058c003016210541438231031a1cc23c4c6bb24091cc60c58de48cb3178c95e431f825604a451142878006003c00380b100921054686819704623402058c003001e001c024944e808f06349f68e088007011c0018dbf0162383c01a831f1b22196471682870c16017404287cb1aea1e02143c003063e364402e80471b7e02c470780350106002c14380851ace1e0c2f8826d041248c412182e905d634448488e7a8cb3000c18f8d9100ba011c6df80b11c1e00d400581a3035219640078079050e338c0428d670f061e0413692310d2a03649bd8439276119661ee8003008e069c0d486591ace1a1e0f4804b00551966023831f000636446df805d0162383c01a80850f06497c91885e3050e4f8c0fc80490256344218fc003008e36fc0d2831f07ba09e40248d11031619646f4805b16c234fa32cc003008e36fc0588e0f063e0f7413c804b1ace178c0248d11006a002c0d1808502a21e0c12c923124be4a849f1909103f210e424c8e7b0592035c2f686f70dea170c3a3867900fe020c36083f981c2043a18fc0b112a90a1e0588e0f01f3178c01a81a3035202140a8878304b248c49a880d88163002c0d381a303520f6c2f7804d08b20fec06c825904da359c01980b11b2207ac13c802b1c5a015c03b807b010a338c69f87830f02497c94e929921ba217c2f08e771cfe38e452340b18066020c02e80850f061e0492f8695253216942f08869042239ec671827d097625f42154003808e) (ReplayFast.packedGroup 6 0xd8c14e808110fa230c462802a8103002c2d6808b000e076c976843908b206a40d180d104b2038404081a701ce02541ee84191c1e380c01586af11b5039e0d481a301a2096497684390016076c070809503a90036976800b0352068c068866504b210e40ed808101c200346b38e0f012b178c0734055812a105c02a40d7818e19d204ac05507ba000c00581a30012315c20a840f18d631d463086af0baa025413c802d0092012c6238c4f036632042f680f901ae21b49e9862718fa17f431d92cd0d96321206bd23124be4a2c055843904b2035a07cc00b000601542078c61082a31d42ea83dd012a09e401680090092311c0258c4f036632042f6807f03d6315c63586af034e503c06080f918fa17ec9e9937110da126492f81f905921bd437b87470b861b0425040f98006015404a807f07f102562078c61082a31d462b8c6b0d5e314430090bd269e311443580790d2a025430b897d248209f4276821100ce312a04ac0790fb9015604a81a70352051407c841d0b5a01546df8e2d1c9a070c0f88d9103d600ac0fa8ce308d2024c46a41f1838622940fa8ce2838701c40368d91114a338a02ac0550126070a0edc1a30352076a0e1c00b034606a40e181db84da034202ac1c300160db40d1854506c6152c0d4809301a2034c12c84390cca0384006807100da01bc02a829d288a13f403085d701ce07566ff8e031b02229466a400d834606a4069843901a209640d38a5d001a00ac0ed85d501ce075400241db9c06075635788dc801b487c00641d380d61f2a073c03f03a503866aa8daf007e0382006c1eb01ce234c3ec81f7001a389c72b806b113d03e604a80030016068c0d48009084e03e4026845903a906ce84882d1218905160a28003036631446328c57001631ac80d8e8918f906ce0d981c38116001a0d9c1b300150516005814500e2001c0d9c041012602020a2c0950006002407ccc7518ca17fc0f5800b034e068c0d4842718d60f6c2f7804d08b200ac1fd80d900ae01dc25e825904da31146238c4f08d200ec2d340958006002c21088bf0006108462b80f9028a02520cdc60b00d61a5454141458c1a1c2a07cc0030842106c6308c6b18ca315c004800b0bca068c0d481eb0c2608b41188c5d01f20514365819b18fa1a9c23389ed0b9a06cc37882870cc2198c0e141b38a2e12fc31b8c4702ea312a0cdc6cb19124fdc28b9356828b3174627803f0bc60dc42a781a706b615141b4854b05e6320434587b7101e4f8c84884990366311a07cc2310842000c20d8c61001608b462785e518ba03e46448747028a20443ba80ab0cb2096462384bf0f11051601f85e3271a4f8c21c8499269903e662e8c850e26320202ac0550a9e151429e854b1b32395c71a88a524c10156a59836d06c60a7c02a40ab807e178c94c409598ca31ac63e901b18a102060d181a901a219bc0694055834a03fc52a87d903ee011e2378e26801b3624665846b1b31000e04080ab008e000c0d3835b0352069400680951c4e01540f5822d1aba00cc3868e350d4e05146ff80f900ae01640158cd9020608c49708ddd077a18bc4df414583d6002c0d381a303520f6c22c802b01b2015c03b8259010a33643c2828527fd01560408095001a011c0058003034606a46c2805d028a07c41368803046e036401a8ddd087202143c1878124621a541f392a125c612642ef8054828b02540408d8500ba02ac00580031aba00cc04287810d2a0512073c36d06c64a5204ac00d0156011c00183dd04f210440cd80950512039c20a81931c11039e1ee82790352069c01581e901ce068c2a2853d034a00d404287830f0a48c43ed92cb12fa10542d2827d0b364a8421c80d904b2054415782b1000a0ee423d81da81cf039c6c0428980ba10540c98d8c812b0f740238279012a017402c8cca812b0d8c1ee804704f20db414e80ab0352069c0cd802b03d20c5400680030016104430893730129039e0d181a91aa6039c398815083370034001800b08220f74023827901560db40d183630352015c03e8079053a066ca59809504da08dc06c8439060a00d404287830f0248c434a83e725420a2424c85a50f1208446d243059a6205fc6ec4289806a4a842d285df042236720cdc611272102560cd80951c0624ac01a87868337068c0d48d6d1c2e00cc0a8808504b21e0c06c9231273502560d181a90d4e025412c80d90872039c99087bf0f8220c499d8483010a11ac01a8cd481cf354c6c080b1806621dc9c64095859a354c0a88d80801b020405580470016000c041836d06c6001c00f800d0162039c13c80790822025414e810b259e4ecca59937d14aa18cc64640e7808e02ac0408007001a015c00580030106328401780850f021a5407380771b0a051699087951c69039e1b6836319b2042c0738e350fb20a8c84d4095808e02ac0408007001a02c402b801f0006020c1b6836304f201f403c8411053a042c96f80850f0608dc04a8c9102fe327204ac36906c60c840d281451b02349466583d3088602544668a35051229920a2c19b02fe34c40a28cc0833737646688145888626c2006c057003e389c13c807d00f20032058d29b0872001c02b80810156000c0058411194200bc04287810f0a1a54418879500ae38d435393210906361403b87d88103011c00181a70346020401780310162)) (q (ReplayFast.packedGroup 6 0x20c12046cf8d9e1bca654c6d509260b1a653c2c30645328e10b8ca18762485264fc4950dad327639b82c506e5326601080d2992f1b8c2ae812b23b5324e1d5942695c304ac5704c9187021db2647c1e903d608fa638cc71174503360fe80cd04e9323602080d299130b041924c85875e0e2c1e54c818c5e1b0a63ec3ad284d0f1e1d58343078d31e637082d498eb18442e64c71932630ca149c3af07f1028614980a098cb0d0c1e64c618bda491a62ec2c106e5315e08d82c698a3006c09e4c4f8bce1bca625c3ad078d311e025804905e131165ed8c438dfe30aa620c3ad07f130fe3178244987b4bac03c806d084d30ee007813e98730a8c14f807725d52ffe00c800f01a92f5e1ca86ef0ae21d5a5e5cbd7067a2f2a5ebc33117ed2e5e1c492e0972b148426e4b91881210aa5c4c5eb0bce0bda5c2c1ed03d60a7a5bac5f10ced2dc639c938096df0a3c98c4b6d8b7619da0aec15d02ae00aa42fc73710bd29965328482814302848e94b638dfe2ffa5b0c517098d2d7e249855083ff0e4c09a81fe88c3134c1c981a30aee0b842f0846096a316cc378446188c21cca49cc07d02d51f361d989388f130aec3c44799870a3cd2298c2670f321f3429887ff08952d3e03a8164969b11d4585c52b09b92b1e2af8ac695a711042d64ac7825214442584aa1875e073a545c3af23cd2a0e1d28bda94fb1bfc244850302aa1372532c2ed28bd29762bc945f05da1d5a038c06d00e20a7252bc12923f129562df85c50d1d294e1d783c8948f08fc35d83cc94870aec1904a3f839a01d40e74a2f872204d406481b694534c340e44a2586ce09c2511c6f105f1272e3078706937f01b498649b1892e15424c9c683182925f624b948c92b301bc0b54955875a47a24a9c3af23d124e60ae9402926b0324138492b82be072a494c25104e5247e1bd8740923707ec13a41ff83fe0bc21e7c66b079d2406337827291e707bc44448d58a6a501244fc73904a20dca07bc0f7113d1e8e36e85110f45234e0e7809b10a1233e097813500551f762b787dc919b52240e648c58c7609ca461c43510a121de1b3835906da21da45fc36706b20bca44fc0f5005522660e691fd02d5222615e802a90fb086407b82a088c304bc01540e38a7a153c071846090d306ec43481bc90ef482444c837290d3012406a486783f6090242fc2bf06e51f561c887d490a307340e7807501f920b602683fa900700840b547dd87da116a3eac27305b30b641b947cb85d209d2227c573089d1efe24684c28f2f18bc35e478987660dca269c39309a51e162a3845a8edb193ca29474b84020912399c39303751cc60fd82448e3f0934139470d8092507a385c03322091a3630089528d171554a1e467f8bfe3e0a2f0c0110cfd08ce03f82328117178404541f580ee07d2343c05f25b10bee1c082fa8ccb03c4a37466188f2520232cc391237518e601f90f48c6f046c662406380c64dea319c7330c71184e0d0876c8b5b00fc9c645a78c2a246a12dc06b04b5164601e90908a970e14a1c4533872e14ca269c5731d2113062778636895f01a442f44a1875e4b22170c1a30fa90abe2f882ae83b70b840ed41c38be6070a13cc3dd04f1127e1c79454890715e4a36446d80a642fa22ac1bd29160352227c1bb037a026c9244411842e4c62201c21b0d1a48521fcc75b24710f9e2c5875f0b3d0c561d884ae861f07ec139430d853e0a8c04d9154860b0dec79a42d180ee4c02158c57703790abe025826d04110a5e22784550aa10a262ff80350baa1444285936927c50a1e187834d061908ce30f92410b1a07c686681cc83b7045c14b41d580ba4d4a0e1c051216906ce0379268828b069c0d4868681f313ac38440e78bda4d3204ac1d103b228a2045c2d103f1015637f8634801b01d4081400989b22f62001c00b06da0d8c001800d0116311463580e7012a319430880f9053a0024235939118f900260018055001a025463280e706c6022c1b680f9053a315c6228c51050200241ee81a5028a01f42058c4b161605345cb414586c60db414e81a7035200ac08788c28013315c6228c5105020d8c1b6829d001210446308c710a7a152c0248c47098a127c5ca40f980aa000c0068c7101ce002404a8c65082231841ee8279045a01246278c47219208c462e409581ce00340018c6b0116311402a8c7118ae002400581a70a8a152c0d481a507fa11a44528c5103d603e463083db009a00ac03d8c4b09f2134c59c862f043a086404a8b8481f30ff41f1842481cf003402a842b00aa000c0068c6b18ea315c357808b188a002400581a303520f74073827918a20a0485e935d18c21efc22c87db01b2096415840e780120386026842c812b09f4142828118fa2404628408b80060034045807918ca01546388075189601dc628860b00ae315c0058c6b20364eec4308c7d10363214439861504b609f448d8c8881170154001800d18e2002400585450a7a31ac2cd8591012a109421683dd034a31c42c881a7034606a4317808b18c231c462b80090a7a152c0248869188e131463e849f0d4e307a04ac1a7034606a40d283db009a022e015890903a224d2040c06d119d003604985ad0016069c0d4808b000e4bb422c808103d600ac1ee8233001902060458007034a4bac04580070b5a002c0ed92ed08b203840d4836d034e) (q (ReplayFast.packedGroup 6 0x33fc20b8de7112139361b28235082e0f7411c87390e6e0d742a1853b03d2185c34785cd0be21b0c1e2859b260d379e20b8de7180637e26f3c41706021c847384cff845608d420486951bce083c67f8d7e9bcf08ac11a840915121ce413e8de71b460a0c74d8e4b8c2e1a626f3c235082e300a67fc417032a363a601c7170e2a379a544c6951af636b45448d2d0e2e37543908dbd082e13bc6da8c030e11102611a82390e6a20242048dc11b5a1c746e885f50e2e37543908dbd083a36c491b85d509324f8c25f803d19fd38f63518db50c2e372a204c86b101208d4115823906ca0dac2d38deb1b261024717806b1c7a1bec43092e3064635043e08819087e133c0d98d13030e37aa71ec239045608d443585a71b2620242048e2f0c1601ac7408e3d04221f0440c843f099e392c723c6151c8d392e6c98e792036393a723c7370e0939062d887049c7b08e4740822b1b261ce413e82831cf238c630a86989c3f1ce439b81e907b617dc2e643e58bb2127422083e4881308e439c854d06e2150c29d81e907ba104c70884091d021b4420b85cf0be217d47328e751cfa12741f284411c9d102611c822b046a0f746f587390e6e0d941b581e90df60c8c20485cd0bea1c4c73e44d584fa1a62204cd9306020dbc1b28617053e39e41418409082e2e1c73284d5031e35040d98d128b4f1ce42a683710a8614ec0f485a707ba38c42fb86d11c3d38c639c8e311afe376c30093d3269e37cc34d92d69c630f7439c854d0e6e0dc42a1853b03d238c436885cd0c2e38f438b8e209c7b4f4c38b8e9a9c733a1c9e98e149c6317c42fa88a10c021c746cf48a19142386e38e8e8a8b4f1ce470d8e310d22169c13e8e391c7a360c713934f0c2a1f0a71ece3d1c024d3c3578e289c7b1cdc12d87c1103210fc2678e3d0e2e4fdc7104e3d8baa4d3c33f87170d364b6c7304e399bbe376c2ea867f1bc5169e34885a71bb63e6c9a746918bfe18046c345a78e72228471c86150d221a6c9a78e150b4e389271cc7171c4238fc2ea8e358cfe3982718c7390e6e07a41ed85f70b9a185470f4e2d9afe389e38b8da29c3f387c39087151bf1387e70f841d1bcd387e20e87171ce1386e70d8ddf1c6e4f4c3908e01083a38aa70dce1b1be6387c70c841d0e4239b270fc5d50cfe396270dd3d31c36360c80d8e049c37386c80d8de30e4210747254e1b9afe1c8420e8d8e9c2f17542e98e1c92bb11042ed895d090d37b61c78dec9527097c94c41f1863207c253cca791526195453b4a798ca6194453c4e13871a06da707c60d0c320902704c58b075e0732701c033010937fe02e8084887f182c96a4039888e00e421f4dfb9e0205f47644df5871a33ba61dc01b187537c606382748ea30e3c3a848cd875e23326f6c75d0ea514562b3851523dd247e1c7875d07951d0644b891e887b143436e85610e5e12242be944310ae216441b91eb094e1d0439e834b087a1fea6f4c88710b9379615683be879f0e3c3ad83ce913b211c44e4de18b1e1da2334d0d30dc619a253ec58514f90a2602f82889a07019487645e18346178264fc3a71a05294e1c68a52811700ec04542c5858a327a6eec36d0006191c1ad82769bb300cc0024dd780ea423a186cb850619374e1bd94649b8f0e448eb449b80ea126a64ec1a71939370e0ec81df11d536fe0ef8aaa9b7736ec06c4d2583b2249268ccd191f0a3e5c1418f8a9a33349468c90fe9b77008409f4db786aa0c926d9c019001e03626d7c9050dba244a6d4c5810afa2d0a6d2c5f307f536862c08a3c9b33006400780d09b2b187c2e642e388b20b8a6c8c3950ead36361af835505e53626010801301a9361608c813e9adf07a46b74d818af21d5a6bec7bb048502562c780949a8f123c6a34789834a1e226bcc3e10b9216fc38384f69aeb233c0dd477185061dc26b9c3e10b9216fc38384fc9adf07b41394d6d8c8e000a22ac579243a026c22a4d698baa525a3b8c6050ee1359e1ca8a5c9acb1bfc8364d5f9052201204ac09503be28726aec7770e55356e0ec8a3c8ddb0e5437687569ab315d422d49b1857a0dac15f89b09a7307a469c4c47988e03626a9c0c10055351e15e94009a8716e42e3867c888b16c422246318dba18c269fc093021d34e60f5823c953b0364088482d83b207840ef8a9c85c717bc41642d985c60b6269ac36706b20be2698c07500ee290a5f0c5590aae2f82444d20911120dca692c2850502444268cc28b228934562de85b10de10ac606282b0946707640f08a329a2302f40884d0d8a261caa401c019100518c632a83850c61342e1c287a29a0f15cc2994d038b0a05540e24d018b9216dc37b4cf9968a07445784cf389b24072671c5f50de5308636586f30b6249725e0cce318422f02671c6df19c533be2b981bc99d30d0c1a282c6926b07f449a40fb8022003c07d46d38da60b1a673d1f5254d23362c688cc95c3049c5704ce38dba2eea66ec0a724391cfe328873e99b30a2c881437786ee0b5266ac37b0e85331e8068cc68da3186c36848c38a82230a668c3a717b5333e124837d0f1d332e1c6908c8e7f1b7c39f4cc787021d12662c0110042050a165d45f2916050a132c7c70f1e0b2c1324cc187320dca65fc2710c7617c433a4cb98dfe140c3934cb58ade1544658c451099530863708c2090ab0e9442a4cad8c42) (ReplayFast.packedGroup 6 0x352403a83e888031e0494e936b087d0c0e02e93210e6e1cd4388830287d30174157809b1d0e499c346811510e2346c99d93d085ff08449ae8e1f03aa09f4300805d27c2002439b87350c2a0fa420093cb0d220bfc18087110f8622441578ce3196d224639b873519c63a2a3e1c5f70e721cd417581fb1d1632dc22c867c85ff0844004860100ba4f849ae8e1f0c2a0fa40ea827d08021a44435929d05fd1a4602e93cb05fa33c47308cbb0d5e02140188d1f05d20abc04c868d10d64a7421f84cf029e353c03a92688803180439b87350f024cec94e8871087e040434d86270dfe174c1f28ea087d3387c30a86170e6e1cd471f87111c760f961758ce28607338c74b43018d561a3217fc6ff087d0b3601a8dfe8423002411b800118ee364c02e8dc11c9e084473c93210d4e1f04166933b04b2021401a80311c22344c174846c8423002411b800118ee393c6c9821105fe01e430b92411c3e10b427681791a810bfe11b80011c5e0c0470f806705fe3a02180c2371c5e000463b81e90b7e185474088611a820bfc029910500ea00bc0188cab2612344a17fce2f18ee384401a91048423364c6e0873906de0d9414e8ce50d32229430b8e2e80cf1cdc3828707099e0bf410840098012000412140098c5607a42f5869100ce0fa400487390e6e387c2e682ff1c0200d439b83010e0a13bc0cb8e2a8603361c02e8e3f0f0e4e1a17fc2ff06020dac1b2832307ca18bc1de8da686030dbc1b28dd51b4618bc52a829f08023a6a17fc73706ba0d9439a87050e0e133c17e82110c5e0bfc6d34211a66e10fa033c21107d200040f48c770bd6019c6298c5b06de0d941b5860f0c1a0c8c643829f060231fa033c7390e6e173462d8c530e720c0c31780668d231ce439b83dd18e9181638e8e5c8b4f17dc39b8735041d135638e8c82893b1c5c64344138e6a1c446018df709763452204c3bd1bf90fa6000824303d217ac3158dad1afe1ce41b7873706ca17341f4829f1be61006141898a87d3295435c8dfc86070dbc1b2868105060a7c4c5421180021884121420f89761bc2033c68f18fd00261b58365064200042a185490486083c10886290c1a184427e8009077a3a92004c36506d60c84033800906de0d9414f8db51b0e38dc180c30105062e2a004c36f06ca0a7c1f48d27060600221f4c30107d235245c582831a590fa6180800880cf0dbc1b2829f06d60c846d68d7f1a5e377c6f9830909b2019a108c1e906d60d941908001048617ac10787390e6e173412183dd06d60d94190862f04220ef46d38ea507cb0c044d543bd86ba0d9439a82ff878a1d8a108cd7f1a5e377c4308df8841f1cdc4e5420d9bbe1c7471d406785062e1a031c82d00c6075c0e88acc80c72cac0ee8aa4800308e400080631c5e105c1064063800208e42048695046a37ac1158d931b82019c6a0929d00d6182c12d8635087e4c84031827d05fa229c267935b1cf1083611c822b046a00046e0841307ba102434a8deb1b261ce41b7854d06e2150c1b2853b03d2393414f8e790c0a0a0c107820d06021b44740420d9cf238447328dc10a7615242f885f51cea39f4261849d0d421af45cd40678e72019c93c82ff264217e410684d51cf10006204929d0d2a08d4115873906ca0dac54485a710da48c40008321077a18049ae83e904221cdc2a185491a5e330c69e806d0802353c1f28d3709f201ac38793210c2a35221f2c7390a9a0dc42a1853b03d20f7430d86d11c3e17c42fa8d331a8a352c1f28d3a880334f42a185490df60c049b684fb041e34dc14180e91a910fa61f48d2f0802353c1808635082e34da200c4171a6e01ac12d843f264209f4267935b1a910fa630087390423019c93c934104224c846f98df904fa38c21dec22b06d60d9411a80010642102494e87371a4e0ef43488d8700d212bc20392d91b46133c387861511210006115823508122a242d3886d246200042fc860107d21a42000c22b046a102454486950e6e0004200935d27c20bf445387c30c3613d438747c3a53a1a5499093e105fa084413e87090e72133c20387c2914f102434a9321253a08d45358cd31be639344538dde94d7102434a932125c633c474d8e4d1c7e4a74453c43f099e024c6eb4401800208ac204929d077a361c20392d9099e229c7238400914f361c448cd9b08ce362a200c22b046a38b21dec22b046a35fc2048a890b4e21b491883bd1c4d0fa61b58365045608d41de832307ba011439c87370a7615240f48e1f0b9a360c2fa82011b3e164467d81b3022a13b481043bd87ba1ce42a683710a8614ec0f4861b082e1b4470f8d8f0be217d46c18d8b1b2e0f946cf4001912210344488001045608d42048a890b4e21b491886950e720ef403583e908020a0c3e1ce311c6d10060358cff041e0bf40ca81871c56342427781b287d30dbc39b836504fa0a7c107861505fa387c3878e0109de17549f18e2b09320fa49a58d0924ae38ea1dec22b046a33fc44884091512169c43787db008a1ce41b78365080209f414f8615077a1f0c1594401914e361c67f835d06ca0f140328ccd012603fc1de816114de100453548a7914e33fa448c22b046a224467f8e531c4d229e0378195030e363c67d81b32496150c1b2853b0126145c46988a701b5394e0358de78e2e38fa67fcddf00d635fa448c22b046a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194234935e8003014c00480011c5100260f48009051217d40008229045a393c3028de28003014c0048229045a07a403385f50512377c71780011c02387c30e8de6800307a400480670bea0a24116800107c6109a033c067001208a4116800103d203e410182110c3e0a2470f85cf059a0bac354862710da48c41068ddb02fe34ca175ce111a8200d4220805b10f50b3603f861f21ce10b2108c06700a6002411481911bbd083601a8f808407014c004822903d2084410185f70419080e10880f900ce002411482cd0be2080c1008def1c2a371474588a110da48c4346859102fe126468b930f1a890b361088053001208a40f4820d841a0a2639c873707ba3652108c053001208b439c873703d238bc73a83dd0c3e0a2207cc06700a60024114822d00021ce439b81e90bf2387c07c82111c5e39d41ee82898be21732108c009045a08a402980670bf2387c00081e901f21ce439b82110be20a22108ce1b1bdd03e607c86ad0d52370207cc5f90e721cdc10880f90e960a262e683dd084d08466ed8e110e3a387207cc54d0a76191c22d85f90b4a16ac01a84412542203443c8657042217f41448e3b1bee3a8407c872109d639ba144c6df176d08466f58e2f00fe065c0bf8e6521ce3502033c053001208a411680010e721cdc0f48c7718be319c1ee861f04221732029c0530002019c6318009045a31dc2ff822918be1cdc39a82890e3a320c6458ce30de20bbc1de849918921a6c9b84289801208b4000805318ee08a462f82118bea1352033c009045a00040298c770452317c70f861d0939014e004822d0452014c6f583fd0e6e150c2a480671cfa1c4c74080f9241613bc0bf8d4080cf002411682291bd61cdc39a8ce305de062c68940538012014c70f861d00ce1c7439087171ce2169c75040678012014c70f861d0452104c6fc40538bfe017c004822900ce376c9df8053269d019e033800904220a241668e6f02fe352c38b8ea109de03e2166c009059a0bbc144818b02fe343c67a84c10e2e347a166c7370e6a338a108c0671c3a065c0c5817f1c1a341469984bf24ad019e004822900ce1c746ed4067801208a402f8035277a019a07cc7372785019e2ff934f0e3a014e34d84088013002410880671af6014c6c180f91b0e0bac436923105990bae2ea867f1b150b3603382110002314c0298d8300120c0c6cf859119f6013c346849905d2050c08a81791a4d03e607c8d8f0606367c16687111b450b3639b82cc81f30f7439c854d06e2150c29d81e90e2a368c36885f501f1014e03380090422014c6c3854307b607a42fb853b0e7215341b886d11b460c0c3888d9e80a700040338c53001235ec108823707fa014c21540f98e36367a029cd8b0606367c2e9805f1c3e014c910867f1b3621ac4388615253a4cec6d184af010a349c0188cfb05d212f498740a9855e0442033c0a910d61a54000800900ce316c108830319061c4438d8c8718e603e417e831d2672313207cc73701f247dc633928318fd02a6000800900ce316c108860105d60c0c0548c8285d71abc63742cd8c3613ac382406780120c0c10882eb0d2a21ac166800907ca0bfc18087c1267601749e586010e721cd470b86270d36019c3888cb708023a2a033c21105d61a5443582cd0c02189c34d805d00120f9417f880b06021f0499d93cb103210fc26780670d221c2430a83411c720abc65946918e721cd404c8cbb080309b45ba40678e721a3c0338e9a85ff01741818dd10e220bfc0338dd487cb0844166805d0012387c18183e505fe37421f2c00904220bac3e0933b0d2a21ac1668303103210fc267805d27960c0410883e5042200241a087c30e12174c3888e3487cb0f9433f85d3196e0abc74543e59caa0abc65242cd85d61a5443587bd2462084430080090e6e1cd4166869107ca387c2fb83db0e7215341b885430a7607a420085d31c7639bc36887151d411a4618186911b6236f49bc8dd08d23385c3008691006a4f8c9a793d30602144434d8e6d1c5632f473446919c3a1c6c706468d8baa4e2a166c2eb0d2a21ac1088601001207a418182cd07b617dc70f84010ba6103c71d44018802189c3578e3c88031ce42a683710a8614ec7148e5d0da24ac2166c00906060bac34a886b0f824cec1088e170c02189c1668db10d5e3812175c0090e6e1cd41f2800904220bac200868d10e24cec166805d00120844175840110e24cec435929d26424d7430093e105fa075413e8e1919ae1a449a08d3300ea2244700843f099e49a404280311a09224639c8e4a8d23386439c8e311c411a3670b805d264218049f082fd03aa09f4313869b0d221c44448803503aa0aac6ff878324621a349c548918e6e38848fb8e188d23040474b468d8e6a1b8436e8bfd068a2f22200c60100ba4f8417e873706063744388871b1baa36f438380f905fe36d2181c7370e6a0f92175c21100121ce42a6873706e2150c29d873503d20f6c2fb82eb08021b446ea87110605100670f805d0e6e1cd46da82ff06070f946e842ff8ba61c446ea86151b9648846dc42eb80ba0844300800926420bfc72c86af06060bac1748e971a36174c01883e98c4e4ed46ff430380ba4c849ae8ceb0bee0f6c30093e105fa1ce42a683710a8614ec0f483031d361b4471b8401279632cc1578e870d1a21ac94e843f029e) (ReplayFast.packedGroup 6 0x14640b540379216169c01b81ad23f5011e1c585d302de16542cb875d0ebe17142db890b018e19d40d6849d034a0d8c02383c4835b0dbc448404782de0f043af875d0b8a16dc2e985970b2a242c0638675120a0f741ed804710f2485497e849d046207d421340478ba614642e9816f0b2a1d7c3ae85971216031c8f888ef008e0d0c45040478b7e1724382801f004a241408185c50b6e19d404c887113e6011c3418e9b23f505be2df83dd0052007c2e483e102de14d40d6838b190a0f2c1d5870702ca13f449d41ad82de15ac2b385b70b921bc448283dd0ada15a42e2801707b6009433e80d90d7e1a3447591971eca47548c791d908ce110c21f89ee82df167c2c48215114200a40d6861b003e05bc2df85c90e0a41f43f942158ba606b4101838f07560f2419f851b1a0107de0fb88b4835b06b41f3870f123207444a241f783a222ea032c90507ba38dc0328e28808f24141ee87d903ee011c72b41ad92661c3c2e285b70052007c00b80250b3e16242c5816712be19d449d80d90d1a3d94807907f035a085249dc5bf0b921c141c591af07960eac49d495f8b8a16dc1ef83db0b4e117433b80c711cd24ce38785d30052005c28d813e8e1f239c499943f23e217142db8679093e1a340d185bf0b9248ec1b283ab23f6162438788a1013124ee45087f29267241431786c08fe7007c2df924f004a040c48283dd23be466c8438f9f0fe6447a498c55d091204ac33449258dba3d82489c4210221243e0eb89449217007c00391fb06ba0dbc0008270920f040c0874905920a2952481c90313c924162c888e6920711e44f94575871215d247fc1e1139123f62ea803f21a123de0ef89188b5703cc2d548ef921e074449d48eb8b8a16dc33b8569114f1a348d848a5890612fca2f48a193561bfc5014891800209ca43dc5c50b6e0e6c8ca945f0cf249ec3ab487980020dbc1ae82728317062c7d3487192f2193c4c2484b86f61db240cc1e11a4920361ef83db08b6104a405c81f10b91f2e40e86608adf15642ab89de899715bc26547c38b6e172437984d30de117de15891950bed19be37091f8819f0f7c1ed866f019d1d3e0148017072e1d3a3e0c3df07b615dc062845c8e9f030c6838143036d1c4e3e590e88d8f11eca1946858eb619b43be4607868a0f322fbc679286d06fe1cd81be8aeb0cfc84a44af8aee5172231c6dd08770dec900420d8e6a068c2bc91fa83c7078c106812c87a3461c2238f5c841b13fc2b385710ade14ec29e83df096a0832190c2bb067e0eac190420d8b8a16dc00b802507a2118c10681ad0876036433e8f6503be282432a8962841b242c489820d11de17dc48184a588f22132231c3d10b8a16dc2318913041a19f44778655201d118e21d81df09490f464ea81df11fd08360a3843b0c0d04b60f185bf07ba00a400f80170b9204fc1e88ff1041a12bc21d856908c614640b38fb1025a0e2c1e587050756406426c89ab029624ca096c12d03ba2492231cffb08c610ec1ee8ff10b8a16fc64288350d22119c34c901288c70f6c7f48017004a034c7a0844311a110ee0a381df03ba32144dd420d87a200a400b813f0876241423181471216078447e83af1b5e08341e5443b8052005c09f843b08c6077c25285750dba2822252c963002e00944ea80d9015a3d02231c3db1fd217142db856b0ad23fec33e900f08821b744ef443b87b63fa42e285b703be27d42b585691ff619f44e88441201d0f462e285b7002e00942318685035a0f44252895f03be27d42b585690cfa27e44e880d908750f4634281ad002e0f6c0128f5301b215a40ef83d08d0b17142db83db120a23bc25281870256458447b834511fa0784485856b0ad2244c33e88ff0caa463a231c463095f12bc0a38607921632140f088fc895f15ac6d74463825224140ee81d1136e321449843d1825227d2106c5750b6e005c0128fb707321d3c1ca88ef01b223dc0958fc1201e098c7a041e383c647ec10685d2842b241c0a688ea841b068c0d281470a360f6c71181a3034a00a400b813f1a42129449881d11209078e0f187350dba286a0f1c5d313fe0f6c71280011aee00fc2ef81e30592431410641e3934200046bb81e307b638942ef83dd1c8617142df83d10052007c2e482cf1bfa145c10687051012203c7528695253a181c36384af109635440b5831905fa369c0358215214609f434286991d3d033e2bb80cf08c51c0642c85928da31b44096c1d702591b4649281dd11d5174e47383dd07b6174a30dc56b0e6a0f7c1f0861a8d2307744d9461b834a186a346ca1b0d1a276432a89668d1b193c328895689c70ebc2714657875a4aba30ec58b0ada167230dc58b0aa117e613185f88c0b11bc4f641479b86051a2fcc44712ad17de2bf89028ba7024c21245ab876a073a2d3c5692905169623389f289d316542cb855089ab13a426a459187ba0f6ca5544d58b7e1724382449d8b2e16548fd446b87120f2a21fc6dd13a1104e20989cd08fe27b2209c47908fa2762204c70101f9038602080e0880318ec31f82a287cb16c42dd867886e3175c3134303871a3a32180c3850ca215643a142ff871a113a175c5dd15250b362b3859a85130f341e2838f0ec108462eb867e841b00fc9f142038ad637b207cc46908ce33aa033c6010d5e0fa2032c46b19b5014e22189cc8013)) (q (ReplayFast.packedGroup 6 0x5c37645c9802e23ca2e2c017111116fe00b88ce82bb005c0ae4461802e118207bc01701ed16de00b8876889f005c227430d802e0c3209dc0170275169e00b865e8b4b005ca444591802e51fa2b7c0172491135600b940e8937005c24d449d802e4b9a237c0170dd5111e00b85cc8057005c0154009a686002221fc759114a485a209c06924411026244855d0cd10f861f0840916aa193c5ac44098caa19445d943e1976a2d6c3298bc487bf17941ef43d180020f446ab8c9b04c637121efc6bb0ced0f760008d56841f1cdc39a85f3041d07d60fa8e5487a300041ee83d11ad50f7612f825d195d0f6e14c810e87a3098464a43c998262e843418c2c877b04648fe835503750d8e0d2856d21b64d640e642f3802e09dc139809b24a50bc61c380ad241d08ae1b3835905e1085612e87b4841b005c05b8d5283ef005c05e92f483c74a5c75781711d9105be00b85f10275051600b8145000d04b60099330806f1b2c6534017802e239a014c3b50f71007e2c685aa802f024c00b8a0f003e23fa00bc01f0ba6005c30d80290b2a08343684029802e17142db812d23e21f04a1b85910cf1005e1ee83db084e174c28d8037002e00a42cf856d025b174c00f812d0da100a600f858b121e2722012c53b0a86167a00bc5b70b921bc42e9801f0052005c012859702de12741b5835d00021d8c17986bb028604440d685a7268d05be00f81a503461b42096c905003e16dc1ee85c90a36162c30d86f10b3e15b448c869103c647748cc8467237100de00f859103ee04b401b861b0ec504b60fb812d141e164448283dd07b6109c118810f01e605bc8db88f70f82104a0b7c11107ba0f6c10a9141226a44b40b78efc842b085420980c511ed085600f910f050607844ba412d83ee24142e985b707ba17241ed851b0b16186c213859f0de208c42b6812d23ba46648dc911d2036457a0fbc591003e24142e285b707ba0f6c0fb8215141e109c11886d123e21f0433c94370d1a455c8ea91b12232406c8cb4215803e20620fbc5d30b22007c0fb8a0f0b2a1b44106876283ef164400f8de082df00d446040378ed2007e01b8a0f003e23da023c387035d007e02388e7003e17142db943f232a19d402388e70186246c3a741479f1a33648ae40cf875a485201cc0c304e1007e4738037141e051c02389050b7e0f742e483db02de030c91387c30e9e135c29a87070a26007c6bc88a1237a46248a391c1238a3d7c2ef803901321aec211401f806e283c023816f0e9e135c06192270a6a144c70981231a0e051c067838b120a0f74014801f0a3a35cc088814902ca020c21083af0d7a0f1432383290ade06643cd91eb13fe42ec50d416f806e23dc5074147808e2414336875b0d7d03e6289859280cb0eb43e240538ec2332a023c8e7008e00dc507943f11ed011e2e285b707ba005c1ed802500ca014c33c8147084e011c002822b012603540b7821503ee46047ab80f9227108564828f5b227a09841de41f78d3a23720b7c90507ba0f6c8c891ab230646948858d692275011e2e285b700a619e403281f7042a051c032804702de25bc12f913882df011c0298065120a05bc1b1913c877b24141ed9185002e00944ab8447012603547ad436384be1aac4b3416f808e0f741ed8147084e014c032869d12ce098c12f8f4f225e4c2c3028f88808f0f6c2e285b700a619e403291830bc6051c8d2890523560f748c8800b03ee109c211804702de46b43a491fb06c6459c38b84d501310d8e0fb8749028e17142db80530cf201948d2890523560e3c1ed83dd0846005c2e48025272e06ec89d80d9279e3d620b7c71d22ce08bc89d94972215051e0298065006e283c0b783db07ba10942e285b70cf2005c012809301aa051a10ac01707b60094a1b91b101b20f4410a8f5c82df239c21085c50b6e014c33c8037003e1724012816f071a043c0fb945f041a15e43ab887b272e1634970810283ef014c0fb80370ec107de2e285b700a619e403288a70b8a16dc33c87510efa15c43038d0082df005c01280d91225051e289890507b645fc8cf913723423d5407cc5db0071014e317805280cb00dc4818a0e80a724142e285b70d821af43ad867c808f24141ee80651cb238a40238cdf08de27ca023c0650e6a17142db853b07b60f7c023845b0cee014c1ee8e29120a396430183db1c0a000400287350b8a16dc29d83df08b619dc34d843906ba16fc2e4802508123a3435d88fd1c9d019639a85c50b6e14ec1ed83df008e116c33b890507ba0dbc1ae83650b7e172401289f300ca014c2048e8d053e0f1435d822f084d014e1ed83df0a76117422d87c100a5019648280f900c9014e1ae8365006e0f2c35d81470a860d941ee83db039e04142134047920a0f7439a8037141e17142db801707b6009433e804701aa05bc7198e871c2a3954657846700a505be00b802501aa000439a83db02de07dc0028e050bf2329210ac26312ad07de23c88d0808f00dc5078591008d07d6000800504be36e20b7c9ef139a19544ad40478b8a1cd42db867d0a7620343468e54806f24142e285b707ba174c0b7875f0eba165c2ca80370cee169c346800b23f638cc74385a51ca900de023838b120a174c0b785950b2e1d743af85c50b6e00a400f8025006e191c33a800323c647ec1b283bd03ee382442892150632) (q (ReplayFast.packedGroup 6 0x34405783ad073a26744b5898707020adc124832f0ffa1fd447188af0fca152c16a89e1024e50fc48a4261815e0ebc4a04227815e0ebc4a08a17015e0eb44c3896b049226741be80d1044e0eb44c3896b0552284c01381d903a2282c48a843f0595089e1d589a7065a052c013801d075e059415b819f073a34ac11387e105aa0744091945f122909763408147050a0a0c7c340d192d622442e580af0756170438386d906aa03443a98571133a1b844fd40d1875e0eac1d686d90406282c1ce85c70b8207ac3ad83c125e626744d38a131282261c1be82b7065e0aa40cf8581049244a487e91271b560d4c14583090f5e0712057c0af0e6a285c05791e90b72172c39a86f312d60d741e580d10ec21a6c12e86df1339097639a85c703d607a46b88d9f1ba2097412f8cb71d16350c1ef843908b239f470e81f58c0223f2068c0af06ba0f2c4b591e90b72172c05787350de6153429d85c70ebe19dc28a826101a2284422d81f507da1ab43918dd08a2b16e42e587350de6150c29d8e8b0df21c8a068c5b90b961cd437981e90ca2240c6b8825f1ba102be0f681ef015e0e3c1b9890b06ea0342264c09303d607a41204375868a098e0498d3881a302bc4528015004600740f681ef071e0dcc00380d90a7a000c32387570a9e16e42e586f707da3562057c5b90b960dd428a80d1015e1fcc1c4838d07861bcc40682630476191c36190171142049c45a890c84c72034323872304c6194448186c3083e108426442639222098c2b381d1127a162c2cf47f3815e03441ba8647002a07b400e81ef00460dcc29e81a30a9e001c06c845b0fe607a40d1880d003a0694013834302ca21ec12f8cf702e2348a43dccfd02e234a23f9c5b9002a009c2e581ef03d20fb409f8a22815f07b40f787f3071202bc1b947f381a214541ba85b903d600540f6801d0b9607bc3f98373000e242c3798105053a52544448dcf1b3a0a0467647f38c8e0f0c3f9823b0d85203600a802702791fce1e189650b72172c379888922be1aac11d91d081a325ac06883c484c724440ef8a0684c30984508865313b5098632a865113ad034628a837507120e3450b86510b96323c6278819002a07a4011890304c2024c06842618fe6098c13090ac8fe73d3412f8f508a2b0dd428a880d071a0e242dc8015004e172c0f492e50de61fcc444887b1f82097c7ed487b90f6097c0c28ee290f7061477e47f383d2457c87d87f3202d203628a83ca8fe7097c43d451583da07bc28a83730a2a0f140d181a5002a0074013834325ca05949484723901a1b7c3f943758006482445983750a2b0f0c69c4375879a0e341c485c70b72005401385cb027a1c8c379837511ea244c1a185150ea219f480581851e65145647c801d004e0594474814b1da606147d6437587121c8c013838d002a04f41e6832906ea07ac0f48241068623fc28a88ed0b8e16e40f581ed003a008c0e888c70cee350c35a8569053e0f9c081810f116d231e09385b90b961bcc00a802320163f54463825d11bd14562dc85cb0de6009c00a813d0b8e0074011899b129607444908e090ea205ac33e80d9132214540568925132923fe0138015027a171c2dc81e90046074447f892112961d4433e80d9132202b47a548ff8b72172c37981e9024e3efc7de88c71a851c8e0f581e90e4609023a2c0f305391c8e1e68329071a0e241ba85b903d6172c31086f3068623fc499891903be244447c85590e8a144c454911d0eee1c8a47fc99711fe242450389a5024e159415b8cc69267077c47a491983be244a459c00324120e241c68093116523b6476896910f625342b282b70dbe331a46fc0d91e79231e0e881df11fe1d4436f893c916716e400a80270b9607a401180d11166231c45e92e50de6237c0938f3f1f7e09747ec49138dbe2442487ca070ca22582485c015003a008c0d180d1000d24160f681ef071635bc6b683729207266436f8a1091ff265c36f8a0691bf237c36f88c691ef0ebc1c7920891e7061c75348ef91de06240c981951d5d23be4778f01030e3ada477c191030a3f7a475c8eb11de05e40c28fa691df23ac75b81711d9923ae0c4819302fa3a9a473c19102f2412a46ec9c511a3077448a48cf8b16007401193ab039a0ed407e48cd872e035245dc5c70b72478c1cb86751add22d6488865111d9229e0cf8587085e49da452c1a30e6a0e6c904489191222672450c99b0ca22662448c6df142d22264a586df12d121ee4a5812711d921de2c08587182921c6053921d122920663178c8e901b266c37089f68fe71b744ca47d9856e4e223e1c47b22ed1f0630893d48f73085c93847b594f22914526864f149d0c3651b847914690a8e1518b8501ed06b6000836f035a09c435b830c81a7006400780d28f370ebc48f477d8e5e15743fb47518b1617c23a7c3b525911d261da80f303911c3e1da868c8ddb0a9c95346eb871a15b4183869103751b460e78a3f089d1b2e37084aa8d23382432f84a082df0934922829d240e05bc138468d8b164b2400b81cc8cd30e543a9465f8136012400b461b839e18161aa81bc8bf315ac2c5839b03760c1ca4592c9039a026c00b45f18ad2167a0cdc61510121a5494e819b0b86499213fc04d05c60fec2f98756813f18f404f8436802f005c13f42ff802e0bfa2efc0171199174e00b8d748b9b) (ReplayFast.packedGroup 6 0x16961cb80c3240d16462b587568b0307dc7b780a48adf162c26ac15d0399126e1bc8de4877b068c1de855088ab0e6c22a446f805604f40a180b919dd11861cb81bc82df03cc1504015802a05ba111c0150445113e00a865e888f005438743c1802a1a321b1c0150d210bfe00a86d085e7005437542a3802a0bca0fbc01503ed083600a820c802f005400b428b802a0bfa142c0150bbd0a0600a858084c300542e64227802a16fa0aec01502b907d600a846081ef005407b41ef802a113a0f6c0150b4d07ae00a85a483d300542c841ad802a15ba06bc01509a9035600a849a815f00542374039802a111a015c0150055009e3c68752803b14d40e640158d02238c00e81ef01ae0054471858f015e07b40f480390b8e16e406a802707260ac433e9157116a22da013c5b90b961bcc013915e81ab163c0578764804f07840d689c0802b1a0406b80af044e005446c81ed03d200e4142828a802b1a0400a801d815e0072011c62f294d00761428281138a0a9c4c3401581ae15b40b680af05020964130862f0b82035c34080af0ada162c2cf828104b2172c38282610d36436c0f785b903d600540f6801d004e07a40118c8f0482107499588630de2035421c88cf02d60d041d981430e46214415186b703ea0d8c87b90c721e242642ed803d0ced0d8e12f8099231644548e4860911f907d60f581e9200e3efc7e381f51fcd089e0f7868101ae089c2b6858b078219b41b181bb103205b4450834111110d8e0f780d70d020e4c336858b0e0e22842dc85cb07261bcc2b6928910f63f641b187230a8e32c2383c0d70ada1a042c5859f0b7207bc2e583930de60d741aa866d07821a6c0d181eb002a07b401381e90046048c944887b08720d8c2a3809f08a232d44288723054642b4880915322561ae401d85dd229a19de30090d086c715b42c5835d06aa068c01385cb0aa20d8c99584968cdb024c1e081e903d622ea1e0c0d70d0207bc057858b0ada1d8c2cf4227815e171c2dc82270e0e19dc44c876b22ad089e0f581e90c5e090404988d883df1a0406b80af03d607a4452839b044e0ecc0f7866d078107be06b8227243a07bc0f5801503d2008c33580d5118e529a145c28b1371231e3178226917718bc1204681815e27140eb89408bef03140884227844e22921e0c62f047d06b636f898c81af234406b81ef118d035e46880d7119202be05782590501035e46e81eb03da07a4057838b04e6035c52380af0716035c0d6827d0d0200740118907015e0e2c06b88bb0bee0f040d6827d0b8e170411d86990d8122ee0f480af03da0e2c13981eb06ca0f2c35d94a68d0307ac0f488dd015e22ec1d785f7071632142a1887901ae2a8435d8680918f02bc4e248bd8b164ca245dc1ed03d24ea405748b583c222d245bc94f138219544d648b5940e258432a89d291670e4c15848a78ca211f42ac91ec91430054013932b028522664878a04912f159c28d85989123156487c90d291130074013816b119d21ee2b68015004606ec46692888d9f0ed4131463b8d8218ec361416d8a3205b2102c2050b9101161218045047d186630c8299263d0b7616e86ce90e31d1c073480d8582515a3fec5c30cf11fd6431813e8fe71cbc32788a68fc3156436f8897100d1f3e19d86df0db615c23dcc39b1b0118160e581c90a6a18123d7c4bd05c51d16009800f02d50c4618c83110241088e0d384d51bb905be1d8824d053a088c39a839902de13540d38c5c82df0e6439a83b1049a3774883816e8e7f3f7c0b98f008e0f07bc45d42f18ac60bc22fcc8a50bf11be61c58c4a86df0d841b7409f88a6027a2e9c0011ad509961be82648b6f28fc44c45818726174a1b4c369136115c61be873e8a2b0cd45b142d980020b621b7c36f0b6d13261d583f885870b0c36b445b873219cc87941ef899207ba0d6c015004e261c74683ad035a15c20f7c39908b607ba264c3990b010a060f481ed12d6238c01c828111b907be0f681ef044e098a140c38b1ade0a0447185150d761322340c105048114560f481ed11c600e4642868085030e2c28a80d711c5097612e8f9d0502446a131c735198100e61cb803881af171c2dc81ed03d209c406b8d6e844f14544e283550a2a238c2e385b904c623448ca82b1044e19e41d886f884c70d5413183b111a2145447185c70b72465415886790df319b437c426383ba1be419488e304c6465448a426386aa238c13182b11229098e1aa826312d627841bc92a710021f1c383865314251c1e438946884c7238c2e385b9130207744788579243a517c8ca82b1014e048c13189470cf225dc194875714ba194c36c834f12e11be613188e28a2b1cd42fb851511c60f0413145f7920a02ba28ac38f0bee1454340c94103a224522fbc8e30b8e16e42fb466d94ba0d1a2c0c66d1add15c61d689048a9f0bb41a3454b87620c9a28ac1a50e6a23da1c1c2490d061f3c1c1400988d2002222dcd6d1add10fe1a087b88847162c0e643758aba1b74281874086a714642d042cd859a159c56d4309856e325a16ac50b0dfe1c9a145c961054e25fa142c1eb03da0ed43a24283884a08ec21141bf8af206fa130c8c9117a0ab446d4227844e251c4b982ad1301089e113894f05562592113c2a7055226f2057c0af06ea238a068c6b5215502be05783ab134e09840cf82270e5e)))) (q (q (ReplayFast.packedGroup 6 0x155c60340f581ea356a286c50d08fe155c36e864f254622a445588ad1072207c41d85930a52149c22594490d1522460ec8a388fe729ec23c8a8088df15fc23c889081eb1634452839708de0ed412681cf039a03d449a81ea88df2294453858d075e07340ac84e308de22d43f9446f875e28fc1cb80fd11a600442378e12916b16341d781cd02b228fc0d28a2f093a234c9138e130a760b6a453c1e114e10c26196830889b7136c33048a583be28aa115c22b23960bda450c1fb23fe09d43a388be9133076ca0c87b90ffb16d43fe421b84360902444c01b001e050a43dc021022e4f6a152c2a5055e1ee22a5c51318550896112854a90eb0fb428d842490cb0ed42fc48518ca651a241bc0c9005519f6288867c904b1a0c99148198ce2198c01c43778dc204ac1bb480b8762511a402c3ad0ec248ea3fccc4317a91fde06992ea88bf0fc422f47f3875e1f1224dc56d0935039607288648b5f03942d7477381ca1dca380c3970e011f361d6838b049a4d8c81146f98df208c4067478d87261c02132d1eb0e5e3354952852504c91d0e1d08ba08e5b0e14453444da4520b8497b80bb02ba1132391c5130e1f0cec3f046db8a221b7436d8e928e0315b418381bb00921bce1d9856f01364b22365d45f089e4872346c3ab06861f12342c5790d091a0653283cc8cfb04ac36545df8ad20f9a252c75f0605039607281df0bbd0f6619f8b96826f12a40e740e581ca04dc50643d7875e163425284e2819702ec065802a826f144c09b43d5809a4be21e9c58d091615cc0d181cb039e186c0f5836527ad0c861cb918c860b163425481cb07b2186a09bc0e5141a0c842ab89e3122e04dc18283d714310c861ea891707a60c82302c58d09c60ebc90e945f094b113c0e643d383b2250c1e988e4887715e424586ef02722d821ecc0b303d50f5609b8a00860b0c1450043338afe1292182c5df03b2250c2ac88e502c226a42c685ab13120e941e989c7060a0ccc4fe8d0709a625b44cf82a70dbe10ea1e9d43f13c6039450683d307b216341d784e305fe073451f89f101ba27f40ac81f708f20f54709868110491736a1682a719cd11ce2498159025e4f1a1ebd46111c90f561ea83d70afe11ca2c0c47d0b25136e40e8700895b1814254c0ef01d600aa226c3b501ee0722224c381076615cc0e481cf02ae15040fb85810dd50e060779476826f245c1c085df095204dc190c1e1138d04de1c6814d029204dc0dd85730d1a24ba09bc149029a15f41e983d7026e1134a1f8321125e249c2b98557244e029c33e84490b250c860a4814d026e053c9ec8321051627f209bc38d026e012449781bd075e0072226c149029a053c22693d9117111264058448889b0c8414588d68643052400d807900ee01b422681430642268a226c17907a60f5478484bd1e250e0625485df122e07641ea83d90afa136c916885b108247ac40e81e10702271c37989e3243a029ca45945f073615e41ea83d90afa136c420881d099e03941e983d70aae1134323875725f249ec7058e0709590e061e983d7070224bc49f8923117215cc2ac943f1a0e489c493891d014e195422643818b9a26d44e188cb09a61564683898f12a20e04a168743135e191c15880c5094e0d5446a81ce8b9b15f42e685930e1e235ca1f89cf08f2279a2e6c5570ab21732387c573244e4fa41c683af25ee133c47281f701de0724a3b87078366043a379d43f11c91bae0d690de894f03bc25342ff871a0ebc17f46d1873615e413f81bf00a2070c1fd85ef0f711a460ae81b28d1b0ebc00e93e88d0320dca1a467d81ca24dc23c892c8953039450683d307b20f542be81e10aaa245c47289c7287e278c4f884790b26215c42c8827106e136c0b884a88bbf039450645cd93ba50fc470459d8ad61d742ce44ad87b20f5425644a781d606b4257449b872e1e9405c81bb0192111a072c0e50d36129c1dc8677140217342c5932b094e177c47285cd0b164cac2d584a701ca0f4c1ec850b131227f41d0833d03ba245c8f8946128be25b44f181230936156c6af84a88cef14640b6931d0b4119b6423880481cb03942e6858b2656129c2efca1913fa144418240e581ca250c45e8a148b4f0d2428a44ad8b4e210426d44a78bbe144433b86dd095a157c1e983d90cda129a33bc9c70b9a1e6c50c466d907222a474944ad895a271a2efc5cd0b164cac4fe45cd81ca250a256c0e5095a250a2e5c58b0ada167a256c2f3122d03960eb80e5095a271c2e0c75d0b4103962e68a190b8212b40cf83d90b9619b43af86770ada489c0538a1513e203944fe85df13c6158423d87f28cef074448b466d83ae271a32fc56d02d9172e0e881230b961cbc0cf83d907ae075c47d88cb0ada06e48f880c512a226bc2b087f88b97048c0e885ca8c1315b42cd40e58e5e0f4c1ec83d70aba1b7407245dfa3c650842a084d307da1f7463082cc8b9b12b42d045c78c9e374a2e0c58713e112c63278874860b0f4c1ec86dd0aba4ab418244ad89fe12c441b81d70b82171c1e989c704061b642568ac70246172e6b089168b8f146c4fe45c18a32146c2588a010b0a27f40cf83d907ae1df450c44b18a3212c42c3858513d112c642084ff14020f641ea814d09b512b62568521096116fe13482d88b731b6439641ff85760d040ff87cd0055169e1eb83d90fed) (ReplayFast.packedGroup 6 0xc322bdc3b125a50a860f082a1118d136e07680f1005510ee32386ab0b721ee2150c0f9075a24b43e285a503b21ffc90e80a70a260a846b386470aae18a423f8b3b0afe136a150c1d901f224b42d2858f0e5a1ffc10c8513243a029ca2f948b075a0e340d18143022e2dc42bc87350346155c45d857b0c5211fc2c98859103a2cec3308653160d086690e843b054a0eb43898219010e03c4150829d1c1e095434747ff8b1e03e449685a510091cb61d6923b232a1d822d2c0f9125a31040ec893103db0eb43e2923b071a16940f686b7019d1c4e1c68df525ee07da30dd42d100e2d72286c38d1bea4bdc33281f688df1b7ca1243a98d060aa43964383874a0e0a17fcde90b250a36289833281f303e40afc15f03be076456c8b3714f6181409a858d02c2303c5db82ff179e0c2460340f982be03e40ef81d9156a2c4452c8605026a16340b08ba717060bfc5c583091739051e1548249075210bc341828c81f3057c0a380f90a1a181423780f5126911be27180dd075e16340e6815905fe058451f86050aae04d40fb84a9020222d4709857f08f249bc021804f08de1a0c3e187791046217444085930d66064c2878f0f0c723b82237cc37122e309c2378bc68a1b051c0ec8d5b01f2057c2868147169203e48ca8b070ca64874053847f0a26186c44589091675186e2ab883b0ffe512a286c1d9169211fc5a58403160e186c3418b3a88072d2c5a4838d1a0e143459f40f9828e057c0ef81d91556138c06e8add15ea15fc34187c30ef2217456e84790afe155c07c4147828e29640a3815f07f224840ec814716210fe60ef8ab4828f057c38982931ab6057c389875b07f20f341d5892d286e120ca2f921d14ca196c05980af28f6100c44486990206051a48ec1d915551c4e0af891d0e2624cc49089358a262a5c5288333150124ce0ec871312632c1c2898b4b06662cea497c57309a64fa458d812326290c362898da1147628b4186884c923b1c4c0ef851312332bdc56e833315611c4e07a815f123a14cc0618d070a6a384c38983af026a073427c930e8e2703d40618e131a0e076448c87130c8e24bc23c8b3a925f144c09185571696508c59f491983b2144c59d85570afe11e42c9885923d6246248ec15f01ea2474496c1d91b7d249e0ec81df02c22aaa492c65315e5199e32a8c368c5318145a440afa86e199c34281bf0906196c057838d243a4bdc0fb86290442021c1204923969650b45834921875e163427180eb039a024c68881ea923324645a5491d875e16342718a3f039a0564254891b81ae13e248cc807163513e6046811084ef193c3298b04840f035c40c827704ea094424e8207007113de27c84f6922f143c6134915945602b4528491383b22c42484c47b12110dde19e83768df31aec37c48f78d5a23da152c04b054915be1d9856e92231414498443f876210fa487c3450de90e0e15483828fab21e43ea42d5866a0b52486c0bf0221242e1cf8bdc82bf07845f1815f08f22f92127c24f04a210da484c6830d6520b60948bac8d67194c35947ad83d60732376c3790dd9057e0f0815e8b9b0dec2e6461b870a0aa43d64473979a20b45fe43d38ae616341e980bd0c3504d62c68473026a02f405984a911a707ac0e541358b1a11cc09a84ad03d612a445f48c783b22cc2416cbed06122ec20afc15f03b2077c5388b310b1e2424568415f94e2242c5f18be103b2077c0af882d165e2c94289857f0b26213442c8afd23d6030c68388d3164e1b7495186471235057e5f08be50a262b445fe857f0b26213442c8b6b23d614cc06188c70a7211cc51784ad0952057a09ac393026a06da485ca7103b2077c4858b308d670aa4359490b95a20c162c68735286e15e490e948b013e0ef418249098b1a068c3b293070af20e6c90e945f29160c1409792f7077a22ec483c09f11b523765bf864f17010c066068301181d22fe0e78361117e186a0dfc209009e012c0df474d8e9a1a6241bc38b1925100e92780af1111097601c881911b907b6201824d04520864931871f106e32740f6414784ba051a482c49d04e123162f682f88e9b094446246c98e9a198c364490380ea493247fc6e1167912e629a93608923050425c42c389220b0a27cd2ff09f1237e0fd822a901b105420b8d7c8e071094215804d11bd056e0ad880c85871c0c16142a3893a0a8a47ec62b015d1b4e99980d311f915261b985490da613ea47ecc9902c91c662d8871891f74c0c47cc8f7234a1a948d548f78d421aac8d348f5834e4962273c4e704e923c6360863b0d3123b6171842c8a93152465483728f0b14dc3c248e98dbe2ef2367c24d0d9d1a768d4869d236123960d38b5e863f0c7c513812714bd238e471847d08f229da471ca7f08fe29ca470c42b084a237e2f483fa91bb094413b48db8d121ee246cc64111af028c21b48cd867a0cd446648d39626201c59748d18dea232c8e1416382c6056c01548cf83f64792466c33b1751232e5f58baf0dba2eb23bec5590aaa2a121a5c34b0ef9232636e84aa82bf057c0f5849d0149032605c80c8918f2ec4a2c8bfc916b22d45dc40c9819207aa45fc53901491b5e24886d69177008424986c8906f02e441b48b98ce21bda345c5550d1522de1608262916b2f44608830918310ed61b08a3f093903de2c683b5039e07340ac80f68d17)) (q (ReplayFast.packedGroup 6 0x301c37f8593107e50c20f9c053012a29ec0ef8ad903b22cdc06f868d02762dcc5db8bcf065a30242be8509181a300423e8301243a0a94a2f81232916053c1c686ff03e6510c2c98c070a424bdc38984dd0952209c9ec889312b201ec6868621048107ce37f837d065a0adc0a785090afa215c42c885b0fd2209c3f1879d0eee145414384e105a6066468683a500d607560ea81f30f0d0c0660783010ab243e2057c75b015d037e02980df03c207645f18293166d0cce39a91950959037e0f0833300a602546048be3181e0e341a58bb703b2134c59b8a7b180e0ebc06f84d7078a2dcc5e7832911210d2e04a8053181214241998911180e1c3c0ec86ff166e29ec1338bce8667014c0ef8ad8862701246dd42e5829e053458e42678702112407581ef0dd606b41ab80bd03ee057497d40df872e030c04e80de83db0cc414341cf8682290a0e0cb0f055a2be20b7c33b14b5037e5178533036e14d409784a9039d02760618397145e11840db83810a7604bc24e878880a707840298a7100a6027454a816f14a2194c4718095114a2a342be85090aae164c42c881d109a2a5c90e80a701bd02760b78a51012a229454685090afa076404e8a970fe621320b7c095114a2a34284857d0aae163c0b788e30b26215c0e08a6309a62a1c28e8489150210bc7248e450ff50706546857d0a12155c471859310b61ddc42c91eb103a2a54403833b152e4874053868d150229a438486610dfe10ec89f416f812a229454685570d0a2a5c0b78a6309a62a1c3f9843c82df14242be8807115a20ec3f9859281bf1984540409da43a15e41c68869013a36245ff845528be1cd404a8a8d0346163c3ad848324f6037c1d793d914a60dcc189880281bf1d6c2848167099241bc0a78a3080a702540f680df00a651f45f98bfb0a122f942ab847f0b26216440e842f02de2dac329884d0cc233745fe416fa3d646546838bfd17da1db4244834a80a70254133868d027605bc2be85090aae070423f859310b61ddc42c881d10ae209c029921d014e0b94329866108962f4429582ff829e1bfc26e42e596ee1f645b240538b1e014a0e0c5090afa155c5ee8c1716fe11e41998593186e216442d921d103a1ddc402416f82760ebc1c68c2d18262dec32982e501e616ac3a492e10a6a4fa491392690366029c03d807d0cc205bc14e881f0c864844455868f0cf250b430681c1185d0b966168b7b0ca6304c5d082e5121237d444180a70f950b962ab8c2d18260f245bd8ba1183a11fc2bf86b30a1e0bfa133c557012a163c6d4868d076a11fc21485090b26215c42c8827103a47ac133872d03b22c845838923029e194c90e80a708961bfc58542679b52155c34683b508fe10a4284859310b247ac3e388570fd2244c0ec8b21074a100c1728b07243a194c12482a9014e169c1334403a32a100a214c1d916850ed60ec8b4885cb076449141c18f72359c1ea82e5085104ee1d780c30a66384c29a8a3f24d2073207cc0f30371037e0f6892d076a0a34284857d0382155c04a83af03be2bd423f859310ae217441187e9110e03e4561814f01be03cc3a4813b0e8a200c1ffc0d90126041a06fcadd085e2bd455a810112121a0c55887c308e20e2c06f83ff078a0ca456187090dfe456c458828681f32b741d781a501f211cc55a40f9921203e455844738b561d242a187cd12320e3ca1343b5812a1ffa09dc0f30716408c97e86572426484409d82290e3d07b604a81ed0a1a2fcc2dc8be50a1251f42ab84790b26216442d881d0eee0ed45e68473243a201605387d98cc2191c3dc86d905a911ce5fe833316d60e5c0618d070a6606dc23985350f8b073c517812f09510ed62c783b516d60ccc5fe8735095b4874a458281016605743a441cf839606cc08341b98766073c0e4853503710ed68ca83970186341c2998765036e147429a853b11a228bc09784ad09520ed40838789036516e60ec81ed166114360f6828d83be2b420f6c805071a076404a828d03da310497083290f8a16e4346850d16962c845838891167d1f1607985ab0e9214d40dc861b8e0e4fa22dccc4103da07645808b410a260ccc59c428d83b2155c146857d0a122204149868d0b722e9c60c8bdf08f2053c37f83a50b26215c3f488270fb250c45e484d3185116e61d787c5065216e4284861b09a622d423c8333087a2de245acbd118222ddc448c6ff1a15186e2dc861b0e2603bca37461b8a1215f42ab861b115a20ec2c9847911172ee44888c10910314240ec85570b1e1a3438481691642053c37f833520da421c28e875b125e2d2a146cb43052616e41464805812a077c2ab87ff0afa14244968293075e2b7457b84790b2621648f5945923d22afa3ffc1df15d906e61c0844902ae07dc4318107008606e232dc06f021d0a0690e80b328be0e6c2bc81a307660e040fb81ad050221ec32d88da851b2dec609828d185d16e61d780c30a66384c29a8aa1039a03ac00b80430221057e0a7814d164103e61c59426812b02540af40f58ca62fe204ac09501f203dc2dc80f5114a522c49a4629866a0df415b812b18f116e604a858d0b5603e22d2c09302210c3647282ca85432c0c32a8b46812b0c34150889103b203d4516865308fe02546d085570a2621342c98a3b10b2487440e80a70cc228da186c2a101ea03e40ec8a331882) (q (ReplayFast.packedGroup 6 0x1a06057810f022203c4106467da3c21a3a338c64f0d8d195e92a93d48c5318ac31680388bcf09341c892c68af32a5423e8a8080a70724029415582aa3592029c1d901be014c0ef85e71ab5014e0f081d90b1e28cc2bc80531645062e0c58ecc8c0b2cec3418b488bcf50fc55544f78f7613da2d7c6990c1a1b0a2d3c5a705560a9c58145a7965a0aa457e457b879e037a2bcc8b300c50fe61c583c6839307242bc8b8301be22cc1fc4579839229620fac2a9104907260fa81c90a97077c55f44a7841a13e20e4c57907ae152a084c267094e04c40e48959021115e60fa8a62858f1b54163454b83ea07845d8452f90e616ba291d30f111228a2272c691137e4f62266c6ff14d10cfe41d88210a46164a0fac1e103be07d44a9833e87af50fc06f433f81be22cc56841f583be078453883d71456037c1e7858f09a61814289851d03ea2a34080833f0e122a045348a950d061bfc8de44c98d062f921ebc4c914e102561eb8094867f0ebc19f8d3128ed132606f84c923c628aa264c0df071213241eb8a2a8993037c5468509099228ac2bb93e90246294454b877d150e0e1427392ab1e6913262698a2a87af15dc9f483d70379120e0758159041a1196057811088c31bfc5ef445f82522a1a22dcb7b0dfe2d921e9c0c102210e762bf8adc866703bc254820d08bd0c1660c8683186d0c0e15b83a5199e1192149c0c50219099625383d28457099440042279e0606147f0422180ea49b4006412f802225ea057c08f011200aa043cbc122f500560578015025e116c1b08399018e19cc6f883c5046a0442014c111021a0224081401585260054057812f190a46541cc81fb068a228411580bf010e0af40144087868a371c1b091e8805304fc5eb86ef1142196406b82bf010e20641109406802b02bc097822718820a4c12681a5005203cc36787492426005462b4293815e465467c4227825e089c05791950525089e5e18227015e04bc8ca873518662bc40938cf9034a0ebc642858d020215ec27181cd147e03ac0ac81eb01ae07f413a86c9091613940a08c230a223ffa113c227015e4654080870918662bc45ed8c2b0af6049c621814f20224204140c7452659089e09780af0732324a097cbf7025e0c120a9c489109e29f2097d195015f054c05783cf17ee518418240af815e04bc0a9875b0d020a4a097cbf705020774057815315e215e4199813509a6517c2148bdb0e1230ac621851d0da204bc285814f20da256403e84248367089ca2f40af96fa06cc0a98461015e0a4e1498cf8815f0f3c3ad923b0af24fa41818483015e0f341ce81230db20ca45e18ba31846302c1be82b7049218a42ad85110a5d06ce0d98bda88c32fdc1828b7d0366517ca45828108c203dc07987070e9111865e18281243a02cca45945f0736118497b81ad095251ba230cbf703662f2c6118ba317b6169c314428185022fda1ffc58d11a506ce0a984c90366118403183ff17ed118607983810e920c540ab82530056023408743ff81f20a060eb8b4484330ecc1c084cd039106ce5fb815303ae2d1439a82810609054e61981530366254c0a9821912aa06ca10ccb7d19f2054ca1f821885130a240c8817b1da10a267828179209908662f38b44836708640d9824781e634fa0d9cb7d0366054c144821902022f0c2bd943f06fa2f6c5d18af1056e0aa41248a83033a372466787910fd6037428a84e3185508660a981b3287e33e20d9cb7d02a611841d6838f043203cc00f874905121d1440183ff034a517c0df889924d206cc5b8824710f9086667c82191785091e707868e84331cd40a9838f08c20eb40d1945f051222641b9824702464b841948c0b06fa2d145ed8cd1056e152c61582191846156c31485110dc214be3f3852f105214b433e4531871e324a230cb7d02a60e3c649857b020211845d182a904922a0c6e48bc317b62bc46058c1506fa0adc2b180ad0ca611ec298446182a60e3c32b83af192615ec08081a50e6a517c90e889901660dcc8598fb50f72118434481ad01de021c9ec807b17460aa468c866183263be232bcb4516fa179e5d18c15028e302a2a5c3a7033e16141be82b70a9515ee4c98ba28a971bfc0a7850b0a2a1fac3f7878f108e14b426e44cd82ae0834086428982a60d0c1d5828882a7054c5fb434986921dfa1a7c50b0a95054e182839b0562302c0a9830583ba2bc20a9c3b90ed210e40a981d7286e120c1f284cd09060ee45e58b45060a517c93d854f22fa45bc28587f882a72df4619865307721da40eb8439067a077457882ad0e6a068c1cd94370906517c90e86d90bda048c053867908e20d3c2e1863f02a62c342bd8b1682a70ecc133815288e30de423841bf873615e4a2081be8b7329f43aa8c9e8b4f1f8c40086ec8aaf209ca14450f855a194c3e442918b060a42286c56b0eba167a273c489119112b62c5932a88ff1bfc8ad44798b06519a239c7290e7911c6a1d87930dd9118639a81a328be12fc165868910f511562c687ac828f11ec2c3814688931d7c642443d86864b4221dc567098d07a637481e888530e4c399812f080707dc0de43b58eba41f21a5c3990ce2179c3ab4301849a0ec445b42a589ce0d9c46241f38dfe1f8206fc05301be07845f140df80a6037c04a8c090afa14246068c0108fa077c56c868d179e053c0f984d30d16) (ReplayFast.packedGroup 6 0xbcc28e834f0e260ebca1f82f3071a030438491a3036e02f40fb80b30efe42cc12b9097013216cc2dd91bd07f6493c92091892226464c22084670cd906de0db81bd24d200723bfc3af071a068c3bf8aa1039a046c00b83730a764fa23bfc3af071a14d42a188f527d11dde1c589008eab0cf403147378c5e090a192c469090108161c883730b8a081405f83248c8b23dc47d86a70d5e471a192c35714490aee39a83950f120ecc2c581a50ad60aec2e185bb0c7e19143828d9117ae486c1a08324803f007c5704723803e31c200ac01f0029002600f80088d23007c4ae468b803e2f02342c01f19a119ce00f8d028cdb007c7bf4481803e120232ec01f1861179e00f8a74890f007c2434485803e12122bfc01f17cd15f600f8c228af7007c5f74579803e2fd22bbc01f1775156600f8a4a8aab007c55d4531803e2aca292c01f1719148e00f8aee8a43007c60f4513803e30ca284c01f181501be03e806f084d141e215847f084d1406076816325b5120e530848289cb07740e889eb164611ec59644d5959e075c5534483863e405a23fc51b282111f6538844d83ae28f2204c09b020a32321eccbfd03ae07745544011849a32fc903400f8022003c2f3810287af14642c49420879f17946b143bf8136036201cc7370e7200e2033c0350baa019a1d4c56925e10e7603c80e8867f007c578430b81ae0442170c2e1162a1b7458c42e18dbe23fa169c6531645021e00f86f5010d0a3633683be83b3140c0ec8798850f007c61a4265803e2d120fac01f16f907865d58bc717721bfc341915a83bf140c0ecd2ab09cd075600f8a8e8393007c5e141ad803e2f6a06fc4cf0e122f7c182847e819b1ff424b40cb8ca611c2060c01f188902ee328864f16cd025600f8ba280c7007c5fb40539522007e0f081df0182007c0298063114a091c48e406383b202540e48062812b229448e80df0ab2144c56e9459115a20ec2bf828d0905014e568801f8182014c00f83d70d0a298c0fa80df0aee4fa409183d7012a2a342048a87089a1334391401f8182037c53880c5118e014c00f85ab0a8212bc09186850e764a142804053819a03040fa80df245202ec2bb93e907ae014c29181ad01960ebc461838d05c2025427291e303aa1cec3ee83ed0cba109c1ef8cca83eb0f5c6ad41d587ae037c8f18a5914a22a041d48a94819b29c406f91e3118e0724060873b171e1a2c3bf8bf304ca05845f6830907b1032e03c807d27b1030606080cb09aa037c3aa83cf15a1032e2bd80c181820f64065850709aa1d545688aed15ea07646df801f09c61de455a80dd01d60e940f5875515ba11f4341839d01be144c19f87d303ea2ac433980cc8197032c26a80cb0eaa07646df8add048e14c2065c57d01820f6454b8a2b152a4874a2f812301be14240a791e301761a140df8a5114c60df454084cd0d220cec15b80cb150e15fc0d685210a4a015c17f830b1082212441387e30f3e1fc444982d303320a1c0ea8d0c81970cec0a7850910ae216c3f4879d0eee0a1c6868199041632b2060c555019603042bd40cb819615562838793124e2bb2283ca2b14e22a3404a8d5a87b32f3453483d71585032e06583d909ab2ff41eb8af687b31d5426a40cb952e28ac53885790196298c1ec80528197141ca2f8123291648741cd8a950aaa2a1c97b80df03b202ec0658a3d02ba51dc036844d15022964080868306860a22186c735061915ee538857b152d1e4e06f83d7018a48745fe444d871a1132280cbed0a022ec2241c65b15da1de424184e28eff03044534523875e15dc1c6922927d20b84291410984ca0422348c6ff28622274348477d8232050a359c6b315d91de61d794148edb0d5c6db46fb8b1e20b2340c6ff1799164e2d893d48b1f049c0958ac88a971fb43f78779108e2d32298c0c102020a3423e81e103be152c2988af68a97133c3848ab50d061acc8da453183be13562988ad0852719cc91e428d8182077c57a41f3820246d2060c0c103e6037c0ec81e103be018ca1f88b31625018e2c780630d022a620f9c0df0182072434282930a9503062c9891101be133c0ec81e1018250fc59880df287e2fb4084c2b106aa12bc0628108818307646df859303be07cc146891115862b9c06f865b075e086407584d5018208340ae82c10e461bec1a183248ed303142d24755a8c2037a2c9c1df01be1d54a1f85928eab07845fe81df03c2037ca308ad0852703cc14944d582224a14047854109a90c0e0ce83028cb703bc32d93d886f70dec9e242ff8a160bfa273c55d09cd1d262ae93de8e67157c52b4095871a025237cc6b50df1179e05f85e68603069c18040538592014a163c11f058d1b2639a86c88e5b0e4446f4729834e22ea013c737004d1c7e55a868315b9164e1e78af68aab15542be85928c0b1814588470f821e113c08847078dc23012368c8ed022103d632a80f48d9f194460745819aba22120e0c5a7038115fe2bf85808cdf245453d430b874a0adc2be832f0a0e1bfc181830b0a5a43822c9c59327e619ba348c6e10d2107ce28381f28d671bfc5614691865e32e20f9c32f03e514065fe8bf308131404204468b97fa2f945fd83a916d51a1634088a701be1a04459828d83c20a32340c2c912aa014a21ac0a50d01085646e8b72816f1abc10a40a584a603b421a80b70149))))) (q (q (q (ReplayFast.packedGroup 6 0x32140fa869b02021c8c04a82a922b90c9602c846921860c92182c305174d139617081d71195124e2498a9f03ba2c8a26ac4e509aa287c23d8a9f03ae2b122f3d1f10a49116e22d8bfa8a4318140eb845b0a41171e2e3819502f641aa2e3d16d02fa41322bcc4c71ece16422b8c53721a9149629285388ab33adc75c87151d8114e6568853183a22cc2292c1d703ba2aaa290c521159d148e26a852183ba0744596450f963a139e0ee8a9a89570744560449383ae124a250c1dd0d65124e0e88ac4891716c4920428d851a306a23cd1d5239e1aa48db445b89922e3a219c4a927550e9629c93ee86f32b3c1958ae8865f074419781d706f2181c567857917e215b4a17432f83a22a541bc832f15ea197c6164379952a075c0e88c0d06f20cbc5fd83a515ea134c61343a58eba141461b8af51ac247c409184e7107222a4a168b7e86f3075c3038bfa851b075c5a481dd05190cae14681d7169104ae5e3812b15c50a3654a8379074a0a341d985f915e90a3654a83a5051a2f7457a814f0662142c61386ff07362a54a4584cf0e120ee426992f7178e0d1c254832b209e3e3c3f48939112645ac8b180090e550e961dc876306f2172c57a4379851a133c1dc85230a4200543aa876b09a6099c32e8bc717ba0d1c36f83a4851b144c14683b315ea1e342fc8bc7122230da146c83509122f744858af5174a47c45bf8379054e0cc460b8583051a0bfa1d2c6ff22fa30848bd43858916124c0a143838ad619a20aec15d191200aa197c0150ec105260fa8063029206b2142d15d050a07d2181c06305560774298428585520ab429242818d062f4210ac68117e507862d0931d0b35063e2d585350a6505263288385073e0ab419893c081bf024c41a869b0202037c0c783af23d21e6c0cc81490e1212b437a821503c21c448ad86af23690856341847883c346cc35791588293037c31084a101d60a1428c80e10221037e0c783af23d2128406e879b01e606640a480df17562ee45e48383157d037e0cc8149055220d434d8101094203ac06f8285011a063c3cd81e117be2f4434186610f9d07860a4837d0332092415488350d36040425080dd0f3603cc1d282b703c22bdc182819d1b921e420f0c37d0332092415483af23d21e6c39786df0ae212b445186f51b9a21520a4c215031e0ebc8f4879b01e62ac45b28b5d170212b419786db16f1037e10a818f075e47a43cd80f301be2ac45b28b5d1702116c19786df0e4a480a06fc19901e61e6c7048149075e47a40c782150d3620d414081010e12128406e82a90606037c0f04303985e2bb41c18bd881bf20d434d818f02020664079879b1c1205241d791e9042a0a0434182a90942452c3e091330e12456c06f84d10f9d0a066098bd118322b745dc8b770dfe0cbc3978302842b12b4049818f08661c2425080ef1c1205ac3cd83af23d21bd416281a507160f1431b889f01e60a0441a869b0202066423c8683042911e6609888b183111de8ad86ad236910ce25080eb01de38240ac891b050908563148f2f030a40120c7c3af23d21284075879b01e6382434d816102ae15bc1a18c93011a0e2c256818f028219ec10a813a831f128407580af01de1e6c2b48751066608341f8818f08ba4f5421983df084d1196a3c830d809a04420ccc4ad0a1e1cbc18680f3075e20d40cc85c708ee11942ae8b93156a2e2c21784b1033a05844518479174111de5ce830923d22e0a0ccc46503320c34079883502522ad2232c8351739066641a8b99061a03cc41a8ab50ad2143c41a869b1d261b740cc88a910721ccc0b683c88333143c1c3855d075213fc18684a101ba38240a48e930dba228c45488ad10461e7441c877b0e6612ac56381af0a56149c053847508ee119419a86db0332017c9d74465894203ac704883507ae2e1c0ab84648a1f0c343cd8835174d0c3641a8559061a179c41a861a861b143c32a8161093220d409a830d17162e9c1848b82861b04d42b6858b0e6a5184165830d243a241c3944655906a2e82287c50f0b8f20d45cc450f8caa10e4217847b0ab620d434d85830912179c0ee8ab50a1e47c439d864f0b8e19ec728450f8bce19540ee84cf0a1e006c1c080ef27562564087450f906a2e9c55a856b28be47c490e842902462d4c053850f170519562f3858b0cce073432a92c88ccf20d41aa8b930562186a32ac8350d36179c5c987510ec61b2c30dc1dd1569179e41a8b8e8ab3162c9958b9c86db1b742ae874086931e8c1a48892832f1f742a0932a831f16c45b6418d83c64a5c479418b831a062c0cb818f1d4d0636764904b031a3e8a1add2510cf9085610a835b0ca61b3a1adc66718190cb6556865115ad09de13b8aff0ca22cd2150c2a116650bce557892515a9038e0018647000e0bcc6ee835b01c60cb40eac7b5093e014a071c6470eb61d7c07185e70ab219540ea435b86b63a32196cddd0006191c07142f386da06a40d3800710fe00ac03680750006191c1ad81a31b3209cc0fd813d252102060a6814f163d001e0d3835b034a136c0788081000e324c0248b4f252103ce17980f300a50a2e19682b70dc6331a079c92101e5089e7ea81851ded06f677d8179208503ce17980f300a506de78f817920c904ee1138191030e3aea079c68d027603cc9ec413b81e62a8429a861a81e704ec07980ef0516) (ReplayFast.packedGroup 6 0xc6403d924b02ca00840dd8879153900c60da82c7046208bc21584f30062182418c807b02920594010933304de10b4108924f02da508408890d7021e210c06c8295051e1f54003834680630c6403d814924964ccc0da82c7046208bc21584f3085a08a40b694210b42435c2b5856d10863694369827500620d143af81d5063e29848054031845e08c41638149063201ec0b292b3036a05b42b6842d2666168c2e7822921ae492c1a382c9006209e40eb81dd1439052618c8231058e084403d924f0292038407b4149858e08bc118842d085613cc278831904de06d40f5807b0422493c27a8229052e20d486d842d02da168407b90d70ad601440a4875f05a30c0c5154149952a19ec0a4831f063615640c98ffd0d5e3fca14bc2c7045e08c4216842b09e613c418c826f036a07ac03d8211249e20d41148275052e01440b6874f0ad6507435e8a950f6a19141134297863201ec10882c701ee493a13cc51114d907ae1f8856908ae0a5c9fd81ea836b0c64118822f085609bc16384f109e610b40da84570b4a014a137c1a5266609e20dac053058e08c4117842b09e6084418c807b249e005413785ab249a0594088810f283a0a541478373036a0e34472809f05a109be1178111058e08c4117842b09e6084418c807b249e03842d5801504620c6403d924d02ca008406c824d021e507414a8373071609bc168c6bd0a261d9c1684211845e0b1c1188b90806311740188ffd1f2a3c9420090e4806300c477990a51f1600cc1fa40318d5e084476e8fb91ef60164018867326aa433c2fe84f521d50846108803b00663ada108c6af03f21edc92f933b10da0dc410885fd091e4cf478984f51e55123e7c884f51f3111768ce80051fe63e4c78c85d7080300ec1fac88d26790b768cf81931e390b360878052858f4f9c118822f08550aa612482a90fa1094e30a8bc6840b088c102423583b60a1a0e5c1ef0b1a072c0ac81f7117e041c04681ea83df1634077892a83b70054029419786ce2dba08fc6dd0a065132052c51902d100467e986a91fa9001e1ab875f075a247c1c5824d2046001c138823504524e8c008829e800f47c4038902312aa0504126838b06ae1d7c1d6891f008a031c00382e3032e1794049842d084e146432b8680800f408c06380bf23e201c44aa8141049a0e2c1ab8835008a0eb41398879046a08a414f829d11b2001c07884db06e6493408f80a4832f20d4323867500061ce4200863d16e2240c08282c7014b13a4475407180e2408c8f8824d07160eb448f80450ace146c99585710a8615141b980a5098a076c16640a587e60fd442982dd098d01c628d807106b2094c049810f022203c40f790d728f20fd41f680d880e302940388d61032e008400980d90b49065e86b8045106a05a40528071075a247c1ab875f12aa117434084db011a065a22ec83502d219ec049813b03c60cec1f04435810230b21e5c08d2455065e28d88ea814b011486b8835014a05a46a38434814b10d486b8045106a05a41ab80710ebe0eb448f81a725f6123c1b5819718c24e4c2658595052d01c62b383570ebe0eb448f83cb014a11740218071005604cc08c819718c20fb428d84c288bb146c22e45f1813211de23b86a10d3e44fa22ec3cb021e03c4088820d023204cc1d6856706ae1d7c48f81972626318426143cb8b4a01241e5871301b200844aa813c87970eb493e4357875a0f2c1ab8835008a19b4a35867d0cd215a42f8942f074a14fc0b4845d02420832334c67d008a0eb433683cb06b211ac8d7923b123e20d404983530b42043c08881690a3603b432b86f501b2109c009804b0c5e19ec34e866907c2403a34ec171030a1a747678ec704be3b12365c1270252074458a469d9562049c0e88afa8d030a74117810e8cfb0eb41e5804528d619b41ab91af247620d40498353021e04440b480ed009a00ac06c81210a7e17c2336c5a1075a48ec235851b028119a633380af0b69199e17081d10dbe19863708ae48b6b3eb40bc8ebe8aef05e475d4501828212d440a44ef8b6a3902208cfbb214d011634680450aee135c1d68343078a4b441ab835908220c54a23850125b6023486b84ef028223ba30ac6df0dc230920b1c12705e101166328343042e00542bb84d7075a0f14811939d06b20c54a2380ed0c2a198411f80450412058c9cf46618d721d8232ed1490d3e452a32ac51b0b41163e2b580148afb049c0e44577868615da162c6d7058a059a2bbc3b125c20d5c10b83228a83110c9938535a75a121a23cc61128e911a60c281791f610e8676181711dad0c8637d858f156d0c6e75681931fa104ae5e3812702550c0e0ee8a7085a311e434e869f0d464732152c241048a0c6c16842859fde061478b422b8dea050418f8a611fc5009e3a99233004e22e20c7c1290aed021e3b2808681f30e84124822b0dd9027623480f9013a005434d87670e460404142409d813a11a400a869b0ece03e43918101060645720a4c39104ea0a94138409d864214cc06185350292027409a87c482931a6c23480f91a0e00543b38755010e0d1c0b0851d069e1c8c08091be81f303e40fa8655031e077419f40f988d2018c2d585410c3609640ee833f0afa11a430d80f9029115f62ae85610afa142406292848cab11a4031461b802a0a1a234c015050e091c34d873b0ec2)) (q (ReplayFast.packedGroup 6 0x2a52150c5db24a242a214ed2bb09010a56418848481a31054850841b213e1a6c11482952152180c06842958d3608a485486b52156119c24292bb0d0d0a4e76c810f022206140bc8fb3089e407213fc6230dfa1caa0efc12903bd09de15b837d055109ce139906d02f23caa139c19302fa3b520efc1df1e6905fe2b0837a82a716140a940b582fe02d2099c13301f509ae92a829c84c74cfc208426188d20e8212ec2bb03b505761d9815c84a315843384229806a1a42111c0930e6d087e05f84f8840f1ad41e741fd860609820f1d2170029037e06f809c83ab0e0c0ed4199833202720e1c3b50029070645e8014833f0c0c6c84153833e054a0dbc56d2512010c431418d8b4e0704584418b83b61d920c0c24d07160eb41b94107820e2a520bbc889020634fa0bac277054105be433834682b7191447d865d11f61a8c354915080ff187c03f85892481054622788ee822f0cf40b7410795021a0c52c40a5814a05d40c640a3813e10dc051810681af035c0c9817d1da1035e83581791e5102d68b891650d4e449203ec37903ba2fea013c0d71209005e051810c801f024c00a858f00fa003c00b8027204902960c5873f02ee0604757402780fa003c2c7842d004e005c18d86e70f7d009e03e8015001e009c00b858f085a0d2c8f88399014a02d42e185bb04ba51e405f8c50816b10b405a88fd098502d62468628814b163c5eb86ef03f6196433184c30daa087a013c01721ae005200bc07d001e10b400b80270f82043a013c00f0b1e01f42168015002e09a4978829307321cd42c4840b0b32009c05280b50e52170c331831b0b221cb434440b58446035c0b2810b03fa136c24e83b723fe1522052c00f002a163c2c4859900fa10b400b840b25e20a4c8f883990282029406b813f03fa042a052c0150b12163c39a8729022e170c12880a4804f003c00a858f0b12166403e842d002e1844205829323e21cd4013872902b60b042e182510282029618d8dc6804f003c00a858f0b121664978839901ae081c08581fd05861d1c151401780fa1094007c10f121a003c05a80f101da0054003824700560c0400b8347014a078a00bc0b501e203b4015802704460e64126807d0526163c39a85c5052a005c21b8551092a18a44334017816a09341cc8663061d003e0138151016a03c411180ed049a091c03e8293002a47c42c783990e6a050400785c90056005c6c28551086e18f42c8822904e5009e0a880b501e2088c00a8399000e0934123858f0a7e16242ca92330ea6044406b826d0602009c131829502d204842a7823c804f0e641af82bd004d054628d8014816b005428d80b4828b18140a683c8816b01f40a28151016a003400a91170526247c8f881b682a3054405ac0b5022105460a2807d002a47c488b858f04b20034081894900ae01e40e18349093e084c1d5811126ce09b43ae942f068a1c2408081d502a21acc36581d10c0a3eaa0eac17902e207520a8d02720aa054476a41b7820206da0e1c58f00fa109c149801523e2445c1cc82030eae04940dbc4d50a4206da00dc0210036040a0a2c07d052600542c783990e6a06943cd858b01d603bc088859f01ae02fc2b7814503860d7c0e3826b0eae09b4364811905f20d1c0f1c8cd03c509ae2c783990e8e09cc2fa82290d9a07ec37b42298a8e10dc09082ef0d11070e0d2801504c6046c211414586c2093c8fe407d80fa051425d81c280fb01f4087421f8c520912109c0150eba0f3203ec07d038704442c78399018e09fa03ec07d03862f5c37786630cb21cc415f8628826702fc09941c3802a163c9788399038602fc0fe41c3802a163c978807d23e20e6408880b5018e166c4778545038604f43ab801b022e09b4135810304c60a5411e407d80fa04420fec1fd0267498c097407d8b1e01f4109839904fe02fc0a280150406043c2b88579043e136c1808133068d087e087807d0732051410980bf0b1e00542b885790eae09ac05a92f10c8e000c1018103003600548f88853027a098c1a083b6828b163c1cc87570c8e000c3a98213002a165408880b504fe12cc364407d8b1e0e6403e84bb274609fc088407d8b1e0e6408880c704fe070c25b86ef0dce09a41a3831b0856087c114814501ae01f44754145a7720b0418b8144843f0e64120821f00fe0c4410342698b8200520a2c31b0856090403e8269028a098a18dc399046e18a43318928830740e482f86a720d505fe0bf831b224105fe35786a522d105d60ba818302fe3ada146c28d17d10f4678f81851fed0dae113836b0d3e3bc41b8c1851f9d0dae77c81851fad0d262f3801486371a8c89343038b1e15ac029429da7ce4f5414e42c7824e04a45ab4297883e17dc1fd42919fc60614783428f8dba23a213cc75f06ad09d635c80e9085509be2668a8c8423134c28e834f238907ae270852709bd0526288814881f3194407c418f89120a4200fc01f031e15520eaceb31d4e3aac4308ec0836b2ca40e88aca82930cd436e83490e4d00c611782c704620c6403d8211249e08a4215842d09e613c4018836b0e6a14ec1ae854d007217bc1f783f307ee17cc43c814901ee492c0b282f91b1248bc1e8831f1492293c52086e31a3905261178231085a0844018803907ee0b1c18c807b249e03dc1178231085a0844018803907de0fdc2f7835d0a76) (q (ReplayFast.packedGroup 6 0x129a0aec21901d60e043b6815d02ae129a0b1c1c903ea14240378162803b0074289809d00a500760ea801d03821cec0b0801e83ab070400e833f09ae05840dcc38703ba075200ec3b300a606e41c080eb050e10a40ff815700390a1e079816103821cec37a87650d160d3c28e91c2810f1d5404341c180a6070414342b18eb2078c33593290d86106c25c401f8d1614741a7801e83f70e7423c93d482a7043c17182c681cf0e241a291e903f636340738f628273014c20280a71ac204e453d8a871502156c0a9875f0eba2a5454b82510c9e1b74239415380a629ec5408d6102722a1c2ad842f01e628f42b6857514d2052ca178a8d02d21c241378d4d02a504260eb8a70808703141588109095e04441aa85e100860f020ddc56d06ca0d741e081ba861f0c3c89181931dd50c3e0c881951de50c060c8817b1d8d0bde17b8191030e3ab217bceeb030a3f22179c57325ee100a166c4270f5e10aa153c05d00b640b2145cec702e23ab2134c3d10d420daa109d06302f23c720bbc12b04a6402a0a3c56d0a6605dc34d87690196489c053821316f6051c2698c09182630bc60e847b085e18c2109c56d27d214cc24f8203042617b433c85c3272e09a20a3c56d01964fa4091817701be1da46048c13177e2d0c329814706fa2e8403881c3008a3074617828b17b1032e5f981d701950a2e2ad828a82ef0a9c616817717e61d7c3034177854e30b4166827d17e615b49f492270ebe0f9c05985a10a3605da169d06902f23c8a166c2a7185a2fcc13c8ba0854f0a9c61642c78d820afe1ce8426852f024c61f40f98bd20a5a065c2a70ada14cc6168b7b1686066412380f9177e1e3445992a917b230240538331019503e61538c2d0ada14cc5bd82ad066e1bb407c8801185e1f1c90e9461014e0afa153c56d0a6606ac5bd81d71686091c0e08743174230bc15382c7183a157419e8462858f195457681d7058e04245a142c789a6341c3ac8b4316f630246178bbf048e0ce42e68ba085872d041238b9e857f2e844288c08836b06d40eb81dd15450a562498653156207740e882948577487433d42a982f241c2152c56d08510a8e20693e706450a863308abc852b2bf41698b2c807f00146ec803f1e150a4e190814111963f8a141c34105ed015602a8c2c84f7200c3a280d884c7162c1d992c9039a055c199423f9e7205e40c29081202230ec934422f9e6206440bc818522e641e48048c3b02820d0493440f585e62ac4329832c81772ff405d80f516d10886110818502e23b3a110c5771f5103d632880f51819082e1638ab083d32cfc0e881d715910546082815083ab15ec0ef857e803f1bd400f81412001066e110810e82171ab411440698c06119c353806881ef170c7da885e80df072436f828680c307a40ea40558dfe2f72017c0551db200bc0c990a480ab00bc852805500c201bc20f90a7005e429438d8715215a4f348574061805e018485240d18c4e21bc418848680df00bc852806f0832429c38d90ad0e2a42bc390909d04f605f480e406f805e42941418061832a427202cc09b25d603dc07e405583123eca017c0551db2042c28d80d1214e001402c86a92152018421382e31e8e00bc85890a10bfe098c34d932f1ee23a8c8578619220a4222030c00500aa3b6408580d100b2098c28c840f02f2407403780e880b3015476c810b0a32001406890a700c23dc402c80092142103c84f85d5006a4f9c76c80d1214e4224300935480d34b6414a881680c3015476c810b0a320184844806921424fac0bc901c80d3066c7a380612112015476c823f0216146c00280d1214e0ff42ff805f084e0b8c85485d10c4e488443580692155066e030908900aa3b6411f800501a2429c0178541213e103c85085ff00be4ddc04290ab0f0201a614c941d253a0a9418c840719e642ba030c05501a2082c1204055847e042c28c800501a2429c20e841700c2427c850806d0baa17fc02a8f730c4e3d1c436886b020a026c9188695045e42240348f7c80ab042c28c806100da105c850841d213e08fc00280d1214e0f746aa869b04c61aa485890a90b2a165c0498091045e2a3484480551e8e026c0158ea3215e136480e811d0aa2114c46c4055a64e20240cd869500aa42ba11fc0d1214e0a4c20e909f0baa105c850810b0a324274002823f0e2e1c7485790ad09824ff480e841321550a4e84e81911db1042e085909f0526428420b8ed9006a034485385d5054221b491893e30932105c76c8179203a13b428e42a185420a4c85080d1214e042c84f85d5000a0a8c85784eb073a3eec4c190aa85470344853810b213e175400285fd0c4e1c4413186a928190a8614990a1082e0b32034d3271e8e01a4035901d2112113c1178fb3030e4272149c10b01a20ff4213809300a5042e20e8ed90526107476c840f2142034485382a10a2e0a8c0858241053250741528319068242bc80e871102e642b47d986f500a249bc1c28015250213f2085c0051ee2014c004810b0d520b8c85442a3883a3b6420790a100be034485385ff099e101c40b8831000a3eec855846709090a8620e8ed90a3a12f40c28fb281a303442108ed881a3001420a90a101a2182c84482310527064484e40d1882a428431580d10836427c01a805f0106021446087830f0242ac918929d0d0e0a84950847b0526) (ReplayFast.packedGroup 6 0xd1c18c862f00461af41ce8427024e031c236417785e63202016c093026a0c6c1bd800f022205dc113945f027608841a38319031200b4025812d0046091c080820b045e3aec9db8fc48313024c087822706f604ec1a3945f063604440bb809b001e03641f382b104163aec7fa85230d5e1a9c0c49009083606e2113c31b012604440a080c5086e1ee20bbcef702f2089c0bb903c84170c8409582ad0415084e357854082f70dec18d86f5026a04440bd80f30552094c1708213027608841e18c9302d1084e08781110016087c18f804902824c3c0a380c5042605346a2903d02c61a9c46c9078855306140bc900b20f605de024930e81e70dec37a836301e6037c0bb41c980be01a20c4c2a9089e0614801417b821e0dec37a8f3302f6094c1bd821f063e043c0888ef71e3a31ec00586af0d4e3cb479884151e2a08dc0b7818908c63aec46c804902c505ee0888f03026a04ec0bd804901aa3b3a0c4c18508be11a40c481231e6e04d418d8ef71e3a31ec005831f043e043c110813b00ea18dc1188ee900d601a4798860d0d7223649bf8551243642dc2e181c9058911a60c2845f0312118e21c8edf1dee3c7420d8f0d0b5a0704404869b0d4e1a547988125021e09f414c825b1dd1117e0c28f1485430bcc132428f851e0a821ecc3d90dba07a20fac1f524a107c61868241048a07c492740a5825a029221ec43d06b6124c291864f07b1117622d81d70c0906d618d82648197032c0da4437897e1a2437a8141198a1cd4181943703460c7ca45843702c505d60ba81d101e9115e0c38eb488ab07741bc41378766055c09b4133830a05c47694017813e005ca3840278266009a224c25302563fe215dc35b0575111e0ee8a2a887b05d40eb80ba8877157439e41c1890e4eb42d6401583820052131c263002906ee0dd8014886748d400a40cb819600520a3c1470029010e0218014854b0a9400a42b185620052211c701002901fe03f801487af0f5c00a427984f200520dbc1b70029107e21d8014800f001c00a44198a020052038c07100290d5e1ab801488271e6c00a441188fe0052206c78d0029102e3048014880b10cc00a435386a600521d2c3a50029100e2b88014880312b400a41e183c200521fec42300290ea61d4801487ef10f400a43f58a1a00521f9c49b00290fc6432801487db177c00a43e78de600521f2c4a500290f762e5801487a3167400a43cf8cee00521e2c59100290f06a10801482db05b400a43b5912e00521d5c5f900290e86223801487330f0400a436386c600521c4c75100290e1630e8014804b009400a43839ac200521bece090029080e101801486f7127c00a4307860e00521b9c40500290d7e992801486b747c400a434fa75600521a5d2d100290d269448014867f436c00a4339a1ae005219bc5a300290cce978801486634ca400a432da6560052191c58900290c7e2ca80148637146c00a43178ace0052188c75900290c362c5801485e71d7c00a42f18eba0052132c5a1002909262cf8014846b166c00a421f8b2e0052108c56d002907fe2b4801483eb0f940078718814718f405141ef882e076e1ce810e83973cec3538f2282ab119c30181548393091c3494125802a15a4306812523c21a4a0dcc0150ad218341ad41ad9e721a9c77d419da0b6419c82186731ed5062e14e8426831306240c28f2682df0d143b141638aa212d43be415da60a0052039c07301d1056632f8014826b146400a41278a0e0052061c7a50029030643a8014815307fc6fd409d8d1a00541d6891f23e22a5c00a91f114c600548f891e314f615846b0812320460ca42528a95080a029c64888ab103e094498a8a66812b1a8c8ae406f8c96194494c4063829a142c81c40538c7e0a7a00ec0a90481005600e8014803f043c088809b188d005619f806f046a018c029943f002a099434281ad029621dc049801504ca014c087811101ba030c0e287a9003d021e2d786be80df01bc19f801d802a0072037c68d00c7005403181d704c9007e0b181f4802b01bc029801f002a08d4397824701e61de4271833f012a0564075819d070e15940d680af0222029c0438249013a049c42a87a1008d02761d791e90391021e029801f09c61de40ac84a9043e07d2037c15d00a6007c0f7801503b604d40e58347010e03ac17986eb06aa02f422a401f802a0304384801f067e03cc0c5875522fa08441a3401f83b601bc3aa80150e1203040c5917d003e014c04e8513048e18bc04986c10d8618ec08782c7283a1a641f6816f088901be029823503b60ebc8f485a5014e15f4037401f846a06ac0ed81b912a6007a14ec08d06190a1e0bd8efe84cf08f4121804f28c5086674688f083ff064c4734155853a4b62073c0c50bc200a2056c45f02aa02b45348a87066a1d240738a62815b2a5453d84b1115a1dec1c3856314a202b422f81ae82ab06ac53d80530ebe05540ea83af089211ac528831f14c20bc20eac1d114790556029875f03aa28f44098169151a142c0298a690e12146c0aa41d580a6159c1f340d18d4617ec06841c1884216820b1d42d0a1100760e88264802b014c00a801d04ce057619f81dd00c500561a1801480df159402387a7115e01bc34b4015813a144c00a801d04ce0cfc0b084d70766483430d8163078a0e040ae84ef0382082414b41c18026)))) (q (q (ReplayFast.packedGroup 6 0x1dc04981e1022201fc3814077872a003c181831f0222043c1b4809b00ee06cc623401f872a067c00782ef05be517c00f40a5801e4ecc181803b0666051c11c85eb045a082413380a4828f024c08083db047903d604988ee817702ec0ee80f4827b05e40b88ec0826f3b540c28fae80f7049c20d807a824f0c6c171407b8636013609a803b00f601341fd8337018a114406d800102d20d04121821703350006186826306d2043c0e385b706ba000410782f880f716c4100874b04820d0403d8169048e493a08bc2e3084d045617983530d86054c0884091855e00ec216846d018e5042027c5a508fa0454186832d0662169408b8307069218bc1aa8889198a07341cc804f0122091208bc117045504562d2862f068e045418683b3065a28fc0e6831902ae0b441a481b7198a013c12041158b4a11f2086c2f30d810236088810d06920c1c04680eb06aa0e62030c061086503ee53d8a8101e711ec54a40e3829e0b940a684e6809f0454027802a819f051c5464069876604dc0e640298e3e2bd2013cd3f0033006404d802701fe04bc00d800d12920d6c08280cf005208f4136813d007623aa014c02701fe006404d8949020a033c41b810300f2015c1ad800d003604bc1c58237005204f4475813500d10346170866703a22ae436e8abc80d31c2403480d10d6607445a1815f01ab3b440c28faa81a3404484081731e7101a638480d1050a06f43178069028a419a068c6b303a209841798604819f0d14a03409d82e23af2014c60d0e99009e4aa80e3000e0eb400c824d18721834316803903024acc07d809d25de408c11b8ce90eee484a00cc38b0032488c12686f904e208b495f80ce80330e2c07f801b0052044400c8239004d00b60bb802c81430754515408b861a0922040c379055a2ac2037c21507ce14e202ec6dd0dfe2f4a02dc461058500ee049800a806706e400240118dea094c75f400b821e04440e0800b026a0c6c0088033028201240d880d503460844062803b010210dc1e28252807700ec356869f18b63bf40c38ef880773bc463786a11e46061c78f4033863604d400581c1002200cc08780dd00b601747788c6d18d200141348eb5005a028435085dd0076097c1ce841b04620bac7888f0b1dce1ec43db860b0c7201ac94e880f09464b6420392a1085e063a02ec10f01ba04d4356869f0d5200bc7568c5918aa0dac77a82f70bba00ec118839d08363b947778eed088216b440488110d2a1dd431a825b253209dc0fc405b826a0c6c045812b1d5a3ad475485dd04be03cc758840f08363acc75c867f10de1f6c15a83b908a900ce08783cb00b600cc02e806f014204ac75a8eb90ba2049c60680d127463af423682be824f10e422094111d61028635586ad1e3501be7568ef11dea1aa40954033879608dca31800f0dea0284129802d0d5a0bda016c4571dfd00460e0800b026a0c6c01983cb00b60044016841b046e518c0bb800f06b61ab4037402d863604d401983cb00b6004408781c100160174093802d084d049e00581350636103c03c839d02b601bc007848b041101be09586f50892094c0858fe680bb043c257808b024e0e740ad405b821e04440a0835b018a518c1048593024d0046019800b030a0bdc7e78237002208a47e5840f005900ce0e0800b026a0c6c02e805b005e06ac019808b02563f6437a837b00f900ce2ee8033021e04d41b5839d00de017c04287832462497c94c8653254206147e78fcb083600420d7c179030a3e820d5c05b00ba043c08881c1026a0c6c0a0804901aa031404081790636050410881a3026a03540058d2d208240dc37a869f286e40fc0c3c31f11b2058a02dc05d021e04440e0800b026a061c02480d501021ab435580050372016c02f9061082a4162040c31b028203141ad8135028e06ac0d8800b065610dc1e280bb19260d8c04080550e1242120c3c111014e07040058135063606140fb8bc70116061c1bd800f06f20a343c5855f06fe2dfc0d7825f05ad061e09a808b06361bd42248187045206e47f3805f081e3fb2045c1ab028e0e0ca2f835b095e0cac05d405d821e04440e0800b026a0c6c02e808b030a07dc129837b03e107de08786ad000a09a40dc839d00be3faa0f8cbc70dc20a32045c1c1001604d418d802f0116094c1bd945f00f9022e019810f026a0dac1ce806f00be02143c1923124be022c7e7801115a6106c7e5406f830a3f3202ec6d90282012406a835b018a1ee41f0825303e200bc019806f0f6e4cec042805b00ba017c81a93e7205501be2ec929900de194c38341f18d5a1aac00282cf0372016c1539049046241820e0c111021e026c0bd840f08361b0c35e82f3005a0a5c0118e0f068e087414c81f1020506e601982eb0f66380a0c3c1851f7d05ee09a862f0d7a07bc2134177830a06447ee40f388820702050c291030e3afa016c127274611b2005c093026a03cc088810f009203540058f3702f241fa005c0f30016024c016817b0ec5002e18d88890282024c08881f703620124062810f198a02843cb831f0d360c6c0a08211001604d41ce86b911b2058c63d8e331cea407c2e940a186b6009435f83dd0206028414d88f481e7024c08880f302ee00b4049876303133cdc0c2900e81e705dc0498135063605ec079822106ae066a0bbc177012604d4087813b0442) (ReplayFast.packedGroup 6 0x4c03480150076005c384803f0802050404588710042003c1788043068e2334105818f1fc90086384840102821d8c06f812b04a6015480a4015811600fc18681a500be008400982bd0126044406c800f072201ac00a8763075e2a2c1b191fd113e16fc7bc942b10f10056035805f0026008401f809302220364045816d080201b417180150d76109c9f3802280db0c3443c91fd06c2233a035c05f0026008401f809302220364051824f119d017e02f804d066601ac1a7840501da023c0bd406b82da01ac3a289590952043a035c05f009a0ccc034808f053a05ea02fc16d00d6022c3b1816d00d6013402f803f0802003c69f80eb0952235c05785bb04ba04449ea87450626001411081810d5a01f202fc16d00d6022c200830d034a1d8c39a819f0aa21ba424b404d80be0132035c37d09ae196c0b5405f9a7e03ac07780af0615013600b808b02da100418681a5009a0c4435d84451a7e03ac9ea84a9015e062a026c67b0e6a03342a84043834a0c3439a8551007e10040a0811d0126060201fc30d04220cfc021808d016602f404981bb021e03bc2548429077a028c01d403383fe05b40cd804502d1002e212840107520a7447040058126002c01f8005006500fe002803f012610aa01fc093000a002c78c803f02fa3b2a01fc005084a17a401f800b00da00c4773860b00d6013402f8407099e05a43a283370665017e0358ef1103621cc03d404d80da002c00280311dce01ac30582fd063a061c2d4403f800a024c317842a80673c640ca8efe800b002c0498f2300da002c00280931d96013401f8eff18de0c6c019831f043e04440b88eb500920d0401d814102c6114c16685e506b618f435d8678809b0ca4143403f9dfe0c6c09a8ecb02e23ad43848f2109b2033c0a08345031d00b60a6818c800b0014049870f00590016005806d009a1084088862f046e10841188ee70842106c01f800500d63c2c778810f089e3ad402f87bd00f7096c990827d02023c7a02fc5e32462497c3b793e2809b0c6c0498427009a0442019c1a9034e02bc635400b80da020c07e81050222002c019807b084d0136093804c806704d4118823701060444087844f0162182c0f28075014e037402f8dd9010a01fc3c1878105fa1a5494e816b04b6101c96c81130b061dcc218824b0c2620ac23a93b706e1002e08280fd02f201b402f800b083608dc0028dd9046202aa005c179020a06147d290370106044407e806d00be0b34005906305d200ca082c179020a064c82f410581fa020c215806d020a042c18b81ff0e060442085c33302da05a2082c03105fa0c7408282371bb1041603f910919c2443203fc05f00fd02c60c28fc2815702143c1925f206e414c81681b9016202ac9db9063087209649d9906481fb06440bc90490106043c088844f02ed01fe3c3863480db024c788810f022205e40c29059089e3faa033c127085501462648ad1033214c2020c4e5054a0f6201ec1dd00dd00d611b842a802b012c3eb4009a0d2002482b805104c900261f18009007a10e400a8ed7006a18bc132841520ba017c02080b1010a420c8148781045a1a54818825b04fa0492020c05f02aa00f603f80fb0c5e0026020803d0011010683b8f450426411201ed0770d5e4112004d07707c6019c01e807f001210241ee8c3c807b019c83b85d507c610e4243882f24624a8401e8fb120ee0104004cf6d0012417420b826480830104082806d013630f41d080fc80cf41dc76b8067006a10e429a928a80ff09940339045082e108482e90770ce61abc7b68541020a3d12033ced7006a01fc822810b20fe099409a81b31dae0f8c83b842700ce06c20d9c41520ba2304841801f040d01fe76b803507c629ec220907f04ca04d407d807f0d3606cc83b84270baa4f9c818860107d106ce20a86b520ba119c8414051883a106c83b840f20ba17fc834831b1dae09840c8805120a206cc21c81ff07de0c941248f6d061a06dc166811125661fd20dbd06911aa41fc354901f20520ba438641b388220fec81485ef203e1aa483f41b1a7ce40c20d7c33517b906ae2918295001e10f20c7c4a10429061e7908f1909a23c42034c30d00d106060d7828a82e747cc90a4155887205520b2c1d10051055e0ab903b0d4640fa0abc6a70d5e41ca0a3c26f22b504f60fd842a81a3034409985b4826f04f409b4095812a10d40a34095839602520a9c4ed02d104560da8114828f1c2402a8ed4812b450404a914e81db0a7425440a587921bfc02a8281171501fe03f80ed014a181c5dc40a58592051c60880ed014a01fc09a862f1902304c32382fb1832080c1c7947b0431051e18d80a481db01fc07683dd17ca075c59d40ed95ba07745f240a584ca01fe179807f17ca075c0ee833d15022cec56e835b0086091c5bb8c010b9a2e6203fc31118310166036805880c3064c800401f801e4ecc00f86b90c1a018401d81e2803f003c9d983030c1a007c11d807f026a0c6c01d819f03fa10cc17683410dd20c7ca2f8111021e026c06c827b00264a444be407f860605b400793b3003e183411d868f0202190c03f866528f101fe14e807f0f720e6c1ea830680ff18b41bd800f07f62f5c1a3831501da2a7200fc30302da007a03bcdb326661b140b2401f8c1a003c9d9837b014a067c0fe84330dde1904049801f047a)) (q (ReplayFast.packedGroup 6 0xabc00e80230bca19e4015845928f1002e00c80030016085c1d8880b06ce0c9c1ac80290126043c078879711d600cc1e7947880674f341e2835e8063002c049810f01e200ca014c0190006024c08780f1022204d4014800f008204d4317823100610106049810f01e2002c01d8033854a0132007c00b0126043c078804300760a94007402987624904921826b06ce089200cc0930222043c227800307620c6414f835902ba002c026400f80021af40ad85228007003c001800b0126043c07880010032005c1a382a50052143c000800f0016024c08780f10006006400b8347054a288401580cb0b06142c0b485230c42053c37f8183063607a42ab94308057002c1e740298002148c51080930222029c08780dd0b0e07440eb8ac102960e9c0e287ab103a00a41eb816d092606ac2a986c68053075c0e88ac10296024c08780dd0002032c0b4850b0b72060c18d81e88033000446682a5067a0cd42558b1c802f024c0008017026a10540b48005051200640bc9047039240ca00ccec91dd61a9c21a4017804202a2007c62f0007002c049810f01e2003c35e86c10622043c088809b0002000c18d80e1005200ac47581310a49000e32380030086044404f810f00021b440208135063e087c0a980cb27aa16f468a90b9026615440af849702323eb2007c00b01260444000800f064604d41eb816d0672102c21680e109aa06ac421852311f244ea007c00102d2024c007809502f20022007c00102d2002c0658093021e03c43848763001e0d1c1528523031e038c00b400f801e0c0c0058093021e03c41448019085206fc12240198002148c028833d0169002e13e80930222029c000835705e60bc40388045000e0064005805302d21c2400a8033026e2e5c0a04053821e044404d813507ae038406c403381260444053800102d21c2400a8061026d005600086b303a22d0c02d805d0029002e038835705e20bcc08780f10222084421480bd287e05b4005809111c2086c9ea4019800e0114038835705e20bcc049810f01e20444029801928b60d9c1ac92e10066084405e80f902da002ca3c403385e60bc40498111000200cc02a820d00be01860b7814080bf23ac090841b0f0901560ba83130441014e1ab8007008a01c41788111000208c44aa806502821bd40688033806601da026c0010a49002e1ad8429287e002a025c1650c09011e3ca80438222019c213403f80e6076a018c31b07621794650829f06ce095419386790c1e1c14062820d039e124200cc5e500020d5c13c81c300320eb490c805307bd00a6087811101360004006844f04ca00a41eb816d067223bc18182e3006210b435d820702e619ea014c40304ca043c088809b0002003403a844f28f205a422c82e3008a0ec4477841f00621d1c3b18275242a1aec09e401782ae419a00acb3f1686157c094873308c220f40234011821e17c404c81bd073a1ab4002400b8cf600ea000c00103ba002c1c48001077200543b1800f048e04041eb803f010200a400840158002002c1c4803f08020c4400a801703ba0cf4573837515ed005e005801300d200041dc83d7007e063a00ac00b07120c4400083a907ae004c03484ff007e100425081dd067a2bac1b68ade8003002c1d483d7002601a43848389048e005408086b90d6e07bc17982150126002c00983d703fe00fc18681a5021e044421384a908a200041fe813706ca4f92000c3a9007607fc20080db00010056005801300d20e241eb803f048e100400a801705e20fb406f8029014a0f241828c27035e047a00bc01500160ea41eb801300d21c2412381a508b60854049810f022218bc35e84592166109c3dd880d0046007417482d9038e04da00ac00b07ae004c0348709007e100400b82150029005e00583d7002601a4384803f08020fb406f8055002b024c11f401180160f5c00980690e1200fc008915b07da037c02a4013811e0f4a008c709031e456a005c0930016037c1be8013060600fc200811106c600541508021121e0d14095825300c2004200ac00b06fa004c01f8135043e0f34642834304f5002e0098303001604d410f8093021e044400b8069053a02fc00a867b0c5e0b1a00ac00b0126044400b80690096043c00a844f00760a0c005803b002e004c29d81a50802091c181821f0126044408780eb002a071c2278069009602fc0218789053a04d401f8d1505ce4f5409d842717121bc42e180870175010e1ac82571a6a03dc5a840178026002c10f8093021e044400a844f038e03bc07581350a7600fc12381a504f605ac08d80170076081402181010e1206240c7847700f9010e35f8643010d005e85983ea802b004c005821f012604440878401002e320400a862f022d005e1fe83b3001604d43848013043e024c01f824702020024169818f00fa05e40d64015812604d42078415058d002e01f8401061a010c00a81e10126002c08888eb046605041898017280d005600a8043870201a40b0808f08c9005618681e1002614dc01f8247002a13dc00b82228043043c0a88110802f0d1c049862f0b4a219c08780e1077d005618681e1007e10043a280db01ea200c3a283470062024c31785a510ce0362009c333002a00ec0268015007e1004045816d002601a4384801705e60c441a388cd0dea0a4c0c781dd051e45e200bc33302da) (q (ReplayFast.packedGroup 6 0x29ec00681ed0fd61fbc3f4881d108e224c39586af002f005c225851f1729005e00080a701860b42006c00100062a540eb814f0dfe142c1cf833d003214543f587ef0fd2211c44981eb04fe005c0e9800d0b0622c426e81a1012e14b43c740198002000c007814f0dfe142c54a8a7b003207ac00dc84123d6212c00a40198002000c15b82b906a20794007814f0dfe142c19e8a9514f6182c12d87bd111e005c00c862503a603942c186331156211444d884b28621b9416a40198b021ac200bc0010006003c53d80f303a50056000844d0016000400a8a5107e6108c00b826f0e120004001800f01f6041c0f94017800600041cb83070172057402483f3026a03241ff81070202016406b40158016005c0018001001e29ec54a8653067a48741f880a708e22962007c0070782001c0018001001e0ee40ff8a95002a002c8f18a51055a04d4124876307560fc41d9810702021c240a3401780022a5a00ac001147a075c007c00114e20f5c0038001001e0fd454b400f80022a340098a87001e28ac1c191e3024607645284013800e0cb2004c00104de0022007c38703bd00362c1854a800b00040078004800700040018a6907ee0034000847c801b001c000800d02c22a34009840d14c624441968a86802700041fb82d0801b00040098a968007001c000800305e60d2c0098249062e243c012853d04220d141d284190905000e0008007001a005454686ff002e08d418d8002802f08440054015801a056400540038002053c009839f0006052454b4013800e0cc2008c343106e19ec8ba400780020c3405080110a160004003838d070600440098017002a0c8c186834318fa0f1c083831f0b8e45b466481911e51005e008800707ee004a00ac001061a0284003838d0202004463e80138002001c191830d099a0022008c00106462a32007c3a314e1001e0038001061a28f2004c00902be000454640098e1205a400484392086419c00782f30d360ee4243862f106604343ef801104fa0aca007c001152a1abc35386ad20ea420495f8098801305a438480090002410c83390750d5e2a5408682f314f62a34008827d07ca003c7a18443016e4154813850b082241b2008c00120ea23c407f86170339003e00087f701a603a40ce40098e1205a4833862f000205a43848a9500120bc482186a70d5a42041038098801b0004538400b8002111a003c001021100160008a3c80072a1c000c00300020014003800b054a022408780f10201001e003800503ea000a005c001001602f40038005000608440b6803f00760404006807101262382006c03b000e00140018001042205b401f80930856007c1af400b800e0014000921d06e60aec01d835e800f1da400040058002001c00280c51166013a002c0010006001435b86b90126000c108816d007e043c215842703160c6c01d83fb054a16c42d980f10d3100160018001042205b401f80930c5e0012000c001009a001e17980930c5e0452002c0430d8500062d280070006024c00583d7007e011c00380010006002c1eb80930202148c002803b25b610fc0b4818f00210016003800100160f5c0658093000600fc06081e90a0a0014080810f0532148c96d800d0d5a0c3c8a3913121fe3bcc01a870b005d003600380010006002c04983d7007e4b6c06580c103d21414063801322860264037803d0101002e0498003000213540d58005007e32f409a82dc800f024c0018101008a484c8fb800700e2070c13e80a70002002c201800d06460f5c03b84fa801b00040b4801504e5002e00192110202070c003921912aa00ea001c0010126043c088809b0006040c03c800b00861af4006804b001a024c087811101360004001810300f2002c21580430076056c35e80c5065e1812006c093021e044404d80010006040c03c800b0856010c01d800d12920a2400b82e90481002e049810f0002000c088809b001a040c005800f0032035c00b831b068a222200cc62f001e0ee4049810f0222026c00080030206015c097800d1292006c025860504220e0c0b681450792142c00c81430636060c0318771205d006600783450015005e06a81790139003e3178093021e044404d80010006040c03c8005001e0d6c06384d4801f0004001845d0126043c088809b0002000c0818079000a006426a80170016003400d80d7001e0c6c1a082ca8033024c087811101360004001810300f204bc006801b07ae031406080cb027e14840c0802d01a9005e0058093021e044404d8001000600341db845d01ae04d418d83470e1218b43158039002e0064073818f047d0066049810f0222026c0008003020601e400284d5001e068c1c9815d1ace42cc16d40178126043c088809b0002000c0818079000a0d6c9d184d4801f024c087811101360004001800d087a19ec798817920f1002e049810f0222026c0008003001a18bc144845d0126043c088809b0002000c006862f0512252411e810300f20014097939d004e012c302801728c622cc19786a70601000e0498111021e000407880030762002c00e81350032113c096816705820a8c007862d0c56085c651880b047a0d641b79463006e0bd200cc00b0006024c00c810e803b000c405800b0006024c0878021032d00660cb880a8017000c049810f01e204440148031042e328c40582550016) (ReplayFast.packedGroup 4 0x1c1968001000a00241788a97001e000c09c84d7015a28aa001c0010006001400482f1152e003c53d8a950c9e2a1c36e8a630dea0cec184801114d10026000800500162a5c1c783c7000e0004002800b152e104c004813507a1002e0038001001e002c534800d14561cec00283b501590036000800f14f6158400283830272048c2378a6280170004001800f14f62a5432781b5150e1b7421d88ab103e00145408251014e0dcc1fc866e800b0004538800300020ee40078a7b152a002c009800d002a212c00b88a9069a00143f28a8714d207741bb8a2b081a298a006c00300022a541568a5103ba002c0eb8001147a29a42118a2a8017002c39d8014801700040eb8a3d00020ee40068a8d026a002c0018763070900360018001073e2a5400682ab002a005e0008003001e0cf454a817f14f500360008003001e0e7c19e8a9514f600340bf8014801b0eec0008003001e2a5453d800d0a5214ac00d82fe801b00040018a95001e00641568a51029e1bfc285833d077229ec00686a50d4e1cac4498895104e207400b40198002000c54a800f029e1bfc285839f067a29ec32686490d561cac44987e9104e14540f681eb03ce0ae4305852f04b500360008003152a003c1568a51029e1bfc285833d0772)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36625 : (runProg 6 (evenMask 217) (s36625,get4 s36625 0) p36625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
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
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7275,(R u1 Z3 1)⟩,⟨(R u84 Z924 84),(R (R Z4691 u63 63) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1783,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1783,Z1783⟩,⟨(R u49 Z2579 49),Z6536,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z139,Z3826,Z7393,Z139⟩,⟨Z1154,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z1154,Z1154⟩,⟨(R (R Z2052 u8 8) u36 36),Z6018,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2787,Z6668,Z2787,Z2787⟩⟩,⟨⟨(R Z351 u103 103),(R Z4158 u103 103),(R Z7575 u88 88),(R Z351 u103 103)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2243,Z6190,Z2243,Z2243⟩,⟨Z3015,Z6832,Z3015,Z3015⟩⟩,⟨⟨(R u12 Z574 12),Z4406,(R Z7742 u104 104),(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6410,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,Z7092,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,Z7311,(R u65 Z28 65)⟩,⟨(R u84 Z972 84),(R Z4754 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u100 Z1864 100),Z5845,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7503 u88 88),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R Z5065 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,Z6066,Z2152,Z2152⟩,⟨Z2844,Z6704,Z2844,Z2844⟩⟩,⟨⟨Z455,Z4202,(R (R Z7635 u88 88) u104 104),Z455⟩,⟨Z1407,(R (R Z5257 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R Z6230 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3072 60),(R Z6861 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4468 u63 63) u127 127),(R Z7799 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6442,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3451,(R Z7176 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R Z7340 u88 88),(R u65 Z62 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4800 u8 8),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1936,Z5939,Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R Z6598 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,(R Z3992 u8 8),Z7524,Z286⟩,⟨(R u93 Z1292 93),Z5127,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z6106,Z2182,Z2182⟩,⟨(R (R Z2891 u88 88) u104 104),Z6762,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4250 u63 63) u127 127),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z508 u76 76)⟩,⟨(R u84 Z1441 84),Z5301,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),Z6272,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),(R Z6916 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z724,Z4546,Z7830,Z724⟩,⟨Z1639,Z5645,Z1639,Z1639⟩,⟨(R u113 Z2514 113),(R Z6472 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R Z7214 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R Z7371 u104 104),(R u1 Z99 1)⟩,⟨Z1111,(R Z4836 u8 8),Z1111,Z1111⟩,⟨(R Z1974 u104 104),Z5990,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2768,(R Z6624 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z320,(R Z4043 u8 8),(R Z7544 u104 104),Z320⟩,⟨Z1343,Z5173,Z1343,Z1343⟩,⟨Z2214,Z6142,Z2214,Z2214⟩,⟨(R u60 Z2962 60),Z6802,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z557,Z4350,(R Z7696 u64 64),Z557⟩,⟨(R u93 Z1490 93),Z5445,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6369 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7028,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z4618 u63 63) u127 127),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5723,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6502 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3563,Z7243,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z7283,(R u1 Z8 1)⟩,⟨Z934,Z4704,Z934,Z934⟩,⟨(R u100 Z1799 100),(R (R Z5806 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2590 49),Z6542,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3830,(R Z7489 u88 88),(R u100 Z174 100)⟩,⟨Z1165,(R Z4889 u8 8),Z1165,Z1165⟩,⟨(R u45 Z2084 45),(R Z6026 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2811 u63 63),Z6678,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4170,(R Z7605 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨(R u12 Z2249 12),Z6200,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6839,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z4419 u63 63) u127 127),Z7752,(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1527 93),Z5528,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6418 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,(R (R Z7110 u88 88) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R Z7319 u64 64),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),(R Z4763 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1868 100),(R (R Z5852 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u84 Z2661 84),(R Z6572 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z256,Z3876,(R Z7507 u88 88),Z256⟩,⟨Z1205,Z5071,Z1205,Z1205⟩,⟨Z2158,Z6078,Z2158,Z2158⟩,⟨Z2852,Z6750,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z472 12),Z4220,(R Z7641 u88 88),(R u12 Z472 12)⟩,⟨Z1413,Z5262,Z1413,Z1413⟩,⟨(R u45 Z2303 45),(R Z6246 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3076 60),Z6865,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4511 u63 63) u127 127),(R (R Z7807 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5587,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),(R Z6450 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3460,Z7183,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R Z7345 u104 104),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z4806 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,Z5964,Z1946,Z1946⟩,⟨Z2737,(R Z6603 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z290,(R Z4006 u8 8),Z7529,Z290⟩,⟨Z1307,Z5141,Z1307,Z1307⟩,⟨Z2186,Z6115,Z2186,Z2186⟩,⟨Z2916,Z6768,Z2916,Z2916⟩⟩,⟨⟨Z512,Z4316,(R Z7673 u88 88),Z512⟩,⟨(R u29 Z1469 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6280,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3196,(R Z6951 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4552 u63 63) u127 127),Z7834,(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5652 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),(R Z6479 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3530,(R Z7227 u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R (R Z7376 u64 64) u104 104),(R u1 Z103 1)⟩,⟨Z1127,(R (R (R Z4848 u8 8) u63 63) u127 127),Z1127,Z1127⟩,⟨Z1984,(R Z5997 u104 104),Z1984,Z1984⟩,⟨Z2773,Z6636,Z2773,Z2773⟩⟩,⟨⟨(R Z325 u8 8),Z4122,Z7549,(R Z325 u8 8)⟩,⟨Z1347,Z5179,Z1347,Z1347⟩,⟨Z2221,Z6154,Z2221,Z2221⟩,⟨Z2979,Z6813,Z2979,Z2979⟩⟩,⟨⟨(R Z561 u76 76),Z4362,(R Z7708 u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),Z5460,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6382,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7054,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1735 u36 36),Z5734,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2551 113),Z6510,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,(R Z7256 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7288,(R u65 Z20 65)⟩,⟨(R Z959 u20 20),Z4714,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1847 100),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2604 113),Z6548,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3854,(R Z7493 u104 104),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1187,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z6038,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2835 u127 127),Z6683,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4182,Z7614,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1388,(R (R Z5234 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6210,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3054 60),(R Z6848 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4434,(R Z7771 u104 104),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1531 93),Z5555,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2453 16),Z6426,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3370,Z7138,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R Z7331 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z1024 84),(R Z4772 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u45 Z1886 45),Z5864,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2681,Z6582,Z2681,Z2681⟩⟩,⟨⟨(R Z270 u8 8),Z3881,(R (R Z7511 u64 64) u88 88),(R Z270 u8 8)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5101 u63 63) u127 127),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2162,Z6086,Z2162,Z2162⟩,⟨(R Z2861 u64 64),Z6754,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z492,Z4228,(R Z7653 u88 88),Z492⟩,⟨(R u12 Z1419 12),(R (R Z5267 u63 63) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2310 45),Z6254,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6874,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z714,(R Z4522 u103 103),(R (R Z7811 u64 64) u104 104),Z714⟩,⟨(R u93 Z1590 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z6456 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R Z7187 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z7352 u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨Z2749,(R Z6609 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z294,(R Z4016 u8 8),Z7533,Z294⟩,⟨Z1327,(R (R Z5147 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2197,Z6126,Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z6775,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,Z4327,(R Z7678 u88 88),Z524⟩,⟨(R u29 Z1477 29),(R Z5423 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R Z6292 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3206,(R Z6979 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4596,(R Z7841 u64 64),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1659,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R Z6484 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,(R Z7231 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7383,(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1998,Z6002,Z1998,Z1998⟩,⟨Z2778,Z6648,Z2778,Z2778⟩⟩,⟨⟨Z332,Z4134,Z7554,Z332⟩,⟨Z1354,(R (R Z5186 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨(R Z2993 u124 124),(R (R Z6821 u88 88) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4370,Z7719,(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1498 93),Z5477,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z6392,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,(R Z7083 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z883,(R (R (R Z4647 u63 63) u103 103) u127 127),Z883,Z883⟩,⟨(R u100 Z1751 100),Z5739,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3579,(R Z7264 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7292 u64 64),(R u65 Z24 65)⟩,⟨(R u84 Z968 84),(R (R Z4731 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u100 Z1854 100),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z218,Z3861,Z7498,Z218⟩,⟨Z1193,Z5060,Z1193,Z1193⟩,⟨Z2136,(R Z6054 u88 88),Z2136,Z2136⟩,⟨(R (R Z2839 u103 103) u127 127),Z6694,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4188 u63 63) u127 127),(R Z7626 u64 64),(R u65 Z441 65)⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨(R u100 Z2273 100),Z6218,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3062 60),(R Z6856 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z589 12),Z4454,(R Z7795 u64 64),(R u12 Z589 12)⟩,⟨(R u93 Z1535 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2482 u104 104),Z6434,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3385,Z7156,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7336 u88 88),(R u1 Z42 1)⟩,⟨(R u84 Z1031 84),(R Z4780 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1924,Z5899,Z1924,Z1924⟩,⟨Z2705,Z6590,Z2705,Z2705⟩⟩,⟨⟨Z281,(R Z3983 u8 8),Z7515,Z281⟩,⟨(R u29 Z1267 29),Z5120,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2175,Z6094,Z2175,Z2175⟩,⟨Z2871,Z6758,Z2871,Z2871⟩⟩,⟨⟨Z504,Z4236,(R (R Z7661 u88 88) u104 104),Z504⟩,⟨(R u60 Z1426 60),(R Z5286 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2315 109),(R Z6262 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6879,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4534,(R (R Z7816 u64 64) u104 104),(R Z719 u80 80)⟩,⟨Z1606,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,Z7208,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R Z7362 u104 104),(R u1 Z89 1)⟩,⟨Z1095,(R (R (R Z4825 u8 8) u63 63) u127 127),Z1095,Z1095⟩,⟨Z1969,(R Z5983 u88 88),Z1969,Z1969⟩,⟨Z2757,(R Z6616 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z298,(R Z4030 u8 8),(R Z7540 u104 104),Z298⟩,⟨Z1335,(R (R Z5164 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2209,Z6134,Z2209,Z2209⟩,⟨Z2946,(R Z6794 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z551,(R Z4338 u103 103),(R Z7682 u88 88),Z551⟩,⟨(R u93 Z1486 93),Z5439,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6358,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3304,(R Z7011 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4608,(R Z7847 u64 64),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5697 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6494,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3546,(R Z7235 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7388,(R u65 Z127 65)⟩,⟨Z1146,(R Z4874 u8 8),Z1146,Z1146⟩,⟨Z2032,Z6010,Z2032,Z2032⟩,⟨Z2783,Z6660,Z2783,Z2783⟩⟩,⟨⟨Z347,Z4142,Z7559,Z347⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨Z2237,Z6182,Z2237,Z2237⟩,⟨(R Z2998 u124 124),(R Z6825 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4388,Z7730,(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1502 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),(R Z6402 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,(R Z7087 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z907 u20 20),Z4668,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z5748,Z1756,Z1756⟩,⟨Z2575,Z6528,Z2575,Z2575⟩,⟨Z3594,(R Z7269 u104 104),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z7278,(R u1 Z4 1)⟩,⟨(R u84 Z925 84),(R (R Z4692 u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1787 u36 36),Z5798,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2587 49),(R Z6538 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z141,Z3827,(R Z7394 u64 64),Z141⟩,⟨Z1155,(R Z4883 u8 8),Z1155,Z1155⟩,⟨(R (R Z2053 u8 8) u36 36),Z6020,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2797,(R Z6670 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R Z352 u103 103),(R Z4160 u103 103),(R (R Z7577 u64 64) u88 88),(R Z352 u103 103)⟩,⟨Z1370,Z5218,Z1370,Z1370⟩,⟨(R u60 Z2245 60),Z6194,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3041,Z6834,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z575 12),Z4408,(R Z7743 u104 104),(R u12 Z575 12)⟩,⟨(R u29 Z1508 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),Z6412,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3352,Z7093,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7312 u104 104),(R u65 Z29 65)⟩,⟨Z979,(R Z4755 u8 8),Z979,Z979⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5846 u63 63) u127 127),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u60 Z2633 60),(R Z6566 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R (R Z7504 u88 88) u104 104),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z5067,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2154,(R Z6070 u104 104),Z2154,Z2154⟩,⟨Z2846,(R Z6710 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z459,Z4211,(R Z7636 u88 88),Z459⟩,⟨Z1408,Z5259,Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6238,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6862 u64 64) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4487,(R Z7801 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6444,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3454,Z7177,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R Z7341 u88 88),(R u65 Z63 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4801 u8 8),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R Z6600 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z287,(R Z3994 u8 8),Z7526,Z287⟩,⟨(R u93 Z1293 93),(R (R Z5137 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,Z6108,Z2183,Z2183⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6763 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4251 u63 63) u127 127),(R Z7668 u88 88),(R Z509 u76 76)⟩,⟨(R u84 Z1444 84),(R (R Z5302 u63 63) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),Z6274,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),Z6930,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4547,(R Z7831 u64 64),(R u16 Z729 16)⟩,⟨Z1645,(R (R Z5646 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u113 Z2515 113),(R Z6474 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R Z7219 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7372 u104 104),(R u1 Z100 1)⟩,⟨Z1114,(R (R (R Z4837 u8 8) u63 63) u127 127),Z1114,Z1114⟩,⟨Z1975,Z5992,Z1975,Z1975⟩,⟨Z2769,Z6630,Z2769,Z2769⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4046 u8 8) u63 63) u127 127),(R (R Z7545 u64 64) u104 104),(R Z321 u8 8)⟩,⟨Z1344,Z5174,Z1344,Z1344⟩,⟨Z2217,Z6146,Z2217,Z2217⟩,⟨Z2965,(R Z6805 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z558,Z4352,Z7703,Z558⟩,⟨(R u93 Z1491 93),Z5450,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R Z6371 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7029,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4619 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R Z5724 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z6504 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3564,Z7245,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,Z7284,(R u1 Z11 1)⟩,⟨Z936,(R (R Z4706 u63 63) u127 127),Z936,Z936⟩,⟨(R u100 Z1800 100),(R (R Z5810 u63 63) u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2591 49),Z6543,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3831,Z7490,(R u100 (R u84 Z177 84) 100)⟩,⟨Z1167,(R Z4890 u8 8),Z1167,Z1167⟩,⟨(R u109 Z2110 109),(R Z6028 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2812 u63 63),Z6680,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4172,(R Z7607 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,(R Z5227 u103 103),Z1383,Z1383⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6202 u104 104),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3049 u124 124),(R Z6840 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4420 u63 63) u127 127),Z7760,(R u12 Z579 12)⟩,⟨(R u93 Z1528 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R Z6420 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3361,(R Z7111 u88 88),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R Z7320 u88 88),(R u65 Z34 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5856 u63 63) u127 127),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u100 (R u84 Z2664 84) 100),Z6576,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨Z265,Z3877,(R Z7508 u88 88),Z265⟩,⟨Z1210,(R (R Z5072 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2159,Z6080,Z2159,Z2159⟩,⟨Z2853,Z6751,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z475 12),(R Z4222 u103 103),(R Z7649 u88 88),(R u12 Z475 12)⟩,⟨Z1414,Z5263,Z1414,Z1414⟩,⟨(R u45 Z2306 45),(R Z6247 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6867,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z671,(R (R Z4512 u63 63) u127 127),(R Z7808 u104 104),Z671⟩,⟨(R u93 Z1580 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),(R Z6451 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,Z7184,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z7346,(R u65 Z67 65)⟩,⟨(R u29 Z1056 29),(R Z4808 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1948,Z5966,Z1948,Z1948⟩,⟨Z2745,(R Z6604 u104 104),Z2745,Z2745⟩⟩,⟨⟨Z291,(R Z4007 u8 8),(R Z7530 u64 64),Z291⟩,⟨Z1316,Z5142,Z1316,Z1316⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨(R u113 Z2921 113),(R Z6771 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4318,(R Z7674 u88 88),(R u12 Z518 12)⟩,⟨(R u29 Z1471 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),Z6284,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3197,Z6954,Z3197,Z3197⟩⟩,⟨⟨(R Z772 u80 80),(R Z4590 u103 103),Z7835,(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5658,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z6480 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,(R Z7228 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z7379,(R u1 Z104 1)⟩,⟨Z1131,(R (R Z4851 u8 8) u103 103),Z1131,Z1131⟩,⟨Z1987,(R Z5998 u104 104),Z1987,Z1987⟩,⟨Z2774,Z6638,Z2774,Z2774⟩⟩,⟨⟨Z328,Z4124,Z7550,Z328⟩,⟨Z1348,Z5181,Z1348,Z1348⟩,⟨Z2223,Z6156,Z2223,Z2223⟩,⟨Z2989,(R Z6818 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4366 u63 63) u127 127),(R Z7710 u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z6384,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3316 u124 124),Z7066,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4630 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1736 u36 36),Z5736,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2552 113),Z6512,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3574,(R Z7257 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7289 u64 64),(R u65 Z21 65)⟩,⟨(R Z960 u20 20),(R (R Z4718 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1848 100),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2605 113),Z6550,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3858,Z7494,(R u100 (R u84 Z186 84) 100)⟩,⟨Z1190,(R Z4899 u8 8),Z1190,Z1190⟩,⟨(R u109 Z2122 109),Z6046,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z6684,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z406,Z4184,Z7616,Z406⟩,⟨Z1389,Z5236,Z1389,Z1389⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6212,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3056 60),Z6849,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4436,Z7780,(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1532 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u64 64),Z6428,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3373,(R Z7145 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R Z7332 u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z1025 84),(R Z4773 u8 8),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1905 109),(R (R Z5865 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z275,(R Z3978 u8 8),Z7512,Z275⟩,⟨(R (R Z1226 u8 8) u20 20),Z5110,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2164,Z6088,Z2164,Z2164⟩,⟨(R Z2864 u64 64),Z6755,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z495,Z4232,(R Z7656 u88 88),Z495⟩,⟨(R u60 Z1420 60),Z5281,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2312 45),Z6256,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6875,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z715,(R Z4524 u103 103),(R Z7812 u104 104),Z715⟩,⟨(R u93 Z1591 93),Z5621,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R Z6458 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R Z7203 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7354 u104 104),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z4817 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,Z5980,Z1960,Z1960⟩,⟨Z2750,(R Z6610 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z295,(R (R Z4018 u8 8) u103 103),Z7536,Z295⟩,⟨Z1328,(R Z5157 u103 103),Z1328,Z1328⟩,⟨Z2198,Z6128,Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z6776,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z528,Z4328,(R Z7679 u88 88),Z528⟩,⟨(R u29 Z1483 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨Z3207,(R Z7000 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z780 16),Z4602,Z7844,(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5692 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6486 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,(R Z7232 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,Z7384,(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),(R (R Z4868 u8 8) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1999,Z6004,Z1999,Z1999⟩,⟨Z2780,Z6654,Z2780,Z2780⟩⟩,⟨⟨Z334,Z4136,Z7555,Z334⟩,⟨Z1355,Z5188,Z1355,Z1355⟩,⟨Z2233,Z6170,Z2233,Z2233⟩,⟨(R Z2994 u124 124),(R Z6822 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4378,Z7723,(R u12 Z567 12)⟩,⟨(R u93 Z1499 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6394,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,Z7084,Z3320,Z3320⟩⟩,⟨⟨Z900,(R (R (R Z4648 u63 63) u103 103) u127 127),Z900,Z900⟩,⟨(R u100 Z1752 100),(R (R Z5742 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2556 113),Z6520,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3589,(R Z7265 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,Z7307,(R u65 Z25 65)⟩,⟨(R u84 Z969 84),(R (R Z4732 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u100 Z1858 100),Z5839,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2615 113),Z6558,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3862,Z7499,(R u65 Z221 65)⟩,⟨Z1194,Z5061,Z1194,Z1194⟩,⟨Z2145,(R Z6056 u88 88),Z2145,Z2145⟩,⟨Z2840,Z6696,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z4194,(R Z7629 u64 64),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5246 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u100 Z2279 100),Z6220,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3066 60),(R Z6857 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z618,Z4462,(R Z7796 u64 64),Z618⟩,⟨(R u93 Z1536 93),Z5568,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6436,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3433,Z7165,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R Z7337 u88 88),(R u1 Z43 1)⟩,⟨(R u84 Z1035 84),(R Z4782 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1925,(R Z5907 u88 88),Z1925,Z1925⟩,⟨(R u113 Z2708 113),Z6592,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z282,(R Z3984 u8 8),Z7516,Z282⟩,⟨(R u93 Z1281 93),Z5122,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2176,Z6096,Z2176,Z2176⟩,⟨Z2877,Z6759,Z2877,Z2877⟩⟩,⟨⟨Z505,Z4240,(R (R Z7662 u88 88) u104 104),Z505⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2316 109),(R Z6264 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,(R Z6880 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z720 u80 80),Z4536,Z7825,(R Z720 u80 80)⟩,⟨(R u16 Z1620 16),Z5633,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2511 113),(R Z6466 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,Z7209,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,Z7368,(R u1 Z90 1)⟩,⟨Z1096,(R Z4827 u8 8),Z1096,Z1096⟩,⟨(R Z1971 u104 104),(R Z5984 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2762,(R Z6618 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z299,(R Z4034 u8 8),(R Z7541 u104 104),Z299⟩,⟨Z1336,(R Z5168 u103 103),Z1336,Z1336⟩,⟨Z2211,Z6136,Z2211,Z2211⟩,⟨Z2956,(R Z6798 u104 104),Z2956,Z2956⟩⟩,⟨⟨Z554,(R Z4340 u103 103),(R Z7683 u88 88),Z554⟩,⟨(R u93 Z1487 93),Z5441,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6362,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3305,(R Z7012 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u16 Z787 16),Z4614,(R Z7848 u64 64),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5701 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6496,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,(R (R Z7237 u64 64) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,Z7389,(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z4875 u8 8) u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2033,Z6012,Z2033,Z2033⟩,⟨Z2784,Z6662,Z2784,Z2784⟩⟩,⟨⟨(R Z348 u103 103),Z4147,(R Z7565 u64 64),(R Z348 u103 103)⟩,⟨Z1359,Z5209,Z1359,Z1359⟩,⟨Z2238,Z6184,Z2238,Z2238⟩,⟨Z2999,(R Z6827 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z4390 u103 103),(R Z7731 u64 64),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1504 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R Z6404 u88 88),Z2382,Z2382⟩,⟨Z3337,Z7088,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4670 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1763,(R (R Z5749 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R Z6530 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3595,(R (R Z7271 u64 64) u104 104),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,Z7279,(R u1 Z6 1)⟩,⟨Z926,Z4694,Z926,Z926⟩,⟨(R Z1788 u36 36),Z5800,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2588 49),(R Z6540 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3828,Z7395,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1158,(R Z4887 u8 8),Z1158,Z1158⟩,⟨(R (R Z2055 u8 8) u36 36),Z6022,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2803,Z6674,Z2803,Z2803⟩⟩,⟨⟨Z380,Z4164,Z7581,Z380⟩,⟨Z1374,Z5220,Z1374,Z1374⟩,⟨(R u12 Z2246 12),Z6196,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6835,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4416,(R Z7744 u104 104),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1509 29),(R Z5524 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6414,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,Z7100,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,Z7314,(R u65 Z30 65)⟩,⟨Z980,(R (R Z4760 u8 8) u103 103),Z980,Z980⟩,⟨(R (R u100 Z1866 100) u104 104),Z5848,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u60 Z2639 60),(R Z6568 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z244,Z3874,(R Z7505 u88 88),Z244⟩,⟨(R Z1199 u88 88),Z5068,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,(R Z6072 u104 104),Z2156,Z2156⟩,⟨Z2847,(R Z6712 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z460 12),Z4212,(R Z7637 u88 88),(R u12 Z460 12)⟩,⟨Z1409,(R Z5260 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6242,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6863,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4494,(R Z7803 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z6446 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,(R Z7180 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R (R Z7342 u64 64) u88 88),(R u65 Z64 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4804 u8 8),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1940,Z5958,Z1940,Z1940⟩,⟨(R u113 Z2726 113),(R Z6601 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z288,(R Z3996 u8 8),Z7527,Z288⟩,⟨(R u93 Z1299 93),Z5139,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2184,Z6113,Z2184,Z2184⟩,⟨Z2893,Z6765,Z2893,Z2893⟩⟩,⟨⟨Z510,(R (R Z4252 u63 63) u127 127),(R Z7669 u88 88),Z510⟩,⟨(R u84 Z1450 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2321 109),Z6276,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,(R Z6931 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z750,(R (R Z4550 u63 63) u127 127),(R Z7832 u64 64),Z750⟩,⟨(R (R Z1653 u80 80) u88 88),Z5648,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6476 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3527,Z7222,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z7373 u104 104),(R u1 Z101 1)⟩,⟨Z1117,(R Z4840 u8 8),Z1117,Z1117⟩,⟨(R Z1976 u104 104),Z5994,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2770,Z6632,Z2770,Z2770⟩⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4047 u8 8) u63 63) u127 127),Z7546,(R Z322 u8 8)⟩,⟨Z1345,Z5176,Z1345,Z1345⟩,⟨Z2219,Z6148,Z2219,Z2219⟩,⟨Z2971,(R Z6806 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R Z559 u76 76),Z4354,(R Z7706 u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6374,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7030 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4620 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1733 u36 36),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2549 113),Z6506,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,Z7246,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7285,(R u1 Z18 1)⟩,⟨(R Z957 u20 20),(R (R Z4707 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z5813 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6544,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3837,Z7491,(R u84 Z179 84)⟩,⟨Z1172,(R (R (R Z4893 u8 8) u63 63) u127 127),Z1172,Z1172⟩,⟨(R u109 Z2115 109),Z6030,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,Z6681,Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4174,(R Z7610 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1384,Z5230,Z1384,Z1384⟩,⟨(R u60 Z2254 60),Z6206,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6843,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z580 12),Z4426,Z7761,(R u12 Z580 12)⟩,⟨(R u93 Z1529 93),Z5537,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),Z6422,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3363,(R (R Z7117 u64 64) u88 88),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z35,Z3689,(R Z7324 u104 104),Z35⟩,⟨(R u84 Z1019 84),(R Z4769 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z5859 u63 63) u127 127),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u100 (R u84 Z2670 84) 100),Z6578,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨Z267,Z3878,(R Z7509 u88 88),Z267⟩,⟨Z1216,Z5093,Z1216,Z1216⟩,⟨Z2160,Z6082,Z2160,Z2160⟩,⟨Z2856,(R Z6752 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z478,(R Z4223 u103 103),(R (R Z7651 u64 64) u88 88),Z478⟩,⟨(R u12 Z1416 12),Z5264,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2307 45),(R Z6248 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6869,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4518,(R Z7809 u104 104),(R u16 Z682 16)⟩,⟨(R u93 Z1581 93),Z5601,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R Z6452 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3463,Z7185,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7349,(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R Z4809 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,Z5968,Z1949,Z1949⟩,⟨Z2746,(R Z6606 u104 104),Z2746,Z2746⟩⟩,⟨⟨Z292,(R Z4013 u8 8),(R Z7531 u104 104),Z292⟩,⟨Z1321,Z5143,Z1321,Z1321⟩,⟨Z2188,Z6120,Z2188,Z2188⟩,⟨(R u113 Z2927 113),Z6772,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4322,(R Z7675 u88 88),(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),Z5419,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6287,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3198,Z6956,Z3198,Z3198⟩⟩,⟨⟨(R Z773 u80 80),(R Z4592 u103 103),(R Z7836 u64 64),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5662 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6481 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3533,(R Z7229 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7381,(R u65 Z115 65)⟩,⟨Z1140,(R Z4852 u8 8),Z1140,Z1140⟩,⟨Z1994,(R Z5999 u104 104),Z1994,Z1994⟩,⟨Z2775,Z6640,Z2775,Z2775⟩⟩,⟨⟨Z329,Z4130,Z7552,Z329⟩,⟨Z1349,(R (R Z5182 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,⟨Z2990,(R Z6819 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4367 u63 63) u127 127),Z7714,(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5473 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6386,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,(R Z7067 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4636 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1749 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2553 113),Z6514,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3577,Z7262,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7290,(R u65 Z22 65)⟩,⟨Z962,(R (R Z4719 u63 63) u127 127),Z962,Z962⟩,⟨(R u100 Z1852 100),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2612 113),Z6552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,Z7495,(R u1 Z195 1)⟩,⟨Z1191,(R (R (R Z4900 u8 8) u63 63) u127 127),Z1191,Z1191⟩,⟨(R u109 Z2128 109),Z6048,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6690,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4186 u63 63) u127 127),Z7624,(R u65 Z434 65)⟩,⟨Z1391,Z5240,Z1391,Z1391⟩,⟨Z2269,Z6214,Z2269,Z2269⟩,⟨(R u60 Z3060 60),Z6851,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4442,Z7789,(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1533 93),(R Z5559 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2467,Z6430,Z2467,Z2467⟩,⟨Z3375,Z7152,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R Z7334 u88 88),(R u1 Z39 1)⟩,⟨(R u84 Z1029 84),(R Z4775 u8 8),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1906 109),(R (R Z5868 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2687 49),Z6586,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z276,(R Z3980 u8 8),Z7513,Z276⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5114 u63 63) u127 127),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2166,Z6090,Z2166,Z2166⟩,⟨Z2867,(R Z6756 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z502,Z4234,(R (R Z7659 u64 64) u88 88),Z502⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5283,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2313 109),Z6258,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6876,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z717,Z4527,(R Z7813 u104 104),Z717⟩,⟨(R u93 Z1593 93),Z5623,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z6460 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,Z7206,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z7360,Z87⟩,⟨(R u93 Z1083 93),(R (R Z4818 u8 8) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,(R Z5981 u88 88),Z1967,Z1967⟩,⟨Z2754,(R Z6612 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z296,(R (R Z4020 u8 8) u103 103),Z7537,Z296⟩,⟨Z1330,Z5161,Z1330,Z1330⟩,⟨Z2199,Z6130,Z2199,Z2199⟩,⟨(R u113 Z2939 113),Z6777,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4334,(R Z7680 u88 88),Z531⟩,⟨(R u93 Z1484 93),Z5434,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R Z6354 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3208,(R Z7009 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z781 16),Z4604,(R Z7845 u64 64),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5693,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6488 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3543,(R Z7233 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3806,Z7386,(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),(R Z4871 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2001,Z6006,Z2001,Z2001⟩,⟨Z2781,Z6656,Z2781,Z2781⟩⟩,⟨⟨Z340,Z4138,(R Z7556 u64 64),Z340⟩,⟨Z1356,(R (R Z5189 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2235,Z6172,Z2235,Z2235⟩,⟨(R Z2995 u124 124),(R Z6823 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4380,Z7724,(R u12 Z568 12)⟩,⟨Z1500,(R Z5484 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z6398 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,Z7085,Z3328,Z3328⟩⟩,⟨⟨(R Z904 u20 20),Z4656,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u100 Z1753 100),Z5743,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2557 113),Z6522,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3591,(R Z7267 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R Z7308 u88 88),(R u65 Z26 65)⟩,⟨(R u84 Z970 84),(R Z4751 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u100 Z1859 100),(R (R Z5842 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2616 113),Z6560,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R Z7501 u88 88),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),Z5062,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,Z6058,Z2150,Z2150⟩,⟨Z2841,(R Z6698 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z4195,(R Z7631 u64 64),(R u65 Z447 65)⟩,⟨Z1396,Z5247,Z1396,Z1396⟩,⟨(R (R Z2291 u76 76) u124 124),Z6224,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3067 60),(R Z6858 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4466 u63 63) u127 127),(R Z7797 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R (R Z5571 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2484 u80 80),Z6438,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3434,(R Z7169 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R Z7338 u88 88),(R u1 Z44 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R (R Z4783 u8 8) u63 63) u127 127),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1930,(R Z5923 u104 104),Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z6594,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z284,(R Z3990 u8 8),Z7522,Z284⟩,⟨(R u93 Z1286 93),Z5125,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2177,(R Z6098 u64 64),Z2177,Z2177⟩,⟨(R (R Z2889 u88 88) u104 104),Z6760,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z506 u76 76),Z4246,(R (R Z7663 u88 88) u104 104),(R Z506 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5296,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2317 109),Z6268,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),Z6912,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4538,Z7828,(R Z721 u80 80)⟩,⟨(R u16 Z1623 16),(R (R Z5637 u63 63) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),(R Z6468 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z7210,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R Z7369 u64 64),(R u1 Z91 1)⟩,⟨Z1107,(R Z4829 u8 8),Z1107,Z1107⟩,⟨(R Z1972 u104 104),Z5986,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2763,(R Z6620 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z300,(R Z4036 u8 8),(R Z7542 u104 104),Z300⟩,⟨Z1337,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1337,Z1337⟩,⟨Z2212,(R Z6138 u104 104),Z2212,Z2212⟩,⟨(R u60 Z2958 60),Z6799,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z555,Z4342,(R (R Z7684 u64 64) u88 88),Z555⟩,⟨(R u93 Z1488 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6366,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3306,(R (R Z7015 u64 64) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4615,(R Z7850 u64 64),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5704 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6498,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3550,(R Z7240 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3818,Z7390,(R u65 Z129 65)⟩,⟨Z1148,(R (R Z4877 u8 8) u103 103),Z1148,Z1148⟩,⟨Z2038,Z6014,Z2038,Z2038⟩,⟨Z2785,Z6664,Z2785,Z2785⟩⟩,⟨⟨(R Z349 u103 103),Z4148,(R Z7567 u88 88),(R Z349 u103 103)⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨Z2241,(R Z6186 u88 88),Z2241,Z2241⟩,⟨(R u60 Z3007 60),(R (R Z6828 u64 64) u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z4392 u103 103),(R Z7732 u64 64),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1505 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6406,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z7089,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4671 u63 63) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1765,(R (R Z5752 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z6532 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3596,Z7272,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7280,(R u1 Z7 1)⟩,⟨Z928,Z4702,Z928,Z928⟩,⟨(R Z1789 u36 36),(R (R Z5801 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2589 49),Z6541,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3829,(R Z7397 u64 64),(R u84 Z173 84)⟩,⟨Z1160,(R (R (R Z4888 u8 8) u63 63) u127 127),Z1160,Z1160⟩,⟨(R (R Z2056 u8 8) u36 36),Z6024,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2810,Z6676,Z2810,Z2810⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4168,Z7586,(R (R Z400 u80 80) u88 88)⟩,⟨Z1377,(R (R Z5221 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u60 Z2248 60),Z6198,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6836,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z4418 u63 63) u127 127),(R (R Z7747 u64 64) u104 104),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1510 29),Z5526,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),Z6416,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3357,(R Z7106 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7318,(R u65 Z31 65)⟩,⟨Z988,(R Z4761 u8 8),Z988,Z988⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5849 u63 63) u127 127),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z6570 u104 104),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z247,Z3875,(R Z7506 u88 88),Z247⟩,⟨Z1203,Z5069,Z1203,Z1203⟩,⟨Z2157,Z6074,Z2157,Z2157⟩,⟨Z2850,Z6748,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z471 12),Z4219,(R Z7639 u88 88),(R u12 Z471 12)⟩,⟨Z1412,Z5261,Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z6244,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6864,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4510 u63 63) u127 127),(R Z7804 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),(R Z6448 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3458,Z7181,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,Z7344,(R u65 Z65 65)⟩,⟨Z1042,(R (R Z4805 u8 8) u103 103),Z1042,Z1042⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨Z2734,(R Z6602 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z289,(R Z3998 u8 8),Z7528,Z289⟩,⟨Z1304,(R Z5140 u103 103),Z1304,Z1304⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨(R u49 Z2895 49),(R Z6767 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z511 u76 76),Z4314,(R Z7671 u88 88),(R Z511 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5308,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,(R Z6947 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z767,(R (R Z4551 u63 63) u127 127),Z7833,Z767⟩,⟨(R Z1654 u88 88),(R (R Z5649 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),(R Z6478 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3528,Z7224,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R Z7375 u104 104),(R u1 Z102 1)⟩,⟨Z1119,(R (R Z4841 u8 8) u103 103),Z1119,Z1119⟩,⟨Z1983,Z5996,Z1983,Z1983⟩,⟨Z2771,Z6634,Z2771,Z2771⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4048 u8 8) u63 63) u127 127),Z7548,(R Z323 u8 8)⟩,⟨Z1346,(R (R Z5177 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2220,Z6150,Z2220,Z2220⟩,⟨Z2978,(R Z6810 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z560 u76 76),Z4356,(R Z7707 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),Z5455,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6378,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u127 127),Z7039,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4623 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1734 u36 36),Z5733,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2550 113),Z6508,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3569,Z7254,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7286 u64 64),(R u65 Z19 65)⟩,⟨(R Z958 u20 20),(R (R Z4708 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u100 Z1846 100),(R (R Z5816 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2603 113),Z6546,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3843,Z7492,(R u100 Z180 100)⟩,⟨Z1186,(R Z4896 u8 8),Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z6034,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6682,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4176,(R (R Z7611 u64 64) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1385,Z5231,Z1385,Z1385⟩,⟨(R u12 Z2255 12),Z6208,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3051 u127 127),Z6844,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z581 12),Z4427,(R Z7762 u64 64),(R u12 Z581 12)⟩,⟨(R u93 Z1530 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6424,Z2435,Z2435⟩,⟨Z3365,Z7126,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z7325,(R u1 Z36 1)⟩,⟨(R u84 Z1023 84),(R Z4770 u8 8),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u45 Z1873 45),(R (R Z5862 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u100 (R u84 Z2673 84) 100),Z6580,(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩⟩,⟨⟨(R Z268 u8 8),Z3879,(R Z7510 u88 88),(R Z268 u8 8)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5098,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2161,Z6084,Z2161,Z2161⟩,⟨Z2859,Z6753,Z2859,Z2859⟩⟩,⟨⟨Z491,Z4227,(R (R Z7652 u88 88) u104 104),Z491⟩,⟨(R u60 Z1417 60),Z5266,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2308 45),Z6252,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6870,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z696,Z4519,(R Z7810 u104 104),Z696⟩,⟨(R u93 Z1582 93),Z5606,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),(R Z6454 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7186,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,Z7351,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R Z4811 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,Z5974,Z1956,Z1956⟩,⟨Z2748,(R Z6608 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z293,(R Z4014 u8 8),Z7532,Z293⟩,⟨Z1322,Z5144,Z1322,Z1322⟩,⟨Z2189,(R Z6122 u88 88),Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6774,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4326,(R (R Z7677 u64 64) u88 88),(R u12 Z522 12)⟩,⟨(R u29 Z1474 29),Z5422,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6288,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3204,(R (R Z6974 u88 88) u104 104),Z3204,Z3204⟩⟩,⟨⟨(R Z774 u80 80),Z4595,(R Z7839 u64 64),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5679 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,(R Z6482 u88 88),Z2522,Z2522⟩,⟨Z3538,(R (R Z7230 u88 88) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R Z7382 u64 64),(R u65 Z116 65)⟩,⟨Z1141,(R Z4853 u8 8),Z1141,Z1141⟩,⟨Z1996,(R Z6000 u104 104),Z1996,Z1996⟩,⟨Z2776,Z6644,Z2776,Z2776⟩⟩,⟨⟨Z331,Z4132,Z7553,Z331⟩,⟨Z1353,Z5183,Z1353,Z1353⟩,⟨Z2225,Z6162,Z2225,Z2225⟩,⟨Z2991,(R Z6820 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z564,(R (R Z4368 u63 63) u127 127),(R Z7717 u64 64),Z564⟩,⟨(R u93 Z1497 93),Z5474,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6390,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z7082,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4644 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1750 100),Z5738,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2554 113),Z6516,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3578,Z7263,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7291 u64 64),(R u65 Z23 65)⟩,⟨(R u84 Z967 84),(R (R Z4730 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u100 Z1853 100),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2613 113),Z6554,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,Z7497,(R u1 Z206 1)⟩,⟨Z1192,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1192,Z1192⟩,⟨Z2133,Z6050,Z2133,Z2133⟩,⟨(R (R Z2838 u103 103) u127 127),Z6692,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4187 u63 63) u127 127),Z7625,(R u65 Z440 65)⟩,⟨Z1392,Z5242,Z1392,Z1392⟩,⟨(R u100 Z2270 100),Z6216,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3061 60),Z6854,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z585 12),Z4450,(R Z7790 u64 64),(R u12 Z585 12)⟩,⟨(R u93 Z1534 93),(R Z5560 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2473,Z6432,Z2473,Z2473⟩,⟨Z3382,Z7154,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R (R Z7335 u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z1030 84),(R (R Z4776 u8 8) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1920 u103 103),(R (R Z5871 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2688 49),Z6588,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,(R Z3982 u8 8),(R Z7514 u104 104),Z277⟩,⟨(R u29 Z1255 29),Z5116,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6092,Z2170,Z2170⟩,⟨Z2868,Z6757,Z2868,Z2868⟩⟩,⟨⟨Z503,Z4235,(R (R Z7660 u88 88) u104 104),Z503⟩,⟨(R u12 Z1425 12),(R (R Z5284 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2314 109),Z6260,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4528,(R (R Z7814 u64 64) u104 104),(R Z718 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z5624 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7207 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7361 u64 64),Z88⟩,⟨Z1091,(R Z4820 u8 8),Z1091,Z1091⟩,⟨Z1968,(R Z5982 u88 88),Z1968,Z1968⟩,⟨Z2755,(R Z6614 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z297,(R Z4023 u8 8),(R Z7539 u104 104),Z297⟩,⟨Z1333,Z5163,Z1333,Z1333⟩,⟨Z2204,Z6132,Z2204,Z2204⟩,⟨Z2942,(R Z6778 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z550,Z4336,(R (R Z7681 u64 64) u88 88),Z550⟩,⟨(R u93 Z1485 93),Z5436,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z6356 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,(R Z7010 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4606,Z7846,(R u16 (R u12 Z783 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5694,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3545,(R Z7234 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R Z7387 u64 64),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),(R Z4872 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2003,Z6008,Z2003,Z2003⟩,⟨Z2782,Z6658,Z2782,Z2782⟩⟩,⟨⟨Z343,Z4140,Z7558,Z343⟩,⟨Z1357,(R (R Z5192 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2236,Z6178,Z2236,Z2236⟩,⟨(R Z2996 u124 124),(R Z6824 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4386,Z7725,(R u12 Z569 12)⟩,⟨(R u29 Z1501 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R Z6400 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩,⟨⟨(R Z906 u20 20),Z4666,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1754 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2558 113),Z6524,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3593,(R Z7268 u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7310,(R u65 Z27 65)⟩,⟨(R u84 Z971 84),(R Z4753 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u100 Z1860 100),Z5843,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2617 113),Z6562,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R Z7502 u88 88),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),Z5064,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2151,Z6062,Z2151,Z2151⟩,⟨Z2843,(R Z6700 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z452 65),Z4196,(R Z7632 u64 64),(R u65 Z452 65)⟩,⟨Z1406,Z5254,Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6228,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3068 60),(R Z6859 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4467 u63 63) u127 127),(R Z7798 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5575,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6440,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3439,(R Z7172 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7339 u88 88),(R u1 Z45 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4799 u8 8),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1931,Z5935,Z1931,Z1931⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,(R Z3991 u8 8),(R Z7523 u104 104),Z285⟩,⟨(R u93 Z1287 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,Z6102,Z2178,Z2178⟩,⟨(R (R Z2890 u88 88) u104 104),Z6761,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z507 u76 76),Z4247,(R (R Z7665 u88 88) u104 104),(R Z507 u76 76)⟩,⟨Z1440,(R (R Z5297 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z6270,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3180 u64 64),Z6914,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z722,Z4540,(R Z7829 u64 64),Z722⟩,⟨(R Z1628 u64 64),(R (R Z5642 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),(R Z6470 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,Z7212,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R Z7370 u104 104),(R u1 Z92 1)⟩,⟨Z1108,(R Z4831 u8 8),Z1108,Z1108⟩,⟨(R Z1973 u104 104),Z5988,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2764,(R Z6622 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z316,(R Z4042 u8 8),(R Z7543 u104 104),Z316⟩,⟨Z1342,Z5172,Z1342,Z1342⟩,⟨Z2213,(R Z6140 u104 104),Z2213,Z2213⟩,⟨(R u60 Z2959 60),Z6801,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z556,Z4344,(R (R Z7686 u64 64) u88 88),Z556⟩,⟨(R u93 Z1489 93),Z5443,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6368,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3310,Z7020,Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4616,(R Z7851 u64 64),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5707 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6500,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3551,Z7241,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R Z7391 u64 64),(R u65 Z130 65)⟩,⟨Z1149,(R (R Z4879 u8 8) u103 103),Z1149,Z1149⟩,⟨Z2044,Z6016,Z2044,Z2044⟩,⟨Z2786,Z6666,Z2786,Z2786⟩⟩,⟨⟨(R Z350 u103 103),Z4156,(R Z7571 u88 88),(R Z350 u103 103)⟩,⟨Z1368,Z5213,Z1368,Z1368⟩,⟨Z2242,(R Z6188 u88 88),Z2242,Z2242⟩,⟨(R u60 Z3009 60),(R Z6831 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z573 12),Z4402,(R Z7741 u104 104),(R u12 Z573 12)⟩,⟨(R u29 Z1506 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),Z6408,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3341,Z7091,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4672 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1782,(R Z5792 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2578 49),Z6534,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3613,Z7274,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36625 ok36625)
