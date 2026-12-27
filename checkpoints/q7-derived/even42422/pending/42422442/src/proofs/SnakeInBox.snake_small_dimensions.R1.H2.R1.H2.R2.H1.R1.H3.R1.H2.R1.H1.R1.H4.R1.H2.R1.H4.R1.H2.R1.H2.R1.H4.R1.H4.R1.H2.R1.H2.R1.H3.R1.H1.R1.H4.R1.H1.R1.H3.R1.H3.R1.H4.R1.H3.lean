import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s19429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527082324569524437036) (lf 57349) (lf 57349)) (node (lf 64324987297813) (lf 140749837500424) (lf 64324987297813) (lf 64324987297813)) (lf 1892581) (lf 3244303)) (node (node (lf 11476770955) (lf 139649654702126) (lf 11476770955) (lf 11476770955)) (node (lf 4362575925) (lf 1153030367264423972) (lf 4362575925) (lf 4362575925)) (lf 1117020815994978472) (lf 3228021)) (node (node (lf 5972860937) (lf 14362001472) (lf 5972860937) (lf 5972860937)) (lf 128106595147913) (lf 16443662517) (lf 1135024762163740739)) (node (node (lf 128104447402149) (lf 1130494775867523092) (lf 128104447402149) (lf 128104447402149)) (lf 9076798002144061571222) (lf 136905641238745) (lf 16912449564))) (node (node (node (lf 872488965) (lf 1144008871808335916) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424759972) (lf 1153049057351761932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852564517) (lf 3260711)) (node (node (lf 1215997189164187654) (lf 12080119860) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8523358271) (lf 1044936279760633894) (lf 8523358271) (lf 8523358271)) (lf 68726792233005) (lf 3359103)) (node (node (lf 1368227) (lf 9371909869724328706120) (lf 1368227) (lf 1368227)) (lf 100344827939109294114947084) (lf 66528440148023) (lf 11543085084)) (node (node (lf 11745452171) (lf 1130534359494672422) (lf 11745452171) (lf 11745452171)) (lf 16711885001) (lf 2056435) (lf 9371720700947792756776))) (node (node (node (lf 1006706695) (lf 1144008871808598060) (lf 1006706695) (lf 1006706695)) (node (lf 135801968320663) (lf 1153040261392826382) (lf 135801968320663) (lf 135801968320663)) (lf 7986798663) (lf 3211591)) (node (node (lf 1712271) (lf 963869282746941492) (lf 1712271) (lf 1712271)) (node (lf 1679493) (lf 1153040265150922822) (lf 1679493) (lf 1679493)) (lf 131407344877742) (lf 963864889196724268)) (node (node (lf 8412526037914533249156) (lf 138552827412566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14027432137) (lf 136905775308983) (lf 918833285130780700)) (node (node (lf 8707709974640019669132) (lf 1130534361642156102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1126021967398977738) (lf 14093884496544365527102) (lf 7379517376979811090472))) (node (node (node (lf 13355835527) (lf 918829986595995694) (lf 13355835527) (lf 13355835527)) (node (lf 1007677) (lf 1153040261929697302) (lf 1007677) (lf 1007677)) (lf 66527500754985) (lf 3473761)) (node (node (lf 12147925139) (lf 139650191573046) (lf 12147925139) (lf 12147925139)) (node (lf 57730333745223) (lf 9076897092324469669996) (lf 57730333745223) (lf 57730333745223)) (lf 16577880275) (lf 112155286831139)) (node (node (lf 6715398561535624495238) (lf 1130522262853320712) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1098999269854691476) (lf 66528306077785) (lf 524316)) (node (node (lf 385069) (lf 1130533264412213352) (lf 385069) (lf 385069)) (lf 53332690018385) (lf 3227907) (lf 9371864816135868874792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371756731943835041836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716973740197) (lf 1153049057083326472) (lf 101716973740197) (lf 101716973740197)) (lf 1925351) (lf 3375389)) (node (node (lf 42333143932939) (lf 1116988373153349678) (lf 42333143932939) (lf 42333143932939)) (node (lf 4094074909) (lf 8781587017975575740452) (lf 4094074909) (lf 4094074909)) (lf 15906726091) (lf 3277175)) (node (node (lf 153937533632520) (lf 17046683712) (lf 153937533632520) (lf 153937533632520)) (lf 15638143177) (lf 16712114405) (lf 819747494782369820)) (node (node (lf 101716168319113) (lf 140754333892628) (lf 101716168319113) (lf 101716168319113)) (lf 1777753) (lf 141303956185273) (lf 1144031961552699420))) (node (node (node (lf 2483134469) (lf 918828888426643500) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424645268) (lf 828752500919402510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15638241445) (lf 3391797)) (node (node (lf 1171595) (lf 1144013269854847028) (lf 1171595) (lf 1171595)) (node (lf 12819292335) (lf 1153040263003439142) (lf 12819292335) (lf 12819292335)) (lf 139104127590605) (lf 94568939094044)) (node (node (lf 29140078370853) (lf 136353133035596) (lf 29140078370853) (lf 29140078370853)) (lf 14832771277) (lf 113039213253971786519593046) (lf 1144008871808172060)) (node (node (lf 3020201997) (lf 138002669437008) (lf 3020201997) (lf 3020201997)) (lf 778315) (lf 14020088513050138345532) (lf 7895990182247599030312))) (node (node (node (lf 1543626759) (lf 7527082325669036064814) (lf 1543626759) (lf 1543626759)) (node (lf 9076626847213796245654) (lf 7305649324896429572116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040927463) (lf 3424585)) (node (node (lf 1712265) (lf 1144013269855109172) (lf 1712265) (lf 1712265)) (node (lf 12027736542807803314182) (lf 8560262142076933308496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449976937) (lf 819750800632234030)) (node (node (lf 88859811084653856798556166) (lf 138555109113976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1761491) (lf 140204310323383) (lf 1135006070465789980)) (node (node (lf 7449468967) (lf 1130531063778312272) (lf 7449468967) (lf 7449468967)) (lf 8389369933) (lf 9445881521099733975230) (lf 963862685005905960))) (node (node (node (lf 7305658333200028598407) (lf 1144009971319963694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564861) (lf 7674593222366639472676) (lf 1564861) (lf 1564861)) (lf 66527500509225) (lf 3162467)) (node (node (lf 5838659603) (lf 9298276005921082507318) (lf 5838659603) (lf 5838659603)) (lf 48933703852041) (lf 2007157) (lf 117653516083264)) (node (node (lf 1384489) (lf 1130484879725854732) (lf 1384489) (lf 1384489)) (lf 65426915254295) (lf 141303956300021) (lf 139646432968732)) (node (node (lf 368681) (lf 1130534364192292972) (lf 368681) (lf 368681)) (lf 1585320401457348688) (lf 3514795) (lf 9371909852132142661672)))) (node (node (node (node (lf 1335429) (lf 819749696624312364) (lf 1335429) (lf 1335429)) (node (lf 103916265447589) (lf 828752500785184780) (lf 103916265447589) (lf 103916265447589)) (lf 1925283) (lf 3490077)) (node (node (lf 11610988683) (lf 819754092523339828) (lf 11610988683) (lf 11610988683)) (node (lf 8389107741) (lf 8560262117887677497380) (lf 8389107741) (lf 8389107741)) (lf 9224444023324234301610) (lf 3539321)) (node (node (lf 10478164998020038606860) (lf 1135043453861691456) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8560262142083443769480) (lf 139104664461493) (lf 963862685005709340)) (node (node (lf 828755251310133384) (lf 1130517866685792292) (lf 828755251310133384) (lf 828755251310133384)) (lf 5973401673) (lf 9445854497302812360888) (lf 1144052852273938460))) (node (node (node (lf 1122437) (lf 117659287601196) (lf 1122437) (lf 1122437)) (node (lf 11437512784544503578646) (lf 8560027918612425900046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16443547813) (lf 3350935)) (node (node (lf 1433743) (lf 918833286473154612) (lf 1433743) (lf 1433743)) (node (lf 17114325167) (lf 140751448506448) (lf 17114325167) (lf 17114325167)) (lf 1135037413930598572) (lf 548892)) (node (node (lf 95119098552453) (lf 9298122895628379537484) (lf 95119098552453) (lf 95119098552453)) (lf 14832738445) (lf 140204444672243) (lf 918829986595848220)) (node (node (lf 130303739125925) (lf 138004682702958) (lf 130303739125925) (lf 130303739125925)) (lf 1810635) (lf 9445872513900345131228) (lf 810740296198815784))) (node (node (node (lf 4764917767) (lf 9371756733043346669614) (lf 4764917767) (lf 4764917767)) (node (lf 136901614297269) (lf 9076861015148939018260) (lf 136901614297269) (lf 136901614297269)) (lf 16577847527) (lf 3359063)) (node (node (lf 12013707411) (lf 112162400469046) (lf 12013707411) (lf 12013707411)) (node (lf 117661167575174) (lf 1153051260938453072) (lf 117661167575174) (lf 117661167575174)) (lf 909393) (lf 95668451147822)) (node (node (lf 96218610196615) (lf 9298276023513268551766) (lf 96218610196615) (lf 96218610196615)) (lf 14430134419) (lf 9372063017957968232630) (lf 12214255644)) (node (node (lf 131403384938639) (lf 1130538760359821392) (lf 131403384938639) (lf 131403384938639)) (lf 2072797) (lf 141304291885304) (lf 1144006672785080360))) (node (node (node (lf 11342520455) (lf 918829987938271278) (lf 11342520455) (lf 11342520455)) (node (lf 1564851) (lf 936849888569327652) (lf 1564851) (lf 1564851)) (lf 136904835899593) (lf 3178857)) (node (node (lf 14429642899) (lf 963880277192015936) (lf 14429642899) (lf 14429642899)) (lf 14027399367) (lf 68727597867061) (lf 112161125564492)) (node (node (lf 7046766631) (lf 1130531059214909452) (lf 7046766631) (lf 7046766631)) (lf 119311441748119) (lf 141303956299993) (lf 963882476215304220)) (node (node (lf 3691421747) (lf 1130537662861443182) (lf 3691421747) (lf 3691421747)) (lf 942181) (lf 3260681) (lf 6641611587432091074604)))) (node (node (node (node (lf 1335435) (lf 963864884029161516) (lf 1335435) (lf 1335435)) (node (lf 134702591025301) (lf 8560027917512914272268) (lf 134702591025301) (lf 134702591025301)) (lf 7852597349) (lf 3227941)) (node (node (lf 13758472325) (lf 819754094670823476) (lf 13758472325) (lf 13758472325)) (node (lf 138551150149804) (lf 9076843009546522525732) (lf 138551150149804) (lf 138551150149804)) (lf 8389501005) (lf 3416479)) (node (node (lf 122058542596238) (lf 13422559304) (lf 122058542596238) (lf 122058542596238)) (lf 1679437) (lf 2023543) (lf 1144006672784883740)) (node (node (lf 1044936279962452104) (lf 1130517866820010022) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 8120901705) (lf 1024123) (lf 94569274638376))) (node (node (node (lf 11074183301) (lf 139649520484396) (lf 11074183301) (lf 11074183301)) (node (lf 101717107859607) (lf 140749837549582) (lf 101717107859607) (lf 101717107859607)) (lf 7047274567) (lf 3506497)) (node (node (lf 1171597) (lf 117659824472116) (lf 1171597) (lf 1171597)) (node (lf 614467) (lf 140753327554668) (lf 614467) (lf 614467)) (lf 8523735087) (lf 783720904101576748)) (node (node (lf 99517413499013) (lf 9298276018015710412876) (lf 99517413499013) (lf 99517413499013)) (lf 53331750395977) (lf 140204444672215) (lf 1116988373152940060)) (node (node (lf 846771849111306380) (lf 1130517868967493702) (lf 846771849111306380) (lf 846771849111306380)) (lf 2056415) (lf 9335178535360133824700) (lf 810740298346299432))) (node (node (node (lf 11208302727) (lf 7896026214343152943150) (lf 11208302727) (lf 11208302727)) (node (lf 136351858475176) (lf 7969732112650693017622) (lf 136351858475176) (lf 136351858475176)) (lf 16577781927) (lf 3318163)) (node (node (lf 1220629) (lf 9298077847537477845046) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 1153051261475323992) (lf 1646665) (lf 1646665)) (lf 1657385143260479568) (lf 1144009973803499566)) (node (node (lf 127004935774343) (lf 1130494775062216712) (lf 127004935774343) (lf 127004935774343)) (lf 2007257) (lf 2039929) (lf 1135007169977434140)) (node (node (lf 1071961176664260750) (lf 1130534362850115672) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8523604055) (lf 17249042680) (lf 9371846801737359360040))) (node (node (node (lf 900812293645844612) (lf 117659421818926) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2056371) (lf 7674737337554715590692) (lf 2056371) (lf 2056371)) (lf 1117020816129425576) (lf 3457393)) (node (node (lf 963870385950048390) (lf 112156629106752) (lf 963870385950048390) (lf 963870385950048390)) (lf 119311039013063) (lf 16712114419) (lf 16912769148)) (node (node (lf 7046766601) (lf 138001058480142) (lf 7046766601) (lf 7046766601)) (lf 135804250415255) (lf 136905775325369) (lf 1144026463994478620)) (node (node (lf 12282388627) (lf 7674584199774221926408) (lf 12282388627) (lf 12282388627)) (lf 843843) (lf 3195149) (lf 95669054717996))))) (node (node (node (node (node (lf 90117) (lf 98967589650476) (lf 90117) (lf 90117)) (node (lf 11363464594523139899412) (lf 1153030365385375752) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1925349) (lf 3408153)) (node (node (lf 11476787339) (lf 963865984212058158) (lf 11476787339) (lf 11476787339)) (node (lf 4362575917) (lf 7969930278730879074340) (lf 4362575917) (lf 4362575917)) (lf 1925227) (lf 3277173)) (node (node (lf 153933104447496) (lf 786496) (lf 153933104447496) (lf 153933104447496)) (lf 14564335817) (lf 139104933028069) (lf 1144031964036055126)) (node (node (lf 101716168335497) (lf 138001058529300) (lf 101716168335497) (lf 101716168335497)) (lf 9076770979996205891734) (lf 136905641238713) (lf 17046683676))) (node (node (node (lf 1409359877) (lf 7896107278036934131756) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759956) (lf 9076861010750892507148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15906709733) (lf 3309863)) (node (node (lf 148435076464646) (lf 98962489475124) (lf 148435076464646) (lf 148435076464646)) (node (lf 4228309039) (lf 140749837746214) (lf 4228309039) (lf 4228309039)) (lf 139104127639757) (lf 3383707)) (node (node (lf 1400995) (lf 1117002666804510792) (lf 1400995) (lf 1400995)) (lf 14027432139) (lf 65428660084791) (lf 963864884028997660)) (node (node (lf 15772016811) (lf 1130537658029604902) (lf 15772016811) (lf 15772016811)) (lf 136354006221000) (lf 2056427) (lf 6715398561528040243240))) (node (node (node (lf 1543577607) (lf 9372062976718496792620) (lf 1543577607) (lf 1543577607)) (node (lf 7010591510958326464662) (lf 1153049057485979662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7986798631) (lf 3227975)) (node (node (lf 1155209) (lf 9150548929844295155764) (lf 1155209) (lf 1155209)) (node (lf 125358017413252) (lf 1153049061244076102) (lf 125358017413252) (lf 125358017413252)) (lf 139654017663150) (lf 94568939520044)) (node (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027423944) (lf 140204310421719) (lf 12080021532)) (node (node (lf 1062952877763625100) (lf 1130537660177088582) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510321741) (lf 141304358953199) (lf 9297978760649094119464))) (node (node (node (lf 11208417415) (lf 11677466670) (lf 11208417415) (lf 11208417415)) (node (lf 516147) (lf 9076861016248450646038) (lf 516147) (lf 516147)) (lf 7047258153) (lf 3490145)) (node (node (lf 12147925125) (lf 9150548930943806783542) (lf 12147925125) (lf 12147925125)) (node (lf 48933166964745) (lf 1153056760375722092) (lf 48933166964745) (lf 48933166964745)) (lf 16577880243) (lf 112155286855744)) (node (node (lf 8486285992611741450374) (lf 1130531058946473992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1761367) (lf 1693419988264583256) (lf 117653516058652)) (node (node (lf 4362461225) (lf 1130534363923857512) (lf 4362461225) (lf 4362461225)) (lf 12986944728738600517712) (lf 3293443) (lf 117659019165736)))) (node (node (node (node (lf 1106053) (lf 819749694476828716) (lf 1106053) (lf 1106053)) (node (lf 101716973740181) (lf 9076861008551869251592) (lf 101716973740181) (lf 101716973740181)) (lf 1990887) (lf 3391773)) (node (node (lf 42333143932933) (lf 1144009971320225838) (lf 42333143932933) (lf 42333143932933)) (node (lf 8389107765) (lf 9002947946860493013028) (lf 8389107765) (lf 8389107765)) (lf 15906726059) (lf 3309943)) (node (node (lf 237595) (lf 1117010363385823296) (lf 237595) (lf 237595)) (lf 14564270217) (lf 136905641205941) (lf 92363272028188)) (node (node (lf 128105521160357) (lf 138001058545686) (lf 128105521160357) (lf 128105521160357)) (lf 53332287348809) (lf 141303956054201) (lf 138546787385372))) (node (node (node (lf 2483200005) (lf 9150503889449974857772) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 7305649321597894688782) (lf 1499191) (lf 1499191)) (lf 16443613413) (lf 3424565)) (node (node (lf 11745222795) (lf 109963242962996) (lf 11745222795) (lf 11745222795)) (node (lf 1564855) (lf 9076861025044543668262) (lf 1564855) (lf 1564855)) (lf 139104127590573) (lf 95668450738204)) (node (node (lf 88255274378863047984037892) (lf 138552156323916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15906513101) (lf 113039213253971786519461942) (lf 810743593928343580)) (node (node (lf 7315234853) (lf 138003206307928) (lf 7315234853) (lf 7315234853)) (lf 680011) (lf 141304224719085) (lf 783718700582027304))) (node (node (node (lf 2617368583) (lf 98967723868206) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651826838) (lf 7674584206371291693076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577798375) (lf 3391821)) (node (node (lf 114358739894408) (lf 918834384642506806) (lf 114358739894408) (lf 114358739894408)) (node (lf 98531217821732469624815622) (lf 9002983999846767853648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909421) (lf 95668450885678)) (node (node (lf 88859811120682653817520134) (lf 139654889193596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1990867) (lf 140204310192311) (lf 1144013269854748700)) (node (node (lf 7449468943) (lf 1130533262801600592) (lf 7449468943) (lf 7449468943)) (lf 6241755165) (lf 9445881521099197104318) (lf 92365419708456))) (node (node (node (lf 1122313) (lf 7896107279136445759534) (lf 1122313) (lf 1122313)) (node (lf 1548467) (lf 7969741127546529169444) (lf 1548467) (lf 1548467)) (lf 108807751456828358694338600) (lf 3195235)) (node (node (lf 5838921751) (lf 9372062982216054931510) (lf 5838921751) (lf 5838921751)) (lf 57729796874249) (lf 68727597867123) (lf 138546787147840)) (node (node (lf 2751782949) (lf 138001058463756) (lf 2751782949) (lf 2751782949)) (lf 65426780905495) (lf 136905775554793) (lf 13422362652)) (node (node (lf 532525) (lf 1130537662727225452) (lf 532525) (lf 532525)) (lf 1585320401457315920) (lf 3547567) (lf 1134999473396383784)))) (node (node (node (node (lf 1138823) (lf 9371765739143089799212) (lf 1138823) (lf 1138823)) (node (lf 103916265447573) (lf 7305649320498383061004) (lf 103916265447573) (lf 103916265447573)) (lf 1089999768121016482) (lf 3522845)) (node (node (lf 13758472331) (lf 7527091336166825705524) (lf 13758472331) (lf 13758472331)) (node (lf 12685058221) (lf 9076770951952484466724) (lf 12685058221) (lf 12685058221)) (lf 1941613) (lf 3187075)) (node (node (lf 1237135) (lf 1144050653250650176) (lf 1237135) (lf 1237135)) (lf 15772262603) (lf 16980549813) (lf 92365419511836)) (node (node (lf 1044936279962468516) (lf 140754334023716) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 8120901719) (lf 9445854497302812229816) (lf 6420241649148895789096))) (node (node (node (lf 10000375941) (lf 11543511084) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 8707601871202370748430) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1876133) (lf 3375425)) (node (node (lf 11745222795) (lf 9150503893848021368884) (lf 11745222795) (lf 11745222795)) (node (lf 2089151) (lf 1044953873154637912) (lf 2089151) (lf 2089151)) (lf 1067481769849749676) (lf 774711505823563816)) (node (node (lf 125905692598437) (lf 9371909871923351961676) (lf 125905692598437) (lf 125905692598437)) (lf 15906480269) (lf 136905775538391) (lf 11677319196)) (node (node (lf 130303739125901) (lf 138005085356148) (lf 130303739125901) (lf 130303739125901)) (lf 2056413) (lf 9445872513900345131196) (lf 7527082322370501181480))) (node (node (node (lf 4765048839) (lf 819750793988456494) (lf 4765048839) (lf 4765048839)) (node (lf 136901614297257) (lf 6125057705276382412822) (lf 136901614297257) (lf 136901614297257)) (lf 16040911047) (lf 3490135)) (node (node (lf 12013723795) (lf 7896125297933001785398) (lf 12013723795) (lf 12013723795)) (node (lf 126457260597382) (lf 1153052360450097232) (lf 126457260597382) (lf 126457260597382)) (lf 893033) (lf 1116988376039227438)) (node (node (lf 127005338443943) (lf 9372062999808240975958) (lf 127005338443943) (lf 127005338443943)) (lf 1777875) (lf 9150697582724241866934) (lf 963870381587218460)) (node (node (lf 855780147877691534) (lf 140754334384208) (lf 855780147877691534) (lf 855780147877691534)) (lf 16980353229) (lf 141304291885304) (lf 109962437656616))) (node (node (node (lf 13490004103) (lf 9150503890549486485550) (lf 13490004103) (lf 13490004103)) (node (lf 1564843) (lf 972878685588357156) (lf 1564843) (lf 1564843)) (lf 136904835899561) (lf 3309929)) (node (node (lf 12282159239) (lf 1144024264971190336) (lf 12282159239) (lf 12282159239)) (lf 14564270279) (lf 13724918087124272316468) (lf 14362001475)) (node (node (lf 57727112241161) (lf 1130534357749841932) (lf 57727112241161) (lf 57727112241161)) (lf 122610110881943) (lf 141303956299961) (lf 112156629106716)) (node (node (lf 12282405043) (lf 1130538762373087342) (lf 12282405043) (lf 12282405043)) (lf 827459) (lf 3293449) (lf 6715398563727063498796)))) (node (node (node (node (lf 1335443) (lf 94564442964012) (lf 1335443) (lf 1335443)) (node (lf 103915996881045) (lf 140749837533196) (lf 103915996881045) (lf 103915996881045)) (lf 7047258149) (lf 3309861)) (node (node (lf 13758734477) (lf 9297978767246163886132) (lf 13758734477) (lf 13758734477)) (node (lf 1564735) (lf 1153049058962374692) (lf 1564735) (lf 1564735)) (lf 8389500973) (lf 3441021)) (node (node (lf 303139) (lf 138551887888456) (lf 303139) (lf 303139)) (lf 59928551710733) (lf 69827109511255) (lf 783720896249823260)) (node (node (lf 11745468587) (lf 1130522264866586662) (lf 11745468587) (lf 11745468587)) (lf 14564384969) (lf 1040507) (lf 7895981175048344272936))) (node (node (node (lf 1220741) (lf 9371909854331165917228) (lf 1220741) (lf 1220741)) (node (lf 135802102669479) (lf 7969930266636251168782) (lf 135802102669479) (lf 135802102669479)) (lf 7047274535) (lf 3522881)) (node (node (lf 14026924173) (lf 12080382004) (lf 14026924173) (lf 14026924173)) (node (lf 680003) (lf 140753864425588) (lf 680003) (lf 680003)) (lf 140203773485231) (lf 810742501865848876)) (node (node (lf 125906229502117) (lf 9372081008709192351820) (lf 125906229502117) (lf 125906229502117)) (lf 5436448841) (lf 140204444672183) (lf 1135002771930857500)) (node (node (lf 1062952877763674276) (lf 1130522267014070342) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1728715) (lf 2089087) (lf 9297969753449839362088))) (node (node (node (lf 13355786375) (lf 819750796135940142) (lf 13355786375) (lf 13355786375)) (node (lf 136351858458792) (lf 8560027923010472411158) (lf 136351858458792) (lf 136351858458792)) (lf 15503777959) (lf 3375457)) (node (node (lf 1946329107) (lf 9371864823832450269238) (lf 1946329107) (lf 1946329107)) (node (lf 48933703852103) (lf 1153056759033544792) (lf 48933703852103) (lf 48933703852103)) (lf 1990771) (lf 12080930868)) (node (node (lf 100617059360903) (lf 138001058430984) (lf 100617059360903) (lf 100617059360903)) (lf 1777813) (lf 66528440393833) (lf 1144014369366392860)) (node (node (lf 1071961176664227982) (lf 1130537661385048152) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 17114587351) (lf 3187075) (lf 112161460944936))) (node (node (node (lf 1138699) (lf 11677728814) (lf 1138699) (lf 1138699)) (node (lf 2056363) (lf 7969885242734605287460) (lf 2056363) (lf 2056363)) (lf 1049465172316979368) (lf 3482023)) (node (node (lf 1543675913) (lf 1117004865827602496) (lf 1543675913) (lf 1543675913)) (lf 114912455614601) (lf 136905641320629) (lf 16912449603)) (node (node (lf 10920940888539839889416) (lf 1130517865209397262) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 122609976533143) (lf 141303956283625) (lf 14362001436)) (node (node (lf 16308953267) (lf 1153011673687425032) (lf 16308953267) (lf 16308953267)) (lf 843811) (lf 3244301) (lf 9297942734051098345516))))) (node (node (node (node (node (lf 548871) (lf 810742497369554988) (lf 548871) (lf 548871)) (node (lf 11363716799950764785700) (lf 1153035862943596552) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1990885) (lf 3424537)) (node (node (lf 909820592747806859) (lf 9150548926545760272430) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362575901) (lf 8560226089090658467876) (lf 4362575901) (lf 4362575901)) (lf 7449976939) (lf 3162487)) (node (node (lf 153937533648916) (lf 16643981376) (lf 153937533648916) (lf 153937533648916)) (lf 15638077641) (lf 16980582645) (lf 1144031961552699459)) (node (node (lf 128105521160359) (lf 1130512368053829652) (lf 128105521160359) (lf 128105521160359)) (lf 9076798002144061472918) (lf 136905641107641) (lf 1117010363385823260))) (node (node (node (lf 2483101701) (lf 112161729380396) (lf 2483101701) (lf 2483101701)) (node (lf 9002839869819446395028) (lf 6051207674188580175886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16443580645) (lf 3326247)) (node (node (lf 1215997189164187654) (lf 1116991671687970868) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8523341879) (lf 8560226090190170095654) (lf 8523341879) (lf 8523341879)) (lf 139104127639725) (lf 3506559)) (node (node (lf 1466531) (lf 117661435084876) (lf 1466531) (lf 1466531)) (lf 15906480331) (lf 69826975031351) (lf 1116987273641295900)) (node (node (lf 8633859947400709554314) (lf 1130538757541249062) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 778333) (lf 2072701) (lf 783718698434543656))) (node (node (node (lf 2617319431) (lf 9372080991117006307372) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925158) (lf 9076861011850404134926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6912794663) (lf 3293511)) (node (node (lf 14026907785) (lf 9371909858729212428340) (lf 14026907785) (lf 14026907785)) (node (lf 1630279) (lf 9076861042636729712710) (lf 1630279) (lf 1630279)) (lf 139654017630382) (lf 1116987276527599660)) (node (node (lf 1368103) (lf 16912449632) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 140204310421687) (lf 963869282075574300)) (node (node (lf 1433647) (lf 140754334302278) (lf 1433647) (lf 1433647)) (lf 8389402717) (lf 141304358953183) (lf 918826688061112360))) (node (node (node (lf 13355901063) (lf 963865983540789294) (lf 13355901063) (lf 13355901063)) (node (lf 516123) (lf 828753601907441700) (lf 516123) (lf 516123)) (lf 8121032777) (lf 3514795)) (node (node (lf 98966046916740) (lf 9371909859828724056118) (lf 98966046916740) (lf 98966046916740)) (lf 57729259986953) (lf 16309182643) (lf 1335360)) (node (node (lf 8486322021408760414342) (lf 1130533257969762312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 65426915254343) (lf 1693419988264484952) (lf 136347495432220)) (node (node (lf 385065) (lf 1130538761970434152) (lf 385065) (lf 385065)) (lf 12986944728738600517712) (lf 3449251) (lf 138549740404776)))) (node (node (node (node (lf 1138821) (lf 7527091331768779194412) (lf 1138821) (lf 1138821)) (node (lf 99517816152213) (lf 1153051256106614792) (lf 99517816152213) (lf 99517816152213)) (lf 1892515) (lf 3440925)) (node (node (lf 42334217805837) (lf 9372062977818008420398) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009373) (lf 9076734923155465437220) (lf 4094009373) (lf 4094009373)) (lf 16040943819) (lf 3424633)) (node (node (lf 10478164980977407000588) (lf 1135024762163740736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 15638012041) (lf 16712114357) (lf 918826688060915740)) (node (node (lf 128104447385737) (lf 1130531059885998102) (lf 128104447385737) (lf 128104447385737)) (lf 66526963769431) (lf 136904835801273) (lf 1135043453861691420))) (node (node (node (lf 10000343173) (lf 9298077842039919706156) (lf 10000343173) (lf 10000343173)) (node (lf 65424633159703) (lf 7674584203072756809742) (lf 65424633159703) (lf 65424633159703)) (lf 1941733) (lf 3359031)) (node (node (lf 1171591) (lf 112162266251316) (lf 1171591) (lf 1171591)) (node (lf 17114325175) (lf 140750777417798) (lf 17114325175) (lf 17114325175)) (lf 139104127393965) (lf 4496818204)) (node (node (lf 88255274414891845003001860) (lf 139651667968076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14027432077) (lf 113038991888536552793096246) (lf 819750793317302300)) (node (node (lf 7315234829) (lf 138004280049768) (lf 7315234829) (lf 7315234829)) (lf 104576584825608356753915930) (lf 141304224653533) (lf 9297942731852075089960))) (node (node (node (lf 4764852231) (lf 810743596881182766) (lf 4764852231) (lf 4764852231)) (node (lf 9076653868811560468630) (lf 8560027921910960783380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257863) (lf 3457357)) (node (node (lf 1543675923) (lf 12214337590) (lf 1543675923) (lf 1543675923)) (node (lf 12027736550504384708614) (lf 1153040265822011472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7449944145) (lf 918829992434565166)) (node (node (lf 88859811120685952352403462) (lf 1117010363385905238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728659) (lf 9372063017957968363734) (lf 100059853537308)) (node (node (lf 131403384971431) (lf 1130534362313244752) (lf 131403384971431) (lf 131403384971431)) (lf 8389369885) (lf 9408965512754617893054) (lf 1116985074618204200))) (node (node (node (lf 4899282953) (lf 9150485876150976970798) (lf 4899282953) (lf 4899282953)) (node (lf 1548459) (lf 8560036937906308562980) (lf 1548459) (lf 1548459)) (lf 136904835915977) (lf 3309923)) (node (node (lf 47832446984211) (lf 9372080996614564446262) (lf 47832446984211) (lf 47832446984211)) (lf 57730333745161) (lf 68727329415221) (lf 13422362691)) (node (node (lf 22542605918217) (lf 1130517865075179532) (lf 22542605918217) (lf 22542605918217)) (lf 103367511432038939215151126) (lf 136905775554745) (lf 1144024264971190300)) (node (node (lf 532521) (lf 1130538762238869612) (lf 532521) (lf 532521)) (lf 1585320401323098192) (lf 3178761) (lf 1144006672785342504)))) (node (node (node (node (lf 1335431) (lf 918828887084367916) (lf 1335431) (lf 1335431)) (node (lf 101716973625493) (lf 7674584201973245181964) (lf 101716973625493) (lf 101716973625493)) (lf 1876069) (lf 3178789)) (node (node (lf 112711552835723) (lf 100067638165556) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980091061) (lf 1153040262869221412) (lf 16980091061) (lf 16980091061)) (lf 8389501035) (lf 3219847)) (node (node (lf 1564823) (lf 1144052852273938496) (lf 1564823) (lf 1564823)) (lf 13758980235) (lf 16443547829) (lf 1116985074618007580)) (node (node (lf 1044928033423917192) (lf 138001058676774) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6510288969) (lf 9187586568371679461560) (lf 774711499179786280))) (node (node (node (lf 11074117765) (lf 136350985551916) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503480342) (lf 8781388847497343172622) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1892455) (lf 3408193)) (node (node (lf 11745222791) (lf 9298077846437966217268) (lf 11745222791) (lf 11745222791)) (node (lf 175926223028284) (lf 140751985377368) (lf 175926223028284) (lf 175926223028284)) (lf 9298226494919463764140) (lf 11275624488)) (node (node (lf 99517145063557) (lf 1135019264605683788) (lf 99517145063557) (lf 99517145063557)) (lf 8707854109071898132620) (lf 136905775538359) (lf 963865983540641820)) (node (node (lf 130304812884133) (lf 138005219573878) (lf 130304812884133) (lf 130304812884133)) (lf 1827027) (lf 9445872513900345000124) (lf 98967321215016))) (node (node (node (lf 9597689991) (lf 7527091332868290822190) (lf 9597689991) (lf 9597689991)) (node (lf 136901614280873) (lf 7305649325995941199894) (lf 136901614280873) (lf 136901614280873)) (lf 16040911015) (lf 3359067)) (node (node (lf 14161207443) (lf 918834385984782390) (lf 14161207443) (lf 14161207443)) (node (lf 1035945575462789254) (lf 1153049062452035672) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 893009) (lf 1135002774548742190)) (node (node (lf 100616656707719) (lf 9372081014206750490710) (lf 100616656707719) (lf 100616656707719)) (lf 2007251) (lf 9372063017957162926262) (lf 100062001020956)) (node (node (lf 1071961176664260774) (lf 1130531064315183192) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6510338135) (lf 17249059068) (lf 7896107275837910876200))) (node (node (node (lf 13490004101) (lf 9298077843139431333934) (lf 13490004101) (lf 13490004101)) (node (lf 2056383) (lf 1044936279626416164) (lf 2056383) (lf 2056383)) (lf 136904835670185) (lf 3342697)) (node (node (lf 14429642887) (lf 13690830912) (lf 14429642887) (lf 14429642887)) (lf 15638012103) (lf 13724936101522781798452) (lf 786499)) (node (node (lf 2751766537) (lf 1130537656284774412) (lf 2751766537) (lf 2751766537)) (lf 135804250415303) (lf 136905775456473) (lf 1117004865827602460)) (node (node (lf 12148170899) (lf 140754334629998) (lf 12148170899) (lf 12148170899)) (lf 827427) (lf 3326217) (lf 783720897457799212)))) (node (node (node (node (lf 729663413244969092) (lf 1116987273641459756) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 134702322458773) (lf 7969930265536739541004) (lf 134702322458773) (lf 134702322458773)) (lf 7852630117) (lf 3162407)) (node (node (lf 112711552835717) (lf 9371765743541136310324) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362592311) (lf 9076861023945032040484) (lf 4362592311) (lf 4362592311)) (lf 7315497005) (lf 3506557)) (node (node (lf 319523) (lf 963880277863219272) (lf 319523) (lf 319523)) (lf 59928820162573) (lf 69827109511223) (lf 819749693805658140)) (node (node (lf 11611234443) (lf 1130531060959739942) (lf 11611234443) (lf 11611234443)) (lf 16711885015) (lf 2072827) (lf 774711501327269928))) (node (node (node (lf 1351813) (lf 1116987273641721900) (lf 1351813) (lf 1351813)) (node (lf 135802102669463) (lf 9076734911060837531662) (lf 135802102669463) (lf 135802102669463)) (lf 7449927751) (lf 3547567)) (node (node (lf 1171593) (lf 138550545711156) (lf 1171593) (lf 1171593)) (node (lf 1679561) (lf 140753998643318) (lf 1679561) (lf 1679561)) (lf 140203773452463) (lf 94568939257900)) (node (node (lf 125905692565637) (lf 14362083414) (lf 125905692565637) (lf 125905692565637)) (lf 6510223437) (lf 136905775440087) (lf 1144009971319816220)) (node (node (lf 1062944631225090188) (lf 1130531063107223622) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2056403) (lf 14093884496544902529118) (lf 9371756729744811786280))) (node (node (node (lf 10134610055) (lf 9150404811357684154414) (lf 10134610055) (lf 10134610055)) (node (lf 499763) (lf 1153011674626949142) (lf 499763) (lf 499763)) (lf 9076870068535266164902) (lf 3408225)) (node (node (lf 1946329093) (lf 117659958689846) (lf 1946329093) (lf 1946329093)) (node (lf 57729796874311) (lf 9076861061328427384936) (lf 57729796874311) (lf 57729796874311)) (lf 7986913395) (lf 963869282075697204)) (node (node (lf 127005875364007) (lf 1130512367248523272) (lf 127005875364007) (lf 127005875364007)) (lf 1810581) (lf 66528440393817) (lf 109955995140124)) (node (node (lf 8781505959233624260750) (lf 1130538760896692312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827031) (lf 3195139) (lf 7896125290236420390952))) (node (node (node (lf 1006739467) (lf 136351119769646) (lf 1006739467) (lf 1006739467)) (node (lf 1126004373065187498) (lf 8560181053094384680996) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 9150634525732254580904) (lf 3178869)) (node (node (lf 5972877333) (lf 1135019264605519936) (lf 5972877333) (lf 5972877333)) (lf 128107668906183) (lf 16980549875) (lf 17046683715)) (node (node (lf 101716168335525) (lf 1130531059349127182) (lf 101716168335525) (lf 101716168335525)) (lf 135804116066455) (lf 141303956283609) (lf 786460)) (node (node (lf 8929043885775664726162) (lf 828753600028393480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 942147) (lf 3162383) (lf 9371729710346070769708))))) (node (node (node (node (node (lf 548875) (lf 9297969755648862617644) (lf 548875) (lf 548875)) (node (lf 11363716799950764785684) (lf 1153040260990173192) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1876131) (lf 3490073)) (node (node (lf 1155085) (lf 9371909855430677545006) (lf 1155085) (lf 1155085)) (node (lf 8389140541) (lf 8707800041680603316260) (lf 8389140541) (lf 8389140541)) (lf 16040960235) (lf 3252619)) (node (node (lf 153937533648904) (lf 16912449600) (lf 153937533648904) (lf 153937533648904)) (lf 14027399305) (lf 139104933028021) (lf 783718697226534940)) (node (node (lf 128104447402121) (lf 1130531059751780372) (lf 128104447402121) (lf 128104447402121)) (lf 9076798001593970114710) (lf 141303956185305) (lf 1135024762163740700))) (node (node (node (lf 1409392645) (lf 7896125292435443646508) (lf 1409392645) (lf 1409392645)) (node (lf 9002857884217955877012) (lf 6125057700878335901710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1908965) (lf 3506473)) (node (node (lf 148437156880390) (lf 1135006070465888308) (lf 148437156880390) (lf 148437156880390)) (node (lf 8523341871) (lf 8560262118987189125158) (lf 8523341871) (lf 8523341871)) (lf 130307900154029) (lf 3539327)) (node (node (lf 1351717) (lf 13690994764) (lf 1351717) (lf 1351717)) (lf 13758980237) (lf 65427854778423) (lf 1135001672419213340)) (node (node (lf 1417261) (lf 138001998348358) (lf 1417261) (lf 1417261)) (lf 761939) (lf 14020088513050675216444) (lf 7379481348182792060968))) (node (node (node (lf 4764803079) (lf 810743594733699118) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925142) (lf 828752501322055700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108203214782563847118569510) (lf 3342663)) (node (node (lf 1712269) (lf 1135006070466150452) (lf 1712269) (lf 1712269)) (node (lf 12027664485213765386246) (lf 1153051260267364422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1144045712696983726) (lf 810743601377476654)) (node (node (lf 30239724216359) (lf 17046683744) (lf 30239724216359) (lf 30239724216359)) (lf 7718232147) (lf 140204310323415) (lf 98962489376796)) (node (node (lf 3154436111) (lf 1130522267685158992) (lf 3154436111) (lf 3154436111)) (lf 6510321693) (lf 9445881521099734106302) (lf 11274813480))) (node (node (node (lf 13356032135) (lf 95663954591790) (lf 13356032135) (lf 13356032135)) (node (lf 1007679) (lf 7305658340891777351716) (lf 1007679) (lf 1007679)) (lf 8121032745) (lf 3539297)) (node (node (lf 1237015) (lf 1144014369366736950) (lf 1237015) (lf 1237015)) (lf 57730333810761) (lf 9224480056519836713138) (lf 548928)) (node (node (lf 8486322024707295297670) (lf 1130534357481406472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 48934106488855) (lf 1693419988130267224) (lf 138546787123228)) (node (node (lf 532527) (lf 140754334580840) (lf 532527) (lf 532527)) (lf 1585320401457348696) (lf 3482023) (lf 963862685677174824)))) (node (node (node (node (lf 1204357) (lf 100067101294636) (lf 1204357) (lf 1204357)) (node (lf 134702322573477) (lf 6125057699778824273932) (lf 134702322573477) (lf 134702322573477)) (lf 1990891) (lf 3473693)) (node (node (lf 9887797121270128132100) (lf 9372080992216517935150) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8389107757) (lf 1153035864822644772) (lf 8389107757) (lf 8389107757)) (lf 16040943787) (lf 3449251)) (node (node (lf 10478164998020038606868) (lf 1144031961552699456) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 128107668906121) (lf 16980549861) (lf 11274616860)) (node (node (lf 128105521160329) (lf 1130534358420930582) (lf 128105521160329) (lf 128105521160329)) (lf 6510288983) (lf 9445854497302812360920) (lf 1144050653250650140))) (node (node (node (lf 11074084997) (lf 9371864818334892130348) (lf 11074084997) (lf 11074084997)) (node (lf 11437260579116744491030) (lf 7969732108252646506510) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906676901) (lf 3424567)) (node (node (lf 11745222791) (lf 7896125296833490157620) (lf 11745222791) (lf 11745222791)) (node (lf 1564847) (lf 972891881070067792) (lf 1564847) (lf 1564847)) (lf 1135037413930598604) (lf 1335324)) (node (node (lf 99517413531813) (lf 9150548943038434689100) (lf 99517413531813) (lf 99517413531813)) (lf 15906611405) (lf 113039213253971785714155574) (lf 95661806960668)) (node (node (lf 59926403915789) (lf 138004548485228) (lf 59926403915789) (lf 59926403915789)) (lf 1827037) (lf 141304224653501) (lf 9371729708147047514152))) (node (node (node (lf 2617434119) (lf 9297969756748374245422) (lf 2617434119) (lf 2617434119)) (node (lf 101717107974313) (lf 140749837598740) (lf 101717107974313) (lf 101717107974313)) (lf 15638257831) (lf 3490125)) (node (node (lf 10134659219) (lf 963870381587300406) (lf 10134659219) (lf 10134659219)) (node (lf 126458200129735) (lf 9076861048134287851600) (lf 126458200129735) (lf 126458200129735)) (lf 909417) (lf 963865988708352046)) (node (node (lf 100617059377319) (lf 1144031961552781398) (lf 100617059377319) (lf 100617059377319)) (lf 16309215443) (lf 9372063017957968363702) (lf 918834384642424860)) (node (node (lf 131404458746023) (lf 1130537660848177232) (lf 131404458746023) (lf 131404458746023)) (lf 1810637) (lf 141304359002361) (lf 1134999473396121640))) (node (node (node (lf 9740205152082650513412) (lf 112161863598126) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2056381) (lf 891813892295540772) (lf 2056381) (lf 2056381)) (lf 136904835915945) (lf 3408231)) (node (node (lf 12282159251) (lf 13422362688) (lf 12282159251) (lf 12282159251)) (lf 12101532535098593321030) (lf 68727597867109) (lf 13690830915)) (node (node (lf 2751782921) (lf 1130522263121756172) (lf 2751782921) (lf 2751782921)) (lf 103367511432038939215052822) (lf 141303956300009) (lf 13690830876)) (node (node (lf 1466419) (lf 140754334613612) (lf 1466419) (lf 1466419)) (lf 843877) (lf 3211529) (lf 9372080988917983051816)))) (node (node (node (node (lf 1204363) (lf 11543248940) (lf 1204363) (lf 1204363)) (node (lf 134702591025317) (lf 7969732107153134878732) (lf 134702591025317) (lf 134702591025317)) (lf 7315726437) (lf 3195173)) (node (node (lf 11610988677) (lf 7896026217641687826484) (lf 11610988677) (lf 11610988677)) (node (lf 16980091053) (lf 8781695104366632828964) (lf 16980091053) (lf 16980091053)) (lf 68726792478797) (lf 3391869)) (node (node (lf 1826967) (lf 117661166649416) (lf 1826967) (lf 1826967)) (lf 128656552321162) (lf 9298276040563618513076) (lf 1134999473395925020)) (node (node (lf 1044936279962468488) (lf 1130512369261789222) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 8120967257) (lf 9445854496202495295672) (lf 7527046293573482151976))) (node (node (node (lf 1155205) (lf 138550008840236) (lf 1155205) (lf 1155205)) (node (lf 101717107957927) (lf 1153011674090078222) (lf 101717107957927) (lf 101717107957927)) (lf 7986815079) (lf 3440961)) (node (node (lf 9597722761) (lf 9371864822732938641460) (lf 9597722761) (lf 9597722761)) (node (lf 581699) (lf 1108015263054217324) (lf 581699) (lf 581699)) (lf 1957999) (lf 963862690173468712)) (node (node (lf 125906229469349) (lf 1144026463994642508) (lf 125906229469349) (lf 125906229469349)) (lf 1712209) (lf 140204444672231) (lf 95663954444316)) (node (node (lf 130303739076749) (lf 17181925560) (lf 130303739076749) (lf 130303739076749)) (lf 1827019) (lf 9445872513899808129212) (lf 7896017203845363302440))) (node (node (node (lf 10134560903) (lf 100067235512366) (lf 10134560903) (lf 10134560903)) (node (lf 136351858475188) (lf 7674584207470803320854) (lf 136351858475188) (lf 136351858475188)) (lf 16577781959) (lf 3391835)) (node (node (lf 945853788350218387) (lf 9150503894947532996662) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 126458200121478) (lf 9076861052532334362712) (lf 126458200121478) (lf 126458200121478)) (lf 860241) (lf 1144009971319816227)) (node (node (lf 127005875314855) (lf 1144050653250650208) (lf 127005875314855) (lf 127005875314855)) (lf 1728661) (lf 9372058511608756486326) (lf 1116992771199516700)) (node (node (lf 1071952929991475342) (lf 1130533263338471512) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8523620447) (lf 17249059064) (lf 900812290893873192))) (node (node (node (lf 13490266249) (lf 9371864819434403758126) (lf 13490266249) (lf 13490266249)) (node (lf 1466539) (lf 140749837729828) (lf 1466539) (lf 1466539)) (lf 1117020816129425608) (lf 3285391)) (node (node (lf 14429905047) (lf 963882476215304256) (lf 14429905047) (lf 14429905047)) (lf 13490512009) (lf 139104933028083) (lf 16643981379)) (node (node (lf 7046766629) (lf 140754333827084) (lf 7046766629) (lf 7046766629)) (lf 119311441649815) (lf 136905775456441) (lf 1135019264605519900)) (node (node (lf 16308936883) (lf 9076437670186895654920) (lf 16308936883) (lf 16308936883)) (lf 942183) (lf 3178765) (lf 7527055302971760164908)))) (node (node (node (node (lf 1089541) (lf 1135001672419377196) (lf 1089541) (lf 1089541)) (node (lf 6936804533563976614036) (lf 1153040261258608652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315693605) (lf 3227943)) (node (node (lf 918828891447050372) (lf 918833285130879028) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362592303) (lf 1153056755543883812) (lf 4362592303) (lf 4362592303)) (lf 68726792429645) (lf 3539325)) (node (node (lf 1351843) (lf 9150548940839411433544) (lf 1351843) (lf 1351843)) (lf 12249124504285802504266) (lf 66528440279127) (lf 918828887084204060)) (node (node (lf 15772000427) (lf 1130533259983028262) (lf 15772000427) (lf 15772000427)) (lf 136903762043081) (lf 2089211) (lf 9297933724652820332584))) (node (node (node (lf 1105927) (lf 1135001672419639340) (lf 1105927) (lf 1105927)) (node (lf 100617327796375) (lf 9076770939857856561166) (lf 100617327796375) (lf 100617327796375)) (lf 7449927719) (lf 3162439)) (node (node (lf 14026924169) (lf 139650057355316) (lf 14026924169) (lf 14026924169)) (node (lf 1876173) (lf 1153035867104346182) (lf 1876173) (lf 1876173)) (lf 139654017663206) (lf 11544059948)) (node (node (lf 8412490009117514285188) (lf 136353804124246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6510223433) (lf 136905775440055) (lf 98960341893148)) (node (node (lf 1062952877763674252) (lf 1130533262130511942) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2056395) (lf 14093884496544902398014) (lf 819747495453573160))) (node (node (node (lf 11208351879) (lf 9371765740242601426990) (lf 11208351879) (lf 11208351879)) (node (lf 499739) (lf 140749837615126) (lf 499739) (lf 499739)) (lf 1908841) (lf 3440993)) (node (node (lf 3557007381) (lf 138550679928886) (lf 3557007381) (lf 3557007381)) (node (lf 44535120453641) (lf 9076870070726705397868) (lf 44535120453641) (lf 44535120453641)) (lf 16577896691) (lf 12214362166)) (node (node (lf 127005338427527) (lf 1130517864806744072) (lf 127005338427527) (lf 127005338427527)) (lf 2007189) (lf 66528440295513) (lf 112155286831132)) (node (node (lf 4362461229) (lf 140754334449752) (lf 4362461229) (lf 4362461229)) (lf 2089183) (lf 3219847) (lf 9298077839840896450600))) (node (node (node (lf 9597722763) (lf 138550143057966) (lf 9597722763) (lf 9597722763)) (node (lf 1548349) (lf 9076689887159191650340) (lf 1548349) (lf 1548349)) (lf 1117020816129196200) (lf 3195253)) (node (node (lf 5972877321) (lf 1144026463994478656) (lf 5972877321) (lf 5972877321)) (lf 119310502125705) (lf 139104664576181) (lf 1117010363385823299)) (node (node (lf 92919941079177) (lf 1130534357884059662) (lf 92919941079177) (lf 92919941079177)) (lf 9076798002144061571270) (lf 141303956283577) (lf 16643981340)) (node (node (lf 1482805) (lf 1044936277747367944) (lf 1482805) (lf 1482805)) (lf 106994141370981130044981282) (lf 3211535) (lf 6715425585324827770924))))))
set_option maxRecDepth 524288 in
private def p19429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292c10c8b9289070fcc1f785f50be618c432c86470c460b2c5df836306ce120c534437b950a2d2c1bd4beb85ea11ea335c6950cd60ffa5f4c6590d152f9e09081648d0b1a4c3424be5884e11f25a5ca7116962f8e0b78a689697113c5a58be194ae2f345efc0ff15050dee5428b3706f514be2978a7086bb0d742f986590c4605240e2844d17bb07245ed8a889783121c2594bb9824229c40c2823b847605921bdca8506f629a45e08bd517720d5a5edc48709812f0653c8445008e29c45ec848515060d5c5e080ff14ae2ec412c4bd9888a2e0a1bdca85089e0dec538858d16962ef4541437b950a113c1bd8bd7884629c40c284788907154c1208a5686f72a1459b848286bb11344c8806f01fe040400f8bab14ae292c17a842705860b541a4835d064e0dec1e0452f8b122a3a295c1a304f90fde29783f70a55136e22682fd05a5120e5438a8514f2120c26d4bd3823a11140a54bc3889e2d2a1dac3b51511120e023848500de17d43188647056e120c5348bc3151a082c5e98a5697ab161c5474bd3889e2f265a58a709787011c242806f0bea18c42418a690c8e15d45e1823b14e12f0e2278a8f17862f2421e8a890b862c2a5e4c2b705960d8c2a885c309962a22241c047090a01bc5e48482890b008c5e54483951a111408e82b70bde17d42f986950c62196433586470c460b2c0a581490a4607141ff8483090a2a245e8c44909812f265e48bcf94ae2f3607d8bcb86b6292a5e4c44506f229c411e80f9019e292c5e3c02317052f160e3814897870adc2a98b8906c62a2421e82ca977f0adc08e844502960b2c11583630aa5136e5418a8714e22ef453c8bbf14d20d5c2bb823d04b208f42bb844b088a011c26d8bb100dd136e222811d056e17bc2fa85f30d2a18c432c866b0c8e188c165814906c6071426d855286af29e4222811d1506011c5468bbb0c8a1964311814b045608b40808a571496033c07c811706ae0dfa5e0c23d1779136e20784db09820ffc2428a88977f2a0c2278a7116962ef607f8a5697770adc220836505952ee62b78a8e976f04045254bb58cb2188a5d9c58b151d0dce22885c31712103c263437186e60dc41e0400180c629a40328a79088a0174516800300022e8a5d8c00302d229c40c28a6902262e8c516454f839205221dac5c3151d0e162a784bb08250e0e1c183b507092c9e0338b26975f0d241c04bad845a118a5d5c02500422852105c44106d60b2a040c033002e0204105827c975319642f94ba780ae01e2125c45700b60b52124c24904e2092a5ccc04900fa0022231c11d17310fc63458623023a0fc42318529029216ec5d2c1c509852e8e08e81c702922e860508b9f8c3e2e76343860097370ddc16a4b998876013c0a54229826a038c112c22904d6089258bc067162d2e5e1828b95884e11da5c9c0cf01c92e4621c846a971f10cc0a14b8d8552090a0d7c6310ce904ae08d8029035e04aa2aac59f0b3a174a2a8c551081615525c5c45902cd18be347862e971311442e1854e970f0d2c273467f8c821a5433f420b841603925c2c123033a00725c1c04716e92e0622282c9856e0b225bfc2b700a60b2a341c6770d052df60f9827c96f7048422a841296f313142f64b778306115402c81628c2f01bc30b86950bdd2dd615b82c916e701bc31f86930bd92dc617582dd12b92dbe20985a109c20f025b6c30908ed2dae14f82b48d1b0a1415a45e58bca1a325b4c6930c7d2d9e08d812a8c3317ec30c4b658a2616d25b1c3df0566172a5b0c59f07b6152c2e444fd8a1e13f420945bd8b36146c2de44a1851e12842d44b5f8cc6199431c4b5d8b3a0f4428285b88b6f0f4c2db4b5b8b3a16d42db84df0856104a5acc11f005e10c410b81890281177e00485df0bb92d460328b5096af167c29885c9076a139a5aac3e90b822d4e350865a8c0b1a3c3024b5186fa115c16b4b4f856217325a6c429030211ea5a5c121047206140b24b49883604aa5a3c1fb04f92d161e783349687113416a4b4183e6091259fc37705ad2cf606780f88b9b167c2e64b3b823e00f400e4b3986920f0259bc2f516612cd6219803d05852cce34a861685f30ddc17c82d0966311341694b2f86ee0be416a40d181a209f2596c42f09652cae24384be9653167c0b3845508b21732593c45b05a52c9622c8164964704840b34b218336076258fcb1307d12c7622d82d69637048422d81668bf71a1c2fd4b198b3a16da58bc45b02c919463518650962b182c32e4b138d2e1972329c6650ca5171e2cf85c6962313c414585a6961f121c2584b0d88a212fa240c19b03a911fe23f840109012c2e205840f097d2c262008403097d2c1e2f4869c960b021c2498b008cf311442a745e78bce19e2578c28d15e12bf61448afc9607048c092827c9603066c0df4aff8b3a0a5c25685b88c77166431d4afd8b320f3427885a695f70a743344ae995d20ad257cc6350c171a643054af7825e0a4c0dc46298d3218a257ac0d909d20d82579c06505a52bc61e6849b0b512bbe0f98aed83360a4c13e4aeb82160f340874ae98d2e18d2334c1f1046118ee1e685a6898b1a4c30e44c38986102426245eb8bd618ea2edc5db0cd20ffa573c34906c11a5e34c86968d431a8c3504ae5810e06fa308c293037517a62f4861087db042c1e38285021d0fae1f683a507d5) (ReplayFast.packedGroup 6 0x1ee031812104822e2a001c9f9000205e40b382ed05e60d8c2a78a7914e201ec310808114d210ec07f8a5706fa2a342af8115022628b45d1800300dd0456000843b02f217d42f986310cb219d423584cf07e22a22040c531177901ee53889f902ce0bcc1b1854f14f20004176817908be26440ca812100ce03fc52b8239163607140808a4b019e04540898a2d008201ec037801f175600740408213172501ee2f686930bfa028403d803b003918fe5c486888a9f00041768179056e10e402382cb0c8a18fc32c86930ce617b41888b4b15150c4620c856117210bce00089f902ce0bb40bc831114e22ecc31080ff14ae01942988a6908760bcc31286310cea04045258b3d047a2a342af846b08320d7c5454531824214c2179c001087605e4179854f05ad2ece188800108be0c9c0ca4311800227e40b3838908be0c445388bb3032a00040bc82ed0faa0e3c3eb4bb3976e03fc52b806304722cf20b3ca8302ce2ecc538454f88b6114c5348a89090b04742a742f38002019c0308a69035e28b20b3c167150627e458b8a4b05e60ddc24242f39506059c17983a28c430114310812114d10866000855b1516086412d4b1786b62a0a579c4530d111886022804314d2295c298c239162d06be21d8bc482cf2a0c4fc800102f229e4172816714e215e42c28a8d15162bcc33986590be618820b3ca7114f200044fc82e502ce05e40d78a5706b6292c01184db151a14c45798b5586b22a2a579c4190ab62e42298c04700020b942984a8582ca1154344c4cf151108ee22c823a8cef000426984cf150e2a3c5448583890e170c25f41678002117c0cc8bb30002117c0ca81af14ae018c0b3845b167d059e000845f033206bc52b819513f229e433b839b0cee011c00082e50472018c090899101f2005c00780cf01a6292c2c185f50bda045408986310d2628b432385fd17c62a2422a8167038a028403e8a1504ae2bb415e809e8cef011c00082e508720adc1d18363059618fc34985ed0c432f2c2c1c04700020b940bc802300dd14c60bc867306d319642f9806e864f019c58e41af979a27e20a5c1af0be90006193800105b22a142268af314e22a145e48583151615dc54684dd16aa110c2c68a830ab20474193800105b2013c1b4822d0a5a1a2433b8621029605a407e8a4b0a6227e402d83568a6329c4542853117910bf603282fc97932a142138bc895e72bcc52b4bc980020b645428327089a11da5b6c06506fa0b525aaca85064e113400082d90bba29a2343c3cf06c1187602d82d28c030b6416945dd80ce0b4a1b8c3d716a90c9e5428a790c3a00fc193855906e227e402b805900aa295c5348a2d023a1114538858d0aee160c5418a8d15160d9c11684dd0a5a1a2433b8621038e05321b8c32714f2000454282e317aa2a0a193c32713f229c45b68a84864f187401f800b14f2000416c8a8513220b8c541842706b60b0c52583cf0bba10d4227844914d22a2408e816f039203ec0a48a570c3e01743438a2d0c02029403e8a15064e0dc230eca7900020b64542861d14e216345e4461d94f2000416c8a8514e218745e4ca8305c62f244fc4b958d2617f230eca850c3a2db60c7800105b211fc542461d93f22a14000835b149617742278a6902de03ec52b8435008e04742248a890392052430f86870c02109c16c861d006e28540898a2d00fa028230ec99105860f3c1b8832509962a1a2eeca8500020b645ca437186e20e8a242c0fb14ad0d5e016807880030d5c24280008a6316345ef448580b627e40328be080030d5c01f8a8514f229c4000805700b2295c5348485088a15642c685770b062a0c5468a8b06ce2eec26e822d0a61121602c8a6900aa28b40e3803f00ae295c222811d031e0adc2428a8306ce0b2c32286590c4605341168a8d08962db2242c05914d20154516805714ae030c50a8bcb019a009c2ee400186ae29e45e78a69088a27e4242805d145a00fc0b78bc50c3a1a4c2f6800100dd2f1608e816f178912164fc8a5701fe2a0c2428bcf14f229a401f816f00de111415b85f50be618c432c86470c460b2c0758bd2979f27e40318a5717be018c5e74be3887a0b225eec40f09812f5e07e8a568603113418082d286af0d5c4fc8a8514e20c345e4c18f177f00c403c45dd80a6047415b807d038e2e642ee86950bfe02825dcc0a5176b2e743214bb187760edc1bf4b9b817a28b25b6c30d17c90dee01b837a8a6319145f4852c8a5f084c12d44db847a096217ec44d05fa2e6a241c2b7045a082c5e983f5976a19121bdc33305850cc6198832707810d5e542837b0a5e0d5c5f1835702d21054227847886af14bc1ab43ef8a62104a1aec04717750d5e1fa83ef09060d5c26d8a8306ba120c1ab844d17ad0d76534804506b90d5e1fa83ef14f2011c5b6844f0892112c5348a8906ae121403785f30cb2188c2a74b6d94f2120c5b68bb106ae2f5c5344bb1808e120c242806f17622efc5344bb1951a011c1f9848500de17d4318864704162f2452b4b6d94f2120c20a8b6d15062ee45348479008e0fbc5df806f01fe2ec452b4bbf87ea0fbc2f986590c4605240e28bdc96db10545b64483966e2a1c20e8a8b14f2120c227844b14d20d641ab4483808e2a1c20e8a8b06b22a0c5a585f50c62191c5dd8a8d09be120a5a5c06f01fe040400f8a7114ae)) (q (ReplayFast.packedGroup 6 0xb542668a348013002402c80cd0b0f061c5df414d8b1a11fa066c00900b218c40188079030619bc000400988860024066858d074503365328443145a00241fa85870186297432c82b706b6047402481c71422291c03e80cd004e292405240ed8062109c1614009945a110c1fa80010d320124322811d0cae1994061863b0d1201f40e382b7014a2e74321861f059a05340768009004e0d6c31e46658cae00041fa86990092030c109863a8caf10ec2228a7c8c8b299c16e8a6c8c77286416e8a128887000431d84430cca28bc51382db145518ee01880590c6201e40c3863a888700041fa8657145a18ec4c88427031e01240618a1700fa27e422182db14d62a4c22281c706d602945da82cc8887109c4fc804914ce071c2218a7f045a19124fcc44b0aee11f2221c435088611f42bb8a7e8caf00044fc803100b62d0c32b80789497294c0258a5514b605c432a4a49973a0022516c05b05a1289e02d8b42942f284c16d8a16942b0f7c08c49f994de0b6c539499194b20b6c52a46a3862a021234cca5b05ba295234ac277049919d62d7862287eb00c433a40818102289c1fa84e7088a191c2fa81e502991a4e02680a789ce190c5ce81c7014d1a2653e817114cd19d602b82d10cea01e40b48187031e29945148a6f088a012c0e386888ceb015c03c805705a2000433a868f8306135c53a468b8c660ad2344c1490c3e2e74052807d0186284233ac1690cea19ee26b8a308cef012c0e3843b029119d631f84d714da111433142d588a60b52337ca7505ba29ba336ca3105ba28aa332ca2f05ce28c2331c04b038e05245cf80a687eb139c1fa852e8b0f161c1d146598746161c540464d838e01f4222864c8c97192c273458188e615d42c083f10825195e0c986310c7519562738445038e192a327cb0b0a9919360528b9f029118ee31d8a7b05ba2a42325c6470bea0522324c45502c519165d0814c8c7f135c53e463d949a0b74524463b85ce0b6c53e463188b60b521c2c451070918b60908b2886230b8418841af808206ba315c0451789120e02984828c4b046c5a444a18b321282310c59d16c916f61ec85bc821f042c087412d823604b2088c10b02210436085810c829b04740a642cb856e0b2a0a4c11d029116fe2cd85be8c27166457846078b322c422d3c5990b4d0b1e15b82c6859b0adc16645a98b3216a22e0c59b0b8117f631e86128bf3199433145f38cca193a2f1c6650c0d16be32c85ae8bc3196432245cb8cf619322e4c68f0c9116e6347862a8b631a642d845b78d32192a1d6c6a3075916d6351862c8b671a542fc44478cde111a1ffc66d07fd0eb632a83ac8b63195c1d640098bc200222d7c5e30011153e0268be28a5f014c5e9435d85c60d72296c11f171d107e2d08b868257107c09544e780a62e02248c59d0b6d0be603282f888d301945974463889e2d321f8c5a109cd069609181a4876b167c2e4437b8b3e172a0b1c12102c5050e08f81428283047c0a0413f823e04fa1bac5a309210dce2ce85b486cb16742d9432d8b3a16c20fec12503f90bfe2ce85b885e70a4431d411580c60452169c45716d9092e0318bc2847b0ab45b042198b3e2d8a0e1c3d315fd02060268053144d014619682c2800709dc13982448003000453c8081009a070a000c00305ee000c02880570001070e1798a2c837b175c28285d480a3014453840fd837a09b40e140518006086402c80fd1506014411e808080a3000c07e8a830432016452b805114f208f622d82ff05a503f60018a5701fa01245cd40fd800608640c1805914ae020407e8a4b05ee0d5a10cca57000629a4027808100b6000404082f7000500061698af30001059622982d282c30bfc1ba824a810302040b08559000229c40b28a830abe15845468a8b151e08f426f83f082cb05840008165151a156c5aa416594e202040b0855900020de411e8551099e0ed2040c1610ab2000453c8439056e000c52b82191496033407e8a711506059423483591516156c5468a8f010229a408e80bd018628b450a80271732178c32c862306e5059652b8219149603f45418a7106ca059210cca79000208641708b168433295c10c8a6906cb29e40008171090617f4546421982c229c42ac80030306020410c8a8c846f10b41bd41618006000453c816102e210e406180bd142a28b4109c07d1745082e1548aee82c3000c534805902c20b640188079030629c20b3c0d301f105860018a69000229e421c8167149629c40408161151a191432c868b04262a0c1b2820b00060204546818300b204840008a8f0afe2a2c26e852d099e08ac2f98a888417000c0c180011322082a109c003030600044c88a8f0b16082e2978689039f060c02c812116ee11540e681cf0a9d059e0018a6900b204840008a71030605945418213150905965348a8f0b16000c0c18059024200044c884d3099e2a1c5448b7708aa07340e78165046e09f42d785d882c3000c0408a8d030601640908a79056e082c52b823902ca058422a816715110dce000846304560dca040c059030602022fec001099e2a2422886768beb18c431245f388aa05922a7c165046e09f21f8c63f00010dce08e8149038a07241b98a8885e702f4001423b80620c2c5d3421384722f5a0b3c1c5016228b45f18643173a029a08ac12104822c92040c1210475) (ReplayFast.packedGroup 6 0x2b8420c804f141605e40ff88230bde2ccc3d3812d061d1e9e02787a71415208e0278a0b00de1e9e012830f861e2a722eec03308aa013c2ee8a0a843b00e4218821d0281019e3d38ac500ce178e2f184d705e22b3a3d3c04f14161e9c0278a0b05ca10e40bc8b828f4f00943d347d388360b223d3c67b15391e6e16c842708f5177616c82e50bba2b1234cc021008201ba298c17d0a611a4e0c7804f00de282a347c0ff15ad00ce56f8033099e2b72344c04f141603ec326467b82fa2ada337c2f1006d193e067821501c910f61af8ad706222b8217bc427060a00da019c033009e282c17b8ac5087a192e16f864a887b2b7c17b8ac5031e10f41638aaa887b2b7c17b8ac5087a013c5058033031e27b402f864f153a00945c1464f807a072a028c185156d00de01b80508c970304567463d808601143278a62890b013c50582e9087f0d6c56b42f78066018459b41cb830218f2052c43f090900ce56f804f1416291402081cb00662e54052807d1446031c2688ace80672adc336804f141601040c78adf0bda17dc0378033144601f417b8a5105fa03ec5628a63087a092c5d18aaa85ef00cc51182d90cda109c01d866505862a7418c81a9011d00ce16c804f14160bdc56282fd14a200cc1ad8ad705d2192a336c04f1416007c0128023153a2944332c18b0852196610a81408caf10f40108b8286eb0c4c1ba465583e6091a17bc03705ed19360898a6285f701bc5bc8148831f063c17d8add009e282c0b7817515562adc54e824b007219260a68a628c87040456b42fd809e282c07d810114c60bf456b462581f6298a0e3c169009e282c4f6842902820c3c53181c700c618f2187c04f141603ec55b821514a10bee02781791415063e0278a0b031e05d454e42f7809e282c16c82df0c95063e0278a0b156e063c0e3c16f1555063e0b4804f141605e456e8429049605045318215029b03ec528404f818605340b48ab703062aac17d8a63009e063c56e843b03122a7451180290352189430a84c5019a0bda0a6c6571446071c0a6864300620c3c03c4643807e016c02c8055158a2aac3268a44829b071c55b8031061601e402c8aab02e2053456e430f861e196217dca23038e08ec55b81690312063c0c18a9d15ba2aac20d82c90c2a131433b82f7948a02fc2ef42c9805206a45b341cf886205020e3c1c7039e0bec1648648839f071c02d81cf05ee2a741c1c02f00f10b361498b0085930c040e341cf85ee2a740c48ab6838f0bdc54e8ad7158a0b3456e82e10186071c0b4817f155618c416441c787060bdc54e802f039e050414981c6839f0bdc2198a9c838f0e0c5808ad7158a0b3456e82e1039e0bdc54e802f0b0e2aac0e382c88b0f016403c41c782e2071c3d342cd87062b1417b8a9d005e2b5c4f6818d08520504149865515561114029858705b62b3c05f80c5148a288c58081c700fa029443d8b9d0716190c166458785920bdc54e818d0852073c56280c30b0d19560c6802f00b218f22c3ca2300fa161c56f863f889211ea1c1c2f7153a00bc0648acf09ae2b740c68429027d073e0e78ac4859302f452241cf80ee0b6417b8a9d005e27b4219830d028204fc56e8293087202f4522804d0592178433980c30706288c0b8807d156e2aac2c381cf15bd0e0e17b8a9d15ae0c445708b59156d0bde05e865705ee298c32a8a450706015c56b84d715ba2cc456282db0c6218fc3e942f781860bda1c1c30d0cb10bde0648127144603f40d482f7159e0e0c02d8031156e01e40c7865989ae2b721c1c0e715ae2b141c1836705b6208a17bca230352049c07e80e715ae0bdc1868077158a0e0c56e836702ee1e6a32bc0c9159d19560bb816b15ba193e555824b156d178e26785e28c972b3c21380508c93177c56e464586ce0b6c165463f830e2aaa31ec44f08522f9c0b18141041604fa31dc4330281189e219813e8603016c18045e382ca2b7a2efc4d7159d110e21d817302910b1e22280530392192a0e8c1d108aa2c8a120c1d10c91029e1558246809313dc20940098092029c186800884270f9c2d8865c814f00241858213009a029c02c800905b2110c54880770186286403e8587152e11540b18be7038a02945ce8643058e2eec1b38a990482296a2c3c04d0a9e072c5dc444389ae0002109c001042618fa1fdc1fb083d0fd60d184128427029c02c8b1c814f029c024c0010092135c26a84d1146228cc51b8a350426162451442d588a2193a053c009061a000422182d5009a002416c80a685ab000400482f7061a18fa109c449084611e20bdcb95014103a6156827c81032c2c2ab404980ee002600480590b0e002402c8bbf00021a3c004402781c2035a004c0270092289c51583f5144a002416a87d3010203ac0f688f0804f012422f800907ea01ac109863b056e013431e8a530fa6030c507807d02f6189c2f180a30bfe2e7432182c9058e0fec1b380e90bbe009c084463d80121a4c31dc049144e00241098a6f1502162423f421382d2063c1098a650c63013432a4213831e289c5374049800219ec0048001145a01243e986310d110126516800907ea0004525804902d2030c10986318d26110e26b8a6c842729f45338a130876084a066c1c702910026004844300020334318814d001228a2318c0090002033416ac18f145103363368a3100b6))) (q (q (ReplayFast.packedGroup 6 0x8d62158a0e846708d4131823288870114221446b80ae2cf21ccc399072e0e4c48e443788a612fa100c4370ab611aa096c201025929362b0846a949714141b944af865612ba524c09b095d282e1828a0a948f0bc451b4a45963e16a251bc32b166928d622984c0946300d4518409f8666027a519c54b049928c621781b7027d28be22884c08c2f185c5b34a2d879a0a442d44a2b879a16a232bc2df0cad28a659a832b037d0e061c08a2c904710b401883071045289e0d48000944b121c5e84a238b9e0dca50cc16f17b1186630c808e942f011c5b9835c942310b4508458388a2160a509c03b172528461958bc0941f121c5bd4a0b885a208a4fcc4370abe11aa4f6c40909652646216830310470cac16147d380fa023a3d3c449172d18861e882950c411e6e04681108d330f1457485a88c6f0a7411782b50c5f18bc31b448d8b4612341e04693824604840e94691878e0da2347c0f101ea00722d8c3d70b36042c1e385b08d13055c0ca467b89fe1444209466d87ae0b2c5a983e68ccb0f541eb890e85970a941654653962a0fa2327c2b30bad1216136826902a21212326c53903b70f6c1da41d783b609cc0eb4249829e0922325c2a9029e000c0ea437b85620dea324c3c50c0d10e606c84388c8b0f242d4464384ba08ba31fc26d04d209ac0a781d50b860912165c3d7059512861e484a08c7b056c5c6446987b211a2312c2a10b7d071e0e3836c8be7025c2f9461d83360ac40ec4601897217022f9c091003917b609781908bc707cc11145df876e0cd20aac155048506160c2831e8af711445ad45318d421702242c0af03a511f62f5869088d3146c2df443f85220f3424985a8887b04bc110443989d2088a20dc05f0039102e04d81be81031144040436981be043a190c227062f09dc0dd430f87520c8217ec5250b7d08c60758230859714742df4241816207620e8cb090c7d017602e8102838f194c352418f88ae18720c2c5f30d39053618b83c080bb182c301405181ce1464123404f829e074a021c06505a100ce2138bea803f00cc00f814d008606140d78ac5009e11140288aaa809f07440e38033003e06140d78ac500ba063c0278b7514150746019801f030a06bc562804f0c96282a0c2c2d900ba063c0278a0b030a01bc0e3c0430cda2ada0c2c04305ea2b142f68b69060a2b3c1848ad700ba053400f8ab7030a2aac22286450c990526222814882db185c164405d8086013c31e8a0a8087013c505816d153a01740218045008e298c5558ac50a622ada02ecadd00ba2b1400f80610bc501760278a0b038e008c52881d115ba10e40278a0b05ca071c0118a5104820b2c33884c500b907460e88adc84832b742f0867303a3063c1ad843c838f013c5058add05ca10e434985ed098a2da402e82ca8297017c0e8405d86c605b454e814d00ba071c531867b031e007c555852f04562cf40a541c7829a063c0758ab70a5e05f4555405d831e007c02f805d1556298c075852e82db2b740b68ac5038e288c0278a0b031e011c17280250c2e1f4a0e3c5df15b905b600f816d0172288a0b6cadd0066114c00f80610c02013c5058025024e05340c787d30332065430d81d1175208e4037804314c505360b6804f141600cc00f8041155601140c7814d153a009403785ef166609040d781c714461f4c17a8adc84832b141208033003e0104555844502da013c505814d153a0094022818f00de17bc2f68b33098a2d9c0f081488483053454e841b15ba00cc20a842115c22b8c224857b08f1071e05c801e82db007c019804f14160b640d78ac505ca05b456e41af80c205920b6c03308921e6a0a6cab7003e050410a814b8d1229420a0c433007a0502033c433060600da020c05f0481007e033803b003e010421f401f80ce007c555804f141605b40b98a9d156e199456e40418296288c033814d15ba0bdc5678485008105360278a0b05da01060a680670076013c5058a45008201bc07f802514c62adc3278a9c829b007c555804f141629142f684c5029a06bc56e414d8bda2da40a58a2300ce007c555804f14160bdc567848509ce2b1417a814c8297019c00f8aab148a013c50581c715ba05cc21d835f15c2106417e8ad705da158434c814b08d50bf61ad80668497102c5ee41c7809e282c01080670076007c555835b15ae092c562844505c62e0c0b681c71539092e03382f506b62b5c0278a0b029b2cc403280ff14c5019e55b8a51009e282c321804f141603ec0338add009e282c00f8aab02e6053421d8bc7158a00cc2298a6300ca2cfa0a6c04f141600cc17582e5159e2b1422984690c49019e0278a0b0046007c5558a45008200cc2248067153a05b417e8101158a2b5c222858d019a188c5d4806f05be2e5c5674067831610a40198449009e282c011801f15562914020816f05fa04045628ad7088a1634315847d0c460b641b4401f809e282c00f8add156e092c531814d003e2b7455b824b14c6013c505835b0d1d007e033803308aa0c3c0278a0b003e19222eec06304722f9a00fc0670066115400f830f80c62f9c11c8ab6803f1774033804f141629140208a6306be0c3c3d3801f004a18ec54e47a7809e282c52280410bba05e403785ef16661e9c54e87d31446177e06385de8f4f17740278a0b148a01040338a6306be0c3c01c863a861f) (ReplayFast.packedGroup 6 0x64608f81908133026400e402783ea009a5efc51504412f761e283c707861dda5ecc501083d247e1cb838f072a247a5ebc501159d207647d881d0f361d920c8c12103212f56305879a86430a4c1904af3855a15145794bd3850e0ad25e8c28505060a1c393421194fa1732104c211041103a62cf81f301d12f3e13b826d044d2f3614e885c979717e41f5490b872e159200bc38f072e242a009c013002d2dce1598b7297570f445d54ae187a213f41b94a2b8522182c34b8a511456021c570494f879a253c30945178862145a5e4c253029e000c027450b84aa142a5e3c2b31646193407c4a8995120f02281c4ab0a060d925b9c59f16062dca5b7c3dd175d081e1408206926b0a1c2d4483f88ae2dba414c829126a127441f4829893220a250ac29714292f1614b84f706e52f0e14b827c848b094c122457b8566167c581857b16312ed629c8bb4978314ec2e6457b894a15ea570c49301f913961c98ae084070a2406f820306d107f6272835103f92ef60e7836495e707ec1224481829e0aa4240457185422bca1f8c57107e118de0f8863687e315f41f8440d855e103420884bf17192ee62068411097d2e8e1408bb295d72bac17980d917450a2e1458644976f2d341b44a4b87a2292a04ec131013a03f25dac39d175d2ece15082b488d318cc350846882930adc0a448e7853a0a844734b1187de0cb61e984a90a060cb2248c2ad162101261e9849106e6128c2548048889b1134209420589d208125d5c50506592d562e78b228ceb0aac5aa41cd829e013c0eb827703990526029867502910f661ec804e974713a457343d984ee0f625b6cb6d0c192e761a6834b03f92bf657e8b9c847f08fc0e94ba183f209f227cc4f9083d08160938204973f10a407e4afd8bfa1a7c57e45098a1213e453f4b9d879a0da2582c6351635255e14883cd0c161a5c5288b050b51230617e88c0840718342dc8202929f1a742f48368839f06fc0dd8035039d147628e89570a42253a28ec51d0a4a253253fc4bb14fd2e6e079891c97330a545b182fe972f088c01c8220805b00b40c84b93852a144c1e882fe971f10a42128224881f103c20485528c7b03cc31e442b885612c2579caf30b8107362e181cc971b048c09081d49717087c5b2813e971310bc2584b8782a6075a295c5a30a5507360e68244970703cc077801c97032dd45bcc06303a52dde1e78ae6951b16845464b7583b2074c22a8be694470a542838a2296730f3c59c4b7387a61244251857a846314841184b6d8c0a041258ec2ab16391bc6378801c96cb087c218822282ab0aac0aa4a7183e629c25b1c221085e2b3a573c39d15cd2d861ee8118848f14ec12343c983e60f225aac3dd01ee046259fc449167d2d3657c82b4841f09dc10781ba8af729542bd8218954305e40b78aa096970a445754b4989d208825a1c219150615cc2ec49fb941205dc4fd4a8580ae2a1254cc29115312cfe22585cc80bb0a4402e8aea841b083413e4b3783e614ec1224b3180ae03e2597c13b062d2ca602c8be6964b0364113415581e60552555c2b115552c8e29d8a54963f0abc5764b1d8a820f2607b8246863b0f2418e85a894df07cc577820b0b4229ba58dc29d05692a6657582f301b22a6202fc3df0566017a58bc2870b4d2c462a585cc94df07cc10582a90b4629ba29fc2930a7e087a57fc12f01f92aae25e84bb1555142e285813704491166217822682970ac425e81d508b22a0a02fc05f02962a0a579ca750d4d177e1d785de95e3168c0cf827c95df0a4c09d850b04412b8e22f81968c5b07d457640b5879a0a44316810e816702d4059462d960e0bca0b1c06302c501ee24381ba80bf01ec316805f1239052e0a5862d00c60462570c0eb02092b7e13b826d07e92b7613b826d044102ce059801c95af07dc1f84acf8442088c01c813e9053126c4144ac583ee13ec5ab4ab78a161642555c29315da2c0c0fb8412953b09f454983c0953313a41134a7d8a9229f254bc151016a075a549c313062a06921facb0307ea09f242dc29f10b52a3e097819490b70a7442d4a8d83ee09f2545c4050802154a00bc01701f12a262708412950f28bc52a4a8580aa2472041c08303490826104827c95070f7c15985cc94ff12f420941c18412070253ec545082529ee0cf837494f30a745744a758bd60ad2539c4bb06e929c6155827c8c8b12643224a6f882614d40ae824494db07cc066453f84ee070229ac5350a7e104a534c1ef0445029e0f980a694cf04bc0cc4a17833606ea0b6c17502d90dc62cd83708d330a1c34c460185c6285a21ec2a70c01080620c8200825b1084096436985120da2066c2930879012e02580cc8f370a343cd42fd854a0bf220dc295083529461488a508293014c0a44033889a00ca33bc1710ced0cbe217832e8c4f00f431340ed861a03b2296c03d0a5929961e1833d07d11e6e1e5879a94c70f2c15a8af90f35296e1e38289072e0f9c58a869088730a441e6860b0d2e043c21c82f287b3053c5c642fd87b20bf252cc3d707cd295e1ea83c707cd25be4b783c08b7f0f9c5a985be809f0aa40274a5587be0acc1da441b8a0e0d9203fc1d503b201fc20d431785260c5c1104a53852609540978317087929461e68110942b12b424843ef8a6e0fba48ec2b314290cbe01a81b702850c96192832f0781)) (q (ReplayFast.packedGroup 6 0xbde01e827b04de0bda0c7c475031e27121bbc417083227ac4e78a47138506362d0859d042e161428b40fb814a0632033c045008605a4052806701f6135c4e642e78866168c2ce8217025e27ac4ba8333096903ee07d80428177085c28b406782d2010c33b8045014a019c3398ba9181602ec07dc443038a167c26140bb92fe02ec4b9406782d201140528367086600f4021822d0316050c2d183bf0b420ee41d9859d023e134c0338451107e27a44e089910656276425a8311151e27c42b6851680cf134c02280a506ce03ec229806681f70d9c22e8a4713d1019e1b38443038a167c261845c808708b40c5814302d2258c4ce804301f60ddc1b3843508a611444de89e50906263403386230c560b9a033c04517521784605835d12e2019c4ea437781f6010c116818b0286258c0b4899d008a278c05286231752302c4b885e1086619bc27389bc81f708b40c589c901f613444f14215842a14b207dc22d0316010c4ce81690b46167c07d843706ce062c4de816908a227942418113131903ee4ce85a304f609d42cf81d312fa131c31884531379012e2d1827b04ea167c22981af03a6131a021c2d9045a062c0a18963133a05a42198367166a10d418c80fb008626f417182df13aa27241ad8037146e25c416e89e1035a012c060897c808708b40c583b3077a06dc2968217042a010c1b040fb845a062c0a18963131a0ddc4de81b70a5a085407d43778316050c4b182e313aa0d6c07dc0fb130d0bde0338991037d0b9e089897c836f0d9c22989e305ce25c40db84cb13c10b9e1b3845313c609ec1378087037e291c26889c885c3168c2d0844c85bb008401189688487156c2138359136508b61b3822d135a11bc2aa89b6845b050c57142019332265c523899e831f168c2cf8436831b26ec4ec845306cd06264ea82e512c1058642e88590a36217a0a1c18904020b640c6822d031e0b84017826f04f20584219835906b6088c0a189a705b209ec13782dd05ee26a4249852e845b0b9c0c68201031205fc1bb82e107720ef41c3835906b626d41378279044609d412189951316269c4c1822d06d6225c06f875285c30b844d3437785ce080416c83b9077a0e04173805b005e09ec1df8279077a047c06180bd010a00741ad80d685cf080416c854f05ce010e1bb804285cf06244d582010312063417380c91351157e2ce859f0ba211d22a7c18d040206242af80c90a9e26ec17389b88abf0d6c16c802f04f609bc13c843305860d641118143013606fc24989a705ba0bda170c2e11355153e17082dd0192271a297c037037d11d626789f4831b06240c689ac840306240c689ad017a05fc0c48201098a265433b8978884f157c4d542018ce206240c68169040226b21b3c5a30b42047c219841286af133c4f442018602168c2d0811f0866104c2288201136a27e420b84d705ed08064d589b506b208044d94301899e26c217bc9af104626a217ac2f5099e25fa17acb69098a19dc4d0854f132d0b4e19e8499148908fe13b823e846f2d7c58d421185420f14601418789720dc2095c59f155503fe154821081db0a4c5768af1098102fe02b83568097012c3e985fb0c3d02de05b80bf15820b7c56640bf85c60ba455f40b7940e281416d8a028057109c225802b05b211ec01585770ade15d455a82d9016e28041718aad05a603fa05bc169060206340c38aad14ee2a8c16d84451562208c17b8ab9143604ac30a84c5009602fc51c402b8aee15ac2b78abb0aea08dc50080ed06022ab417a8a5f00ae0d9c0b4818d030e29dc55184210056033c05b8a1b059218542628b690a5e2dfc1158363166102de1808aad016e18c451c402b879e2aec527868715ce00ac1a680f90c2a08ac262852e86cf015c1868bbe85eb15bc2bb823714020c0455684270aea2ad42b58abb061a112c23d836702d206340c38a77154610842228b7f0c82191c59985f50592012c50d80b7147108de2ba856f0aee2ad407f85770ade08dc55682f505a508de2b78577008e08dc6078aa2846f15dc2b5856f1576045423a818114ee1084012816d14360bdc11b8ab109aa2ae2607c5770ade303c32384e6981700846054c0f888a17d4089862b147130360228c0b82de01ba07fc0ff14bd2dfe2228b7e9813026c07e41c1852609dc0e04c07854230165ff83e898070a1c600ca5917ff29d43334bfd8a0e2fba588c5cf175629542518b1097f70e5c1f54bcb856a2f2c31c45c78562171a5fccb5f17652e3625183748a1f12a428782fe966f0a0415a438d87aa0e341f34a7384a22cda40fc285103d140e14b8502825b068c539402b805604b2348c2890d2101fe5c6807e8b0311bc2c04a45878a29125a6c28516992a960bb816b15492fde1c78710965f0a7434c4425884a2cba298c3d70a620f9a5fac2a1053e0a7442f481f851a207a405c79b10152d365a6811097e70d641114bf1960e1282572c43914a209dc57243bb88b6104a1d8c3bb07620d825f7c29505fd14c6298865a8c4b0f5c3124bed84e209a41104beb83ee107a5f0c11f17c12fa61508370903f0a4440f4be7801e07d40708b8a804f0d340134bd983ee2f62531c28d14c52f964ad817913592f8e142811097c3048c0dd4aa1884a10a4110420f8526083a4ffc2950cf60bfa2dfc3d70b7d27f655089ff02e227f24ffcaa113fd) (q (ReplayFast.packedGroup 6 0xbde2eb862085eb0f1c52c82f196be0b8a176c0b1055e2c82175c3c5050e0ba65ff83e685cf0a845e94241855e0902171c28517650b861eb843c85bf0e5c0c54187854e061a0b7c16f05950b7606c810e858b09ec16242db803e06e2164c0b10ce90b1e15283708317062c34842c5803e06ea086c0d9010e0432147c28d035a044213cc281163508de1e3823684eb0a1c1ea82d2848f091c1cb83e6848f0a1c5ff424397aa197211dc2b30c9908de1f2822d962a1a42100c2a10401085e14a8222842b07cc156824684030a042348bb2839b2be408741c9850e2c6a0dbc28516d5063e12a812f0449062e58a83ea83132fe452c4185854e14c20c0c2a10b7d05de1568a7282df2d4c1f1416b82ee05ac5534149855a07320a1c3db0781050611b83ea823b1864164407980f22d2a07dcbf10f3503161e68185145902ee1488644814b0a443058697063a294203ccb071459015e5138a1c8097121c24581d8808b10044f64043808e009430b4037851e126c1e285a8803f00dc02289a90086007c0a0843307660ef40e440458096007c0a08045042e08744c18079003e189c411805680f304044ad404b803e01140218141042e26aa022c01f0086011421980bb07660ef41b0404580860d9c00f814103fe012c0c08307060a0bc44ad89ad135626cc4d385610832011c02289b508a20c02021c01f028209bc13c8043018a00dc07d89d2806f135c01b405585222ba4516404589ba2eec33f84f2806f00dc00f843307660ef4022830b00aa2d640c54055806e011418689ac808b00dc00f8141007a011405280bf00f2015408e40a584de09e4111850d08fe26b2022cb35006e007c219803d077209d41de8b5901761a1c11d807900aa046201bc433003e00dc0a480bb008a135c0a18367086a012c4de89850892113c01189c10312265a022c03712ba0294022414992b600dc1b3814908b6269a0a4c03709aa007c4d78a31134e0d9c21a804b08a605244d88189132900de1b3801f028210cc2d185a107660ef401b844f16f605bc0c781b717ca072610b818a836f135c0db418f82de0d9c01b85a30b4210cc5bd844f031e2f944d884cd036f135400f89e113c628c432b8970831f168c2d08433006e2dec1b3844f018a279c26689f482df00dc1b3844f008b135c4b1403786ce10cc022803709a2258c2248966808b1354025801f09ae134402289e9134205bc518818f00422862022c367086a012c00f859f089227844ce8a3102922e94022418f858e25ca0a4c433003e00840a482dc82df05bc4d0418d81362cd20c5c0bb06c106260e4804582de011417d4149817625aa062c58b0aa902ee01c865880af09ec13780ba80970b6459a8189018a007c01c8429027e015c02582d904f609bc1ad8149031625744dc82e91375062606282d9003e062423f418b8316257c16d896083170b7c17189c68313031400f814104de0ecc13c83bd0a1a0d842c68222818b031402b804b12c626f417182df031203ec4e440c58096015c06282d90303007c13d826f0c4e2cd40a4c09b145103165b8895f05ca26e205dc0c5037d015e05d805500ae04761dc8275023103ee00f82f70c4d02ee16c80ba80b704740a4404b85b2012c07d801f00b5012e0258143814a007c0db862680cf13cc33e86810bb617ec003808e80970bac1768143009605e4033404b803e156431381810ab6090c02589cf05ee276a0c0c3b9023e0ecc2d183bf086620fc00f862713ba0bdc4e84067858a007c2d183bf07720ecc08f843302820d9c033883f03fe114c0c084cf139a27644f9835913e21374279867d098a2eb417c898e8303080426489a082870b1400f814106ee085c1ac89aa81f70d9c229896705b202944b184cd12be007c313843304f609bc523852e8177007c1c1405b80b60e0a052c11f08520b82033c5a30b420eea021c35b17e5007e00f8181008605f44d64043803e168c2d0843316f605f4180401f803e010c1b38067132e114c0524067803e010c03384d71331019e00f81690086050c4ac806713360b9416283670176008c4c0835f13460c443388b6906ba269422880c105e902ee00f81690086050c4ac806713360d9c30089a508a2029626789a080cf135c4cc8303146e134c4cf401f8286007c0218433006d012e2d0859d017500de2d1859d09ae134c4af84af12c9007e116804300ce188c5d484c50ce200dc172804b0bc22dfc1b1804502d2302c269801f062225d4173818c803f010c1df83b907660ef4052801f01f6275c197896e803f15641b382c5008608b40c5859f049e04bc17385510ab6117426b801f1422274207dc41709ae03ea0c6c32f13d503ee4e5832f12d90296021822d02d22e4420c84d713b60b9c20b89ce809716842ce82170a2e06341af857f01f6277a01bc067098a19c4021822d02d2012c01b80a481f704044c440a5814a0d9a01bc3370b42167401b80fb06ed00de2d0859d006e03ee10b85170afe063a01bc43b006e291c51b89c313760b645264037806e0bc426989be806f10cc13d826f07660ef401b8361037e0852025c043007a0d9c05283031322134c4df804b06ad029626b89b908a6133c4e64067808a010c116816900ce0b6417582ed05ca03ec0528255088607142cf84c30abd029633b80a50702105e17b852c870327344dc81af12f5) (ReplayFast.packedGroup 6 0xeb222ec3c508ba181a2adc35f0385099615d82b905d20994133821286e716142c58372842f094410b4147828e08ca2a7c31303d1153628981c28a8f0f2c22145418e0a1b7451186fe8a6b0974118452f83e62c720b8c0bb0d59014608280510ac505ae0b581708a2f02cc08c44fb872e241210bc1f3042d102e1488a44862f11bc097861108160c5c0cf84fb03d1143e0058ba684e302c40eb423582fe08d2008c01104e108f6008823c84d3004413443e380220f8a197c011065d0d5e00883568133004404c42fb80220bea284c011162103fe00880fe89fb00444ff44e780222a22271c01115c1137e0088b828093004402444c9802229fa059c011016505b6008816c898b004453e43ef80220fba25ac0110a6912c6008868e895f004433d44a7802217ca23ec0110b010e1600883848827004427e41e98022104a00ec0110039027e0d8813e8023027c0f48010813f1ad404f81a70021112e29c8a828853126402a4329852603a2191c2af00350b0e0998a1685330f4c17f402f832e00bc0c9402b8b2600ac2cb400f85860ca419183530781002e007800b01f108d6017858683f70f5c2b8412185521a4c0cd81d3164208d425b8271009e19d40fd83b90852048414c44298e161c4c150810317ee14c2090c3cd02421ec43dc87b705420e3c2984121879a0e0c1b487cb02421f221dcc7bd0e321fb43f4837182421a4214cc7cf0f761c5c3f587ef05420dc20fdc67505521a4c0cd81d302b607ec590823504e2013c48e811514aa17643f2870f0f6a039c14c87e701be10a4284841f07120e4453f859508e21f5a14cc0e70fc60e3c14c43718206110a0fdc2a904d607e40fd85f3077109c6154819b03a6056c2ce829704e22e842f94271852e1674154819b168e0ee211ac2930469087625681c3043a03f20d8c01f036100e600f8038847f09c411f4125824a0dc2162c3d108950856128821484f70f4c287427384e609ea137c26f058911d62538a7a884b0a445754411850218da0b6c25114dd00a6014816c8817108c2124209803e0822203c2970af509ee13d8ade84d30f6c5a7841707c508f61ed83e30769048e2e78a4a823f176411e4103878a1f9200cc297095a102a008c4c90822048c08f801917c203f430882970dca1b6c04386af02060a7c04d801082071abc08f86d50da211a41e68a510d9217f4081869f0c0e1b4a00cc4c90822048c08f84930dca101c134829b0372021c00c847503ce1b3423e86aa880f124c09181250032006e2ce8bc28033101c14986db03ce1abc36a86d1145a1a742f484b4802b0ac413e40118022005400d8019169a11f41e386f088d30a1423444118d7a027c0f686b2880f10442038123023e06e45248be0823b00a408e447d87962d32226c3d70ca510ee32e8a64881b0a141e5810e8533037c21441038db61abc226810307061a4438181218c1619741df4103889a0aac36d86af0242049429d84b1081a093414c80e708fa199c081843b0c69040e1e38285023e0ad41318a2b0c06037c1df8203020605d435b447d8bfa1a4221bc24f086d1176589838c8877182c348440d824204941568244832b0f1458b4191872e0bd205ec3930a42158a04fc09f0dca132436181df0da1027e04f859d017a0a54581840d0c9e188205ec40d0322095c37284c509be0484092811f05561324271845d09ce10ec07b8675049a02f428c819508be0e5c257829f08f9117626284e308ba10ec273c3c70d5d10ee1c6843a89c71974333860b0bd60ad414f84b50d8d11761558121024a03dc519443b8d82077c367409f881a0644008801b08ba095c0728299055612c458185d31312027c21d445d89921b940c8824f08ba2f4435786bf056a18d430584e300aa1be2271c3c7051d137e372840d0d8a13240ef86d289bb126c34c44cf878a0f9a264c12102460abc23f44c585020a0c35d4483878e110a206c4830322131420644c78d420f5c2e044c58242005400d811f0b9e2f1c52a891d0aee02f40ca44b58d221aaa241c19104aa0a64258840d881a120a258c59f05662c0a257c6d10db20bd4355447d856a11f42b24191832204840918483017a074c0eb82b11771120e24186b903d61b2a241c1e103ce1af204fc011023e00644c981a9035625dc04f89ee88ff02c40e9417194d605c45484475895a0a5c5f0446994562c1222ec29d053e1b2222dc29d088511360908125055603dc2a0824c88971414573444385122eda21ec3db176910ee35d80df0d5110de0a78b40886b076450781d2846b07cc10585a1003e0b1411a822088532db45a5442782fe2ca220bc1a317190f961c783e687c7151c2a18412877f0e3c52b43bb878e2962180c19b06010ee60cd8b210603074c580830103710ece2498b92839b0a140e682e287070a8414083cd176d0e06305869716962bd42d341b1836206d413e437794260d821b8c44b09c6104a1b3c373075e0ed458183ee86bb06b40474357852e2f142818b19094a104a197c4511632121c5ad42d180c20b4218ec4df0ad2154a0e5c55301d2153201cc03903950c461438a79162d0c3634e85e90d210c2e185849b09322002185c8b5093a201a0c1c1830b0d0c1e21684b0860b066c154827c860709dc136821e807b00f431382cd0c7502660498098860310bc50742fb95e629fa17cc2851635))))) (q (q (q (ReplayFast.packedGroup 6 0xa143bb445f872e0ba2019c03308be119226cc3c7093f0a1417444978f06110c45f4033867a00ca19cc8f5067223ba232c033067a23d221fc79b1041022e24c8934800b2944516808b0112125c24f800488530f1c3b7437f8f221c64394875b0e962c5c097825503e60a4c5a442f18e321ca415d875a80a30c0c27480d900a10b2e33385eb16d507860f587f283bf0f1c1f5865b0cba1a84305881d03be23fc33688ca83bf1e6c0e082cb10410706405874c806710fc0f082f10066070443b88750ac20a841eb828707d2124433388730bd62cdc0e488490a5221520e0c29f125a24ac1eb83c5050e078c0ef83e909221f6c412865d0cce24a434b85eb126a2c5c59b849309d2294c456403385e221bc178843f03c20a7c019882509ba24aa019c2f1087e0784048829f0566167c1ee8bdd0ede0a142218491115a24a41a48539089614341ce837f08a62f6c0e08aff00661652178c1e1087e136421482f10ac910a626c83c308ca0f0c14f84290f021e0c14383d70922078c1f4877f0e1e197433386970bd624d458b8b37092613a4529874288530a7c1e182850852252c1eb8c048acb1fe443f80fb0e6513660f3887f0e66044c2a0842889230e5c5e5443f83c210fc22f446785062eca178c2f103be1c82178c3c303be0bc441c443f878610fc0f081e708cb1ccc44082f187ae0bc41f4445f83ce21ba21fc1e1087e079c0f587f8887f08ec2ce81e103ce1ccc43e828505be2fec4258667087e17ac2a082b488af199c1428a7483c3078447a83a98ec2241c062c29109320b4c1d480c481230acc04b8091017215a20f0c1e111e910fe15983dd01ee12442a581f301da115412641e190c6078411d83c3030e24220f0c1e110c50ece2c0876883c307841e183b3030e244a1d9c1e10986175c1cb83eb0cb61a8421f8ad3018219d422b8769072e0fac16f865b0d42175c22b862111510786482876109f62fec16f81e10cc2197c45088170bce179422f83b3096e2a0c28c856487670ecc26c445f88be119c23287c711de01dc15b45818e9a1d941cb816f87ae05ba2bfc499108911e601b893a887f218c25c890887632e3c23c41858d2e0612000caa50001061621f83b082f312e40c2417582f205d454d457d872a0e5c436407b833e01ea0edc4c3145e076a0a6c5ad094a05320a1c59f0285108e2118b9e8af709dc06b8b848aef07dc1f0453397b614ca2bac3db092115b62b687388a6714cc260456d8e76181c3954563825e2b7457b43bd837e10bc0dc41fd877a07f413e4561878a0f0c43a44ab872e244a095c3db094a12ac09583e3169d11d62e1847480cb0d241bf8065175d150614e829f10ad13f61e984fc88eb11d41f14487899209a20dec23b052e0d2452581bd090d13ce1ce84f316dd14f614287488647066c191423b8b9e08ea29bc8f311521da41ca818a837b17540de83d106ed14ce0cf81be802b167c0cd801480ff04ac03f417d81fa06fc0be86948a5f0104126452984a214ba126c1f3049911c62be858b0445083600f820c88db11b423881e88a2f0abc28b448796de121c5ae44f3857e14ca243c4ab094a14ca22bc9050596233221ec691118510ee0978af701fa16ac56e4425852e292a205c14103a50ffe28183ee87fb0fbc2e343f9850a0a043a243578b9e140c1ab8bc5099214dc2e343f3878e0f0c3b843e1895612940f442bb84a6141c5364005857600121d8c60b15c90eb614981ca874b0a8414e88e486fb16845a341c1838203b2002c00507fd0bbe002866a85af00142ed42bb800a16ba15cc19d09bd0ade5338a8f049e017a132c62d041603e212fc29f0885090e15e83a30761072e54681ca835f0e941d48b9309260c7a0a0c0d300c603e2080c40b09962fa2003c24314c9001600386f5072e001437b406188ae0182003c005000e1bda051c2bf05820c4c18a83e30abd001e37a86b10dce0a1413281010146001c1be86df067a0502080c1010dcd05c60438b4c800f001c089c54b01ee06ba080c6b10dea0f1c12f400785ae1bf2002c2d70dfa001c37d8005020210f407b86e703921b7a080c0070df6166435886f5078e042c15d82b90146158410940a3856e1bd2003c5cf17560f442848219080e121c21684b2800b18d430586b10dea05c41f680d90c7217e42ac83c7077e0da40028007058a1bea003c2d70e020f442a040058d621bd431c85f9077e1bcc1fc855907fa1bd435886390bf20efc16b83f30c6a182c1e383690d2e0bcc279867d0d0a14a45ca82b9057618cc0858599075a05c41f68007000a14e421e839d0226028c51f83e1020228f406489f682e318e42fc86350d2e182c37a86b1077e1ba421e8349073a158c3758171084a0f3c37142b787aa1bca132c6f5056e119419f826505dd0b5e35886f5078e042c15d82b90b360f5c10982d7072a0df216bc6f507ae1ac415d82b90b6210ea030c2d716a2018448e45338a7a14cc0f4456b8342137a022c04517b5151615685450b990d3e1a78ad6835f2a0c1a483df035e24722aec55d0b4d15a61ee84b10231158e1e8850514460dda2b0c38f0de50cbe2e1832e8abf0f6c1a482b309622a0c08c81af96de0e1c1cd81ae87930acc2a583c886fb1bbc15e86ec84cb0fac2e4865e84c329541bc837d158102a605680a90039097e15d82b907ce099432d826104be) (ReplayFast.packedGroup 6 0x60428c817902c2167414a82370a0e05b41288b9701b2103438d80a70ad629c211bc3c3071e296433385eb0302146c1d9416187860e3c52c86670bd62f445d9410d81ca001c01483d7046e0b8c0f5872281cb0b1c003802905ce039415d83c3071e06042928a590cba182c1508531096e05e40f682ed02c21cb408687a282f30f0c0bc410d84aa141c08642bb87ae08dc1e1833d17d2061c25b82ed042f216417c873481cb0b9c163800700520f0c10b838f14b21974305865b0d4207cc14981ed05c20bdc28382bb04a205b45cb80d9081a039438342178b3a0f0c1878397042e07b418681f30b3a0a4c18282bb1109085e1eb82e1042e1a92187c59d05422964298865b096e1a8417081ed061a120415d873503222212186c20b0f510b9e0038029061a0b9a15cc2b9014d0c361e1838f14b2199c2f582a10a6212dc1868179871e05e2173c2e707ae08da186c2a105c60ad414382ed0e750b9e15082e3056a0a1c3c342c7800e00a416382e7061a0a143a1430d85420f0c1c78c0085cf22e4163c3d7174608de31c82178bf229920e3c06b0d1105b62838216817714940e34007878600a40b686650ed2243c1df838f067a001c32e82371042182c34b88a901760a4c48a82f7058e0abc058819b151a2c840e9845507c22d72163c50710d20b9c163810d825e158c086822485cf21a412a82c783ca1f420b6c3c300520f5c163838f07ce196c35082fd119a1d8415583c307ae0e3c1f3865d0d2e182c32d86a10f360da417380b10176205c5908011096e229c2de816d12210b9e1e1833d030e218a163c3d707861d8c19e8a65030e001c32e886510321a5c15780b101762c8448684b700220b1c46742d996f20992141c9070942205a130c3d51285084614382a104220b9c34586350d421a5c2ae862484770a8414e88da806707ac38f402980660984014823b055e02c45b080f501e2039c33a819b094e074c5ba814515ee22b420888d081cb1674154819b052e082c06880e484c300a447a425d86d2227a11ecb1b03d6203211dc1eb104907f621b87968333224c348874e811b1dd41b488b280ff162c38f4029867a023401980b10cea00a403f823b03322f440de829d163618d434b81fd14c612aa0fec5ad0d3220da0dec497101d0666058891d01ea039c33a82af033602445ba81d315ee05140cc8411037a2c6c0e4853c837b0f0c31a8697011622f20ccc3c311be1d4444a830d011501fe014803300fe07ac0588675106a0e5c1f586670bd604ce39082f9101d01fe04680330162247407a83dd0cea0abc0cd80910c3a2dd40e9814b09762bdc12b807f0bb2170c14b81b903fa06f203fc23d1562108c09980c9033100a603f80290ec2166c482407f80fe0232095c73f0176229a03fc23b075100a604680330052205c1ee8033016219d42cf82af03360244095807f0c3a0a5c0fe81d3029612ec2e181b9037b109c065839b068500a6058891d0cea176452a82190a860e141bc8415120a0e5c1308acd1482013406380c90686287c50382d9005210cc54a416f87ae2422046c33d006602340de816f055e02c45b0867504ba0a0c2ce83dd06920e741e8850507820ddc5fe842d091212ca141c1eb0afe204c597884484bb0abc0588b6101ce19d41e183d717d20fa425b865b0cce16d42f582e304ba07ac38e425d84ba051413841bd855e02c45b080f501e219d419c413d88aa2d8407880f50279023619e803302de06f41e182830ed2208421f849d000e0234187860e850700cc0b781bd07860f5c1f4865d0c16205c0efc79b0ec106f615780b116c203d4078867503362c842538b75096e2bdc19e867507860a0c3b488a90a6e1a441cf85fd0d3e06f41ed416f80660abc0588b6101ea03c433a81df089a0cf40b7444d80660abc058867516c203c407a81df0673066c59084a716ea12dc57b833d067104f614b8b0b02790ce633a83c317d211320efc3c306720cf40ef433983362c842538b75096e0ce2255c4a10f01125e46f80fb0ea10976150822f04ba2eca226c3c311c20a7424b433983362bdc1e1890905060cdc19c807780ee032a141c3d7058e0fa43a6822d112105be1e1816f050611342d8878f11d6023414e8b4c889b0a0c1e183d7180d05be0b787291086204c14285ae82df0f5c1f486670bd60ecc1cb819102dd0ece171872483bf0ecc0ef83970956113440e45c187ae0a8422f45b1872e12441f5829d0cba182c2c045af853a12421cdc3d108260e6c1bb8bae8b5b126441b45a785522df22d1c1ed15ee1f0a1dec3bd08690f6e3b080bb120d04ae15883db06f612ec11e83b50a8612f42ce819b052e01fc1f082c3177901fe158862d0562066c09582cd0c22025c09d807e887f10fc3b445a186d21e6c403459b8f36182c32e8bfa8b330da43cd88088b2f0da444e458d872e0cf41f5458b86d220022c3c84906d21cc2187c5cb061d05be392816f0e390b7e3c0894905be22f22c2c18b109d061634b888f111a1cf425086490ffa0614428416388aa058a2b6c72d0f361fca0dfc3c30ada062c05d884e827b129c1f081bf01fa067c5c2813d03d116063ad879b10250c5e3cd87f88437095418b409f885e027a106c21b04190ffe2e783fe8acb066c0274437855210da1b3c5cf06cd158614f829d10a9137614182e8848f0f141234465850e)) (q (ReplayFast.packedGroup 6 0x79c1598125110a2fec33381ed0bd604aa092c2b30b3e0492095c297042e1ea4086c1f315e2055a052c0a5053e0a740868397110a029c471410d82560faa053c0b1002102961fc82b5092218d430580a480d701ec002859f078600a405383d5071e0f9c32d865d0cbe199c2da860b0c0a17ac086827503be0a4c109819b163e29c40f7822b0eb207b414e80eb045e1c5c083814504aa01ac2f6422b83360a145f180871636168a109c21307860f541c783e70cba182c1f680d903da079c0df87ac83bf0f0c1ea838f07ce197430581c1067a07b40ef878106d21eec10fc0b10ac9077e0ef821383ce1cea0efc1e70b090436014800500f617640ef82b304322954228810d03360eb419e82de821b01ec2ec80050052029c1c783c307aa0f9c32e869714aa0864228824b145e154c0cf832903ce04320efc275014d070633385eb03821d6413c87488383199c2f5865d0c160a141b48b1b113506fe286818e835f0a7c59b40a78b3e0f0c15981af033602c448e81d300c609944a080a7160e022a0d7c1e710f1039609d8a2a80f701ec002802901ca24040d783c307aa0e3c1f3865d0c16077a0d7c1af052a0f0c1ea838f07ce19742db860b0cb619440918b93103a124c19e81bf038203ac290836d07560c7a0dfcb930a260a542cf81f314e2122c259842f044206fc12781a10f2a07943fa4149849e05220d7c3c307aa0e3c1f3865d0d2e0a0a085c2d30f0103ee2d08369061628b2062c831128203ec3bd407b835e042c00283c300520acc03d8167018a0f541c783e70cba1a5c1ed41678526167c2e785070836140c252836680f70014159859f005201ec092c19b01620b6448e407b8052005c00283df05660a4c1e1805f042624041ea83e70cbe18140b3812f0456041c082806b01b20adc59f812500f612bc10f8320824b0acc1ef8b3f1506086418e840f15160494113422b81d623320b3c3c307aa0f9c32f85e50c0a196c2da8259045603ac0b387a50f9a0a8c27280bd046203642748a6882cf041c082806b01b2059a115c85303ca1efa10fc577044d084e00280290bb2295410c81e3881e28ba062c763018a24320b3c9fd167e0ec2085c1af000a00a41e1890103c60f541c7819b05620f9c32e860b0d2e02c448e81d30216018c0b3801a83c70f0c48083d5071e0f9c32e860b0d2e042c0f182098b9e10920f1c3c307aa0e3c1f3865d0c16078c075865f0bca181432d85b500be095c083806b04122294423852103ca242c57187b0841303ac34882090a421d92104c6910cd20a8c39741e391221a443a641af800a167c072820b01ca0a4c002859f035e29c409d819d037d055e0f982ad049e055a0dfc1f30a2605e411341af83e60a4c156859f14e204ec578819d03e605e410f82511686176454341858d2e182c54c413b825e04ea0bcc0e301c2137c054891c8277167c1498a71033a0ab40f98af1027604e426284df150614bc48e4157819a12bc2a481571681031619e80c48257197430580a6821b0cf40df40e580520394480410b82561a44145876681cb22841e183d5071e0f9c32e860b0d221d82053c77b06d222e2052c43d0f09001e1c782e8800b029c00383c30052001405280e50f121d6c39483d5071e0a7426e40e5850a03941df865d0cce182c2f58b1b0b0103961d28a63107502960148007014e029400281eb0e5102960538007005200144a183c307aa0e3c1f3865d0c1616641f680d90216001c1e183d5071e0f9c32e860b014e1e6c34b808b108901461ea838f01c900161e1800500a202941ea838f07ce196c33385b50bd6079c086873d0eb6066c15780b1053a03ac0e98b1b028a190a086c3e70cba182c14982850222021c086849f05362fd40cd80b117262a341de410d850a0f9c32e829305d20a745fa895711d9039616583e6814b0f0c02882930f120e94472828516362d3431a8639010e16dc34b85f901ca25542d480a509262c0444340e5867a06bc53240a5850a2c6c31a869707860c4405285a909d21244249895314a6078c3f4405180a20f541c783e70cba182c086829d0b2e1d6a028c3a501c900161e1817903e6250c1ea838f07ce19743058051000a16740c28b1f0e7906161f680d9021705b417b400587860f541c783e700a2197434b81f3000a1cf43c88b1f050e16a4249826e800b0f0c1ea838f07ce014432e860b03e60a4c1428111010e001408581f3111e08dc3d74005850a0f0c1ea838f07ce19743058111010e01440f982930216223c00282510871042e149819b05b62c7a002c29307860f541c783e70cba014433385eb050a182c08882b504ce0a6c1f680db01b2042c32f85e50d2e223c36b8185111a06542d48a2b09d60c6c09c8209042606741a284df0af600fc002851f08c2242a028c3e70cbe179430281f3052608ac0d3829f03c6091c2ce849f0e320bc41558a71025e093c06680510f1d091e1f381e3053e197434b81ff034e127c3c8837f048e1e3a11bc24f087105e64a1817907860f541c783e70cba182c11b80b10aca07b41dc423790a21a4439e417987860a7c07283d5071e04361f386670bd62cdc346874a81cb23142218788814f001c08680e5014e0b1a0b0c08b0ff5029e1e1838f14b2199c2f581810a4a029c23383c314b2199c2f582e30e39029e0f581f307860e3c52c865d0c16) (q (ReplayFast.packedGroup 6 0x3ec1ea807b00460a5401a801f000a00a4465874f050a0f1c1df86670bd6048c46b845f047a04942b0402381f62f74011800500a2199c2f5807f00a61ddc17c88fc80a703ac02886670bd6197434b860b0cb616d42ac807b03fe007c002802903921d7c3708a51169628b4179808701ba124c20e80ed093612540928aff10c21f14033814680470014014892500fe03ac5ee80510cce17ac32f85e50c0a197434b865b0ca216d41c783d5020a041c0118089017a04ec29088fd0ebe1b841b7890b046628b427584ef00a5022647d80890ee901fe002803517ba00a400f807b124a014432e86970c160e3c1ea88d911961d3c49a84d90ac20a3c092880c80a7111402982e502e601bc2f7849505dd01ee01a801f000a00a403d807f0b9e295428c80bb071e0f5404683710e9e1d7c07582790c5e2bea05dc8d307e61dc4457845b11ed01fe01a8005005224941ea838f00fe02364498741113e022614e84d880ff0e3c1ea807f03e2023414e827909b218cc0448774811b1d7c52d88fa811316d4118407f8e9e296c46b407b97ba00d4002807b00a21974333860b0bd602240e081c9033101ee0148005006a24c44698771115e1a443058635039223da01bc3c5126900d600f8005005200dc03d876f0b3e0a5453881f3055a01fc1df865d0c1602341f680d903da07ac01a8797049e036a046c65d0c160f1c2cf829514e207cc0468815051a043c06c8b930a26122c22c84b2811b07cc156859f163e043443081e50f8901fe47b82ad03da07ac3ee810d104d01ee01b801f000a00a43b78b55078e24941ea80510cba182c044808d06d20a1422f829f109207b40f587b3043e01fa01bc01f0b3e00140148bdd124a014432e869701761ddc3af807b006e079c38f820b0e6101ee3bb8bdd00a2197434b819509d224d424986670bd6182c3a0807b166e1dd414f8b230a76161c54183fb099200dc0f6871f0e1a0b0c129863e81772f740148005003e249402886670bd6167c05d80e511fa11945b581eb10ea082c41640e58cbe179432e8697145a0394076810b0ab2176452a851909a6242a085c65d0d2e28b43058a51035a20ac0f381ed0a7607f43fb40ed806e205205dcbdd0052001449280510cba182c1b48697113e22d449a830b03ce07b42c3821f0f6501ae29d8a8302ee11540f982ad0b3e03b200fc0050052007c49983d5071e23fc035823b09b21de2035c01f000a1de4002801f005224cc05d88ff078e0efc142865d0c16043c1b481ed01b222dc3f082950a2601aa05dc8ff071e0f5449d8287099e197433386970bd611e458d81e703da20bc46d8877043e1f82033c5230a4e019a00fc01f000a00a449280a5000a2342052c38f07ae0a9429280bb074e16fa00fc0fb014a007c2ce82ab02160a540f98a7104a2036a085c0050852014432e86670c1617ac0448ba31159029600f80050052175c31080a5078e1d7c3ba82010e81029602880a5162a022207dc0050052249206dcb930a26122c11081b1165903161e885131731007e5ee8029000a036c028865b0d420bf432e86970c160e3c07d801f018a232a07dc77711fa0da41f6819103d607b445a80d9127220b40df87de803f1a5c30582e1006e03143af808910c220540f9820b0526007c0c240db8ee224c41eb88f70542040426a8054818b0a8449a84cb0a6102ee17e80eb01750296052838f00a20604333851b0bd62e8c45940a5915e24bc14085c08117068400e408984ba1d7a03dc77708ba1d02030c293055609440f985e3172e08845788aef041a12d415c405187aa0f9200ac1eb10610016002801500f607ac390400580a2005403d8005005201842e7828507862d5404483bf0cba199c30585eb0f360da458d86210ffd022614288310f36182c31a8b1b11b9018603d801500a200a403083bf0cba182c33385eb036e103406c828516360f0c1b4879b011207b4099800500a2005440187990162052431040898ada1fc414a81ed0a261e4c035c24f0bc50186418879b0c1619742c6893e80b72d942624051802a01ec0148051018a0f545e8810a80a3016c00a807b000a00a406283c3077e19743058bd10cce17ac58d879b0d2e014407d880f02c205dc0a7806103da1e7a030c6970115016e00a807b078600a406283d5071e0f9c32e869700b6022c0f5872680b701ec00a8029000a03140358bd107860e3c1ea83e70cce17ac58d865d0d2e182c1ef82b30f3610345f180dd01b60224052808b03da176407d81bd0f3e0ed4127814f00c22ab402d8aa2814b0f0c1c783d507ce1974305831680d72f44028c3c300a10056002806b04120f0c014800500f601ac052838f07aa0f9c33385eb0cb616d40f381ed0566005409581250e721c1c086813b0e59043614b810c82570e3c1ea812507860f9c32e860b081a036433385eb050a2c6c42b8035852e04aa00ac029000a01ec03581e7052e0534399819b002a00d405880b38566102c48e4035852e00540cd83df05660df40fc814b07c22c040dd80350a2e02cc11f414d800a0f7c1e1802900f601ac052838f07aa0f9c0f3865d0c160a5c2cf8be3010e055c00a81df07a22e74058840716022474009814c83bf066c159829706fa2c040a583e082af0f0c1f3865d0c160da4425413b853a14d458d412b8a2607cc09d8226814b082419e83c3014a) (ReplayFast.packedGroup 6 0x1a5c0888037010e124c0d680b915fe07b43d74039807204e404b803983222202001c00503ce1ccc0f38075000621f41ef850d007208540bb853b04a201fc07b80f308aa01ec04c84c10452123c05484de8073057401586670bd60562015ca5710f1000e43e850d098605340f9825100c2000c1c4813d0cba182c34b83ed01b205b42f182250baa09b443f803709260dd415f83530c4e12d423e8590800714340a6806104a207cc015859d052a2e4c13d816d018a29c411084a302aa12d400180390b2900ae286814d04a21754015414d857a053409e83bf072a21aa0aec38f072a0af443540d5804e038406a868680eb079c03a806510f901d603a852910f901d61428bf500ea2ffc09e407582ba0fb406c8075057a15f20aec60b0c6a056617c8856829b2fd422b413d8776220209cc3df0b3e053205ec09b0526295410c84510a65025e2ac85d90279011614a82b30a0e173c0b380448033070c04d84ad15fe02f4288829516e6025c1ef82b3008211d412c8019150502f604d821c8033026c25682950a7e04e400c8533033a114c05e414d97260d241924145852a141c2e7804586ca08645b98044827b08641ef82b30b3e043659c831303b502a605486a280cb167c1ef853908962ce415e839d00ca05945d8410987aa24fa07bc0ef004d010615986750aea0f242a580f7049a093c02040a387be167c0518b3881c70c4c15f83e30582157a06bc19d0d45034e05480cb16620462068c50d069a03842388686817b15a4258838706a202a205cc7fb078a1fec10887fc815f0f141e38748814f07ac40140978566059a03ac50d16ed001e1ea829d050e0f14003402f829e0aa4129853b15e62f24124864b048a132405580af01a611cc017801c80df2f6c2008b0e80cf2d1415f854e806b0864541856f0bb1008e03a80730039006e05e8023095a0a5c5ae80bd0046006c2eb8a14803702f401184ad1726006c05e8023052e026c2568b0100cd006e05e82970046026c0e184ad142a173c07e8431003206740cf82b3013a156c00d825709be13140be401b817a008c256809d07be0acc00c819f0386104c59f819d142a173c14b809b1602006c06080c9123a065c26f805e803702f4011801904ee070c1aa82bd06b2006c01a8aaf09ae2aca01ac0b907322532011c0bd052e167403780230336090405882af06462a3418081d30c5a025c253845502a2018c1f08517006a0ebc5f7401b8036029c0ce84b0814f035c05481188047019c05e806f052e167409780230a0e09540c78add17da0344053402380de188405e806f02120a5c2eb864f00be0f7c5c980e303662a34086802281c72e4c289812f052e2bdc13b822701c603840548b85150a0adc50580ca821b2cfc1f04109855604342eb40cd83da1fb2053c6211726144c21d80cd094e07dc03883e102b217b2033c06710ce07943e5406f9206042405e814d00de029c0ae813d116223243a383cb05f2073431980d90d420b14460413d817a04240a6806f014e05740cd824101620abc0e98145027a1044075893c82bb239c0ae414d8212029c12b814d11ce175c0ae80bd0336090405882af161619e40e98abd027a14720aec8990eaa151c46a414d8212029c0a688bb02120ac405e819b016224740e980e702af0514208414d817a066c14b88990eaa23541e5854704c6080c0588323024e02cc04881b8814f029c05e41099206042442d814c8213240c08482a1029b079c0ab88708213042405e82970246251a084c903029a249c05e829702ba222c39b884d055a0f2c06f854707be0da4131810b00ce183410186050b72049c10383d1022613a444182ff07260f840848b3f038d057645d829f0a8e1df20abc7370a8e21320a6c1e71111041604c810482970b0426f4147828e002c2898b9304f60524541814b04b204fc08a8add03b9052e14a8b730a262e4c13d8149016203b20a4c58317d61322076c29501d9051e1ef82950b3a29c407fc1a301fd04ee1ce834906ed03961e98437049e03740728bee817b02f44814077868201da099c0b1029e013c5e4827103462c3207fc12b07a62fbc27e8511097a03fa05cc3910265020e54983d3123a020c05c80c109460cd2099c3931245039614a82b10a220392095c3df094612a406e80ff14aa13242d583fa8217092c2a24105866a0b0418a801c81f703ec25184a9090e0f8c27f834e81f70f4c5f7812d09fa144425e826881cb13fc07284c91682105c0ae84ae81db09ec158859d082e07640eb827702a60fd427184130696107c14c85c5064903961e9832f082e1312024c2b10b9e0cb4072804904d603b4264841703d103b62e784f716ad039620484bd07f9037625184a90989036e5928104817b07ac41940bb84ee02360fb8434811316ac5b1406f8b9e01ba03fc2ad178101ee1568b410caa058c2e6406f85620d5c1d7837b076a12ec1ff406783da079c3d5405385220e0200fc01f059d011e205801a806b083c0e7403384b6169c12c401f85a2007a011caf701862a3a00fc453164e075a002c07b00460a5400f8123006a03ec01185a500f607fc00f80050052011c3af8033024a079c398404781d60e3c1ea83bf0cb6197c33385b50ca218142f285eb05f223ec29080bd09ca0dbc485836d0466041c06e804702e61064172834700de13d434185f0806b)))) (q (q (ReplayFast.packedGroup 6 0x48c13d84a306e601d42b98589008a02ec160801517b2027c0f4815f003201a40648073018600240008027067e00741c7816a804f0cfc48b40018002007400f838b14762b245658057143a01f420c811c803f1f243f48711072a0bd200ccb310666006200ec05b0fa9006619580ca80270f5c130400f83fe000c00580870162143415782c10062006448e80610026007c0078219158a132403d850b090a2cf2007c3df0b3e143405882c1010e009c00e80d1069a038406a826d06620af4285800f00da032a013c485152e01ec26485c309f1007e0ff80031702189c56e4019855e143405882c10062007c04385d5004e006413b81f500be074c08c8151076e007404c808480330abc28680b1058200c4043801901c20af4112822304da074c0ec8463010500660588065090a0062032c2af0a56088c110820d03420074038806e806302c40f980f70c7a006600c801c804f009c120827704da00c2013c0270105007e157850d01620b042ce82950c422e4c091827b00ea02ec00f827d034200740388a9700ca2caa043c2c10069020e040859080632b3c0188017156d01d60fa80d080df2a5c03284be80db0abc0e9804f123a05fc235822480cb054c237819680b71f0405287d8809702c4157827103a611240d184be806f05d44fd403581620abc5b080f501e215a400cc099003100ce58785de80632a84567402783a202041848592803f04fc0448add011900560458b74801707fc00180b103fe000c0198027002a0d8c005891d0096007c2a88031057a0012018c363006d007e12783d8801707fc0018033004e00541b180310c4200d42cf821914aa049425d84bd0aa6140400283630aa61384545800b022e0abc1e7801f09ce090c067833101a500d6002801506c607fc0018027006600c42a88bd9055e017c08b83cf006a0e3c4ef804b00b60c4c29583c1090a0d3407c405b82d2290456d8ac10882198c5548153057e07a201ac2bd074500c60a7804f01e6093c07781a1005a0072013c1ff000602c4013891d0066295426d81ff0006086425d801506c6018425e859f163e0abc08a81d304da0684018817900b500c65458bd70aa5009e0ff8003016200140ff8003055e00c400a8363009600d4019802704da076416a82bd006f247c1d18a6115820dac56d4027804e0d8c1578039003e04641db83af009600dc0f9852b060e04145a2815b018601a201bc36304b20af448f83a3156900c60028035006600541b181ff00060abc01c801f006e09b40e9806316ea03bc04c8019019600c426f403783fe000c00a8363006600d41e78039003e0abc03281f301e603bc2958105013200dc5c482bd019602fc113401f86820e8c00f406583fe000c00a836300720abc12c800b0026017c5f38b8b003a018c0eb8b0906be2b3a019c0330009018613b81f3016500ce0ff8003016207fc00185d90bae00cc07283d3052a00541b182af123a017c295806117de12a40a480ec80c3144427f84af09922e1a019c1ff000602c40ff80030bae0f7c2ec82950aaa00541b1806104b203fc01940618bae24742ec83d3052a0abc2898b9304f615345cc812b02820182016c135005a0c0a030c27703ee13240ea405f84ee102a028c349079e038c0a1404b81620abc022c32704e2074c5858b0908a609ca00fc0b1055e07141a0801f123e01142018409009611dc030403981620abc0cd829305da026c5468300806f012c2154015802a00dc0ff800301620abc0148b6101ea03c404c8019058215a200ac03503fe000c2ec8039024a0052022c3190682247c5208ac1009a010606380c9143e281c03e8021014217fc2d9808f06ba06a456c8b891529005600a89008073295410c84bb00520afc1f14035800a00d417b403792021dec4a18191127d00d601a829503fe000c05882af16e624740928146806b07fc001802901f60bda00cc1a10d45005e20284010aad00360f5871a8007000c431800d00062282006c039000600140068293002e006403a854d0bb1006600c85d90179005e006800500d6005c0328761119a24043e380eb071e0efc32f8605057a041c03688ee802f01ac02f8034801b00141ef82b300a201140f98041002e042c07b8037052a144c5c9827b01d2037425181e901061d8454181a508aa039c043800d1682197c1278605027e036a01bc03701320f3c2ec821914aa01bc5178105091e0304351809782962472022c051000a0f7c159859f079e025c2ec829502721d84043865b0b6a194400b88cd120a24041ea8044812f0f7c159859f0432295408681e2810f0efc4804051828a021c4838901078a1d84028865d0d2e184c40b408780ca001203dc13717bd01d6159821914aa28bc228819f03950116151852101d608c41b681ef068a2a7201ac12f04aa01140c98035144a086a01cc00300721d82033c2bd0ed500e600183c7000a24240c3802b867e0af447740038006079c425400383ce000c002802b0e6500de0568b9a805700e401b8067072e00ac32e86670c1617ac1f682f901b20a5415985131726070c25181e103e603a42f18227034a093c006809e80cf00dc01c82850ab2176410c8a5508a20f7c1e383cf02ba092c5178bdb0056123432e860b0222021c03387a706a6018656a84d315b100de2ac82f700720a141e38191111e221c1c6865d0c16) (ReplayFast.packedGroup 6 0x4e0068802800f001c00688be8023009c26881fa801f1d0c006c00d002a0014009838900060e3c1ca80df016a13a41e782bd001e0d241b0803b0069003e0038921070623c2006c015001a0f1c348860b0cba00441eb800f07d10046003894a801b004400682a1090600560098005072a019a006c00500220f5c0098015078e0a2427d838f001a0b1415e80d9003e0062006c00d000900561c7876300520e5401740118026000c0038005007e004400a8691072a182c00b863504f207ac4094015800e0052008c003071e0b240084017800e0af44794015872a0af43b64013802a0f5c00b8013002a00140018751014a021c3bd40158026001c01183c70d22182c31a865d07ce238413c800702dd004e00983d7002e00540098761004a0f143c04015802a000c164877a802b0014001803f00260f5c003801d0a0a04cc296876105022e8c2b886330c7212dc35085f9082e18941f5851907f6005438784cd0e420e84236812915210076003801d0ec1004e01183c700061a44305865d07ce0b2400380128047001c3c14017878e08b41f3400d872a0af447840038006008c0068ba30c6a182c34886330d42005a006c00d10c5008e0068022804b0a040c4400d801a000c01282e10d4e17ac5d18760805f0af43ae4025854e1a4430484b9098d00360038003001a06bc31a860b0d221e0a011c007110100460038942801b2424003c001000d002e0588010800f003400380a7000a002c0048007004a02bc00682b10136066c058891d117a1d0c0178337067e032c4558077004603bc5c0402f800e0ac400280b1123a066c0e98063005e2dd401883d5112a22e401a813108d100c6058891d03360ac40e98063000a0a1c0178b7505da0fa4522865d09261a5c04e8195006a13a401b402f816208e4015c1ed02410096005800d000a00fc00380a6801b001c450400b8006001e003800d005600bc1e3844304c6080c34885fd0d3e28b40d580df0c1a16e410384ed0842046c305863504f20dc400585590b7607b426584d3092a13540c5839501622474073805d004a010c5b386150c361a1416b8ba907ee3034223402f800e00341e38443053e0dc42a0811310f100ae00386910c1618d40068279000a002c0f6802b00921f9401788de8057001c1e3800d0886002c14f854116aa21fa006c00503fe001c348800d0016012448383cf0bfa1a7c5168493025a037c05a84e906e2240409d84f2801b001c1b88005001600344804007800a00ac00480070ef60144002400780561d8401881eb01620014003872100221d42018c02b0016001402487808057002c002800d00561dea006c3df0b3e0032015c76100560f541c780470e6500ae01583df0ec20014005859f006600343c3402b800a1424005400d8a72003422540118062025a006cb39073a0c4c51a8bb08017002c0028011001a00ac01f81eb106900ae008800d0efe21f41e3825e80232414006c00b005600e4002800d067e028c00282bd122d00361cb8281000a0acc2d2818b09220fac14e81eb03da0034058891d0022044c01a871d0e1212b404e401180221c8a01cc00b00560a041b8800500720af400a4039806602c448e8363000a0acc248829d03d60044022871c80570014015839703161d82007c005057a00e2005c0050016003c020804b00120142025c905078a044c02584430efd012e14f8bcc8083002c007890500961e14084804080970f541c78371000e011c3ab873903d602c439281ed0aca1c52007c00b072e13c4324869b0d3a17942fc856709ae0faa005c907001e002c3c683710886254414e811f11d1003e483804b12820e5c0ff811304ae003c0298780801f003c058891d06f2176455a4053878e1504221404186e20102025c3710f01010652d893e801b0a0432e86670c5217ac59b8263053e003439d809b008100ce00183710065011e14f82ea806f255c135812d006e0afc15e835316f60e8c1f88b56808b02c448e80090295010625680fd040a070a01fc09b095a0a5c580403d87be086403f85d88023066c008804680730cfc48d4037879e002404d89571456014c0da834d007a121459d403383ce1cca018c09501ad009e1e38100803b00743c1401f867e23ba00ec2010efd0066329810e801b079c006401785c21cca00ac33f0ed5003e2ec8a5480170f141e3878c80130684055831501260212000c00503fe000c01c800503fe000c0058009001e00045a184bb002a0afc1f7401583fe000c004800f00022d0c5ec82bf09910026005800f04aa07fc00182bd0012012c22782bf08f500260ff80030016003c12882af010e02c402282bd0002175428682c104aa0c640e2800901aa163c00a8081002e00fc1208271027e068c02c8037003a02dc00f838b00822902004c1ff0006002c0078251055e021c05882bd0582000412a80090a1e060c08c81d7018603245848032801307fc001800b001e094404382bd0002175412a80090c4e00dc19f801c80130e241f5865d0c16003c005857903fe000c12882af010e02c402282bd002600042ea82550012189c01b81030e1e007440f8111003e006452e8a9f06d62a0200cc10303521e543d081010f3d00260ff8003055e002c286825104aa2e04313835b179d0006005800f04aa09440ff8003010e0f3c18c80b10a1a0abc14a86211726)) (q (ReplayFast.packedGroup 4 0x79c24c80170016010a00ec06b00b1004e00d801c80232474159859f03362bb45c08af70122017a007c05d00361754028800f038a0abc058805b16122c2c008819b03a610d459380210686012c56880130046126402240138baa00741a1804b15a2004c24c80388043069c00783190136302411a846300a6290c5618a211412013401040138686012c568849900660e0c009401180a2006c00e8019005207ac0308010805300c44a7802880c300d41c1802880a3014402ec00303ce005a028c05100b70bb402c4051855e02c45848b0b00a20166002805783d6000a010c0210fa601f40bd85f680a7134c56384d305ca2832028c19b052610d4180818d0375012e19d804280030004066401b8002006a024c0011051011e00088e6808b00043c540438002249a020c0010ea900fe00088988077000446a4039800223e201ac001100900ce00088b080630004451402f80022042014c0011035009e000883c804b00043ce402380021dca00fc0010e8d00760008944803300043be4017800221ea00ac0011175004e000893680230004420400f80022462006c51503e6093c09b807b044a09fc16e400780021d1c51588c6800b0004419400392060006000800707ae003c0018291002200344504003801a22f4002800d000600fc00981eb1141) (q (ReplayFast.packedGroup 3 0x1264101803b024e3022003c013001a0f3402b800b00060a1c058891d055e006c14e845b006a2c6c176819b00aa0c4431a847f1702124c24c84e9000e00cc0988009096200da006c0570016000c058891d01ce0abc02087210336004423f8157003d002e00c801b007a004c001800f001a005c0f5803515fa009c15e800a802f02c448e80130006006c01e800f001a002426f801700ae07b40124017829e013c127802c801b0f3400d8049145a01e434e80df0bd207b400a81eb004a053c127800d05f5003e00d803d097a02c448e8003055e066c2b2847f0bba00aa005c013001e007400a80190006037c0f58079000a) (ReplayFast.packedGroup 2 0xba015c002800700060abc058801305da066c5848b0b08fe283c13780090aca082c00c800107060052004c019079a011c0b88047059a110c00a40078162002c02b800700220012003c013001a0f3402b800b0006001c017803f01be110c03c82630926))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19429 : (runProg 6 (evenMask 217) (s19429,get4 s19429 0) p19429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h56 h64 h72 h76 h79 h80 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5434,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1327,(R (R Z6838 u28 28) u64 64),Z1327,Z1327⟩,(R u113 Z2506 113),Z3385⟩,⟨⟨(R u65 Z226 65),(R (R Z5565 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1501 29),(R Z7538 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2680 u120 120),Z3845⟩,⟨⟨(R u12 Z580 12),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,Z1854,(R u106 Z2982 106),Z4687⟩,⟨⟨Z1019,Z6184,Z1019,Z1019⟩,Z2238,Z3092,(R (R (R Z5170 u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5463 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1355,(R Z7026 u64 64),Z1355,Z1355⟩,(R u49 Z2531 49),Z3503⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R (R Z5600 u39 39) u96 96) u103 103),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1557 29),(R Z7582 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2754,Z3880⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5778,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1948,Z3009,(R (R (R Z5094 u39 39) u78 78) u103 103)⟩,⟨⟨(R u93 Z1082 93),Z6436,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u106 Z2282 106),(R u109 (R u93 Z3150 93) 109),Z5326⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5502 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1406,(R Z7157 u64 64),Z1406,Z1406⟩,(R u49 Z2589 49),Z3644⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5638 u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z7781 u64 64),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R (R Z2836 u103 103) u120 120),Z4346⟩,⟨⟨Z933,(R (R Z5826 u39 39) u103 103),Z933,Z933⟩,(R u72 Z2069 72),Z3035,(R Z5118 u78 78)⟩,⟨⟨Z1146,Z6588,Z1146,Z1146⟩,(R u109 (R Z2328 u77 77) 109),(R Z3235 u64 64),Z5353⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5533 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1472 29),(R Z7382 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2637,Z3761⟩,⟨⟨(R u106 Z495 106),(R (R Z5686 u39 39) u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1826,Z7846,Z1826,Z1826⟩,(R u113 Z2933 113),(R Z4517 u96 96)⟩,⟨⟨Z983,Z6004,Z983,Z983⟩,(R u106 Z2185 106),Z3066,(R (R (R (R Z5140 u39 39) u78 78) u96 96) u103 103)⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z6656,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,Z2440,Z3321,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5442,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1335,(R Z6873 u64 64),Z1335,Z1335⟩,(R u113 Z2511 113),Z3451⟩,⟨⟨Z256,(R Z5578 u112 112),Z256,Z256⟩,⟨(R u29 Z1506 29),Z7542,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2713 113),Z3855⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z5731 u39 39) u96 96) u103 103),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,(R u98 Z1858 98),(R u106 Z2986 106),(R Z5076 u78 78)⟩,⟨⟨Z1029,(R Z6232 u64 64),Z1029,Z1029⟩,Z2242,Z3096,(R Z5182 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5476 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1359,(R Z7084 u28 28),Z1359,Z1359⟩,(R u113 Z2552 113),Z3564⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z5607 u96 96),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u93 Z1590 93),(R Z7617 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2777,(R Z4130 u78 78)⟩,⟨⟨Z894,(R (R Z5793 u39 39) u103 103),Z894,Z894⟩,(R u98 Z1961 98),Z3020,(R Z5101 u78 78)⟩,⟨⟨(R u24 Z1107 24),(R Z6504 u28 28),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u45 Z2303 45),(R Z3182 u64 64),Z5334⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5512,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1410,Z7206,Z1410,Z1410⟩,(R u113 Z2602 113),Z3654⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5646 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1788 u39 39),Z7797,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u56 Z2841 56),Z4374⟩,⟨⟨Z959,(R (R Z5835 u39 39) u103 103),Z959,Z959⟩,(R u109 (R u106 Z2110 106) 109),Z3043,(R Z5125 u78 78)⟩,⟨⟨(R u24 Z1155 24),Z6608,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u45 Z2337 45),Z3260,(R Z5367 u96 96)⟩⟩,⟨⟨⟨Z139,(R Z5541 u96 96),Z139,Z139⟩,⟨(R u93 Z1484 93),Z7493,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2648,Z3765⟩,⟨⟨(R u12 Z516 12),Z5705,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1836,Z2946,(R Z4531 u96 96)⟩,⟨⟨Z989,Z6036,Z989,Z989⟩,Z2199,Z3079,(R (R Z5147 u78 78) u96 96)⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),Z6676,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R (R Z2459 u16 16) u64 64),Z3337,Z5407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5449 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1344,(R Z6948 u28 28),Z1344,Z1344⟩,(R u113 Z2517 113),Z3456⟩,⟨⟨(R u72 Z276 72),(R Z5587 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1510 29),Z7546,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2731,Z3864⟩,⟨⟨(R Z695 u16 16),(R Z5750 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1869,Z2990,(R Z5082 u78 78)⟩,⟨⟨(R Z1036 u88 88),Z6372,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u12 Z2251 12),Z3100,(R Z5192 u78 78)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5482 u39 39) u103 103),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1383 u28 28),Z7089,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2557 113),Z3613⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z5620 u112 112),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u93 Z1594 93),(R (R Z7711 u28 28) u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2782 u120 120),(R (R (R Z4159 u39 39) u78 78) u103 103)⟩,⟨⟨Z921,Z5805,Z921,Z921⟩,(R u98 Z1968 98),Z3026,(R Z5106 u78 78)⟩,⟨⟨Z1128,(R Z6520 u28 28),Z1128,Z1128⟩,(R u109 Z2315 109),Z3205,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5520,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1443,Z7285,Z1443,Z1443⟩,(R u113 Z2612 113),Z3716⟩,⟨⟨(R u65 Z440 65),(R (R Z5672 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7811 u64 64),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u56 (R u24 Z2850 24) 56),(R Z4402 u112 112)⟩,⟨⟨Z968,Z5860,Z968,Z968⟩,(R u109 Z2122 109),Z3048,(R (R (R Z5130 u39 39) u78 78) u103 103)⟩,⟨⟨Z1193,Z6624,Z1193,Z1193⟩,(R u109 (R u106 Z2361 106) 109),(R (R Z3312 u96 96) u120 120),(R Z5372 u96 96)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5554 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1489 93),(R Z7514 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2668,Z3793⟩,⟨⟨(R u79 Z551 79),(R Z5711 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u98 Z1845 98),Z2959,(R Z4602 u112 112)⟩,⟨⟨(R u24 Z996 24),Z6080,(R u24 Z996 24),(R u24 Z996 24)⟩,Z2219,Z3084,(R Z5159 u78 78)⟩,⟨⟨(R u29 Z1255 29),Z6692,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2492 49),Z3355,Z5418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5458 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1349,Z6953,Z1349,Z1349⟩,(R u49 Z2524 49),Z3491⟩,⟨⟨(R u72 Z286 72),(R Z5593 u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1552 u78 78) u96 96),Z7555,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u56 Z2748 56),Z3875⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,Z1924,Z2999,(R Z5087 u78 78)⟩,⟨⟨(R Z1041 u88 88),Z6420,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u12 Z2262 12),(R u45 (R u29 Z3115 29) 45),(R (R Z5319 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5487 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,(R (R Z7127 u28 28) u64 64),Z1394,Z1394⟩,(R u49 Z2578 49),Z3618⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5626 u39 39) u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7726 u28 28) u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u56 Z2796 56),Z4314⟩,⟨⟨Z926,Z5814,Z926,Z926⟩,Z2041,Z3031,(R Z5112 u78 78)⟩,⟨⟨(R Z1142 u88 88),Z6572,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2320 109),Z3209,(R Z5347 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5526,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1464 u76 76) u96 96),Z7313,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,(R u113 Z2616 113),Z3756⟩,⟨⟨Z459,Z5678,Z459,Z459⟩,⟨Z1818,(R Z7826 u64 64),Z1818,Z1818⟩,(R (R u56 Z2861 56) u64 64),Z4418⟩,⟨⟨Z972,Z5980,Z972,Z972⟩,(R u106 (R u98 Z2176 98) 106),Z3052,(R Z5136 u78 78)⟩,⟨⟨(R Z1198 u88 88),Z6640,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2394 45),(R (R (R Z3316 u96 96) u112 112) u120 120),Z5381⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5560 u39 39) u103 103),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1495 93),Z7531,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2676 u120 120),Z3829⟩,⟨⟨(R Z562 u76 76),(R (R Z5720 u96 96) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1849,(R u106 Z2975 106),(R (R Z4642 u39 39) u103 103)⟩,⟨⟨(R u24 Z1008 24),(R Z6128 u28 28),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2225,Z3088,(R Z5164 u78 78)⟩,⟨⟨(R u93 Z1292 93),Z6798,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2497 49),Z3373,(R (R Z5423 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5435 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1328 u28 28),(R Z6855 u64 64),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u113 Z2507 113),Z3433⟩,⟨⟨(R u65 Z232 65),(R Z5572 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1502 29),Z7539,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2681,Z3847⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u98 Z1855 98),Z2983,Z4690⟩,⟨⟨Z1023,(R Z6192 u28 28),Z1023,Z1023⟩,Z2239,Z3093,(R (R (R Z5171 u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5467,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1356,Z7029,Z1356,Z1356⟩,(R u113 Z2549 113),Z3505⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z5603 u96 96) u112 112),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1564 29),(R (R Z7587 u28 28) u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2768,Z3881⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5780 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u98 Z1951 98),Z3015,(R Z5096 u78 78)⟩,⟨⟨(R u93 Z1083 93),Z6440,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2293 u76 76) u112 112),(R u109 (R u93 Z3151 93) 109),Z5328⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5507,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1407,(R Z7162 u64 64),Z1407,Z1407⟩,(R u49 Z2590 49),Z3645⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5640,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z7786 u64 64),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R (R Z2837 u103 103) u120 120),(R Z4350 u112 112)⟩,⟨⟨Z934,(R (R Z5827 u39 39) u103 103),Z934,Z934⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3037,(R (R (R Z5119 u39 39) u78 78) u103 103)⟩,⟨⟨(R Z1147 u88 88),Z6592,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2331 45),Z3242,Z5361⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1473 29),Z7390,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u56 Z2641 56),Z3762⟩,⟨⟨(R u106 Z505 106),Z5695,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1827,(R Z7848 u64 64),Z1827,Z1827⟩,(R u113 Z2934 113),(R Z4519 u96 96)⟩,⟨⟨Z985,Z6008,Z985,Z985⟩,Z2189,(R (R Z3075 u28 28) u64 64),(R (R Z5142 u78 78) u96 96)⟩,⟨⟨(R u24 Z1206 24),Z6660,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z2456 u64 64),Z3325,(R (R Z5391 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5443 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1336,Z6876,Z1336,Z1336⟩,(R u113 Z2512 113),Z3452⟩,⟨⟨Z265,(R Z5580 u112 112),Z265,Z265⟩,⟨(R u29 Z1507 29),Z7543,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2714 113),Z3856⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5740 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u98 Z1859 98),Z2987,(R (R Z5077 u78 78) u96 96)⟩,⟨⟨Z1030,(R Z6252 u28 28),Z1030,Z1030⟩,Z2247,Z3097,(R (R Z5185 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5478,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1360,Z7086,Z1360,Z1360⟩,(R u113 Z2553 113),Z3566⟩,⟨⟨(R u72 Z329 72),(R (R Z5609 u39 39) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z7625,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,Z2778,(R Z4134 u78 78)⟩,⟨⟨Z906,(R (R Z5794 u39 39) u103 103),Z906,Z906⟩,(R u98 Z1962 98),Z3022,(R Z5102 u78 78)⟩,⟨⟨(R u24 Z1108 24),(R Z6508 u28 28),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2306 45),Z3195,(R Z5335 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5513 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1411,Z7207,Z1411,Z1411⟩,(R u113 Z2603 113),Z3672⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5654 u96 96),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1789,Z7800,Z1789,Z1789⟩,(R u56 (R u24 Z2844 24) 56),(R Z4378 u96 96)⟩,⟨⟨Z960,(R (R Z5837 u39 39) u103 103),Z960,Z960⟩,(R u109 (R u106 Z2115 106) 109),Z3044,(R Z5126 u78 78)⟩,⟨⟨(R u24 Z1158 24),Z6612,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u45 Z2338 45),Z3261,(R (R Z5368 u96 96) u112 112)⟩⟩,⟨⟨⟨Z141,Z5545,Z141,Z141⟩,⟨(R u93 Z1485 93),Z7494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2652,Z3767⟩,⟨⟨(R u12 Z522 12),Z5706,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1837,Z2947,(R Z4547 u96 96)⟩,⟨⟨(R u24 Z990 24),(R Z6060 u28 28),(R u24 Z990 24),(R u24 Z990 24)⟩,Z2209,Z3080,(R (R (R Z5149 u39 39) u78 78) u103 103)⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),Z6680,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R (R Z2460 u16 16) u64 64),Z3339,(R Z5410 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5453,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1345,Z6950,Z1345,Z1345⟩,(R u113 (R Z2521 u97 97) 113),Z3458⟩,⟨⟨(R u72 Z277 72),Z5589,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1531 93),Z7550,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2734,Z3866⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5751 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,(R u109 Z1905 109),(R u106 Z2991 106),(R (R Z5083 u78 78) u112 112)⟩,⟨⟨(R Z1037 u88 88),(R Z6400 u64 64),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u12 Z2252 12),Z3101,Z5313⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5483 u39 39) u103 103) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1384 u28 28),Z7090,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 (R u98 Z2558 98) 113),Z3614⟩,⟨⟨(R u79 Z340 79),Z5622,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z7712 u28 28),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R Z2783 u120 120),Z4254⟩,⟨⟨Z922,Z5806,Z922,Z922⟩,(R u98 Z1969 98),Z3028,(R (R (R Z5107 u39 39) u78 78) u103 103)⟩,⟨⟨Z1131,(R Z6524 u28 28),Z1131,Z1131⟩,(R u109 Z2316 109),Z3206,Z5343⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5521 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1448,Z7307,Z1448,Z1448⟩,(R u113 Z2613 113),Z3722⟩,⟨⟨(R u65 Z446 65),Z5674,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7814 u64 64),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u56 (R u24 Z2853 24) 56),Z4410⟩,⟨⟨Z969,Z5861,Z969,Z969⟩,(R u106 (R u98 Z2164 98) 106),Z3049,(R Z5132 u78 78)⟩,⟨⟨(R Z1195 u88 88),(R Z6628 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2363 109),(R (R Z3313 u96 96) u112 112),(R (R Z5374 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5556,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1490 93),(R Z7515 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2669,Z3799⟩,⟨⟨(R u79 Z555 79),(R Z5716 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u98 Z1846 98),(R Z2970 u42 42),(R (R Z4627 u39 39) u103 103)⟩,⟨⟨Z999,Z6088,Z999,Z999⟩,Z2222,Z3085,(R (R Z5160 u78 78) u112 112)⟩,⟨⟨(R u93 Z1281 93),Z6696,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2493 49),Z3357,Z5419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5459 u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1350,(R (R Z6991 u28 28) u64 64),Z1350,Z1350⟩,(R u49 Z2526 49),Z3495⟩,⟨⟨(R u72 Z289 72),Z5596,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1553,(R Z7556 u64 64),Z1553,Z1553⟩,(R u56 Z2749 56),Z3876⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5766 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1934,Z3005,(R Z5088 u78 78)⟩,⟨⟨(R u93 Z1070 93),Z6424,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u106 Z2270 106),(R u45 (R u29 Z3121 29) 45),Z5321⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5498,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1395,Z7145,Z1395,Z1395⟩,(R u49 Z2579 49),Z3619⟩,⟨⟨(R u72 Z383 72),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7731 u28 28) u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2828,Z4318⟩,⟨⟨Z927,Z5816,Z927,Z927⟩,(R u56 Z2042 56),Z3032,(R Z5113 u78 78)⟩,⟨⟨(R Z1143 u88 88),Z6576,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2322 109),Z3211,Z5350⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5527 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1465 u76 76) u96 96),Z7314,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,(R u113 Z2617 113),Z3758⟩,⟨⟨(R u12 Z460 12),Z5679,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1823,(R Z7832 u64 64),Z1823,Z1823⟩,Z2893,(R (R Z4438 u39 39) u103 103)⟩,⟨⟨Z979,(R Z5988 u28 28),Z979,Z979⟩,(R u106 (R u98 Z2177 98) 106),Z3054,(R Z5137 u78 78)⟩,⟨⟨(R Z1199 u88 88),Z6644,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2420 109),Z3318,(R (R Z5382 u39 39) u103 103)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5561 u39 39) u103 103) u112 112),Z194,Z194⟩,⟨(R u93 Z1497 93),Z7532,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2677 u120 120),Z3830⟩,⟨⟨(R u12 Z567 12),(R Z5722 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1851,Z2976,(R (R Z4643 u39 39) u103 103)⟩,⟨⟨(R Z1013 u28 28),Z6140,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z2233,Z3089,(R (R (R Z5166 u39 39) u78 78) u103 103)⟩,⟨⟨(R u93 Z1293 93),(R Z6805 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2498 49),Z3375,Z5429⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5438 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1329 u28 28),(R Z6862 u64 64),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u113 Z2508 113),Z3434⟩,⟨⟨(R Z244 u77 77),Z5574,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1503 29),Z7540,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2682 49),Z3850⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R Z5729 u39 39) u96 96) u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,(R u98 Z1856 98),(R u106 Z2984 106),Z4691⟩,⟨⟨Z1024,Z6200,Z1024,Z1024⟩,Z2240,Z3094,(R Z5180 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5473 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1357,Z7054,Z1357,Z1357⟩,(R u113 Z2550 113),Z3506⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5605 u96 96),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1566 29),Z7606,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2769,Z3885⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5790 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u98 Z1956 98),Z3018,(R Z5099 u78 78)⟩,⟨⟨Z1091,Z6444,Z1091,Z1091⟩,(R u45 Z2297 45),Z3158,(R Z5329 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5508,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1408,Z7165,Z1408,Z1408⟩,(R u49 Z2591 49),Z3649⟩,⟨⟨(R u72 Z392 72),Z5642,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1765,Z7789,Z1765,Z1765⟩,(R (R Z2838 u103 103) u120 120),Z4358⟩,⟨⟨Z936,(R (R (R Z5830 u39 39) u103 103) u112 112),Z936,Z936⟩,Z2083,Z3038,(R Z5121 u78 78)⟩,⟨⟨Z1148,(R Z6600 u64 64),Z1148,Z1148⟩,(R u45 Z2332 45),Z3243,(R Z5364 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5536 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1475 29),(R Z7490 u28 28),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u56 Z2645 56),Z3763⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5697,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1828,(R u113 Z2939 113),(R (R (R Z4522 u39 39) u96 96) u103 103)⟩,⟨⟨Z986,Z6012,Z986,Z986⟩,Z2197,(R (R Z3077 u28 28) u64 64),(R (R Z5145 u78 78) u96 96)⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),Z6668,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,(R Z2457 u16 16),Z3333,(R (R Z5395 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5445,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1341,(R Z6877 u64 64),Z1341,Z1341⟩,(R u113 Z2514 113),Z3454⟩,⟨⟨Z267,Z5585,Z267,Z267⟩,⟨(R u29 Z1508 29),Z7544,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2719 113),Z3860⟩,⟨⟨(R Z693 u16 16),(R Z5741 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u98 Z1860 98),(R u106 Z2988 106),(R Z5079 u78 78)⟩,⟨⟨Z1031,Z6272,Z1031,Z1031⟩,Z2248,Z3098,(R Z5190 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5479,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1380,Z7087,Z1380,Z1380⟩,(R u113 (R u98 Z2554 98) 113),Z3572⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z5617 u39 39) u103 103),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u93 Z1592 93),(R (R Z7704 u28 28) u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2780,(R (R Z4147 u78 78) u96 96)⟩,⟨⟨Z907,(R (R Z5795 u39 39) u103 103),Z907,Z907⟩,(R u98 Z1963 98),Z3023,(R Z5103 u78 78)⟩,⟨⟨(R u24 Z1111 24),(R Z6512 u28 28),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u45 Z2312 45),Z3198,Z5338⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5516 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1412,Z7209,Z1412,Z1412⟩,(R u113 Z2604 113),Z3675⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1791 u39 39),(R Z7802 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u56 Z2846 56),Z4386⟩,⟨⟨Z962,(R Z5854 u112 112),Z962,Z962⟩,(R u109 (R u106 Z2116 106) 109),Z3046,(R (R Z5127 u78 78) u96 96)⟩,⟨⟨Z1187,Z6616,Z1187,Z1187⟩,(R u45 Z2339 45),Z3263,(R Z5370 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5548,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1486 93),Z7495,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2662,Z3773⟩,⟨⟨Z528,Z5707,Z528,Z528⟩,Z1838,Z2953,(R (R Z4559 u39 39) u103 103)⟩,⟨⟨Z992,Z6072,Z992,Z992⟩,Z2212,Z3082,(R Z5156 u78 78)⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),Z6684,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R (R Z2461 u16 16) u64 64),Z3351,(R Z5411 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5455 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1347,Z6951,Z1347,Z1347⟩,Z2522,Z3488⟩,⟨⟨Z283,(R (R Z5590 u39 39) u103 103),Z283,Z283⟩,⟨(R u93 Z1533 93),(R Z7551 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u56 Z2736 56),Z3868⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z5752 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,(R u109 Z1906 109),(R u106 Z2992 106),(R Z5085 u78 78)⟩,⟨⟨(R Z1038 u88 88),(R Z6408 u28 28),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u12 Z2260 12),Z3102,(R Z5316 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5485 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1385 u28 28),Z7091,(R Z1385 u28 28),(R Z1385 u28 28)⟩,Z2575,Z3615⟩,⟨⟨(R u79 Z343 79),Z5623,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z7717 u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2785,(R (R Z4282 u39 39) u103 103)⟩,⟨⟨Z923,(R Z5809 u112 112),Z923,Z923⟩,Z1974,Z3029,(R Z5109 u78 78)⟩,⟨⟨Z1139,(R Z6528 u28 28),Z1139,Z1139⟩,(R u109 Z2318 109),Z3207,(R (R Z5344 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5523,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1454,Z7311,Z1454,Z1454⟩,(R u113 Z2614 113),Z3733⟩,⟨⟨(R u65 Z447 65),(R Z5675 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1815 u97 97),(R Z7822 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u56 (R u24 Z2856 24) 56),Z4414⟩,⟨⟨Z970,Z5862,Z970,Z970⟩,(R u106 (R u98 Z2170 98) 106),Z3050,(R (R Z5133 u78 78) u112 112)⟩,⟨⟨(R Z1196 u88 88),Z6632,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2383 45),(R (R (R Z3314 u96 96) u112 112) u120 120),Z5376⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5557,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1492 93),(R Z7516 u28 28),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2674,Z3800⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u98 Z1847 98),(R Z2971 u42 42),(R (R (R Z4631 u39 39) u103 103) u112 112)⟩,⟨⟨(R u24 Z1001 24),Z6092,(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2223,Z3086,(R Z5162 u78 78)⟩,⟨⟨(R u93 Z1286 93),(R Z6700 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2494 49),Z3359,(R Z5420 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5461 u96 96),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1353,Z7009,Z1353,Z1353⟩,(R u49 Z2527 49),Z3498⟩,⟨⟨Z292,Z5597,Z292,Z292⟩,⟨(R u29 Z1554 29),Z7559,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u56 Z2750 56),Z3878⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5774 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1940,Z3006,(R Z5090 u78 78)⟩,⟨⟨(R u93 Z1076 93),Z6428,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u106 Z2271 106),(R u109 (R u93 Z3141 93) 109),(R Z5322 u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5500 u112 112),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1396,Z7150,Z1396,Z1396⟩,(R u49 Z2587 49),Z3620⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5630 u39 39) u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R Z7732 u28 28) u64 64),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,Z2831,(R Z4326 u96 96)⟩,⟨⟨Z928,(R (R (R Z5823 u39 39) u103 103) u112 112),Z928,Z928⟩,(R u56 Z2044 56),Z3033,(R Z5114 u78 78)⟩,⟨⟨(R Z1144 u88 88),Z6580,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2323 109),(R Z3232 u64 64),Z5351⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5529,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1469 29),(R Z7319 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2626,Z3759⟩,⟨⟨(R u12 Z470 12),(R (R Z5681 u39 39) u103 103),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1824,Z7835,Z1824,Z1824⟩,(R u49 Z2895 49),Z4447⟩,⟨⟨Z980,Z5996,Z980,Z980⟩,(R u106 (R u98 Z2180 98) 106),Z3055,(R (R Z5138 u78 78) u96 96)⟩,⟨⟨Z1200,Z6648,Z1200,Z1200⟩,(R u109 (R u79 Z2421 79) 109),Z3319,Z5384⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5563 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z7533,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,Z2678,Z3842⟩,⟨⟨(R u12 Z569 12),(R Z5723 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,Z1852,(R u106 Z2978 106),(R (R Z4647 u39 39) u103 103)⟩,⟨⟨Z1017,Z6148,Z1017,Z1017⟩,Z2235,Z3090,(R (R (R (R Z5167 u39 39) u78 78) u103 103) u112 112)⟩,⟨⟨Z1304,(R Z6807 u28 28),Z1304,Z1304⟩,(R u49 Z2502 49),Z3382,Z5430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5441,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1330 u28 28),(R Z6868 u64 64),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2510 113),Z3437⟩,⟨⟨Z247,Z5576,Z247,Z247⟩,⟨(R u29 Z1504 29),Z7541,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2708 113),Z3854⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R Z5730 u39 39) u96 96) u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,(R u98 Z1857 98),Z2985,(R Z5074 u78 78)⟩,⟨⟨Z1025,Z6212,Z1025,Z1025⟩,Z2241,Z3095,(R Z5181 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5475,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,Z7082,Z1358,Z1358⟩,(R u113 (R u98 Z2551 98) 113),Z3514⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R Z5606 u96 96),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1568 29),Z7612,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2770,Z3886⟩,⟨⟨Z883,(R (R (R Z5791 u39 39) u103 103) u112 112),Z883,Z883⟩,(R u98 Z1957 98),Z3019,(R Z5100 u78 78)⟩,⟨⟨Z1095,(R Z6500 u28 28),Z1095,Z1095⟩,(R u45 Z2298 45),(R Z3181 u64 64),Z5330⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5510 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1409,(R Z7204 u28 28),Z1409,Z1409⟩,Z2600,Z3651⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5645 u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1787 u39 39),(R Z7790 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2839 u103 103),Z4370⟩,⟨⟨Z941,(R (R (R Z5831 u39 39) u103 103) u112 112),Z941,Z941⟩,(R u45 Z2095 45),Z3042,(R (R Z5122 u78 78) u112 112)⟩,⟨⟨(R u24 Z1154 24),Z6604,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u45 Z2333 45),Z3259,(R (R (R Z5365 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5537 u96 96) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1476 29),Z7492,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u56 Z2646 56),Z3764⟩,⟨⟨Z512,(R Z5701 u112 112),Z512,Z512⟩,Z1835,Z2942,(R (R (R Z4523 u39 39) u96 96) u103 103)⟩,⟨⟨Z988,Z6016,Z988,Z988⟩,Z2198,(R (R Z3078 u28 28) u64 64),(R (R Z5146 u78 78) u96 96)⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),(R Z6672 u64 64),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R (R Z2458 u16 16) u64 64),Z3335,(R Z5403 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5446 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1342,Z6946,Z1342,Z1342⟩,(R u113 Z2515 113),Z3455⟩,⟨⟨(R Z270 u8 8),Z5586,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1509 29),(R Z7545 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2720 113),Z3861⟩,⟨⟨(R Z694 u16 16),(R Z5742 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1864,(R u106 Z2989 106),(R (R (R Z5080 u39 39) u78 78) u103 103)⟩,⟨⟨Z1035,Z6280,Z1035,Z1035⟩,(R u12 Z2249 12),Z3099,(R Z5191 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5480,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1381 u28 28),Z7088,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2555 113),Z3575⟩,⟨⟨(R u72 Z332 72),Z5619,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z7705 u28 28),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R Z2781 u120 120),(R (R (R Z4158 u39 39) u78 78) u103 103)⟩,⟨⟨Z920,Z5804,Z920,Z920⟩,(R u98 Z1967 98),Z3024,(R (R Z5104 u78 78) u96 96)⟩,⟨⟨Z1114,(R Z6516 u28 28),Z1114,Z1114⟩,(R u109 Z2313 109),Z3199,Z5339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5519,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1441,(R (R Z7247 u28 28) u64 64),Z1441,Z1441⟩,(R u113 Z2605 113),Z3677⟩,⟨⟨(R u65 Z434 65),(R Z5657 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7810,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u56 (R u24 Z2847 24) 56),Z4398⟩,⟨⟨Z967,(R Z5856 u112 112),Z967,Z967⟩,(R u109 Z2121 109),Z3047,(R Z5129 u78 78)⟩,⟨⟨Z1192,Z6620,Z1192,Z1192⟩,(R u109 (R u106 Z2360 106) 109),Z3291,(R Z5371 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5551 u39 39) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1488 93),(R Z7513 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2663,Z3786⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1839 u34 34),Z2957,(R (R Z4591 u39 39) u103 103)⟩,⟨⟨(R u24 Z995 24),Z6076,(R u24 Z995 24),(R u24 Z995 24)⟩,Z2214,Z3083,(R (R (R Z5157 u39 39) u78 78) u103 103)⟩,⟨⟨Z1254,(R Z6688 u64 64),Z1254,Z1254⟩,(R u49 Z2490 49),Z3352,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1348,Z6952,Z1348,Z1348⟩,(R u49 Z2523 49),Z3489⟩,⟨⟨(R u72 Z285 72),Z5592,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1535 93),Z7553,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2742,Z3874⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z5762 u39 39) u103 103),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,(R (R Z1920 u97 97) u103 103),Z2994,(R Z5086 u78 78)⟩,⟨⟨(R Z1040 u88 88),Z6416,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u12 Z2261 12),Z3104,Z5318⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5486 u39 39) u103 103),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1388,(R Z7094 u64 64),Z1388,Z1388⟩,(R u49 Z2577 49),Z3616⟩,⟨⟨(R u72 Z380 72),Z5624,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7725 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2787,Z4290⟩,⟨⟨Z924,(R Z5810 u112 112),Z924,Z924⟩,Z2030,Z3030,(R (R Z5110 u78 78) u112 112)⟩,⟨⟨Z1140,(R (R Z6532 u28 28) u64 64),Z1140,Z1140⟩,(R u109 Z2319 109),Z3208,Z5346⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5524 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1462 u76 76) u96 96),Z7312,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,(R u113 Z2615 113),Z3735⟩,⟨⟨(R Z455 u77 77),Z5677,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7825,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u56 (R u24 Z2859 24) 56),Z4417⟩,⟨⟨Z971,(R Z5867 u112 112),Z971,Z971⟩,(R u106 (R u98 Z2171 98) 106),Z3051,(R Z5135 u78 78)⟩,⟨⟨(R Z1197 u88 88),Z6636,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2385 45),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z5377 u112 112)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5558,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1493 93),(R (R Z7521 u28 28) u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2675 u120 120),Z3823⟩,⟨⟨(R u79 Z557 79),(R Z5719 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u98 Z1848 98),Z2973,(R (R Z4639 u39 39) u103 103)⟩,⟨⟨(R u24 Z1002 24),(R Z6100 u64 64),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2224,Z3087,(R Z5163 u78 78)⟩,⟨⟨(R u93 Z1287 93),Z6746,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2496 49),Z3372,Z5422⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5462 u96 96),Z35,Z35⟩,⟨Z1354,(R Z7021 u64 64),Z1354,Z1354⟩,(R u49 Z2529 49),Z3501⟩,⟨⟨(R Z298 u78 78),(R Z5599 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1555 29),(R Z7566 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2751,Z3879⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5776,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1945 u34 34),Z3007,(R Z5093 u78 78)⟩,⟨⟨(R u93 Z1077 93),Z6432,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2276,(R u109 (R u93 Z3147 93) 109),Z5325⟩⟩,⟨⟨⟨Z88,(R Z5501 u112 112),Z88,Z88⟩,⟨Z1400,Z7156,Z1400,Z1400⟩,(R u49 Z2588 49),Z3642⟩,⟨⟨(R u72 Z386 72),(R (R Z5631 u39 39) u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z7775 u64 64),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨Z932,(R (R Z5825 u39 39) u103 103),Z932,Z932⟩,(R u56 Z2047 56),Z3034,(R (R Z5116 u78 78) u96 96)⟩,⟨⟨(R Z1145 u88 88),Z6584,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2325 109),(R Z3234 u64 64),(R Z5352 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5531,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1471 29),(R (R Z7352 u28 28) u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2628,Z3760⟩,⟨⟨(R u12 Z471 12),(R (R Z5685 u39 39) u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1825,Z7844,Z1825,Z1825⟩,(R u113 Z2921 113),(R (R Z4483 u39 39) u103 103)⟩,⟨⟨Z981,Z6000,Z981,Z981⟩,(R u106 (R u98 Z2182 98) 106),Z3060,(R (R Z5139 u78 78) u96 96)⟩,⟨⟨(R u24 Z1203 24),(R Z6652 u64 64),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u109 (R u79 Z2424 79) 109),Z3320,Z5388⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5564 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1500,Z7537,Z1500,Z1500⟩,(R Z2679 u120 120),Z3843⟩,⟨⟨(R u12 Z574 12),(R Z5724 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,Z1853,Z2979,Z4683⟩,⟨⟨Z1018,Z6156,Z1018,Z1018⟩,Z2236,Z3091,(R (R (R Z5169 u39 39) u78 78) u103 103)⟩,⟨⟨Z1307,(R Z6833 u28 28),Z1307,Z1307⟩,(R u49 Z2505 49),Z3384,Z5431⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19429 ok19429)
