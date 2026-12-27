import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s24227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641602564839673528336) (lf 57349) (lf 57349)) (node (lf 319523) (lf 8265105231896812109908) (lf 319523) (lf 319523)) (node (lf 117661100425350) (lf 107761669537806) (lf 117661100425350) (lf 117661100425350)) (lf 16443662517)) (node (node (lf 9740205143287027277828) (lf 8264852999531353325596) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926672416811) (lf 85221681004558) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704470319301) (lf 1044949476047650886) (lf 134704470319301) (lf 134704470319301)) (lf 3375389)) (node (node (lf 711647915559436422) (lf 954849988058873886) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025301) (lf 16846274670) (lf 134702591025301) (lf 134702591025301)) (lf 778327) (lf 3391829)) (node (node (lf 10268893331) (lf 11543314476) (lf 10268893331) (lf 10268893331)) (node (lf 4362575901) (lf 1071964473856475204) (lf 4362575901) (lf 4362575901)) (lf 16577847527) (lf 878297596391964716))) (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 137997836484616) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053954476615417994) (lf 101165136543766) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17249001705)) (node (node (lf 2885804043) (lf 95667980976156) (lf 2885804043) (lf 2885804043)) (node (lf 8707709974640019669132) (lf 137998641790996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426780905495) (lf 3162407)) (node (node (lf 114908697059469) (lf 1008900885806055468) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287171734) (lf 1130533259848810532) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 843877) (lf 3309923)) (node (node (lf 1253401) (lf 105564793733166) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 129756331991148) (lf 4362592303) (lf 4362592303)) (lf 15638241449) (lf 589859))) (node (node (node (lf 11074117765) (lf 85772107743256) (lf 11074117765) (lf 11074117765)) (node (lf 127005338443943) (lf 1130538755527983112) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707800064226900869260) (lf 15838576688) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1711438234930479164)) (node (node (lf 95118293049483) (lf 117658213859356) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 1130493676490096662) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 5839069209) (lf 3309873)) (node (node (lf 15944596496403) (lf 117659019165768) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973658265) (lf 1098969578946330662) (lf 101716973658265) (lf 101716973658265)) (lf 7852597349) (lf 3219847)) (node (node (lf 828746454143238280) (lf 105565196386356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624304824) (lf 7231754255613330292744) (lf 106115624304824) (lf 106115624304824)) (lf 15906676909) (lf 5829855753602429288464))) (node (node (node (lf 10134560903) (lf 864774696171208728) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 1044920335097200652) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 15570960488) (lf 1728595) (lf 1728595)) (lf 3482023)) (node (node (lf 7527046286980976582794) (lf 94568603549726) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 16845684774) (lf 1482805) (lf 1482805)) (lf 1728715) (lf 3227973)) (node (node (lf 117108257235077) (lf 8264925065921484406828) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548443) (lf 1130511270958104632) (lf 1548443) (lf 1548443)) (lf 16443547813) (lf 878297595318222876)) (node (node (lf 846763051944411276) (lf 112163071557696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412128261) (lf 891787497708060680) (lf 46734412128261) (lf 46734412128261)) (lf 15906709713) (lf 756691608480759824)))) (node (node (node (node (lf 1138821) (lf 7822194185559232315408) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 698134917183275016) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 130851414065166) (lf 57729259987013) (lf 57729259987013)) (lf 16443416757)) (node (node (lf 84122371432581) (lf 918826693429919772) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 114359612325902) (lf 59926403915789) (lf 59926403915789)) (lf 134704470204565) (lf 3490077)) (node (node (lf 783713206178758790) (lf 112160789856286) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 747687708499165220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101321375) (lf 3473755)) (node (node (lf 118208171548823) (lf 7896161321232462676012) (lf 118208171548823) (lf 118208171548823)) (node (lf 499765) (lf 114362498113606) (lf 499765) (lf 499765)) (lf 16577781927) (lf 918828892922937388))) (node (node (node (lf 4630585349) (lf 8265006115321614434320) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 1130511267736879112) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551661581) (lf 11006246948) (lf 59928551661581) (lf 59928551661581)) (lf 17248985273)) (node (node (lf 7453250302387237781643) (lf 7896071240443822080028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 891797948303196180) (lf 26941189316623) (lf 26941189316623)) (lf 135804116066455) (lf 3326251)) (node (node (lf 936828446616682632) (lf 963865989043896366) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526453) (lf 1130537657895387172) (lf 12953526453) (lf 12953526453)) (lf 1925349) (lf 3309929)) (node (node (lf 31337759301641) (lf 8265060175009817395246) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575599) (lf 135253890130038) (lf 12953575599) (lf 12953575599)) (lf 7315742763) (lf 963882476215304227))) (node (node (node (lf 13221798021) (lf 92369177870360) (lf 13221798021) (lf 13221798021)) (node (lf 11745419399) (lf 10403020812) (lf 11745419399) (lf 11745419399)) (node (lf 7449698375) (lf 108863999754296) (lf 7449698375) (lf 7449698375)) (lf 2105473)) (node (node (lf 95117487743109) (lf 864783498035593246) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416622097) (lf 882790749182656534) (lf 35737416622097) (lf 35737416622097)) (lf 6510157849) (lf 3359035)) (node (node (lf 46732801187861) (lf 1008918477992099916) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 107762541953072) (lf 12953526425) (lf 12953526425)) (lf 7315693637) (lf 3441021)) (node (node (lf 101165338640520) (lf 7896125296833490157620) (lf 101165338640520) (lf 101165338640520)) (node (lf 140750441922744) (lf 7231763262812585050120) (lf 140750441922744) (lf 140750441922744)) (lf 7449960495) (lf 684626313029550096))) (node (node (node (lf 11208351879) (lf 10201137176) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 1071941932861472780) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430150867) (lf 140753863966836) (lf 14430150867) (lf 14430150867)) (lf 3211529)) (node (node (lf 25840603766799) (lf 95668115193886) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638464533) (lf 12349300792) (lf 31339638464533) (lf 31339638464533)) (lf 1663131) (lf 3211591)) (node (node (lf 117110136348821) (lf 7527082324569524437036) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 138002669436984) (lf 1564827) (lf 1564827)) (lf 7986815079) (lf 878296495940796446)) (node (node (lf 8117414155484147122316) (lf 8265105220901695832128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377247941) (lf 78074720927756) (lf 125908377247941) (lf 125908377247941)) (lf 130857723298000) (lf 7084261372214724771856)))) (node (node (node (node (lf 1138823) (lf 7527055287578597376016) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 698139315229851656) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 8560181040999756775438) (lf 57729259986953) (lf 57729259986953)) (lf 16577880279)) (node (node (lf 6198790635083801870468) (lf 6420241642551826022428) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460010125) (lf 1062934733740933134) (lf 103915460010125) (lf 103915460010125)) (lf 1098995421161226388) (lf 3473695)) (node (node (lf 26939175854089) (lf 123155906297886) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416508055) (lf 828752501791981604) (lf 12416508055) (lf 12416508055)) (lf 193522637217886) (lf 3375457)) (node (node (lf 10671546515) (lf 123156845821996) (lf 10671546515) (lf 10671546515)) (node (lf 12953559221) (lf 1062958374113345606) (lf 12953559221) (lf 12953559221)) (lf 197919140266084) (lf 918841538044854318))) (node (node (node (lf 2483200005) (lf 963849490866438160) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 138002669043720) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124496039062568972) (lf 11140464678) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1153056760913526968)) (node (node (lf 42333143965709) (lf 963856087936204828) (lf 42333143965709) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 1062934734143586324) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1108003719927611542) (lf 3506477)) (node (node (lf 114358941221000) (lf 1008905283852566580) (lf 114358941221000) (lf 114358941221000)) (node (lf 12953526425) (lf 882796796832153638) (lf 12953526425) (lf 12953526425)) (lf 1925351) (lf 3309933)) (node (node (lf 1677893641) (lf 8265105211006091182126) (lf 1677893641) (lf 1677893641)) (node (lf 12819226783) (lf 1099005862830047336) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 1008922877850550356))) (node (node (node (lf 2617319431) (lf 7527046284777389129752) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 1130494775330652172) (lf 92919941079177) (lf 92919941079177)) (node (lf 1504253957554880526) (lf 130855037943876) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 17248821441)) (node (node (lf 112711552868493) (lf 11275583518) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 1044920335768289302) (lf 1466419) (lf 1466419)) (lf 1810643) (lf 3350935)) (node (node (lf 117108257235091) (lf 14228455508) (lf 117108257235091) (lf 117108257235091)) (node (lf 516147) (lf 13959913520) (lf 516147) (lf 516147)) (lf 6778560549) (lf 3383707)) (node (node (lf 253979) (lf 123157382692916) (lf 253979) (lf 253979)) (node (lf 614467) (lf 82472499068936) (lf 614467) (lf 614467)) (lf 131407344877742) (lf 5829873768000938803216))) (node (node (node (lf 13356032135) (lf 117657945423896) (lf 13356032135) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 1107970729880502284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 1044943972181000240) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 87420906365067) (lf 8264952079822667284510) (lf 87420906365067) (lf 87420906365067)) (node (lf 93089501971846011145191444) (lf 13288824902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15101304989) (lf 3391821)) (node (node (lf 7822230220957885309074) (lf 7527136367765052981292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056371) (lf 891820488761327684) (lf 2056371) (lf 2056371)) (lf 7449927719) (lf 107213927809068)) (node (node (lf 10551960982613777399830) (lf 963886874261880904) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026932878448541828) (lf 9395634188) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1990771) (lf 783718703803252752)))) (node (node (node (node (lf 1204363) (lf 7084360451406527102992) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 1130493675550572552) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028745) (lf 101165002326036) (lf 7047028745) (lf 7047028745)) (lf 2023639)) (node (node (lf 756688309946753158) (lf 94568469331996) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 846771849111306380) (lf 16845537300) (lf 846771849111306380) (lf 846771849111306380)) (lf 7986667591) (lf 3195173)) (node (node (lf 1225005488064806924) (lf 94569274867756) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 855785096216887446) (lf 891802896575283236) (lf 855785096216887446) (lf 855785096216887446)) (lf 140752589668572) (lf 3514795)) (node (node (lf 118208171532423) (lf 7527136368864564609070) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 1130537660177088582) (lf 12685058205) (lf 12685058205)) (lf 197919140249672) (lf 12885450816))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 1130534357481406472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 13153894448) (lf 114912724033677) (lf 114912724033677)) (lf 140753864818872)) (node (node (lf 81000834017446539126980612) (lf 8265060165114212745244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 1130537656821645332) (lf 855780147877691534) (lf 855780147877691534)) (lf 5839167561) (lf 3506479)) (node (node (lf 12013707411) (lf 1008911880922333248) (lf 12013707411) (lf 12013707411)) (node (lf 1515673) (lf 1044926383417786406) (lf 1515673) (lf 1515673)) (lf 1990891) (lf 3162487)) (node (node (lf 84122774184073) (lf 7527136372163099492404) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705601592) (lf 1130537662727225452) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15906726093) (lf 15033720928))) (node (node (node (lf 2617434119) (lf 7895990173451506008088) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 882790748511567884) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085556881) (lf 129755660517446) (lf 123709085556881) (lf 123709085556881)) (lf 3260675)) (node (node (lf 112711552966797) (lf 7527046288075924013086) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 1130537656955863062) (lf 16308936883) (lf 16308936883)) (lf 1827027) (lf 3506497)) (node (node (lf 86321931657349) (lf 7084333445201925619756) (lf 86321931657349) (lf 86321931657349)) (node (lf 11584834534455200006170) (lf 138004547862576) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 16443613413) (lf 918813493921603600)) (node (node (lf 1269899) (lf 12885491776) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 108860778528776) (lf 1663171) (lf 1663171)) (lf 17248936169) (lf 7084252365015470014480))) (node (node (node (lf 9739988966106397196292) (lf 7084261378811794538524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452171) (lf 10403037198) (lf 11745452171) (lf 11745452171)) (node (lf 5704818709) (lf 936857587298123844) (lf 5704818709) (lf 5704818709)) (lf 3522833)) (node (node (lf 96217938927759) (lf 7822284265248361283614) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517816152213) (lf 15570526312) (lf 99517816152213) (lf 99517816152213)) (lf 1826911) (lf 3359055)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 1044942876092203076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040927463) (lf 13087604808)) (node (node (lf 999903581552459926) (lf 116561923440716) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5839069255) (lf 81373390077966) (lf 5839069255) (lf 5839069255)) (lf 2007157) (lf 954855489643642896))))) (node (node (node (node (node (lf 90119) (lf 7084324422609508073488) (lf 90119) (lf 90119)) (node (lf 352291) (lf 117661971955796) (lf 352291) (lf 352291)) (node (lf 126457193447558) (lf 108861181181966) (lf 126457193447558) (lf 126457193447558)) (lf 134706483601589)) (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 882790748645785614) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 1153035867104739398) (lf 117112149942421) (lf 117112149942421)) (lf 3391773)) (node (node (lf 783705509597364358) (lf 10603790366) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996881045) (lf 16846340214) (lf 103915996881045) (lf 103915996881045)) (lf 6376054815) (lf 3277145)) (node (node (lf 118207768879251) (lf 7822338316140471222316) (lf 118207768879251) (lf 118207768879251)) (node (lf 532541) (lf 1130534361507938372) (lf 532541) (lf 532541)) (lf 16040911047) (lf 810742501865848876))) (node (node (node (lf 872488965) (lf 864770298124697616) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 828747552714588168) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 108861718052886) (lf 1679437) (lf 1679437)) (lf 17249001657)) (node (node (lf 9597722763) (lf 8264952078723155656732) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 828747553519894548) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 135804116164807) (lf 3211559)) (node (node (lf 114908697059465) (lf 11544100908) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989973884518550) (lf 1071946881670430756) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 876647) (lf 3178857)) (node (node (lf 13745439023113) (lf 954858784151896110) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592287) (lf 130855843618926) (lf 4362592287) (lf 4362592287)) (lf 15638241449) (lf 589891))) (node (node (node (lf 13221601413) (lf 7895918115857467949080) (lf 13221601413) (lf 13221601413)) (node (lf 11342766215) (lf 698136016963354636) (lf 11342766215) (lf 11342766215)) (node (lf 8707854109071898132620) (lf 15972810800) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 208915800162364)) (node (node (lf 112710479093899) (lf 123155772080156) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 747682760361295894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510256201) (lf 3195187)) (node (node (lf 29139004497941) (lf 1376328) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 1130537658029604902) (lf 12416622761) (lf 12416622761)) (lf 7047258181) (lf 3375485)) (node (node (lf 84122707067016) (lf 918833285130944564) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620231151800) (lf 7305541231908302716936) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906480301) (lf 6346364587667236257808))) (node (node (node (lf 11208302727) (lf 7822284261949826400280) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 1130531059214909452) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5839167571) (lf 17181573248) (lf 5839167571) (lf 5839167571)) (lf 3514795)) (node (node (lf 7527046286980775231620) (lf 7084333437505344225310) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638579237) (lf 393243) (lf 31339638579237) (lf 31339638579237)) (lf 2056403) (lf 3293509)) (node (node (lf 117110136316053) (lf 95669054717996) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056381) (lf 891813891691561016) (lf 2056381) (lf 2056381)) (lf 15369543845) (lf 864776894858919964)) (node (node (lf 990878240020267148) (lf 7896161332227578953792) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 1044909887320358920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17248919761) (lf 6346391609265000529936)))) (node (node (node (node (lf 1204357) (lf 8264916043329066860560) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 1130480481410842632) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 882783596853985294) (lf 40136939708425) (lf 40136939708425)) (lf 134705544077493)) (node (node (lf 92918464454789) (lf 963862689703706652) (lf 92918464454789) (lf 92918464454789)) (node (lf 90671650296583557193433100) (lf 138002669092878) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1098999269653364932) (lf 3522845)) (node (node (lf 1187857) (lf 116558836432926) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 1130494776941264932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14967038111) (lf 3490139)) (node (node (lf 10268893319) (lf 116559775957036) (lf 10268893319) (lf 10268893319)) (node (lf 4094009373) (lf 138002669551686) (lf 4094009373) (lf 4094009373)) (lf 15503777959) (lf 918841537910636588))) (node (node (node (lf 1409392645) (lf 105562780467216) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 891797947497889800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1495254455082893380) (lf 108862657576996) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 16443580601)) (node (node (lf 1155085) (lf 8265006121918684200988) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 1130512368053829652) (lf 61026184060967) (lf 61026184060967)) (lf 1108007568553951430) (lf 3375405)) (node (node (lf 936828446616682632) (lf 1008901985317683246) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416622761) (lf 1130538757407031332) (lf 12416622761) (lf 12416622761)) (lf 1990885) (lf 3342697)) (node (node (lf 1677910025) (lf 112161863598126) (lf 1677910025) (lf 1677910025)) (node (lf 12953575583) (lf 1062977065811017832) (lf 12953575583) (lf 12953575583)) (lf 16040960235) (lf 963882476215304259))) (node (node (node (lf 1105927) (lf 954855490180513816) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 738675560435449868) (lf 15503581351) (lf 15503581351)) (node (lf 7449862215) (lf 108864805060676) (lf 7449862215) (lf 7449862215)) (lf 8657838145)) (node (node (lf 112709673787525) (lf 92369580523550) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 891797948437413910) (lf 35737416605713) (lf 35737416605713)) (lf 1549285556453179416) (lf 3391803)) (node (node (lf 83418980840614172431630340) (lf 13691584588) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416524441) (lf 138001863180336) (lf 12416524441) (lf 12416524441)) (lf 7315693605) (lf 3473789)) (node (node (lf 101165338624136) (lf 112162266251316) (lf 101165338624136) (lf 101165338624136)) (node (lf 140750441906360) (lf 7305550239107557474312) (lf 140750441906360) (lf 140750441906360)) (lf 7449927727) (lf 7526956208386795044880))) (node (node (node (lf 13355835527) (lf 7896125281440327368728) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468488) (lf 1130534357749841932) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16309199059) (lf 891820483057057840) (lf 16309199059) (lf 16309199059)) (lf 3227913)) (node (node (lf 2080514063) (lf 7084360459103108497438) (lf 2080514063) (lf 2080514063)) (node (lf 64325255864357) (lf 16845832248) (lf 64325255864357) (lf 64325255864357)) (lf 9224371956932425629850) (lf 3260743)) (node (node (lf 117110136283269) (lf 8264952087519248678956) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 1130533261190987832) (lf 2056383) (lf 2056383)) (lf 7047274567) (lf 918821190502998046)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 81373255860236) (lf 117111747289221) (lf 117111747289221)) (lf 140753462198480) (lf 711647910793822224)))) (node (node (node (node (lf 1204359) (lf 7895990169053459496976) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608674) (lf 10402988040) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7047028805) (lf 82473304375316) (lf 7047028805) (lf 7047028805)) (lf 2023667)) (node (node (lf 684626317392527492) (lf 7084324429206577840156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304812884133) (lf 1071941932995690510) (lf 130304812884133) (lf 130304812884133)) (lf 9003002017000365523092) (lf 3490079)) (node (node (lf 26939175837705) (lf 783720904437121068) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577405095) (lf 1130504672546062372) (lf 16577405095) (lf 16577405095)) (lf 141302345474257) (lf 3408225)) (node (node (lf 118208171532435) (lf 8264952088618760306734) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 1130533262130511942) (lf 12953559213) (lf 12953559213)) (lf 1621353597059760200) (lf 11678277678))) (node (node (node (lf 4630683653) (lf 9664266256) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1062934733338279944) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 108862791794726) (lf 114912724082829) (lf 114912724082829)) (lf 140753999134904)) (node (node (lf 42334217707533) (lf 10469572636) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 1130533258775068692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1108007568553853078) (lf 3522861)) (node (node (lf 1543675923) (lf 12080971828) (lf 1543675923) (lf 1543675923)) (node (lf 1581241) (lf 891803996086911014) (lf 1581241) (lf 1581241)) (lf 1990887) (lf 3342701)) (node (node (lf 3825410069) (lf 117659421818926) (lf 3825410069) (lf 3825410069)) (node (lf 1581121) (lf 1108013062084804712) (lf 1581121) (lf 1581121)) (lf 7315742797) (lf 14227767363))) (node (node (node (lf 4764803079) (lf 94568200896536) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 85221546786828) (lf 128104447402149) (lf 128104447402149)) (node (lf 1504262754990112782) (lf 140750642741316) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 17248821441)) (node (node (lf 95118293049477) (lf 6420241643651337650206) (lf 95118293049477) (lf 95118293049477)) (node (lf 11289920812058490978322) (lf 1130531059885998102) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 1810635) (lf 3375425)) (node (node (lf 99516339626131) (lf 1008923975550238806) (lf 99516339626131) (lf 99516339626131)) (node (lf 516139) (lf 127553751547952) (lf 516139) (lf 516139)) (lf 15906709733) (lf 864770297789153296)) (node (node (lf 1286299) (lf 918839882200711232) (lf 1286299) (lf 1286299)) (node (lf 680003) (lf 9127198728) (lf 680003) (lf 680003)) (lf 16040960233) (lf 756690508969115664))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 1130538755796418572) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 936856486981173304) (lf 1744981) (lf 1744981)) (lf 3375377)) (node (node (lf 96216999387275) (lf 98966650126366) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 16845946950) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832804045) (lf 3457357)) (node (node (lf 7822230218758660702340) (lf 7822284272944942678060) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1400987) (lf 1130512371275055172) (lf 1400987) (lf 1400987)) (lf 7986798663) (lf 95668787241006)) (node (node (lf 10551960982613777399822) (lf 14227767368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276495052932) (lf 108861046964236) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7986913395) (lf 864783497096069136)))) (node (node (node (node (lf 1335435) (lf 810727102596153360) (lf 1335435) (lf 1335435)) (node (lf 95119098552453) (lf 747682759421771784) (lf 95119098552453) (lf 95119098552453)) (node (lf 630859) (lf 127553281785876) (lf 630859) (lf 630859)) (lf 17249001717)) (node (node (lf 756688309946753156) (lf 7084333436405832597532) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1062952877763674276) (lf 738675560972320788) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5839052823) (lf 3227941)) (node (node (lf 1225005488064806920) (lf 918828893258481708) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1107989974287270054) (lf 1130512369127571492) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1153045214564942032) (lf 3539297)) (node (node (lf 14429708439) (lf 7822284274044454305838) (lf 14429708439) (lf 14429708439)) (node (lf 12684992669) (lf 1130538759688732742) (lf 12684992669) (lf 12684992669)) (lf 1908967) (lf 13087801408))) (node (node (node (lf 11074084997) (lf 123154966773776) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368157466630) (lf 1098963530357309448) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323533) (lf 13288128560) (lf 130306155323533) (lf 130306155323533)) (lf 2056435)) (node (node (lf 86321394720907) (lf 112160655638556) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 1130538756333289492) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 5839167513) (lf 3178801)) (node (node (lf 14161191059) (lf 12886278208) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703145) (lf 1130531060959739942) (lf 106115288703145) (lf 106115288703145)) (lf 8929278100447367282850) (lf 3252619)) (node (node (lf 101715094462613) (lf 7822284277342989189172) (lf 101715094462613) (lf 101715094462613)) (node (lf 11806492703664705601584) (lf 1130537662861443182) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 15906726061) (lf 15033172035))) (node (node (node (lf 4764917767) (lf 8264925054926368129048) (lf 4764917767) (lf 4764917767)) (node (lf 101716168319113) (lf 891797947766325260) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432081) (lf 130855172161606) (lf 14027432081) (lf 14027432081)) (lf 3285391)) (node (node (lf 6346382602072256233604) (lf 7822194193255813709854) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 11007123492) (lf 1466515) (lf 1466515)) (lf 1827019) (lf 3522881)) (node (node (lf 99516339658901) (lf 7527055302971760164908) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564861) (lf 130852286480432) (lf 1564861) (lf 1564861)) (lf 15906676933) (lf 9664225296)) (node (node (lf 1286173) (lf 7822338327135587500096) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 127552476479496) (lf 1613893) (lf 1613893)) (lf 16040927441) (lf 702640711539064848))) (node (node (node (lf 9740205138888510980100) (lf 711654507863588892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 16845488142) (lf 15772016811) (lf 15772016811)) (node (lf 7852433429) (lf 1044949475913433156) (lf 7852433429) (lf 7852433429)) (lf 3277077)) (node (node (lf 96217938911371) (lf 7896071241543333707806) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 16846225512) (lf 134702322573461) (lf 134702322573461)) (lf 6510338135) (lf 3408207)) (node (node (lf 47830836387863) (lf 918828887084433452) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 1130531062973005892) (lf 1548349) (lf 1548349)) (lf 16577798375) (lf 1376419)) (node (node (lf 999903581552459918) (lf 8265105227498765598796) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 6912925767) (lf 91268994875406) (lf 6912925767) (lf 6912925767)) (lf 7852679253) (lf 1008898685172187152))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774698305577123856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 123159530176596) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 127552879132686) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443547861)) (node (node (lf 92918464454791) (lf 774711505353801756) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416805) (lf 891797947900542990) (lf 59926672416805) (lf 59926672416805)) (lf 134705007206597) (lf 3440925)) (node (node (lf 783713206245908618) (lf 7896125284738862252062) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322458773) (lf 17181139072) (lf 134702322458773) (lf 134702322458773)) (lf 778271) (lf 3359067)) (node (node (lf 87421443301511) (lf 7896125292435443646508) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074925) (lf 1130537660042870852) (lf 4094074925) (lf 4094074925)) (lf 16040911015) (lf 878307491996762156))) (node (node (node (lf 1409359877) (lf 7527136352371890192400) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 1130504670667014152) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710789) (lf 135249997512726) (lf 59928551710789) (lf 59928551710789)) (lf 16577798329)) (node (node (lf 13624254603) (lf 98966515908636) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 1130504671472320532) (lf 1433647) (lf 1433647)) (lf 135804653068487) (lf 3309863)) (node (node (lf 114908697043081) (lf 864786797241565230) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 1130534359360454692) (lf 1515577) (lf 1515577)) (lf 106994141370981130044981282) (lf 3211625)) (node (node (lf 31337759301653) (lf 963865983540854830) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 138004682899566) (lf 4228243487) (lf 4228243487)) (lf 1908905) (lf 1597512))) (node (node (node (lf 11074183301) (lf 8264852997332330070040) (lf 11074183301) (lf 11074183301)) (node (lf 15503532199) (lf 698139315498287116) (lf 15503532199) (lf 15503532199)) (node (lf 8707854107422429315212) (lf 17180917808) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 208915800096828)) (node (node (lf 112711552835723) (lf 774711505488019486) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416622125) (lf 85222217875478) (lf 35737416622125) (lf 35737416622125)) (lf 6510256153) (lf 3391797)) (node (node (lf 46731190542357) (lf 954875282463555660) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 1130538757541249062) (lf 12416622745) (lf 12416622745)) (lf 7047258149) (lf 3391869)) (node (node (lf 101165338640532) (lf 954862082686779444) (lf 101165338640532) (lf 101165338640532)) (node (lf 1153027620231151800) (lf 8559919828922833928200) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1067481769849749676) (lf 6420151563962208682000))) (node (node (node (lf 13355786375) (lf 8265006119719660945432) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468516) (lf 1062934733606715404) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7718215763) (lf 130857453863016) (lf 7718215763) (lf 7718215763)) (lf 3547567)) (node (node (lf 7527046286980976582788) (lf 7895990176750040891422) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325255864371) (lf 1269808) (lf 64325255864371) (lf 64325255864371)) (lf 1728667) (lf 3342661)) (node (node (lf 99516339626117) (lf 7084360466799689891884) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 1130512370469748792) (lf 1564851) (lf 1564851)) (lf 1892455) (lf 10469531676)) (node (node (lf 990895282651873428) (lf 8265096213702441074752) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681115941660810297348) (lf 936857583271591944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17248886993) (lf 6420178585559972954128)))) (node (node (node (node (lf 1335429) (lf 94567664025616) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 698136016694919176) (lf 1466531) (lf 1466531)) (node (lf 7047028807) (lf 7305793436785970806798) (lf 7047028807) (lf 7047028807)) (lf 1103514964915290292)) (node (node (lf 92919001325701) (lf 1008898685977493532) (lf 92919001325701) (lf 92919001325701)) (node (lf 90673421238059478307651620) (lf 1044920335231418382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 990909030104334484) (lf 3359007)) (node (node (lf 9346855575561) (lf 8265105202209998159902) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 90170355744804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123160269340830) (lf 3539291)) (node (node (lf 118207768879239) (lf 8265105209906579554348) (lf 118207768879239) (lf 118207768879239)) (node (lf 499757) (lf 1044943975603830854) (lf 499757) (lf 499757)) (lf 9076870068535266164902) (lf 13087637548))) (node (node (node (lf 2483134469) (lf 918813493921644560) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1130512367248523272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1495237412451287052) (lf 13959987236) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17248886969)) (node (node (lf 42332338626571) (lf 105563585773596) (lf 42332338626571) (lf 42332338626571)) (node (lf 61026184060943) (lf 114359612375060) (lf 61026184060943) (lf 61026184060943)) (lf 999917328870719638) (lf 3391789)) (node (node (lf 114358941237388) (lf 11678318638) (lf 114358941237388) (lf 114358941237388)) (node (lf 12416622745) (lf 1153011674963247140) (lf 12416622745) (lf 12416622745)) (lf 1876163) (lf 3195245)) (node (node (lf 3825410071) (lf 8265096203806836424750) (lf 3825410071) (lf 3825410071)) (node (lf 1564847) (lf 1071984265065775208) (lf 1564847) (lf 1564847)) (lf 16040943787) (lf 13690830915))) (node (node (node (lf 1006706695) (lf 1008898685709058072) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 1130493675819008012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449665551) (lf 13960249412) (lf 7449665551) (lf 7449665551)) (lf 2105569)) (node (node (lf 95118293082253) (lf 963862689837924382) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842879504) (lf 1130512368188047382) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1558297153620230170) (lf 3506491)) (node (node (lf 86321931657363) (lf 963886879764824148) (lf 86321931657363) (lf 86321931657363)) (node (lf 516157) (lf 108862053597232) (lf 516157) (lf 516157)) (lf 7852564549) (lf 3506557)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 8559928836122088685576) (lf 565315) (lf 565315)) (lf 16040943791) (lf 7822104113566684741648))) (node (node (node (lf 11208417415) (lf 112160387203096) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962452104) (lf 1098963530625744908) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14295916691) (lf 114362363183152) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 3154255887) (lf 810734799177547806) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864341) (lf 13154607172) (lf 64325255864341) (lf 64325255864341)) (lf 15101305045) (lf 3293511)) (node (node (lf 6641530511650192507012) (lf 98967589650476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466539) (lf 1130537659237564472) (lf 1466539) (lf 1466539)) (lf 7047274535) (lf 10603749406)) (node (node (lf 10551816850382935736334) (lf 123158187999296) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026937276964839618) (lf 82472767504396) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 140753462165712) (lf 86871082516496)))) (node (node (node (node (lf 1335431) (lf 8264925050528321617936) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 16845438984) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899512329) (lf 91269397528596) (lf 4899512329) (lf 4899512329)) (lf 16577781975)) (node (node (lf 756683911430455428) (lf 7527046286976412385308) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739076749) (lf 1130534357884059662) (lf 130303739076749) (lf 130303739076749)) (lf 1098999269653250196) (lf 3522847)) (node (node (lf 10035244958226898321416) (lf 810742502201393196) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16577405079) (lf 882795697320525860) (lf 16577405079) (lf 16577405079)) (lf 1153045214564942032) (lf 3473761)) (node (node (lf 14429642899) (lf 98967723868206) (lf 14429642899) (lf 14429642899)) (node (lf 12953559197) (lf 1071965573368102982) (lf 12953559197) (lf 12953559197)) (lf 1621353597059760200) (lf 107215269199936))) (node (node (node (lf 4630814725) (lf 112159850332176) (lf 4630814725) (lf 4630814725)) (node (lf 1324083581831888902) (lf 1130533257969762312) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 121510062301381) (lf 130853024677926) (lf 121510062301381) (lf 121510062301381)) (lf 135256306679992)) (node (node (lf 42334217805837) (lf 7822338307344378200092) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 1071941933398343700) (lf 96218744414351) (lf 96218744414351)) (lf 9076798001593970114710) (lf 3359023)) (node (node (lf 3422740499) (lf 105564391145536) (lf 3422740499) (lf 3422740499)) (node (lf 12416524441) (lf 1130512369261789222) (lf 12416524441) (lf 12416524441)) (lf 1892547) (lf 3285391)) (node (node (lf 3825410057) (lf 123156980039726) (lf 3825410057) (lf 3825410057)) (node (lf 70922862534705) (lf 1071986464089030764) (lf 70922862534705) (lf 70922862534705)) (lf 7315497005) (lf 1008923977362178134))) (node (node (node (lf 1543626759) (lf 783709902878392344) (lf 1543626759) (lf 1543626759)) (node (lf 101716168335497) (lf 137998104920076) (lf 101716168335497) (lf 101716168335497)) (node (lf 1504262754990080014) (lf 13960265798) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 3162371)) (node (node (lf 112710479093893) (lf 7084324430306089467934) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482931) (lf 1130533258909286422) (lf 1482931) (lf 1482931)) (lf 2056413) (lf 3408193)) (node (node (lf 117108525670547) (lf 14362673238) (lf 117108525670547) (lf 117108525670547)) (node (lf 417835) (lf 138004279394352) (lf 417835) (lf 417835)) (lf 15638241477) (lf 89619861930000)) (node (node (lf 1302683) (lf 954868679756546112) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 101164197019656) (lf 1614019) (lf 1614019)) (lf 17248936173) (lf 6420169578360718196752))) (node (node (node (lf 1122313) (lf 6346391615862070296604) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 698139315632504846) (lf 11611234443) (lf 11611234443)) (node (lf 64327135158341) (lf 936857586492817464) (lf 64327135158341) (lf 64327135158341)) (lf 3408145)) (node (node (lf 87420906365063) (lf 864777994706092062) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025196665124454420) (lf 1704091) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14832803997) (lf 3490125)) (node (node (lf 7822230220957683957892) (lf 7896071249239915102252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056363) (lf 114362363895876) (lf 2056363) (lf 2056363)) (lf 7986798631) (lf 95668786454574)) (node (node (lf 855771350710796430) (lf 14362001480) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670172895966150788) (lf 13959790604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577896691) (lf 92368640999440)))) (node (node (node (node (lf 1597587) (lf 7527082309176361648144) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 1130494775062216712) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772262603) (lf 140747421515796) (lf 15772262603) (lf 15772262603)) (lf 16577896681)) (node (node (lf 1006739467) (lf 7895990175650529263644) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 1130493676355878932) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7986667543) (lf 3309861)) (node (node (lf 1225005488064790536) (lf 954857690277511212) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1107989974287270038) (lf 1044925283906158628) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 140752589668560) (lf 3162467)) (node (node (lf 14429642887) (lf 7896071250339426730030) (lf 14429642887) (lf 14429642887)) (node (lf 864795044384964764) (lf 127557308735592) (lf 864795044384964764) (lf 864795044384964764)) (lf 15638257833) (lf 112155286896707))) (node (node (node (lf 13221568645) (lf 6346382606463792283672) (lf 13221568645) (lf 13221568645)) (node (lf 11745435815) (lf 1130537656016338952) (lf 11745435815) (lf 11745435815)) (node (lf 130305886822541) (lf 1703984) (lf 130305886822541) (lf 130305886822541)) (lf 2056427)) (node (node (lf 95117487743115) (lf 7896161312436369653788) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 16845553686) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6510272585) (lf 3211569)) (node (node (lf 7748434236364146507923) (lf 112161460944968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 1062940781927301158) (lf 106115288703129) (lf 106115288703129)) (lf 1876069) (lf 3449251)) (node (node (lf 101715094462601) (lf 7896071253637961613364) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806492703664705568816) (lf 5460866824533992112136) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 130307900154029) (lf 15033983072))) (node (node (node (lf 4765048839) (lf 95667712540696) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160357) (lf 1130512367516958732) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101206673) (lf 135253218738246) (lf 15101206673) (lf 15101206673)) (lf 3293443)) (node (node (lf 7526974222789667537028) (lf 7895981169550786134046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1990835) (lf 16845668388) (lf 1990835) (lf 1990835)) (lf 2056415) (lf 3547567)) (node (node (lf 117108525703317) (lf 7822203208151649861676) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548467) (lf 138005084799024) (lf 1548467) (lf 1548467)) (lf 15906676901) (lf 10200834072)) (node (node (lf 1279055281468424212) (lf 7896125303430559924288) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 46734412161093) (lf 140746616209416) (lf 46734412161093) (lf 46734412161093)) (lf 17248936145) (lf 7822122127965194256400))) (node (node (node (lf 9740205143286557491204) (lf 7526983236581629083676) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 738675560569667598) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135043605) (lf 1153035866970521668) (lf 64327135043605) (lf 64327135043605)) (lf 3211543)) (node (node (lf 96217938911367) (lf 8265006123018195828766) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 15838961772) (lf 101716973625493) (lf 101716973625493)) (lf 794719) (lf 3457359)) (node (node (lf 10256777027746147745798) (lf 954857684640268332) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362575925) (lf 1062957274601717828) (lf 4362575925) (lf 4362575925)) (lf 15638257863) (lf 783720904101576748)) (node (node (lf 8191210140077751713934) (lf 117661435084876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 9529851918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852433461) (lf 11275468816))))) (node (node (node (node (node (lf 1106053) (lf 7527046280379342618640) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 123159664394326) (lf 1351843) (lf 1351843)) (node (lf 4899528773) (lf 129751902421006) (lf 4899528773) (lf 4899528773)) (lf 16443547829)) (node (node (lf 92919001325703) (lf 92369446305820) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 1130512367651176462) (lf 59926672416781) (lf 59926672416781)) (lf 121510330671253) (lf 3473693)) (node (node (lf 783713206245908614) (lf 8265060166213724373022) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6936804533563976614036) (lf 17181925504) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101321431) (lf 3391835)) (node (node (lf 10671562903) (lf 112161729380396) (lf 10671562903) (lf 10671562903)) (node (lf 4094074909) (lf 1107993270875504708) (lf 4094074909) (lf 4094074909)) (lf 16577781959) (lf 107213927022636))) (node (node (node (lf 2483101701) (lf 7822284257551779889168) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 882790748243132424) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 8560181045397803286550) (lf 42336231399437) (lf 42336231399437)) (lf 17248985321)) (node (node (lf 13624270987) (lf 864776895194464284) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 882790749048438804) (lf 26941189349391) (lf 26941189349391)) (lf 122609976533143) (lf 3162411)) (node (node (lf 79724123619464) (lf 95668786495534) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542169) (lf 1098968479434702884) (lf 35737953542169) (lf 35737953542169)) (lf 1892581) (lf 3228009)) (node (node (lf 1677910037) (lf 11677532206) (lf 1677910037) (lf 1677910037)) (node (lf 1581247) (lf 138005085552756) (lf 1581247) (lf 1581247)) (lf 7449976939) (lf 954875276826345539))) (node (node (node (lf 13221666949) (lf 86871619387416) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774343) (lf 698140415009931276) (lf 127004935774343) (lf 127004935774343)) (node (lf 8707854109071898083468) (lf 107764488110136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 208914994790460)) (node (node (lf 86321394720901) (lf 783718704742776862) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189365777) (lf 1130504671606538262) (lf 26941189365777) (lf 26941189365777)) (lf 5704851481) (lf 3424565)) (node (node (lf 46732801155093) (lf 963882481718313036) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 138001057775664) (lf 12953526441) (lf 12953526441)) (lf 7852630117) (lf 3416479)) (node (node (lf 828746454143238280) (lf 12080185396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922748) (lf 78074452492296) (lf 140750441922748) (lf 140750441922748)) (lf 1957999) (lf 6641512492847125954576))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (node (lf 1044928033423917192) (lf 1130533258238197772) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5704933395) (lf 140753058660456) (lf 5704933395) (lf 5704933395)) (lf 3178761)) (node (node (lf 1171471) (lf 8264925058224903012382) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 2056240) (lf 64324987412517) (lf 64324987412517)) (lf 2056395) (lf 3162439)) (node (node (lf 117108525670533) (lf 810742495758942252) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 114361558589496) (lf 1564843) (lf 1564843)) (lf 7449944167) (lf 774708756708950046)) (node (node (lf 990895282651873420) (lf 116561118134336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115943859833552900) (lf 1044949471886901256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 140753462198504) (lf 6641539514444890226704)))) (node (node (node (node (lf 1597573) (lf 783705504831881232) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1130481580922486792) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 8560172033800502018062) (lf 4899528713) (lf 4899528713)) (lf 1684411689229664342)) (node (node (lf 92919001391241) (lf 11275567132) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307651596) (lf 1130531059349127182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1098999269653364884) (lf 3408159)) (node (node (lf 26939175854093) (lf 117658348077086) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424645268) (lf 137999715532836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1843297) (lf 3318163)) (node (node (lf 14429659287) (lf 117659287601196) (lf 14429659287) (lf 14429659287)) (node (lf 499741) (lf 1130531063107223622) (lf 499741) (lf 499741)) (lf 1908841) (lf 107214061240366))) (node (node (node (lf 4630618117) (lf 954842291477479440) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 114359612276744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1495254455082893324) (lf 129753378816036) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 140753999134952)) (node (node (lf 24740957921293) (lf 954848888547246108) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 1044920335634071572) (lf 61026049777679) (lf 61026049777679)) (lf 1108007568553951382) (lf 3457325)) (node (node (lf 114358941237384) (lf 98967321378868) (lf 114358941237384) (lf 114358941237384)) (node (lf 1515701) (lf 91269867372582) (lf 1515701) (lf 1515701)) (lf 1876131) (lf 3244397)) (node (node (lf 31337759285257) (lf 116559910174766) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564831) (lf 1130534363923857512) (lf 1564831) (lf 1564831)) (lf 9224444023324234301610) (lf 963886881576763476))) (node (node (node (lf 1543577607) (lf 11275534360) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335525) (lf 747682759690207244) (lf 101716168335525) (lf 101716168335525)) (node (lf 1504262754990112838) (lf 127556503011396) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 2105537)) (node (node (lf 112710479126669) (lf 1008898686111711262) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369129474381430800) (lf 114359612391446) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1827037) (lf 3522875)) (node (node (lf 99516071190675) (lf 1008922876038611028) (lf 99516071190675) (lf 99516071190675)) (node (lf 499763) (lf 138001997414448) (lf 499763) (lf 499763)) (lf 7852564517) (lf 3539325)) (node (node (lf 237595) (lf 117659824472116) (lf 237595) (lf 237595)) (node (lf 581699) (lf 81372987424776) (lf 581699) (lf 581699)) (lf 16040911023) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 116558433779736) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 1130537656284774412) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 1044942872669356080) (lf 16309215443) (lf 16309215443)) (lf 3326217)) (node (node (lf 3154370575) (lf 7822230222052832739358) (lf 3154370575) (lf 3154370575)) (node (lf 64324987297813) (lf 16845930564) (lf 64324987297813) (lf 64324987297813)) (lf 15101305037) (lf 3375437)) (node (node (lf 7822122132367603810436) (lf 864785691287486508) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466523) (lf 1130538758749208632) (lf 1466523) (lf 1466523)) (lf 7449927751) (lf 94569275613228)) (node (node (lf 10551960965571011592206) (lf 13690830920) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 954875284410613892) (lf 90169349013516) (lf 954875284410613892) (lf 954875284410613892)) (lf 140753327947984) (lf 774711504548495376)))) (node (node (node (node (lf 1597575) (lf 95667175669776) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 738675560167014408) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 9932505108) (lf 57729259970569) (lf 57729259970569)) (lf 2023655)) (node (node (lf 756688309476966532) (lf 7895981168451274506268) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884109) (lf 698140415546802196) (lf 130304812884109) (lf 130304812884109)) (lf 1761367) (lf 3178789)) (node (node (lf 1224988445433233416) (lf 864785697729937452) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16577257623) (lf 1130511269615927332) (lf 16577257623) (lf 16577257623)) (lf 123709958095056) (lf 3490145)) (node (node (lf 10671546503) (lf 864786790799114286) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 1130534361642156102) (lf 12685058221) (lf 12685058221)) (lf 197919140266056) (lf 918839882200670272))) (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (node (lf 1324114368627269666) (lf 1071941932593037320) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 130306155323589) (lf 12348489776) (lf 130306155323589) (lf 130306155323589)) (lf 140753999036600)) (node (node (lf 80999653353768227677749252) (lf 7896125283639350624284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 1098963531162615828) (lf 131403384938639) (lf 131403384938639)) (lf 6510272597) (lf 3457327)) (node (node (lf 10134659219) (lf 963875884648546368) (lf 10134659219) (lf 10134659219)) (node (lf 1515689) (lf 114360350629926) (lf 1515689) (lf 1515689)) (lf 1892515) (lf 3482023)) (node (node (lf 10330428896601853558792) (lf 864790089333997620) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806208975238779568176) (lf 1099008061853302892) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 13429720636300764741676) (lf 14362001475))) (node (node (node (lf 2617368583) (lf 7822203197156533583896) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160359) (lf 828747552983023628) (lf 128105521160359) (lf 128105521160359)) (node (lf 15101206733) (lf 127556637229126) (lf 15101206733) (lf 15101206733)) (lf 3187075)) (node (node (lf 112711552835717) (lf 774706002158518302) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 1098963531296833558) (lf 12148170899) (lf 12148170899)) (lf 1810587) (lf 3473729)) (node (node (lf 117110136283283) (lf 15033761888) (lf 117110136283283) (lf 117110136283283)) (node (lf 352283) (lf 129752774836272) (lf 352283) (lf 352283)) (lf 15638241445) (lf 107212047974416)) (node (node (lf 1269907) (lf 963875879145504832) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 107761266884616) (lf 1630403) (lf 1630403)) (lf 16040960209) (lf 6641530507245635469328))) (node (node (node (lf 40133852274697) (lf 6641539521041959993372) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 698140415144149006) (lf 15772000427) (lf 15772000427)) (node (lf 7852433477) (lf 8560181064089500958776) (lf 7852433477) (lf 7852433477)) (lf 3457297)) (node (node (lf 96216999387271) (lf 7527136360068471586846) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593222676) (lf 2056400) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14832738461) (lf 3539277)) (node (node (lf 7822230220957885309060) (lf 8265006130714777223212) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056347) (lf 138002669535300) (lf 2056347) (lf 2056347)) (lf 6912794663) (lf 11275624520)) (node (node (lf 999886538786652302) (lf 15033172040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 129751768203276) (lf 1630279) (lf 1630279)) (lf 9224480056519836713138) (lf 918826692624613392)))) (node (node (node (node (lf 7158066364012550996100) (lf 7822230214356251344912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 85221278351368) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758980235) (lf 8560027921910960783380) (lf 13758980235) (lf 13758980235)) (lf 16577896633)) (node (node (lf 2885787659) (lf 8264925057125391384604) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674252) (lf 747682760227078164) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 47834326425623) (lf 3326245)) (node (node (lf 79724190736521) (lf 963864889532268588) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107986675349635222) (lf 1062939682415673380) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 140752589652176) (lf 3195235)) (node (node (lf 7895918115861830975622) (lf 8265006131814288850990) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 138004280246376) (lf 1564735) (lf 1564735)) (lf 1908965) (lf 112163272884296))) (node (node (node (lf 10000375941) (lf 7526974227183351070744) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 1107970729612066824) (lf 96218610196615) (lf 96218610196615)) (node (lf 8707854109071898132676) (lf 15570108464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8658002029)) (node (node (lf 112709673787531) (lf 116558702215196) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260750) (lf 738675561106538518) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6510272537) (lf 3244337)) (node (node (lf 1220629) (lf 116559507521608) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 1071947981182058534) (lf 12953526453) (lf 12953526453)) (lf 7315726437) (lf 3187075)) (node (node (lf 101715094446217) (lf 8265006135112823734324) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664571351088) (lf 76974940848136) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 15906676941) (lf 5756068777307456864272))) (node (node (node (lf 9597689991) (lf 98966247473176) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 114359612309516) (lf 128104447385737) (lf 128104447385737)) (node (lf 123159329734800) (lf 140750776959046) (lf 123159329734800) (lf 123159329734800)) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 8264916051025648255006) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308920467) (lf 11141341222) (lf 16308920467) (lf 16308920467)) (lf 1826971) (lf 3195205)) (node (node (lf 99516071190661) (lf 7895990184446622285868) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548459) (lf 882806692436803640) (lf 1548459) (lf 1548459)) (lf 16443547845) (lf 10201096216)) (node (node (lf 1279055281468424204) (lf 8265060184905422045248) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 55531042086981) (lf 882780298319101960) (lf 55531042086981) (lf 55531042086981)) (lf 17248919785) (lf 85771570872336))) (node (node (node (lf 9740205143287027277830) (lf 7822131141761518780444) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 747682759824424974) (lf 1417261) (lf 1417261)) (node (lf 12544308434414017740820) (lf 9445795923012080205892) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3424537)) (node (node (lf 6420178585566483398790) (lf 105563719991326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 15973179502) (lf 134702591025317) (lf 134702591025317)) (lf 6510338079) (lf 3539279)) (node (node (lf 87421443301523) (lf 963864884029227052) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575917) (lf 1130533261996294212) (lf 4362575917) (lf 4362575917)) (lf 15638257831) (lf 783720897659125804)) (node (node (lf 303139) (lf 123158993305676) (lf 303139) (lf 303139)) (node (lf 126458200121538) (lf 101164599672846) (lf 126458200121538) (lf 126458200121538)) (lf 16443662549) (lf 6420241635954756255760))))))
set_option maxRecDepth 524288 in
private def p24227 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36be0328d878b0633c265dc55b1b0d1b361d68cba8d131a241ac87190d9936b617081729b5713442554d21883e110a68ac20105563482669c0331a2a334c6b74d1f9a3e16526d4c3af03e9356627b8d588e031d1c3804d6f879a150c6b74da78d4e0eda6d0c3cf1b4135360388cdc890f121c6a643e5879a0f926d2c2010475368e086807a9b43126c1fe4d75840235d26cfc56d1b01365e05284ea8e57150c2b385928cdf19bc3958592894b1cac33741bf837e365a251c4a509453676279848e9b3715f4201c3d700ca100a396c7410e5936361438549085236326ccc6a105990b3e10082ce9b2f00e404b46c98ea21b241ac45a38b4614ea6c0c2011b01365630c831e892b06e404b44918922134424a4d938c3212c21f9c3d507e5364627a81e28d770db415c42cf84720b3c350c6bb0d41363e1af82b89b0f0f546c34d8d8b4e16da6c5c30102e1362623684ea8a6b14d429b801e9af70f3c6b68d251af61bb26c3c043087a0fc2251c4a309d51ce602985728e3f1d0438f852481031cfc39c407f80fe00040404d858d061a3a6c1c27b06f115d61008575047534961008577047506a610081a91a4a01fa6c0c2a9047135fe15281089afb00fc6894573879e15cc24c83fc9af71c3c3524d798a7e16526bbc6e70e4535d6155823889670f342a6847707c912c625884d9096533960388ce49ae711a42574d718bea157c29d4d6f88f20f92654c3d5195135b62b984a107f919b66a980530e5201f4190c70f0cd90c7e18f8365064100c60ff80309ad308046b44d6b800e067a6b4c56d00b208ea1ffc3d707fd0c3e0358402861b0c3c1ae830c9acf062428584ae9acb057427a848e9ac70e0c1c689649ac3192c4ab4d5f836a06c460c4d5d840e01041144d5b826e05b26acc019018632ba6abc0b31a1e16d41478d558e961abe39b86ae8d671b743594d538ad616526a8c26f0565353e2b182309a9b120c2754d4b8146036a6a4c3ad0631351e09b819e9a8b193428e4d438de21d1c37d472b8da21caa10ac1ff005a0a2410a4d41826e05ca34fc59503fe0a24016869e868f0d1c69fc64f013534f605180de9a77055469d451f868e026a28ec51f099e1472367c3590dba1b3a69dc4f50779079e0e981e69a730d1c1e04d378a12145a69ac1d903a60372699c46b0bed34c61058275003d34be1d483c09a5b0f3c02e83fc9a570b541bc4d2986c20dcc14c4d278412161429d4d258476348e08386668e7701ec34cc6990e8219a2393c7270d7f1cec35f4d218b2608e468fc1070e451aee39f86ba9a3b2db41748ab89a370e041dc43e3879a0f8a373c73f0dcd34660ff82149a2f0184049403185d2151401882169a2b150c20985949a2704dc0b740e5883610b2070c0e100120392655c3af195534460e883a501de07ca32dc3a10cb5343e1c685b50c890f2e1c184fb03f314441dd87170e321b620eec1d503f105de0e7847b03b905c60b8800b02ed0f26103803b0ac20bfc12d822e81370f2c1ad83c88133026c00380989a1b011c1f7401d88e2007400984af095a161c2014d0b814a10cc06f440580de101233fc73d0cfd10161eb84a90b0e1012684c55507d912160298113090a30ea683c545042912160898051009633946184481890212142754d0585ba0de2681c4f30885340630486348e070b5418d465b87060eea265c65b0e06132a67fc3d5040e012400f4cfd99f6165254aca95152613aa67dccf70e4933e62b1804907e11b8e38786e299ef1d0434c4cf58afa33c2679c13906f11a7e39582150cbf197c34f40a983b202a2200c3d7080133c61eb840299df160c674c58b057533961eb8ce88ccb1a5428886650e351a36672868c99db1144675c6610d2133a62c58402992713c46494ce787360792672c7510e21338e0b38155003d338613982be83cb13d40f24cdf87ae101266ec3d70b16101266cc1d319b11cd61ca83c68dc31b84338c73b0ce11be63a886f88cf71cd433d472f8e761cba36fc7410dbd1bf634187128cc3198437e46ad8e8e1ab266dc7450e25336627b839503cd335e371870f0d39325627b8c9499ab1b1c39e868499a71b7c3a0872499a307540ec8100999f1b1c39e8748999b09cc15d4ccb8cc61d32664c0ab0b623302663c39307810cf619e8c9885870c8c1b682c2998b03540f34cc3841608341bc4cc184e60a7a65fc05f012a00240804c8f996a0ee2353c6d50d071d1c34146578cae1a9c138475784320e5c14c41fb81fa07ea362c2f30daa1d1c36247558eae1d5400f42a1871a323a111c0d704460a8265ec13f0bf2123a65dc2d5197309cc1cb8378996f073c0ee4cb58e8a1b52659c3991963056c1de4caf83ce078c1cc8172995b0cd40e44cab83aa061c0fc4ca98abe0fca083c73f0d4104160828011020d1b6e33286da8e3b195c38e8524994f0cd4043818b03911ade39b86b68d6b1d4435a4ca5826e007a651c1d503f53286234848e8e8b1d1c3a24c9f8da632763a8868c8d271c643494c9b81560a7a19dc33b19330e441e04c97872e0a6a64ac1d301b2324e1cd81e699230e841c081cf058a0eec05786d903be198e3318688991f073c05781df191b0464645c6830e8e19d21dfc4fd0a2107960e9815d03c90ef60e981e4869b0efc1a683bc9913073c1c081dc990f074427f83a303e132162d7837309d5) (q (ReplayFast.packedGroup 6 0x106c2174eb78492352275ac5c10b7614ea6e9c3a71ba53ace1c485fd0c853ac61cd80cd03c205340ac8083011e34c47474eaf88361b0a05ec0c9017a007a756c2d506153aae26d84429d5311740984ea7996a190a752c55b07e51aa6354874c8487090c18c4ea3996a1912750c48f09c2110a73cc64d1cf13a7e20d842a9d3b192473c4e9b82c6123a74cc4f10bee0ef401f80c1029a007a667c389199e190a74bc55f07e13a461cd8e909d2b11b409e4e93849203dc15c4e9189e2392a747c0cd03c20a7c14c81591d1b15741174e8b871e3a262d886449d0f056c1854e8584320c22741c3931cbd3a0623484ac9cff17e41854e7d819a078273dc64f1ce532be1a48cae9cf3117428e4e778836114a73ac163061539ce1a4809a9ce3017c0844e6f8b86034414f4ceb99d6114a736c3a706660f02735c509195539a61d38333078939661d88e589ccf161c1ff4e65828632da667cccf05e5398e0b483bc9cc30cfc04d4e5f87520f1a72ec5070a31396e72a842c9cb303e46624e5789da146272ac6f30d0d394e2c384029ca31b443a64e4f87b213aa726c74b0de610ba725c0cd03cd32660238d1486530e9c1948c989c930ccc04d4e47866632ba722c23d0571390e27881e69c8301bc2004e3f816603a41638e3d83e638ee08c8e398cee1a4271bc5511bf138d60dc8d469c0b01340888078806706bc019869900fd335e01a8e0519ae12ca652c067194938ce6fc81130e7538c601381130e76387a717c07d090a01fa716c07b06421ca46a94e2b80d6361a2a6c47d0a991b2e33086ca8ea301a43a84e298ada1652713c56d009a389633381071b49379e01284151bcd084617482109c2b158c70a44478aa2111a711c50b194537862b180491bc1388602183ee894f129c66f4e1f8a8a37e270ec56300920fd270dcdbf00f538662b58411004e385e2a28e1284fb09f41bc4dbf864236fa67ec5450ace33f46fc466f8cde368e011804d1b45385602483f29c2719bc03d4e118a86383a244c04709111c6602187189c1f0f941f184631c1b10bc37986ca9aeb15c46ba470f8ae21c3a702c2eb1c09382e0378cf49c1315441f14e078afa0c3a6ffc571004604346ff4e058a9e085a701c41d0b5d380616a831c9bff0abc6fec07b1a4608e26fdc58b049937e601682831a3100ce01982e9042d37de02c8da49beb33ec2904deb806a10246f582169be70b541d6831c8e4f0b3439385209be30e5c6604def830604f26f6c061037a025a6f5ccf70e4a354a6f4c0350aa2379c17486e50cbe085a6f3c47907c90b3e02b82a90ada0b3a6f2c5511a32335c1f24de399fa1c1a6f0c24d045e1b341164ddf8ac608ba3f5c8310f9205ec3f54ddd86ce0a7a375c5630459132e02d849b09961baa6edc03b0451376667b87250b21375e01e80949b5b056c1cc84f70779111e01a83e5042e11cc6d644418882134c2234dd58b8617a23a8c2b70ea136861d7831c80b7016c6d04dd386620f026e8c27b0a75373e09e801e9b9b0eac1e34dcb8c12122a370c549013a00bc14380b90dc20f8a6e4c35f03cd371e1d483c49b8b1b7c6e1c7250a4137062d5870c9b7f1ca4290415782ae04f26dec5410b2915362a683e4919721244a0817b119536ee2a187409b7300f46dbc55507e136ce1ca83bc8b33082400f859785b604f2290c5990a42165a654c50903ed12262448ca89b5301942004d9f883e02a26bdcb19163613aa161c3ad058535b66b6854300661c9436f83e49ae3015c6cf4d6f8ada08e26b6c5430b25355e31c85f50c6d34562ad83f09a0f02ec00f4cc58a12328a657c6510135321627881e28ea31614126467b8a7e1642002c67b000919b6208866c8797192c1e5474783a632ba3a0c56d1a291cfe2b685968e7b07546d44737871a355a390c63d19091c661ea8db28e2f01346cf470f80a23602386c3d51ae11c2e02e8d7a8e130f3c6b6470783fe341a0f6c1d103d907ce0e881f28e0b13dc662421383fe084a108c1ff0421085e0ff821683bf073c0ef43e7879a0f9a0f8c1d103e107be0e881ee846b080411a43fd879e0ff211cc201047108de100823683f70ec40fd46dd882635ba34ac6dd0d291a2e36e868a8cf31b7433c46a98e321aa237ac7190e2d1b4638c86f484e31b44138465d8e1e1972376c70f0dd91bce39b86f28cef1cdc33b46c78e7a1b1a32cc7470cb10d663a383588de31d1c37846c38ea21b0a169c74105a5195639f86548a4b1c8429244cd8e1a1332365c70909991b0e38284cc8d531c2c26646598e0e13321acc6cb06b10b4e36182d284e31aa413840058cb2001232ac6550009197632e80049b23074c6c84d4f8b060ffa692c05d1a491ce62078738861f0f5c1874d33840e353a688c63b1a6508562a582149a1b14146884d0987aa3432663c3a9198d324e1ea8d088bef074c649413d83ae04f2210c63b0bed09f6105827c849b082412643d987b210820f0c1d303c1078e0e981e283d3074c0f44231840e08c2117c207045d08ae103822a845b081c11643ef87aa0fba1fac3d507e916be31e85ae8453081c11441f783aa07da0fec1d503f907d60ea81f49b6b0e3c32143f187aa0fc21f6c3d507d933e61ea8cf89b6710e41f84db186da0d9c18d4d1f82fe007a151c41319a508ee2b682011a3e08ea14ec29d06be0a8a6b7c0331add) (ReplayFast.packedGroup 6 0x14be57e836106e60a7c26b84e903b2075c2298cff088a081c00f8523041e00b41b48f0d05761bea229c02d06c20dcc14f81d706d2076429784530f021e7c15d82090f1a007a3cfc78103ae07643be879f0df62ed458f82ab167a082400f8f071e1e2eaa37dc77d03b2075408481d703b21da4104801f07aa1bea3cfc77d03b207545348789855a042452147818f0235b453244538a5e00b41b08373053e13a40eb836909ae076422283d5003e082415d87670ed21df43c0845314c91e061418287163d1da63b482ad05522cfa3b4c4e909be135c2728a7f05562a523b3c1d903aa0422297c02d06c20dcc14f84e903ae0da426b81d903aa2d5c5298b5b161a14bc144844507aa007c10482bb165e1df41578109150100b61b08373053e13a40eb84d703b207540168b5714a6148c58682890a5e11141ea801f041214dc3b38b2f19e208545a686970aee01740838239054a04240778a808a5f2c3414481d703b21e242148b4907aa007c29783f08a47294c5ab836106e60a7c27481d709ae07641038cff05fe007c2228b4907ae10a45a6879f0812102c5a9825f143d114e5278a4314960aa4142877c85ff075c0ec8522805b0bfc1b08373053e00b40eb81d908a60a141438a4b040e007c52f828707ae296c0ec81d7050a292c67f8a5909ae13a42228a4f06e60da43b482b914860aa42da87908ed301742bb8427141200a420586ff83b207540848cd1054a042c6fe46ed9a4601ea291c22d040e14b400f445386c20dcc14f802d05fe148c26b84e9088a1bb43c48a9101ce171c0eb836903b207543c08ba1040e007c29687690ee208c4282841b0676114c3c286ff07461a540f94ba183ae07645d0801f15621dc25d0c76f1563176c133478b87460ee23c4c1d703b21e243c5801e9523297c2148b748f03109c57a46ed86e6075c1b481d903aa0ae43be86fb003e1d9c37687888df707543c587690ddb03bc54184291485148e1b08373053e07640eb83d5003e14bc67f82ff005a13a41b484d707e2110c37d876f0a46293c2ed8267084e3bf43768a428df707640eb8cff15b51bb6154877c8a4707640eb83d5003e1dbc29783f1084607543b38cff06d2152c10a869b19ee1cbc39285db04ce109c77e877d01de16dc54685230b21109e0918cd085ff0d841b9829f005a13a40eb84d703b2299459e82ff003e081c2978537163e1bb45be8cf117220fc422184270d4633dc70f8f108ddb2cf41038b1f14ca14dc71b8697020e109c6788b90884f07640ea857700ba109a17fc36106e60a7c0168b3d14ca171c0ec81d507aa0f5c5be8b91005e15dc02e82ff163e0a0c2a88d190dda1a5a17fcb3d07ae2e4402e857707aa2df4017852d03b20754116823105fe2eac12f8a330226102c03d86670ddb041c213cd81047235fc54842ff967a0f5c5c8805d0aee0f545be802f06e607340e983690812150c17f8ab10dc61bb41f283e307fa109c23185010cb21bec22980e705520ae43b080b50f012ac602e857703b207543528d7104722a441528ba10a9b048c07f42ff87aa2df41eb8b910812163c59e805d005e28cc135811305fa0bfc03d8ab1176e19a436f854c805b075c0ec8209003e0f541eb852d005a29945be8b91005e3c5458f822d04a2094c5198bab0226105c029856b1e2f150c7094f1585062e847838f118bb62eaa787c3d516fa1544141802f07ae2e443b882591466102c7884f0787ae2e441ea8f0716f900b626b84e907aa11141eb8f0d050a152c3c5802d14b2296c01a8f0f14c215ac2048de29e1f135c27483d5088a0a143c5802d0bb6297a016c3d5005a10a45ba8f0f1e27176c5bc4f1180a638ca787c28507ae0f545b8854b0ad637643834f0d8a5a0f5c1ea8f0d050e1e2c2148b1516e208b41288253144e2de420887869e1b075c0e98a5914b6292c2a4822d049e09441298a5714122984014841700a615ac2c987250e521b7c19083e500fa11cc0d081af02de2912785ca6914ca14fc1b08373053e294c0eb836903b2293c15d82ab0efa0a14525820719fe007c52c83d714b6017420487408efb075c0ec87810efa007a6b6c285149511f60858cd0845707640eb8cff14b2008401d80451412291420b8d6d0b2611f43948a6d0642158478481af14ae093c1154f0983b2075403f8e05021604045214f0788121e1a115c2ff04553c1605a81de9e0708f419a826a8683058c1a081c69e0316e42df853a9cab02d40ef8e55085d3bfe2858619033612ba77ec20b04120ae20c9c1930332007a77dc279057d3be61d7850b0336077277bc4fb13d53bd61d7818703e93bce285818903ed3bc6285818903b93bbe1d7819703e93bb627e8eeb9dc63ba637e85109dcf19e438d4ee581aa07a2771c38b015e077a770c4ff11fd10c623a84309c9b393475e4edb86fe0b1476d4edf811e04c2160c56104610af6160836705793b760ae8d909cff0e6473f4edb84de0a3a76cc4630d853b5e11e831e9dab05742464ed389e232ca768c0cf03c53b3e32685189d9b0ea415d42f38bfa0bca765c03901293b261d48395069219441e24cdd880a337418d4ec781560a2a73fc15b03c11a4e09f8e7e85671a4c15946b98aba08aa349c6930d713b16324809a9d8713b472e4ec1847a0aea75fc0cf19b13af62da86469d77158431a4eb9811e0d2c2d2826c885f))) (q (ReplayFast.packedGroup 6 0x2824508802f1c6e0f942598a1708e628ec022830502e919566e1856d0ad6075c0ec86df19ee1b742908729064218745048a2b1436284471b8209142e01141eb801e8c3b00a40da8e2f1e1117c62d58d268a97150c2a28b4900922c3229fc5690b2914d62ad852f886e0fc2291c05308fb06d403e447983ae076429a436f950211345ad422b889a2a020ffc5e1000501e634c80788007000c57240b7816225ea001c00315f900b602781a300f1000e016836106e60a7c115800303fe139426b803d007212342748445016e0a1c23e8429130611e41b78d87155111f601e852316ea361c5b88f130a9615ac206869e8173027408780b886df13a426b83db080e11144bd41ff8006284a0a0caf108122be205bc02109d2135c504803d007600e42228a590f02292c05b8a610bb62a445228a5909ae13942468479130502de2a4870719ee1c946c38a5b0812354a001ca49045600b4010836106e60a7c089800308fa014c05b8141151a1d9c15282b7167215dc11c86ff0d46102c67b8b79042a012458e414180a614fc2088e2c816f014c1e78113050e008404e852f06de2de40248047163a2abc0ff82150d2e1a6c34e86550ce20c8405b814100f10dbe089840b06dd14be29f84110ad619ba23ec0211b0e044c1438b8d08fa19a435186bd059a0a94297804715521d9c5428d711c0a2ccc0d181af159615d61888b628a5f13a426b844516e210a420b897a88fb14fc27481d709be135c27281d90dbe33dc10a8d7b19fe2dc4214841707c5000e115802d08fa152c6fc869b0ce2044c14380210a5e02e40018e330bb6044c143807506c20dcc14f84e909ae110c403812b1c5615362078b888a5f00842a680470a9637e434e83210bb62ab40d88e2f1c0a103c5448e2b171111f61158113050e00b4010836106e60a7c27481d709ae0764297847d0be233fc022821f04ba111433586c108522d7c5988aa7035e014403c8667020e15d430e8b868d83074c44a896909ae13943608149091a260a360caa7082a25ea335c4d709d211140e984e5092615344b48895130617f40a48ab68be301d4131862b0cd62c9a23ec22b0be211f2335c63f0bb22cb22f8c28704560d841b9829f09d2075c26b81d919fe111448d854d8bb62a42297c113050e01d4115836106e60a7c29787510fde176c095452f84a608ac23ec5db18590dbe21486e084570dcc1b4822b057e0a940168361053e07640ea836f0a5e008423e854d141200f401d8a590f02292c2a482cd1a3215be67b86bc8a9b0a1c16686bd0e5a33dc6c682150a47148c024803d142d148e513803b162911f627484d714d228dc143803d088a2e04214891b0116201a1b7c37306d208ac15d82bf054a00b401085230f020dbc2a58d190d361afc166837306d211f415f452386e60da411582bb057e00b41b0829f09d2075c26b81d903aa33fc22285230a5f042c0804523808a07640eb8cff054a0084291852f0ade153414382cd0d7a1b0439683211b1a01e455381a3035e168e564831116bd153652c840b0a9915be0ec81d719fe01ec334866b0dbe1afc166828714b229142a48de68a5f0a945348b81050e10a448d8253175a105c393452383b2075c67f80530a9a14bc2918b948a9b148c52d452f850e0b3435e872d1b1a2dc4291c58b061d0dbe01084e909be135c272878114962c8c089836f059a1af4360872d0642363458a804715360bfc03c80530a450bfe0d781a316220c4455f422b84560bfc56d4523861e35ea1b7c5650b1615fc58c8b1d00a614fc2088e1285ff0bfc1158aff0f02085434d86bf07ce07640ea810914f10bfe17f836106e60a7c016822b15fe1e0426b84df09d213943908021149628242a58d190d2e041c291836f149e01446ba436f8b4e292c2a580211a3233dc392869d06421a5c0ff800d001e14bc530857f04ae295c1b78a59079a153438e85f10b4515362b78a5b1c0e290c0da8e0486df295c525836106de011c522830705d225b2297c5670832164a291c36106e60a7c0ec81d50f12244a17fc2ff1491114e0ec81d50a990bfe26b84e9005a00f4222836106e60a7c1158aff0b4e1e040ec81d505fe152c10a869b0e5e1afc6c685b715220f9c2a68a8287cf0ab408782cc85ff00f40ec81d5162a10a44ad891b055a022c07f8a7c845708ac57f424f8afe0932115c4d709d207640eb8cff088a00b4022803b06c20dcc14f824f07ce29645048a450a920bfc527824d0aca15fc1158a6087cf0a1c1f38429130d0f9e1438a2707ce2cc4126858b0afe2dc45bc841112310f9e1558912849f011401d81d903ae33fc010821f08a60a1c1f38a27154e044c1278b31055615c402882cd0d4208e2127c1d903ae33fc127825316be2de40d78567083235e42528e2e87cf0a1c0e984290a9236344ad889512d21cc415586e307c60f9c0a48a9f1422094c20b8aae88a7011401d81d903ae33fc52c8a09148a152417f8a4f04a629842b3822a85ff0aac2b8805104721a8c36f8de6805b0d841b9829f09d2075c1b484d703b200b42298207041e33fc17f8523003e11141eb852f0df60a1c7868a6914b2296c5278f0b05760aac530825f1412102c3c746fb87ae135c274844506e6074c1b48a65176a2df45c886fb05762cf41558791016a1d8237dc56f005e09441298a331756044c20580531e2d) (q (ReplayFast.packedGroup 6 0x38c20ddc6fb1a52000c025802f04721a94190807b0d7e0abc489877d0376105c396477d96a6105c5a442398ae235d411c870f855e2a022a6c00300d601c40258afd0a9a175c3bc870f16b62d245978a8116a6294c20b8dfe8e1f1df43878a93151a29fc6dd8a828e1f1e143338321020e1ca43c387170e1e2eb23c3cb39167e1cac598477d95fa1de420c841516f11afe546841715051536001802f16a2153420c8b9c8a9b01ac038804b0efa29845468b390a9a1afa3bec06b00de01c4025878714fe29dc52180230efa01ea3c3c0710f0a199c0838d7115bd1e166d18a488efb199c0838d688ef310dc67c477795fa175c09582cc8ee72cdc1548a888ee311345d685d717391dbe2eb8b508e77010439d4767831e07123b0c6a11af51d560dc80908e77157414a822c8e5f10ec69a4721823e000a360c007006e000a35fcda31a4608d234fc043087234d234dc125006e0252338c1d703b20824038801e8cdf154401a873b1a3115be17e848e821301a408445378e423c5c5ba452f871e1912250cd0d08a7327c1dc4427826204121f3cb5308222d321e1c0711bf50cee35786d6859b1754017836106d20b343fd8b05078e192c3f942cd8baa137c26b851a84b307543f0837306d20afc3f880ef1511052e3378a608283387c2b782cc817303bc4624079855636646ba4005800a052a017c00315ca2924087811314f2017c5094003800609642e18259000601e457a81ff02822b940eb836903b200bc103855d0076097c118801f07ae02e419d87510f2a0b2c3c340b987ae07fc0eb81d908b61d443aa402f800601e457a81ff15da2b9403c8af504b22924211802f15b60a0c71b869b0ce202e42138a7884b32bd4001836106e601e41e1803b0532175c0ff814115ca0da45248aff08a60afc15d86e104b21d441f3445380762b6c141845314f2043c15684a087cf2be45248adb19fa2bfa1e1c00315ea178452481d903ae14bc00f83d7000601e457a81ff02822b941b0836907ce175c2f1853704aa09441e1869f037618741418b1d16222cb420483b50f291a7e34f87848d432c8c2268a7c8a6f0dcc0e983690576114c3b487610efa02d43c843e7949207640eb852f003e0f5c001807915ea07fc0a08ae506e60d841b4827f0532094429b83e716e2175c15d8b8108a61b0229bc5d707ae2e341b9836905762eb4229844d15190f9e1eb837306d2175c15d84530ed21e3c2048b33150a2e546b886a107cd14be001807915ea2b941b983690412175c15d84530ed21e4a0ffc55b007a14ba0a0c72f15ea01e4572837306c2050410382990ede06ec0ff8283084e082452783691dfa290c154877283ff14dc1038cf10ee21dda0a0c36106e601e43b3803b05321cbc0ff8ae50ef2292457682831c3e1a6c35f89190282361c3708aff07ce29e23bcc03b15b51d9e0ec81d70ece007a3b8c40916311d9e1eb81ff0ef21d460a08aec8e5f2be40ffc1ff15e91cb65308283163906ee0dd8a588e4f0ce40c7861906391a7e58283b515d1187627484df09ae139452d82831af5153654682a9167112d658482a914f912863ff808b1225095e41687db016a2012108c7d30fee02d43f741bb85062c5203cc37306d207640ea872f0f1a2e243cf8ba300f20aec084844d151101e63978a2f0f1a2e24029872d15ca1a7c52f81bb173a0dcc0eb836103b2082430e8299185a0a0c250825716ce01e4108801f07aa2dd420587268423014c3b3804708162dd203ccb67155a1d4403c8210894330b41418b890412075c26f84e503b21dc400f854d06220c4c25a8acf1752128448f454d985a2e240298b670a9a1d9a44ac2eb12291d9e141807b1c6619a42a88cf716ea08443b3461d8e5e06ec5ce857f0f3e0dcc1b48253049a187415f472d83ae076437d8cff0e591e7e00181bb0e5e174c5ce478d837633d457c4789836a2a8a3c0c07b1a4635d23b3c04715591d4655681af16cd1cc609387f08e5f06ec0ff8af88e5b008c0148a588e4f154471946fb804e008c52541bb80061bec2eb81ba8e4328bc20b8b74837706ec20c8a2e8df706ec20c86fa8e3b13a426f84d709ca35ec38e8b948df71bec5728a09146e285c38ec5670a8a376470f46fb8376075c0ec8cff0832104c51346e186e60da40ec81d5021233a418746c1889a2a0a35ec66b18591a8e5b8866b16291a7e0898a5e8cdf292c52d866b80a6386230ec13119a112ce02e874083772b940eb81d9037618745048a2719fe12cc50b461d95ca187452c85210226008c39483211c5e01ec0da81ab00a22d7c56483111661187657281d703a6076467f861d1496151401385210e4a1ca467b8321042e3c2417081a1035606c45238a450cab011c6ad461d8966044c0ec81d719fe36fc0118e2f00f606d40d5805116222afc1888b08896737d470f41bb83762b92180c05307f906ee6df86550c3a371401485430dba0f94259847315d206ec0898e2f00f60684180805103a62d046c58a9e860319ac0ddc1d3148a29b41808171034206ec03e804f148d19ae0e98e2f034206ac335831102e20c0456b466b86222a5a32ac61d1412288c32a85690ada28fc1898a1a8cab00bc2a181d703a61654151872514221b7c67b83e5096638dc2398a3b142e0c0402281748c3b150c0eb81d30caa165415187250e521b7c67b83210c3a) (ReplayFast.packedGroup 6 0x10401f854315fa013c03e8aad0e56175c55a407d80fa19a436f86dc80fb06c403f405389d2137c26b84e5152a052c5d1404f8e4a1ca436f8cf706420f9403d807f009e014c54b83110f11014e02982fe805b2c5455385451702159c2c987250e5233dc1908031005a168a029c147042d00ce58a8aa70aba1cec14a823105fa09aa011c01515fa008c0d48033004200a401380b903a60764071829519762c52019cafd03a6076401980530216037439780db034609fc14a86e5048e30b2029c03315fa01f4029807b0cd21b7c07f81a38846068a07fc05300f619a467b8afd03a60764071827f052a1c1c2eb8c2c80fb2bf40e981d9171210ec397812101c62a1413f8295009a2c6403d86990e0d00ce57e8007007e03fc0198423019601f436f81a38a9a02e207fc041007e001c13f80c900fa33dc3838ada80fb03fc0eb81d50cd21ba403d807d02220684578856b07fa125c668819f14ea068c53b40ff83b207540298051009a2ccc54282b701fd00ce020803f008602ac0e980e1021606bc334807b00a601440278b7115522c645998acb0a8600cc2ba41af8d461b7c0d786dd155106be0e680530ad601ec33386e7084e0ff20d4cafd03a607645a68053035e06ec03d8669064233dc39482390352038c2a58d5284732bf413f82950e0e2c320ddc1d303b206ea0d7c05315fa074c0ec810b035e008401480dd087a2d220d7c10b15fa06bc11c42478cbe1c1a0d7c10b0ad602ac0e681d3008601042a58b49161a06bc070827f0e0e1a5c34e86e70dc60ff41f1841b0a0238420d7cafd035310ec5a84023802a2bf4011810b03522d345ad8053047200840d742398e5e2d420d7c56b01562bf40e681d3008601045a48b0d16a210ec070827f0e0e1a5c34e86e70dc606ba0d4c10b15fa13a426f84d709ca04440d48239152a2e8c397800719a108e62b58afd03a608e405c8d3501c20084021804104fe2c542a28de2847315ac02980ab039a00a439587250e461b7c37381af87fa112c2248e1083532bf40e98b95171210ec397869f01c200840208b7104fe2c643958cfb0e0d008e00a81d3004608241668239172a159c0d4872b0a861c9439486df06420f9403d807f08e6013c0d08acb06222d8c0d78d7d155106a657e81d703b22dc41ea8043003e06a40258e16847302ac57e81cd03a60764029856b00f619a433383210dbe33dc373872907fa08e425984271702091c21e870704fe038a213c5010a86109c1f144b38a0202ac0e6804300822e0459185431c12109e20d8e0e84732bf4226872b0cd608e402180410d4508e605c81d303b208e406e80e302420dbe14a8c2c859b082457e81d703a607640108029004e091c0d4844d047201a400f83d50d460a54071843b16e906a627481d309be135c27281d91af606a45b8424783a607645c081a9164508e60e981d9150606a453e41bb804206ea0a5c12119a1008e00a837306d20aec0118b4d16b611340a58a80837700a40138b49161a06a621e829501c5052e0ea8b5102420412011c023002a2bfc0288afd03a607646ba874100f21a942a1827f064201ec01080e3017310ec21e8b748047005457e81d303b22ccc3358b09052a0104071843b166d005657e8003005e001c02581bb017201a400a814b0352293c011807b166e0c8439485350f0d06a600180b900d2005457e81bb029608e4033804b005e15b4123802314a6296c523842714d212cc0d4854114ae187c53642478006012c2b6802f1c4a01ea11cc003009600bc5a98a6116722eb401187808297000c003823902960b345c6414b8822153a00acafd0b56000c05c806700d206ec0258007005e175c35080151712091c152836f0006012c0dd80b900d2019c5c4814b14c2293c213856b1ade17d40838a6d0e4636f20a5c003009600bc011807b0cce041c00180b900d2012c57c8d6f15bd005600180b900d206ec00a8017005e01d457e81d31e0214ec2ae85c10472099c0a58887123202d449e46a195fa175c2c08b8915fa109c01186a1059a2ce4568870b17651a862088e1a884f29845238a4f14e21044385424781722bf42eb807503aa109a05cc1bb0172091c5c68a8514b62bf42a78dbf1b45153e5c484170ef22dc2123c24715fa153c0118a43089a29a42eb8a5e8a9f000c208804b005e386a2a6c54307c5091e546877115f902e60dd8003009600bc57e837306d21bec11c807b0cd233dc12380b907cf092415c4247971a2d3430e8707163102e605c802f048e0f9c33586a087cf2bf42eb86bc848f000c03a8267048e01b4017804b0df62bf40dd823900f6199c373866919ee00545a98b1d14c22a345688e371c6611343848b790a9e2eb45d98dc1176108e6001800707ce08e41b7c411059b1afc5ce4239971a296c5c485d70e3902e669481bb0006001c03a8afd03aa08e4166836f0a9a1afc30e8a850172244a35fc411081614d45bc454d805e06ec16684e909be01d426b84e50e621d841b78d290006012c01781d5029638c414180b915190dbe1b78b4c859b01d43bb42598bae2bf211cc02f04722bf20ddc02f000601d457e807100d6153413381bb047304ac1668258837701d400180710a9a099c1b4806b06e60ae4025800715fa175c29a81bb16722c245978a4f04722cc20ddc003009606ec5ad8bad164629a45c08239882e)))) (q (q (ReplayFast.packedGroup 6 0x17e42d886408b6f169410c82648b5311a46b242718b5209c439985b68f2b1b5436981cf04b20b443644793874a07ca3c8c7450c891e3e6d689de8f1b075c16b8cb88f030e3c3c08cb68e6f03f439b47899a1e3944374478782ca3b92360c0e9074a1b023c2c10517f91e066658db48efb3b6c35786868eef01b4126477382a6059400f47718d4e0eea3b7cc9f07751ba62da86e88ed30e841d188e68ec3196c3698751993a34323a0c36d06be0dcc396473b86da0d7c184473781f6007a398c14f003d1cbe16c84208da30b5c00f42b39a1a0e9415946b1858e09bc1c685b501660a3c35886d1085d1c861de872103cd1cb66618dd106f11cae16482cb12c11c8601f80de8e3b079c1de803f1a791c5e16583528e1f0b641bc470b86f2330c13b853a8e1304145fe80ed01d6239a383c22505391c1664f83b68dff0b2449546fb81d614140f941b782f206da376c16903d11bae164865a856f13d415b46e9816610ba147c5b5051d1b9608280ed17f91b8e13b8e028dc31b6c1dc46dd8bf21242360c50303e51afe1d181f281b30e6c06c829e86a70e0c68787370e9e0d4c36d83ba8d7b0ebc1bc46a584ee16ba351c69501711a861d086cd136910ee1cc843a8d3b140c0f8469982c61242337c5b10f7a1ee416482cb002a26d44c885bb0b8219ba34bc2c90596255c4da899104321a4e1398c968ce314ec333824b0635199e30986668cdf14d41b281a8851f02cc147466d85aa3682335c61d0bcd19a62fc86468ccf185c29d465f87320ef2158c0ed0561195e1cb82250c3f09cc14d461d8b9a173c29d45a38c3218da2c9c3a51c7d15d60d18eb08053102401445518716395223ec05108f9148e20785228a9f15446f5454d801235622a5c4691da9150e1cc8e868a6f0e1c7324535872e3a12274c0351bc90b4e10282d284e3080c13844e58406195a25ac38b1e0912ce1c781de894f019434d4479806a3822225c583094d11260308e34888f0e3475e443d8736392a21dc4f51cc5109e1d58cc487fb074c38241fb83aa07ea1f1c39503c90dbe02486ea86d30124699430187563bc217fc5090a310b3667c8cbb05310ade1de81e70146338a14ac16703d109661c786830e8a32dc3498db4848f0e3c65b4239847a3522115c6130c2e3c020e6c4ef08ae14520ddc37f05960eda0d7c39b1d3106a60a5853b0c760b6465c41a3819a39fa0a5c2410b9e333204ec0cf1db901362d2804c805707cc71c811a800b0274015800481ff140c0bd81f081b70eb472240b98836133203fc6091d3501f60c383af063101ee1b6835d04320a6a029c4f703cd013e05881de809b03341cd821906861d5c136836d010a022c18381531a6100be10c826c805b15642f840298052150c336856b0a86354c01487250e461b7c37383e509760c02012c6df19ee111a010c1d703b2008200ac01514260094016805f0e4100b657e8025005a0134031808500c2019402781ff005d013e26f84e5095a0da41b982b91712014c567849b12510136360800308f2013465d8cf11712101c5ba402f95da101c578402d804a1b0457e802d0006013457a402d86e6137c1b484e503aa01940318061010a020c15c84ad124e232c03e8ac4804b2bf41b984df06d213940128003005e0194031805f00c20ae4256802d009e01fc5a68ac500f6126c418407f804a000c017836900c60dcc02f82b9009e00b403284df09ca01842568afd03aa01ec03e87f5010e1faa03ecac3055229da03dc75103fe014a027c06509be139403084ad101e1fc4409808709821f12016c0250006019426f84e500c212b41b4806306e6017c15c802f15fa174c0168769009e097c3f8402d80ca00b2027c00300ca017c1b4806306e60ae40178769009e203c40983f90c39009657e86c10049014e3b98b50809f00bc1b983610ffe1fc412f8298809b04943974033806a154468c402d969a2d6c02f822a804b074c0ec80db0b86037200acafd002a178457a402380461f1c0a287d6804705240a387be802b005420c8af88043081c020801e802b2be400a807515fa074c0ec802307ae00b40108029004e009433880b90066038c0a5836e805b008c00a8afd009a013c016805315fa0f5c33880430bae2dd2016c0150046013402783d700f619c4021803f00822d24016810b02223344541407b802a008c026804f15fa075c0ec807b19fe052c6168ba316a22cdc2a2807e80f72cc403e805116922a0c08880ff00f5052e2ad871881ff2d243b480fe809f2bf405c8007009601c40358d350296042c29a807b1662389c541404d8046005457e81d303b20f6c027804d000e012c035814b0876175c39780e3021609fc14a807b0cde2c3425a80fe82972d440a58b36809b013c57e804d00a7175c59b805100a615b412c86ff02972a2408886ed0e2d014e3b78afc809b013c2a183db00460f5c00a807506e60da415d804d165e2d445ad805100a6010413386e10e1e249a029cafd0876075c0e981d90e5e007c071810b040e09fc3378b0c809b01f43b48053009a03fc088807a81ff199c19081070e5235bc3c3405394fe014c03fc0510e8101f603a80e719a2014c08581210ace2cdc0288536809f008c1eb801500e219c401f804f02162b94088807d19a229d203ec07d00e20444029856719a501f60388d86809f005401183d70ce2) (q (ReplayFast.packedGroup 6 0x2b5e10e829c95a30874132459d8b421672567c34b1597169413541038032004c0814ac98b620a72179c38714d233541794ac58c923a0a561c2dd06352afe11e83ad19992ade246848f0c0a0fc216fc63b05be0de255ac5fd028e333a557c5c71ced2a1665b8db5027e2a12556ca6919963aca51dc327147614da554c21b011a09b2553c3550dc12a8e103820904c92a7e13b85d0953700dc06e4a9785b60c7254ac3ab07260f1a549c33706350b0613282c104d52a462818a06951b15f429d4a89875e388a53aca7501b52a162fc8ca094eb0db411c4355871e29d2171c2db04710b0601d82c085170d54171828a849b3bd40c3824d00f92a0e2ab822e95030b742ff8d1094ff18640c78a7d9b2a0f0c2584a778aae0a7253ac6830e8a32dc1768db485e705241794a7185de36d2536c6050c7129a61c38149196d29961c786830e8a12cc6648644809301246ef42f18d0a1b1c1784a618016004c0484a5f8c0a14ea50bc38f142e12ca52dc041007e0c1a52cc30b008a0c2252bc011000e037a525c4f3088a13842494115949600ec183407b865e01ec4ab8115047a0b5411c810b0b4a0994135821f1a2d01ee194807b13d9294e13c80c31b3d065e0cb8eb6949f0594113c2270619082e10582090575292e18383fd0459291616a86070c0219c2418c63d1b051ef60cb8191003d1ee62798ca08e1f18ec387478f807e01041864115865e04523c3c00702051c2627b83990f0d1b461cc81650da116de1bf83ba822b26d408a864914960b1c2db89ed00f6196c4188a4e8d2f0ebc34b41698c1213d40b445b78c9e04521fec3070ac20c2a08ac11512ae0bee2d28638822b26d438485b701361cac08a839903a617e43c7899104de10ec3dc87bd12ae291427b854d07fa0ef417d8153003e090e1d782428d7b0b5435e472b8e56294c4cf4a45948a27fa384c5b70136042c4da8a530e111e3e08a85b700f6267c4bb8a5304de29143c7416982d23282529c2c9058e25da527c6d70cee2312525c5b713212926137828a822b230c69f8a490b6e26444da8a4b058e02bc4188114949703b44da4a498b6e01ec4cf897705430b1c07682a0948f13cc21f4a45871a111c6aa828e948716942f74a3f87560cf250bc68b142d0936126831c94771a9c1dc4a3781da0462519cc8b023928be1c08145828a32da515c05f00c60ae237fc18b1d6d0f1637f893883fb0eac1e241998a1606640fe4a2789b603040544a23871e013a2dbc5b7065227b250fc59b0c6d1cbe23786110c021cba182c1c7060a18d2119c38f0465286e16a8318942f1d3c3234a13872e059406981e094230244504803903c10abe6188bfd055e310a504c037012116762ce853a92d300dc049424d8b1201a412641158966322c08a42f985f20de24b0c13f038d256e01b829887830eac1e0493d80720c32121c1970485195e2e086568d2f18640cd831c8b6f255c10c8697072e01ec08583430b4a16dc13680630126034c01c875706da0c1a376c4f50dd92316076811a90270b543ed86cd0c76204a34bc8c50d2e255c1d68273072e0864195823d053633342e982648d2f0b5416483970dfe227c10c832b07060c2418385f9027e32dc345874f0c8e16c434b492989e63a82465c0eb0a0a00aa462c32f072e01ec085883112ae08645e985b700c6024c16a8039060d221e1cb82d504b120c6439807713ed20b61c1864290270b5436683ad0c7a19c2407c60902c60c323ffc21905391fee303822106191fde2e1829c8f8b03ac71d47959b0a013a368c21f060d1ad61c0804e80f70d1403d46ab80be019c0e146a1847a0c6a337c5a50bd919063698547993a1bea2a1c3a30df5027e26884e1088901ee04f807b12ae0b541d682390316063c66e89f71322281c16583f91875083634182cb0daa0eea0f6c20d0da1027e03d809f04e60e5c0f683b512ae086414d85c3059a19bc4fb89ff188e0f743048a0483f70e5c1d88e7f1962030406984cf09aa07ec3c6801e83db01ec57381ec86a71d1474442b1999612ca119c7450d0612cc32280ab0b6237c20d4c4cf1d55027e03d8397013e074c0ad87b90f7a08cc34b89570b76170410c81a906ca0c1a119c15b03a60e0c11983bb15ce1a82119c6d50e8a19044ab409f80f60e0c461809f0d2e16c42e1864513fe1d34331804e813f0a9404f83a312220b5403e823d12ad027e1c1809f077507b657286cc80f70e0c16a807b0e560d4c32489b513220e8413781ed0d021aac2a3828f0732056c3e289fe83db26d464e86b503da244403e823305610d4e16a872b070626d44c8865b06a609bc36a89ff0d061ab42a3839902b61f1203dc2d5072e01ec0ad8543060e17e410c86ff1ac21e523facea707751e561c189b51d4e196a03dc9b5072e0b541c183a10f2a19243dc87bd11861f6c3fa891103da1a3c3418745196e04fc03d8d6083db03a436081ed140e05e430c831f1b2618dc2d283c28feb07541d78187063a199c3f5c63d04ee0de23edc397044a181c184479587420b241cb82d507060eec36a82591185151e4c88ee3118501ee1cb8219061a0c1c33485b100f509c60c28d1e813f0e5c13f86d50f2a1a0c3a284b3009e36d4322809f0a8e09c2320c397043219023b8c771196d1f1618384f7041e3b1c0f4479f82fe3a52399c3f908a11906183830d00f6) (ReplayFast.packedGroup 6 0x17c03182b90106005c02c863d0c76081c29d8557044a2d5419e87f0822700ec03c805906ea0d8c08983d50a5a08b4114869b053e15942f08b8f080e2dea089c059007602541ba84e7022608dc12ec69b024602a2089c0590076025c1b884e3040e007c11b869b0226238c0c0813c846f016401d809700f213542718229009201fc70a422996ee101c5c5411380b20dd41b18229045e157414f40798e7e2bbc089807900b221f41ba836306de39bc67c41138e7e097420c8b7b04ba081c2b1858b16760164089836e80f31cfc514856300b20dbc1ba836314621de411b405780ae01e239fc41315f6097610385571519016612e8ce500b22bca2c5c63d0c760f5c2c54253862e2b5202cc059142a1cfc12e825315f51cfe12e873f048a34ca39fc02915dd09765708059142a298c083872304ba106439f4a6384ba15b40288da48ae318f41ba836b0b0638ac15c85d084bb15c412e8afa8227158c0898a630e322e7a089cd330b062ebc13f805116aa044c03c4a8d8c7a18ec1eb8a8c8ae30164565425b881a2d9202cc05904b6094402ec37106d60c6202ccd5904a2096c02c857100b92dce2068af28ae30dac1b8857106352b4e5c5840916ed15c62b286171a651596206841316e508de38c829e846b07fc5dc405d84be2bea02cc25f00ba08d402c8b8e846b017412f8d35020e09446928b3a80b3097c128805d16aa34d40838b3b00b22b4c11a8baf0ae20aac11b4235880a355202cc63d00b237dc6ba8565046a34b45d7405d84b609441b583710632094402e8d591a51017669a810700ba36941288ae09ab30dc41b5825104b63526202831a80bb3524202825115e601745704d5584b60f5c12f863d0c76081c2c18ebb0a7535261b8836b04a2096c18d4d3584be1c8c2908afa9a6718f431d820707aa158c29d4d2d854a1742694c56b0ada2cd2691cb9303fe2e2a68fc55f1935346e327833f1b8d345e1ca81e099ff116c67ec5c30bd533ae1d184ff03f133a60758b5e99bb1b5466ac6830e8a05de0bb8db499a714241d581dc892b018401c849499a3101c6294c83819e110263ac05f012515de2bb8d2c98e731d42038c7298fb31f42038c82999718644fa4cc9827e1242661c4d90a2905d60ba8eca997313cc2454cb189da122c26c8518994313c40f44c9b89da3282645c247188736140f84c358afa0ffa618c0ef19d52ede1c38cb68a47009c291454d83a61532171c33505c507f61ca81fc8f3f05443cf486389da0bfa225c06f08950d861b980150b620d8414f486187363a3a425c84b13aa1314430484b8992130c43142df83ae0b7a424c8490992131449f48499096130c4244bb5871a190a5d9c38b03bd2ec61ad831c8f230e0c3c8480f868a203a5d6c011000e038a3d7c4bd09861eba5d5cd851911224e0a78892975313fc27d890e9747332c68740ff874603fa5d0c683096602ac1cb829f06da09625cec25909660db464d4b958746346a3c9c0e90f25162e2c5853a972313fc77441118e261442086c10d02222f1c0898be8971b214c264898096c7010c1f847c996c61f225c4c38103f12e1e03781f697030b1c4bc4b7d85920b2c4b1482f93b2130c4f346ed81662d5a06fc0190016037a09dc13b02dd180e1cc86ec82af11b40ab42d985b2180a35ec1d50d791f2641787c896f30e040ef4b759c2a11025b1c4c909861f3244dc78f1a79224e2388b629123226c44982c91121226e16582c711350c3667c83ed1a12157c186416582ca0fba5b8c8ad13c202c44154b67901a205c162882a82cb0e640b2804303c107b61cc81ed06160c24103877292270e0c3c54875840e244a332c0b110e90b5e27f866503dd032e065801e82af0b5c0ab4925874a24925b1c2d71bdd245e30583088c07180c688470b872e1c2a398c03f0e61244e1048262801b003407148e380721cc404b48c7864a0ee2088c111021e2efa43ec065007602523f2c0b3015e21f217ec1c305fa0722034c7e5118d019e03380691435204640882c5100d1fce163899c8fe31fc43f942a9855a0aa461a48c791aa238c16387e88fe724943f989168fe3244c3f847f587061fd23f0c7e111920b244634053819e014a3f2c7e511a60b243f147e5858a0b2c3f24b5f89fe0e8c5adc5110d1a07ca3f9c2c70fe52d4e268813c8fe32d4c3f8491385960b24489482f898a20ba5abc5b5071a39325a9c2c50fdd297e27a843c82eb004c00381748bff17fc52f4b51896a1a9c2db4b4d811e04ba5a4c3a312212d0614f80451d191ae61b786b91aba1102564c38f0d061d14259864501562b2259fc18b04920c7a59ec64103752ce60ae81e8966f0914135454b89ea152a599c4f503cd2cc619b823d1b62036a597c55d04611fee1a187fa965b034c0ac81e0821b2fc45e9810d17f91e1e0048786820300240038100964f00ec0484b238ab21832584c4f702b22c22171c18105c52c7e3048e74963b017c0e44b19806e070214ac4f50736034c14a4b1581d200aa588c3931cd12c362858d72961303540f14b0585b62b9257fc18703892bf61c1864495f3184423784aa870b184430a8eb486b309bc1c2835895e30e546e64aed8b860362574c3890c8d2b9619b823885cf002400c8172851b1ab41ac82e705192b7e0a18c188f2b1e5437d4adb8b8e2afa03ec23d066a01f2538ca71196d))) (q (q (ReplayFast.packedGroup 6 0x178c5c7400180c62b9c57b862d160e00040254081812600e40f44001846e016431486231ada020412a800114e62d146b58b2a800308dc6b6837506d60aec02c85690b221c940008cf704ba2c2a000c56906ea0d8c02c829900ca35b411b87250e4633dc0838d690bc629340de82011c3e346453580011ae908061008059164a2ca415585a70be61dfc38f425580ca129c1a58b90837b016456a8b21037a387c5c88a66810335b41ba836b0576016450e8267148228e451e82010ada0a942f985910eea1c9438f85e30b4e28d2025cae700c62bdc583804b010218a46b682550aca34a402c803d081a2c6c59a85910e4a1c8c67b81071c3e35c452e8a87024a10e469e408199761592025cae700c62bdc3168b070c52188c6b685950e46041c0258b451a4a2e6a025c4e309ba12ac04084e309ba12ac02c85950e4a1c8c67b810700962c6c59a8e1f1ae235a452e8a87159a049401b805f037a024a025c6e700b212642b989410aee012c1a58b0b1722097670f8a50810301641338a2d09322502031caf7160e0164311806319ca097450c8a41145a15142b482550c52354c51e87230be61264040860e84bb339420c8b070c46016456e8b0315e6151439c8d770a7d09562068a2c80c7188c12a873f00c62c0c54c8aef0ad20a8a031c00f04aa1cfc031820906ea139c1b884e3007a375c188825d1b9d35b602c85450a822ca22cace290b2a15a45a24d6b9c3e15b46ec4d5980b228641428a34949b01646ac8a4d16413566142828314cd32ee02c837506c60a6465d8b8e9aab016456e45498a9200d41428de28c5b18b45834a4d850e293269ac55f0b152e46092896894b70e045c881de87cf0c9c59d41d988d2122a033c00f075a09cc16a86cd0f1a07641b08a5b003e019c1f3414186da0d7c18340cb8506050205fc00f017e032a683c00f018e341a696c0bb02d90086007855d0be1000e00780210005346e0058d6a99d7262c262885299a30cb46f94ccf859616da3bcc7791965331e07c8ef4991f02c45f54c7f81f20ec46704c7d86fa0c9c1dc4c7b8c322c52154c0e705520aba63cc0cd053131ce1c98e6c98db0e5473641fd8c9e07f262fc3951ba52bc63278af0971f0dd45c74c5d8c9a146a2b8c64f0ae1311e07c8a88984b023c5674c238662331a5d7c3951cd12e9638983be95a703e45694ba3815604b25cfc3a107752e3e02c829a97070e2c14381de96ab01641ba836305352cee07f8c9f0f152c5619b8ed695c3192c6744ac7870233aa265c38319d50fee1fd84ca8f370e6c3cd4a8f8de61c52545c64b1059298e1d28b148f5f13d424547a5875e061c70046998c121a623cdc0cd19811b86667874f06a21b82159c0ef05650f061998d3e867f0e4419f83c08d4714140e884630d4603fa376c4f7019e07a2315c4f71da118962058bda8aa31a9c65b44df8b6a31fa1ebc5b50aa10f5638987451d650ed626f8518801f003c3d241bf88361bb200bc5070959003e0df8ae10c9e39cc00b800f0a3e025a130c3ab1c4506fe3cd81bf0c9209841da8a6316a90ed61da840d04c206fc1ea85e5189d0ed61ea826107ae312a130c1bf0c922a3a0dfcb3b04c218940df83b48c4b2a2c56341bf95c2005c0df800f1bda02541eb83d50c56189422e849109621eba545c413080e0f5c62b426195c20f5c1da8261158e101c5454ac787ae0f5456343b5876a0f5c62f83d519a12dee2848b7789e214621dac3d7076a31241ea8407188d0ed61da83d516ee101c61c4b7787ae30ea59dcb3b07ae101c62a4b3b87ae0f5463e8ae116aa2ddc59d800f002e2b841eb83d51bda06fc31586250962124428e87ae96ef2d541ea826116772cec1da8c6c96ab0f5c1ea8c79081a31ea59dc3d707aa31ca3dac3b11de11ec626783bc8f5f1ebc3da84b90f612b861ea8ae1081e2c062038bd695c32b841eb83d5082a312a570c3d717b12b4e1d88ca2958f312c2068c4e951f101c3d283d714c62a2e2098c5694c70f5c5318c550bca317a531c40707aa314c2f28c4c94c32e8c25a4a31926a288a50ac3911a3524fe1d881dc926b02c472d48e387220f1a3c0c5f9027e1e023bcc4cf19550ac62d880ab056214ba3aac5e105391cfe03181be8ae30e5472f449d8ae2308c24e8c5c8ae3126c24c8c2487cb00d41f2456f8b1218d22abc05b158d14b61c78c8f0a5d0f2611b8b82878701843aa42a5854a0aac1e18a1c846f33942b842259ac224ea103c64f1269044e49f85fd125d01e6530817280b301e402c894280f3044c03c8af3081e2852089c07900b200ec0898a830092081c2b28b8e840f01640898049080e2bba089c11300f2089411b8ad3002e18f431d8207173e155c19ec59b0a7508de089822500be2a2c19e8113044a34cc1b5806300c20dc42268ba50af208dc57d433d80f22e2c112c07900b20dd41b1822501320494579833d08122bbc1b781ff053d0cf603c811300be018c030801706d618f431d8371040e0cf41e48a8e867b2bcc31e863b040e2bec2ab853b0af21134580422586d6044c0308063002e01e431e863b06e2081c112833d171e0f262ab853b0af60c8a19ec11300c2018c1b58371046f08dc1928318844b1034112423780f21354271856504b638541e4856e844b044c0308063044a2bec2bd836b06e20c8a116c371063108961b583750226) (ReplayFast.packedGroup 6 0xc222aac011000e03722a7c6191661152622981f08a8b1a6467c880e891f0044003848e8a830b54196830a8a7f0e841628b508a7b0e8c164876f0f2514ee1d88cc488ab14041fc84548a471d4434044a78f8a1bea252c3b101f207d224dc64b093316d423c44958762003a247c509047603d40fb447d8d1a0efa0f6c019002607b2146c28d15d111e61c18ea3077508361c080af041a2eca010c273004111de1398ce100430ae46608021053110fe1a281c487e71a0c3a28a8487cb123c32a848a87933274643400f8a12331400781dc870b13c472e433d8d061d141238cbd0c850c8604781ca85df30c468642e98c32063c25842d3814600fc00742bb99460ade1ad81e6854b14c419782d50a66149c0dc417d80d6100209ac13505a619f40be42a388820da46164005848e001425942718c9a19ba007c00f194907b600781ec84d3003c385425d801e1cc212dc00f0ee5095600785fe84a7003c3de423b801e09c211bc00f070908d60078a448457003c39b4229801e1cb210bc00f0e8107ee00781fa842b003c4094213801e0ada104c00f0455081e00785f0805b003c016404d801e01320d7c00f035d06f60078eb48373003c3384193801e1872089c00f0cd5041e0078666817b003c0c9405d801e3c0202dc00f19c5014600780bc8097003c2ba4035801e1662019c00f1a6100c60078d268053003c29d401f801e007a013ccf10a620f62012c32f0e05006e00d8b0117b1006e20a840f1895003601e83ee8003006c672800f004e006c104800d00b218f4273863b09ba135427180011af615ac01485890a7614f46a987230dce016c012402989c6139c02c84dd09aa35ec01484ab13e900a602c849909362cac012c31715810006007800100360094013820900b218f431d836306e200a42af84890a760c1c0188245125d00c600780010036009c31d863d04120094014855f0a76122427184dd0b1212ac0188033093227d2019cb6505d22aaa018c04b16dd00a6007800d0002006c01282090b1e18f431d80290ab615bc29d4029800200342a2801b004e163c0148b930ad6354c39186e70c6a016c129402980b20dc41b18001061200342a2801b004a009c0148107037a15ac6a980470e4a1c8c3948cf70dce0c8410a805b15d6003c10482eb0a4629bc56c8a3d00da04dc0dc801f1a5a024a014c05906e20d8c0008309004e271a012c027001a0004583805d1aaa2bbc0188b650ad615140148d53054628943928723154a009437385568063151466b8051040e00a45cc8113006a151431d86df19ee0f94019821708e60b84306855900622e4a103c5450c7628b451e854f1aa60b8439286df19ee0f9423c803308e618342ac85b5146901460288af282271c9429f861b173501466f48cd70a8a18ec2b5854f1aa60b8439287230dbe1b9c1f2805b08e6044c55c861b0c1a15640284113957a009609b81b90072009202ecce5003501465598aa1157615a42a44027803600340288b070002003400d80270bf201642a08419081a339458d8207145a2e2c0ff8b930bba2e5c2b3867b0e4a33dc1098031850a2d3a013c209004e096c5b684130b16157c5b040278832009c104840d0826017401881130452162c69185648453157c2ac8b7e82272e9c11a8b8480bb104c206820900ba162c1e4855f046e2eea02ec00f0c7a18ec2b28b99172e157c6934031881a01642b38ce50aca2e6458d8489155619ec67d803080a333942b24027841228f42068413145a34d4514401b801a000402e802706e20dac20c840d003628b42028318804f00342c7800100b20174134836309aa0dc42718255061235b449781bd0452009c089848b19762464028805916260a145b58b69086e3262028c05905d6286458580510475009e6b6805916da28f45948b43004e38a4252847c84ab00041b8836b04aa2c1a02ec00d00020dac1b8825d00ba35245b9425d86d6000402c800d0b1e09941b8825d092a0c6212ec001160e01641b1836b06e20c1c49781bd04ab186c18d4207881a041e5cc82eb16c9006e1b583710635003657d800d0c762c1c000801b0c4e016431e837506c613542718201040e15542a9848b0536041c5ae822914422d2c23b84151389041e27184d50916016412a810704ba2ca458b84150225041e27184d509162db4083811284bb09741428b7f1772105466b425d9232245417584151709095602c8a251432356444a8a3c840f18841b58371040e082418d4207801e18ec31e833c8403003c43a859c820f2d8420a8a24803701641b183710035003657d8001160e01641b18371001a006e3138308801b2c1c0008afb040e0184313836309aa138c0068555007a36e41f9848f0372024c0298d5a801b003c1b1863b04aa016431e837509ce13542ef85e50b3e16942cd829b087e080424a853b020e0ef400d800c840f2c1c0008621040d09561708627037a00e41b184d509c618841038061037204dc6ad809302e6014c6dc848a845301645a38b0f05d62d72103c37106d60c720dec059037a2c4c59482ed153908064b38783151a08a20decd1d05d60bbc552410780b229345878a5505122d62031c8b3138e2ab44f9404b80b22cac1748aba800300043168afa8003000420c8b0700c62b9c02c862d000201d41338af70bba0dd41b582bb124e081c1b182c51232)) (q (ReplayFast.packedGroup 6 0x13f422847c58302062c39247bd8f3e1eb411d81f4805b1eb4016475b83ce0d6c3d681f5057606143ad823a8f773bd43d6c77301e2007a3d3c15d03ca2c243d345478a8e1c423d5c2cb074619042db47a79dba0d74061879f0476007c1ad86ab8d5607d23cec3b1045607d23cbc773075e13d40fa8ca30322136c392873f0ec51dce07a8eee879b0f343dd476380b636423adc4db0e7d1d4e07a8772879f0cbc70043cd879a0f3c3cc43cd879a32bc3af43cd8f460f3426087b6886b19445d742ff8c9a0bfa1e6c3cd0a0e0f3c21a83cd0a0e3b3c1e784f10ec639e43ce8752886b0a0c3cb43cd879a10d4211875b0f4619446298ec319260fbc633803d08322f723adc5070c922ddc3d38e9d0eb51e9e21a87650f3b0f341e88a30886b141c21a86490a3213bc3d6455f883a00a221ac6510a0e0f3462985191d86147421a83ed1a121e9c2af8c1d08f631a23b9c0f100b618aa1dac7450d06091c1da8db4879f39e41e7476b89de116469b43cf8f7a19341e7875988ae14721e7c7730f3a1d643d583cf09da12e43d343cf8ee6193417f83cf0ed51ef6283877305061eb23d8c00109d51e4e1ff84010a4e001c1f8479187e207623c1c06f19e11dfe6848e2119411dce3b9864d0a3a11743ad876d079f0e8c1e745878b0e0c3a24ac39b0bee03041de80d309291dce3268e7916f61d6c3b98764895b359c2568615061d0f3e07583ce8efb0e041938da70a6d1dee16a86968dc713bc37147758a1213c428d4773879a0f4449a86b4879f0f3c1e8850519da07ca3b8c1d107a60f44266869503e1087610e85a104d91dbe66d8a8a8da30b5419586d10486007a3a8c27306ba0b6c14d8cc10082007a3a0ca0511862ab44e8442d883607cc34786910de219dc330842d022e102c228473f8e4a37240544739829a1c9239bc5090e67094c0ee4731859207e2396c01f02da05cc0608b328e530e6c0f3455b81f20af2210c4211a22134427084431c3903f62ad80fc85a7156c169448f8ab6123a24ac55b0929003e2ad800e854b156c15240678ab6019a392c55b1a0d02fe2ad80be84bb156c12e425b8ab6096a12ac55b04a9094e2ad82528477156c11d42378ab608da11ac55b046908ae2ad822a83f7156c0fd42158ab60852109c55b042508262ad8208837b156c0de41b98ab606e20c9c55b0325044e2ad8112820f156c08340bd8ab602f202ec55b00b9016e2ad805a835f156c0d7470d8ab61c32014c55b0051007e2ad801e8ccf106c333471f83c2078c1ad870b899e07722adc55b0ef51c0e05a877d09691b9e28382828997192c26546e38a12115c62e461f843a187a36fc5ed0b5617ba346c64d1cb903f607e80fb003e094c582467d8b4a1956135803b04c917563d881dc8ba7011c6db44778c260b7418e42b78b3e29b2028c4571a8900c62348efe805b07dc0fa84cf056d008613980db004239645448ef512ae255425f884e80430eb477e82730572092423b803100a20d841bc839301b624ec33e83ad1dfa09cc15c82490062008406d888f0d1a0e8c1d68efd04e60ae41248477006201441b0837906f63384016824b01b624cc144884f0e4e2554556895106c2173473c825512ae1b7c09f84910caa0a740de85d50ba6355a36fc5031dd232da346c3ad1dfa09cc15c824908ee00c4028836106f20e4c06d8e79044919f613980db11a10a5e024844080a30eb467085cd04e63bf415c824908ee00c402881d706f20a5c1c980ab0042036c33e8649044a117472c85ef1276223c46884b307461a042cf8c9d020e0c740bc868d03e119f61d682731dfa0ae412480310042036c447827301b60eb477e82b9049200c423b805103ae0de41488ac90e2619f4346c50509fa234472c89568cfb144473c895680630eb413982b919c218ec31e8b550b8200c223bc3ad06ba0b6c16e805108ed00b61cb802c85d30ba42b2cce50ac919ee1c0867b0f1606b40d98bab190d19ee1c086d30daa32743418c87034e32da338c45b190508d619782348cd7068c43043e786fa0f9a2c9c4ff0b25159619c8564878700e41e141ed801607b20ecc4ed03b1085e1b382168b7b16f437141b9875a06e21a7c38714e108d61d6823485170d3c14546678a021cca147c38d051d085619782148cab34cc6f0416588760592316c345163d188e19c85a2842f0dd410b461d85ba108230dc3a3199d183e1398aec8b230b1c2c8460d901e0dbc34c45ff874624922f9c7510e2117c606887f6855f1e4436a42ab873631e2154c2a9055e30241558bfa8bc71a0c5d245df89fa07e22d3c3810ee116761c3804e8b33175c15e45918b1603a471d44d7867229fa1dac5f90b210c1e26b83b4850b0c243c08306850719340e6426385062fdc1318bef050a2fc22adc3370ab5159e2b383511569165616283b68b2304fc64d458f8db21bd41df458b89fe1e4a2c4c0f9057115de22d81308aeb0fc424645738c9a2dea2b7c5a504cd15b66288c4b0ad71134600432186960c822b4c5c30885159e7598cb518f9145627685148acb063c6ca455b8b4a2a8a144c38714750a1e1d18b3c8507098c61782831881098e1448287185100861d68273057e074c1cd837905b60b7401080c101a6007a10dc08d0436098a2acc0b3016222622abc2bf040e0ae2105c2bf041608aa016c2d500ce18ec02c8b8f005a) (ReplayFast.packedGroup 6 0x28a410588390c1e27ac51c8953121a27ec1d1850501d61bec348866115b639da51cc83913d6082c512c64b144928a610581fb107228a416489b115c22392514c20b107227a44ce88fb0b16327438889c513d223ec3acc4ff0a21082e0fd802b1072082c3ac8a2912ea0b2c4c7497593d225d445489c51dd928a650389c5118225541df871314ca0d7403e4a27872e28e24afc95f059225d2105c1fb005620e43cf8a27059627a44e2878904162772513c02b0f3e263c2eac3b104e60e6c35585d50f3a08ac11d8a27194517560bf814d0ba91e7e0fd88390eb329144f541df870e077a04fc5b1013d07ee0fd802b195e07ec3ac879f13d5288622b81a88f3f014441c8a730c9227f43cf88c101621ad43408c9d1442299c5374a218a120ec465180e714511e7e5bd8a67121e29ac05580b30bee263a3acc1fb0f3e20e43268a210eb22a1408e89fc9443142414189b314fe27f23cfc9eb03f623042b984f104b620e4326851d08ae26cc4fe890f0d6229ac510898e869305840e241fb940e2a341c1864b03f62ea453381f883f72a3432588390f3e00ac0fd88c1149a28ea0fdc64b03f60d240c38cab16121dbe3ce84d9029a165a0fdc64b03f6339c1df876f139e17f45014a4d8c9623041df87130e361a0c3a28a650db6091c5458397069a0bb44e745a18b421d94781479f940e293454646ab87362cb21a4c98f0f1227f20fec34903f919761ca83491a5d149632e852484170ec44e28ef7077e1c4c3a2820b12ea3bac5da88a90bf236b44de8eb313c6057476e8d6508da1aaa105c7450d060ec430785c3041622a45648a65137a091c6da829106ba2ab409f85f913c6292c3cf8d9d07d20fac115846b03263382546ca8713d52a263418b9c950f39ec0154a8581d603b44724a7f816203b45144a718b8629563268a4294a3170c5214a3381ce14ea015c02b10e104760588a28805729540f68839005604745388a3314ce263c48782cb14de03ac5284a338c92263c22b82cb0eea23044fa8ee3015e01dc5194a718056295453f898f10720b2c53385b714e21b4a53fc1ed0dc604760158a551072263c16589fd131e02cc37486f70cf20472539c64d188900ae0f6802b14e6192422b85c30bde16944aa4a7383da00ac22b864d18c529c664e8a6f8df6243a52ec63b1a0900ae0158a551072297453389fd121e29bc46080b114d529be48789fd14ce20e41cd80eb0a0a106c37d868f0d221bc4330845114d627d40558cc10b62101c2154a6d81d610b2535c9f501d614142164a678746243a52eca5d0055047608e89f494bb09cc4aa80db066e08f433e80fc892b13c424a402b805629540f689b30dc620e416480ed121e3434528c6910cee27d41bdc077023500ae0f6802b14a900161bd80048a4b0dec292465d86f61972015c02b107227f44d986b1131d00ae015883913fa1ad405886870cee26cc1648a368dd709d4129402b8dd626cc52e88390592243c075850514a200aa375c6eb118129761d183a111c929564f58e4703d9294603b89f4947b17f4574478d858e09bc147420b876207542e1839704e6195c6f8870f16aa035c0c9878d0415047603b811c94533234259425f84be17ba510c0ab0e51259e7108d0919091bae1cd896683db281c43886eb14522884325883914a20b2c38b8a3d077e27f4389871b0e8a1b6c545834d0bf20c9c0f689ce947b0b2c325838314792946526898f0762192c0ea839b04e60efc389874515fa16c46608b5512aa034c1bc80db05b608aa526c64b070620e45228a3d93660e842ef425b874226ca0f6c70907320b541978ead032e07b412d822b14a51bae43883c1107228f44e288c10dd60efc389868314ca14dc1cb89ce8dd727144f586eb1365291616489b2948316946804a3d938a230451dceed131d28e65328ba4946b08f41604a299452281a516c64118f928a651083c1138a20e4512cce9121d28861e089ea943b192c375c58f0dd51e1607482c90f09286652d8ac7021f043c5af47f385961fca4e2c64b13d511f623e858a92cf13c472183bd007e1cda49ac64d1cad1cde1d78737014633123a8c1bd0ea11c0e2da8702850b0e5c10c82d5050924be1d081f8918f064c15f47999a1e336c28843d39dd212d21e8c2c50ec10f363408743170614ba1bdc3cd09fa0dec3cc83cd039e0f4c1e886c30e221442430c2191d711e8e3278a948257023c09547998f320ccc76287998f461e623dbc6310b3e187401447b384aa18c42cf8a8100511e8e32583cc8c2b185430880288ee309e4129476d8bf21502130c3ab0a16218413046ab9612030c06a823b0d551d9604682e3010e007a143c327050d0abe1578c7c86f70f341bd876481ab030c06a801e8ebf2a3c072437b86f61d7c26487a28dc3192c1c186e115150dee1bd87b309861e8a1bdc3e30f3207941bd815d07a60f44325876d03a213fc1d187710d8605e436988c703891db60f2835b0f6e3bc43b647b78f6e12f43d147bd83ca3b741ae835b018e02ec3de475b8c56033c27b8b09029a1d6a493c15b112639fc392818d0106070a492c33903951c7e38f8ef302b205343d6436b8a1611a427a81d303ee328c15d80bd06d6365a48cc39b1cf91c7e0c48ef11de61c7c1b2835b01ea0ef45a98724912b116c09548758c9e1cd2430c2d303b9204e3258afc8fef))))) (q (q (q (ReplayFast.packedGroup 6 0x23421bcc9090936238444184fd07420a2447983970a221c4c1bc833711a106961c08c89034a1e2a1f0c7271df23b842f9851087bf0f841ef852494633be443387c7108d126e1d0849a945309d413b83d8944f21e429b88ea84470e94111449b858a126a512c3a1058a16da50cc6b112f102f605e81dc86d713d4285836b018e0aea4fdc039024d27764ac80b31331275e5c089a093630e246b1400384e6000a4adc81701de1fb249bc45f0bdd21f6264883286f31d141bc41b3818a06cc5884751902e34343f643799d162a22166ccf9059a0a6a001c2490ea2000c1bc475185ba092c3a845538aa629da049c469126e21f40494937807a00e4246487d80c2019474048578afa09aa425c0eb01da23a214fc637053e18e20d9c64f018902566af8bcf03662f5201dc2731456025401d895a8faf335434747d383ae33ca3a4c2190e761d5a2bac6050ae918562aa89688bd317b436f85d08ac3215c2618854853f158430a4299853e157414c4565849206746ca40a9803e082c05440c5818a276426482e910cd12c62d2834b15a10bf62e085290a4e187c3a440c58c960312111c0ef11c903163e985650cae0314234872f0c12064c2f487d683cb299408840c583ca1f5c3e985650cae1cbc0c985bd0c2a170c6f880c504e6325c11182951096060c17e887d09611f5e2b287d30a1e000422f8af50d991f560b183970c12150221fc105087d1f4e0f2882b03ca3be44d847c98bda17ac2cd81bc84470e5c111430b85aa18641d6832f05ea38041858a591a25096616a832f04b10796174861903ca15943e487fd0fa30d0c52047c983ca1f222c5c60b0b1501be23484ab00de35ca2f4c5c3197216f46f880290872166c2f441e58fa2079451385648fa31f440f28a190702163c3e088e883cb079467488830fa31dec2b247c781de2d7a3e0c2c9173d15960f2850f126e159440c87d909fa1444389868314d2209c5db813f0e8a0e1c1a7864307e617e4279849108be33e4616456583ca24dc2b284ff0a221c4464e8c870e361b6c389868316be1f0445480e70fa603bc30c8b310fa91f060bc87d7070232243c5813f064a06940e287c68acb079449b88210fa213f428887130d06322429b813f0aca1f0419c87668acb00c401181890aca364a4afc49119f20a723e8cef90fa124de49b81e51df2275c4e088ad077e0e2438983f30d0613cc4af49d799d2220c1c183bf0e261a0c1f986b509e6242249bc1e51df224dc03184c319d2242a06bc3eb01ae11024dec4d70b4a188a256c1890a1612b24d8c8ff08fa26824cec7130e361b6c454498d93b2132443349758d1e327436988a892bf278451188ac929b2ab44db493793ce270455688ac8c4b189441b47cd9216131442346258fbe2ab4410441188221f3420486248f9b315c20b8bd88823312c627841117ad10fe21f80c5003d008e01187dd0f9a050c40f491f8736007c105815903d1243614f829d008a00ca472c4ff16b5227605383d8912f06740ca801e852b086464b41e5992a07944198897052a222c26487ce912f130c41b477b865e1dea445c54b1d2e16a23afc4c5106d10fe21f801e8e9317442f3472d8fb609a217cc05905f11b8626484c513e511be23784ae8b170fa465c443f8066367a00cc01908e2393a17ac18f19a106361be8730830706340c1420b8182082a0f2c2f503ca33a427f8c950736074c4f085110e221c4c64e86f90e8a162c4d08619042a10fc27a8d3b052a0ef4396819d01d6106c22883f7096110fe4e08eb313cd079617a8ce9087e0e6c0f282f509fe27041ea89e68a8f13fc2a3851085eb1c9c17a8ef9192a0e6c4238909098a242c23484f508761ca41de88f3015604fc19386e10bf2122c1ed875f077d1c9e77c88fe85eb0e6c0f2843f1df2222c13986ab11fe242c47983831d6617f43a486c70c320eb419c8b3f0e4e0bd43b343d587aa1442445c8f311fe23a448583a1059217f43fa47f388d213cc03f42f585a20bd20c1c183003d0bd61cd813f029a0bd400f820f01820a6221fca1302b6224c73f80c1003e063421f45c58c9620aa13ec06b003d090612082668027004c003817280f300e403c4139803204e413e453b847a0cd456144a78596129a105c0d3003d07ee1978df2821f356c60c402b83f600ac41c810f041632bc29d87f30c9a16941a5879f1aae18e43038113032617b422b85c504f6218e1d68ec08fe7247c16589368f3f16941a58a350c7114ee3f9895e8417043c0158caf0f3e043c015883913d6082c533853b11822554431845714e1218e5338383121e1e544fe453b841619342788c95035e17dc28c80ab09f208fc466894114da251a11fc23f010e2b3a105c64d0a1217541d888630a760a0c0ee80fb04760a4c445894d1282082c4a342938b4a0d2c554420b88360f74518410f950e07ec41c820b121a0a4c4ba82cb112e2374087898c8527082c48681fb107222741498a25140d22a61c183550f150a4e4f488a911f6271407583bf05ae1c4c0bc86830e8a29945648a23048e36d41ae839705220a4c4ee813f0bf226f453489e314962b94024489d907222744f4899d115223ec074858b126e1a3c3418105096602ac08685a513ae36a4602840d18052276164889d13622394087c64b021e296a486c20b03f620e448689eb05962374570898c921b) (q (ReplayFast.packedGroup 6 0x21ca0bec17d0b07160c67282bc8dd7214c5308840826704cc05980b1107904ce3df80b50f850016099800489330b141d08498833f082c2fb40df81be295c0cf467584b6016425f89fc8b2b0c9c1be83b68613327c1bf83a10b29084e3b9879701e2084c3b1805b06ba031c39282531d29096e12d805907820c22336c1070c610c2625f89c485f30e5c0ea83af065e0b547568a5906121fac3ed82f9020e19b21fec0fd1265096e02c867504b50c6e26489f484b701641fe831b097e096a35ec8e1144a23a212dc25b131e155e27e879884b712fc12d4033819a0e6c509872903c21dcc26a815300661af212dc83909fa096c37589cf009a255212dc25b14ce03e42ab46eb8cfa31f233ac10b0ce90c6e02c86eb097e0c6c46046eb8dd612fc16a84c514060cbc304853512a91bae25f89cf11821b662f185368cdb1bac336467d8db21bd42884675897e00aa07ec337047a19f407e80db0ee229d21acc28b06b118be6a08a9702e515963e98172894f0ebc65184a703e912a607c8ad3094a129e26787730f2e06443928747024e00e40f144758e1e064a1fec059078212fc4f5431b94c2263a02cc059063621b21e6c6d3079a16da033c21506ee019a0fdc5f91515065630c83ad03a60e6419782a505aa1cbc0fd8565106200a40ca823507fa293c00f830904f20be218dc059099227ba117cc9d0a85087e42887cb1dd620fa0f7c4a90c5d06960cd8c7a80df087c13640599df20164037884682ab059c0aa887680df069402c806f03cb192c433406f80de19241d4873510822b1442980b5096a1a1c37988530b6a10ba0d2c059034a07940d988670f9e1c5c42941e5834a0164037886709fe14443cc87130e36214c3a286db15fa244c2d883250f3621044548ba110bd069602c806f0752193c39a84ff108229840f2885280b301640d2831b0465016602c831b08ea06943d780b3036621d40f783a3094d07be05984ff045e03ac33a868f03de06ac08b487590ea3b8c34386f30dd121d632588ac8f5f06cc378c64b12f111d60d2805906361712155c6491c9106961df81a500b206cc38982998e8a29aa0d2c4ff0a22069402c81b300de1c44389871b193a1d1436d85710c32343c4bc8913190e0c940bc8ed7124506b61d68d2a80b306b402c422f883613fc0e887450de225e42da84470cb23a7c2fc846107b611d43d789e680b30efc389874500b221d40378a6b075a074c1cd8273019a1e6c10a82ab053229740f081bd008a052c11749ab82ce05560aa894b81e603dc00f405990ea0c6c03780591295182e1ee8e9e80b313fc30c860b0a21000e02c80028c170e8c27f87110e261c6c64e87450db6321c0f98c7d02f2039c58a81fb0aae182a4a5c4ff0a221c4c3a281d312960854687897892971c4c3a289c11a1e0e244bc86450b621e6a2abc3ad03a60e6c13980cd0f36297414c855690ef0eb415e8efb0492016a43ac1a5035b0c6c0d642338c9623fa0d6c64b07c1069618d81a5035a0efc3898683146106b627f85110e221c6c64e86db0466321c1c181ad0f1508ce389868306f1019e1978066834b01bc18d81a5077e1c4c11988830e8a1a0c517853716f23224055813f06c2085443b88ef15920f3e2fc8cf9092108ce34188790466289a0d2c4ff0c3214441d687110e261c6c64e86830db621d41d18c8718fa05e40d283cf114921d634188ad0a6e29941cb89c086f30de4456431b80de0ea443a831a8727177415e41e58726079218dc06f12960ea430c83331cda0d7418d823d111d252e4a58c7307ae23824a5ca1518e6252c3408c9d09fe193c1d48619066639b41ae835f06360c74125817903de039c15f85cd0f6628ea4a5c537096a25b2469c12d025e00dc07143a7899222ca037c3a713560e9c469864900de252c5d788a0929731cc1eb8962874f0e9c469806f0c92252a28fc73506ce0ca428f43a7948a01bc469864909fe0e945378a7110a60e9c30c83331cda1cd41ae8841063a12d40bc8c4294e331cc0374a6f874a29bc27f83a70c320ccc736873506ba0c740bc81f109921a3c34184b5116529be1d284ff14e1147e28f8a6e94e30e9c6398619066639b4730873506ba25b444c831d028605e46454689839e1a247714a6f872a03341558b411a2d234e03788d30c9e252e28f894a8ccb02cc3324a6b9a1e2382526c619066629f2469c06f149a234a52dc4c9134d234e5d28a5b0e8a343c77c8c7311a5296e27f85110e261d146878c7312c529361118a459df2290642389a38992240a383c5c10e0d182e6878914844f182c0b5822690ef36d4321838910ed15862b084c9098a268a51dc6e110d2130c4374a3990d20f744374a359a1a220a518c8e1096a220a4adc5590fbe02d440645679096256a054c03301510c0e193856685f30c0c17c453b875a14ea496c1b300551f3613980da854b0eb415243f3871e0fca2a4c3a30a911c9e1c78cdc80cf0e5c03345f387420e8c474406f80de1496325898c87c313244ec4379896a25e2037cef900de0de442e88e9074613fc288871b0db631f438987451356265416a8799105a244c4b185f9064a14d44964379934201be1f08a311df21f1c03740c584a20a72037c3a11212126c47080c506f203341cd85250f9a23cc27a8c7d055e07a436c85b102aa1bd4486851109f218640374525809a) (ReplayFast.packedGroup 6 0x1c9c51a436f88b609da13ac90b0986240a0fbc2c5119a07dc46e412d872e24b473780d108b609d40968e71026104d609a86c8840b1d0c3a68c9d0cc607c4102824686832654199c3331cf60ccc29f8341072e0dbc16a862d135d0dbe1b784b70986063c4d2436f896e24b21a0c3330b021884407869906de1f441a085de8c430ccc310818f0c4e26ba08ac2d50732056c73f87c50229189e25b89b28c4316042efc9a119d2205a2c0c01b11d115de3e88341984a023c18b8340860b1db45da418f868a18640c784d7011e16941828eb88ac307cc002c055000a32da199c99506520ccc29fc64b13410cce42e801b066623a44d0867b11410cce21d856080370f04199801b134100961228024817b011c05e44998f0e31d219fc2650caa2cba199c01b067e2704199833f003634fc4e0444186be380a1bfc221122d027e259852f0156027a19fc37f02be0cfc00d837f0f4a110441582a112f1110619f87791159108625e89d484c313dc6d9826103cd0e762fc832f0c610dfe00d837f067e0f821bfc33f10cd0d9e43e87ce852b182417c41ed897e12dc437402f897e12f4434401b803600bc4ca4139817e15da016c919087a1aac0a684d30059006e0f6802f052a04e477c8933011e3ae46128d4d19f2006c4e341398c9607b414a875b005e22941d9802f03da0a543ad8309073a0d9c162813912290d9e27e831b87422e22184c45b01a23b7c0974295805e0a5442f84bf139d0a56017803110be13144e6427781a2170c5ba85f0805f07b40af802f0ef609dc42a885884ef12fc26489a484330fa452341f7843217c20afc3af05aa3bd41968187049a1dcc18441578322055a0a0c37f058a2922017c64b005d03262e1845b1cde33fc2f782770b361742017c15f0f4a057c0f6802f019219d4019884081933254420877b097e2302017c15f074207b40ed81f70cea213c1a182190b4a0a5437a802f06ce1cec0a080c9023e07d43048d1283ef057c0f680d1072e39bc383836d06ce09dc0fb85d10b02161401241f781a2116c2e184410be233fc6ea859b0c42189c210802882bf192c0af40f5996639fc06380bb01e9057e0f6831b0932057c4c78189897a26020afc1f702be062224cc38307420b142ef418983ee062404481c2863707b418d839900a619d44298675093221b218dc1ed063611e61d3884086370c6c33a88530a7e21b218dc45b171a0e841628a250b4e1b5409f868316f202ac18d87f508f21c9c2fc85b1125221ba18dc4bf0ef60c6a01bc0371a9507b60f6887713291e961cb834503aa0ebc16a87a50fb61fac08348778ef600ac43ac4bd134d07b643a892d03da21dc41047d58c262a020f6c91303da21d449687d5125712dc41b491390ea24b443bc3a105920f2a43aca1d0c960ecc5b3885187420e0c2ef47b98c121ee20f6c1ed10a2217242ac4bd10a9214650e87ce83db143c25f8ef903d90a5e22d8a50825f116c06885c3052e17c201fcd5b007e27ea071c12f024e116c071483f88b6033c0964231811e061c0e0c1c1029a05643dd413981fa0cdc1d781d5011e32ac0c38eb909ba070402287bb046214a409c483d88b60cdc2d28a43041218c23ffc45b019e3b7a35cc45b0d710a361c4874505191cce1d787328abf110468183e90abd1f2e60981ab179d1f0e5f3840d17c91efe02383f08f5f16040144365945213aa18cc36706da0cd418c42018052080459b425d848a36c20fbcef311261eb207ac23b09a2133c0ee81f706ca03d43d6825d027904560e0808f02291e6e2c18cf081e703cc77d479785b6054474a474988b61d223c0c2c512551dd611e80f90ab61dcc25280db032209e400f808b024e04bc0208ab08d8b02fc3624749875e1dcc0fa874902591dc66ae8ddb024d1d8e0478cac8e93064405f4747885a00a2362c44108860fac20f801e8d770c9c36285948cd71aec19144ad895a3bca329c08f0b4a3c0a184c0f1011e053c0e041e186123432054c27303c219aa016c0cd0f5a00b40c280a883c30e6c35580cd03c2194c0a6894a8e6b05640f142fd85fa1a3a359cedd02ba1f140e2421b847a0b8c3e6833504351a36041801e843703dc079821b003d194e0478126829f053c0af801e840b05e44b042038406081436443858ca60e12285cd430dd10d5e278868c851f106c2da82cb01661ba470686f706ae1acc14742fd88c6196211bc5011db102f628580bc823304647238872823321cc08c82fd046e219a296c193085b0eb411e8337020e2b0a11bc86d0e6a08dc42382b181fa213a11bc7cf08360e0c0e883a30a0a03ac2a187950d1e1a4442086590cc20e6c230845107ee21a421683f9015600ac6608507046e12aa14ac52d05620a5217ec2fd10d91b962cf85c10bdd0bf617e8866867b0e3c19e42fd90e604643a3884f10ba1f3c16486e505fa29fc42042fd8a12169432684f107361dd417e87291cae1c6451c8c388dcb1b943e7474790e6046439ac84f08ba29542dd85c10b4a193419b8721820e18da296c7ff0dea16c4192852c8deb08643ab87490f02050208cc8730dea21b408c88668cf30d7c13c87208233214c73c811905961f3a08cce790f9e02cc37486ef0dee327433c8543023228cc423465f820231d20bec17d07fd054e1cc865f02a61c3e39281e68deb1bd4436885d10a61ac43e746f59cf2))) (q (ReplayFast.packedGroup 6 0x89c41b4203917e07e60fc822700aa178c53488211dc625b20fcc1f9044e22b4180820283f308cc11a801b06fa0ecc11384fd0fbe22440fc423587422282119c7b50406089e6638227066202261d78088844f32ac27c8233198e089c4d7898b13ce0b1418d4233917e089e6638227155a006a113c4b704433be4460421f998e006a10acef90055080e25b802a8113061c3b181c9049a022416d87ba83cb0f6c6e5415b817e2252079c2170b5d03262ee80f280ab0b8402a801b0192030c0a0c4bd12050456389868303c90326064820305c2024410a815b073201540618333097a050408a821e8283203c301820f015605044ec421f896e024441b86c10d1e1d14182421581920b8402a80c3040612f445982e100aa030c25b84bd066602440d0838f13b22894353816281930b8402a83330122030c27d84bd096e03241c1853d12fa18342bb880481930b8402a80c3097a25bc16a82e1012201540618497072218b406442039cf602420b4c47d10110506512833b0281058e1d184ff079a0f24002cc9d03a207cc101800480ab024402a860d101e088430481630a8a3674235816880ab01540998090840b1e6441a416b8f32278209acce9101904ce0ad839903a60b541d682330a81045619681148193262c25b898e80ab015404880c912fa12f410a898881930154261898080ab0154099827480ab024402a80c9115e12f410a88bc8193024402a84b709860854458405582d6015404889f3097a0854501405585c202441a284ff03a2068425b84c301921c9c10f822707460f3464385b703e6015409a8205011e08544a04227942a276210fc091042a20e209ac38b1b6a14bc2fd8281026905ae0b5821f19d228544bc421f9dda05ac50a821999d222b210ac61905e905ae0b581331dda063e43f84c310f505ae0998620829f19943f288d88267024416a8187065a1bfc77a80fb029e0712086c37913c1024604882e100ce063a048c10d012219d4170816b031d043608680910cea10ec375886c821b024433a805902650246048810d037300bc438410d85c2063c086872f08d2162c0b4c19305aa0cbc15281b900ba085c701410d812204cc170818f032a0b840c7872f065e0a94086861906160174319863506be167c2ec8168826721bc25b887081230b840c78091099228540cb409185c2063c25f84c50992024421d819513e1024609984c9012219ec459409181222902099c13307c1079644187ed1dc623820cbc64b13b105ae50a81e482670b8450a818e8123024432482e1031e0ec4471850f01fa0892086c2a50c0e180411a821700ba064c701409185c2063c04881d504290246197825b02d60b840c786090a1e024407c889b09fa180c22f813281230b840c78091094a0b54170818f032e096c0ab82a5012218241d8810d003e09e407982b90b9a0c5c3d985d91a010436113821f05720afc18b82188123096c0b5867505c2063c30482d5087603f40cb80e1012204343e7421985b2064a0b5c32f05c2063c12d860907620b54152815702d608ac65184d90f3a0ec41298279083e3bec15c85cd062e18743db805d0372177410c416b89e60fac0b58299092611ac02e429987d605ac3c78a4a826719d409942778cea214c33a879910d9096e170818f01fa2122119c831046901be045806e843f0db41af8a5881230244593893c83db0ec40ea82730cae0e5c23a8c7e8267038410f813317e9063e194825b031e030c1a0827703da182416a832f087608cc29a884e84671d744298233108109de0c7801b108d096e433818f897e030a0bbcebf005505a67018028828b022434640c38652030a096c5eb0bda166c02e40c38682006c061812d005605a40bb8145031e126c46e88611199063e12d884282ef006c1a080c3025a05a401589050f5205dc0d0818f116e08cc4c28861128d08ce325838109fe0e8451283cd0daa1c9c64e86830ac2321a0c7c1770346261432583d082ef19d4435416982d223ea096c0c30682006c0bb864b02ee04b43e38059031e06cc0fbc86111a1063e02c818f0a8a14fc35e418f924e06cc034865b05321b520bbc12d00b205dc119818f124e07dc43084d6831f06cc2e285930de105de11188fe825b278432589e11212016413b8545031e05dc4308945025a22ea13bc4ff070614f40d98276831f13fc02c8927031e0e0c29e827790221d820fbcd0d1b0a0de20c7c1a31259030e1a081f7018605a64f581458c96088a096cd0d01930e3c3eb40c383ee0d04061864b025a192406488ad1a1a1bc41c7868f05421a0c2e28cb7027e1ee44f38145031e219a096c5810c9605a427b83990de2279c2628867124e056c09685c483070cbc2d1412d83d202ac2c840c381860e340fb8341025a1fcc13b8177870634343b0868f058a1a0c3a2889902ee262a096c0c3071a0d040fb83a5003604b431387b9027e11e42d382c51719030e2c0870909ee05a41cc838d03ee0d043138893068a249c0ad81e9018603540c181c7010e1fc43b046278ec20b14675458182d209da1c6c34103ee16044c687f313ce0e3413bc92d08b609da1c6cd0d12f222b4347838d19a916060b4882e81930e5c064892c83ef006c11983410036160401588fb03ee21422c0c01b0b021fcc520462191b6130c46b427784ee24b22c0c01b04e914fe48586d3193a) (q (ReplayFast.packedGroup 6 0x32243888c9d190e1d141d1838109fe02746da847b000907de02584ff0a221c6c36d8b95064a1c4c3418c89027e1c4464e8c8702f207120d1c36f010501fe27980d10b8604bc68184e100fd02a604180a9198e071c0d188f504ea020c05481c7198e068c025854511d60efc38986830e8a2b245db8db519f204fc36e41c7843607ea0d1c0a90096020c66384fd0a221c4c0d18a65072e0a6447941a380961a0c644813f0e8a020c56483cf1b6902a6054808305c2087c0fb40a98152022447f40a9809613f404488f30be6144404ec3870e262a9c38d404b81060984054804b013a071c17a409d8106098467381a3005a0a04480809d11d90a06025808304c2339c01681c704eb130c47c404b8106098401680cd19ce012c09380e716be09d2130c083111e023c4308c2505260d2c10e85a5061233941f88411116507ee2e185f103f603446f8423589e61b1210cc50505dd08165be89d683f704bc35c41f38a5610b20ebccc70951071e327851e831f0e8c16c417f872a09820afccc702bd05ae27f8a9082d30d044c9416383420242061c2e1018504d60d086748033075c00c41299dd2288a086cedf05a62d32041ce7b0105033e3b1832102f204fc64540a181d6199a041c0a1010604340bf8055019e25c446a896503a213fc28887110e261d141c48eb30c8625cc2fc8d6508c23aba067c5570142020c0bf88f709fe05aa050c3bf025204d40678383040a028401583a309fe043438887130e3632743a286db190e07cc3c5817901ce0c940b181fb0b51028609a84ff0a2201541c1813509fe04a40678083031e08141d181d1021a1c44389871b193a1d1436d8c8703e61e2c1dd817901ce0c940b1815d038e2a2c57e85f905ca0bb417585b309221b3c1b48db901420a9c2728c1f0e4612f429041639d6605a40b1420580aa33a4400418f99d2201a0b1c91d14ea2572067c2e9021a04a40b1897f0986033c4c44163821a04a406784b7131504d614081298aae04a4041810d026a020c4fc84c313dd04d60ae854b1b22010c4454129825205fc04187ab0e2e2422094c17f175204a40418204825304a4067810c825305fc5d4808302521e644fe41298f3212dc4fc40cf86721aca041c0cf12f20434067805501060efc389874513823acc5da89e70bf216a411a89d8819f0efc3888c9d0252033c0bf854311c104a606780831019033e06787ab01060454041825a819f020c067811585d200aa067c17f0281027627e83d48107043404e808302fe13f4029835f0c56053458480cf00aa116c3ff811501ce252c4e088c913ce3acc3a18c9d0bfe07ca041c10d00a60d7c315814d1612033c09483a30106039c47240839b3e007c0418126825305fc08687ff11a104566cf868d0251043608a810d026a045410c8162826b045415182f500aa04d427e818f1362116c07b84f30a22060438983530d890a964f38aad13810a8e08a817f09fa058c02a88eb11aa0a941c3845b0a221c4c3418745176619141a780ab0b620a8a16cc3a5134106261a08a691335058e4568115826a039c0b1811509fe0e8c0f98c9d079a058c08a84ff026a039c1d181f3193a1b4c5ca83250d1e1a0c644813f19d206243b38235100904560bf818909fa04542884235897a00aa0c4c1350312039c5af418982c60624140817f060106260bf8163046a062416d8298850305fc470418183021e5a11ac17f0ca623420b1c13501ce058c14084ff074607cc64e86d31132186c3ef4163826a0a0427f80e7074607cc64e86d302c6226451288a082c7194c447413582fe08d409a8163043320ac776897882c71f6410c8878826b05fc11a8163026a23820b1c305061608d418b81a105b211cc27f83810a221bf40b1431799d20154312430b860a3bb40bf82350fd90c1644c82810f5608d43ef42a591aa3bb43f44235846a0a94086c5e302190bd611189a0854b08d417a897908b605fc77085110e261a0c15242f5915a08d611a830505ea0b6402a896d09fe01541e989c3097a0ba44e4430582fe0a04470830189fa14443898683096a242216dc4f302821af448783f30da908d616d82f509fe116c11a42f585ea0ba446042f5897a22ca16dc45b09fa0a0411acee9046907e619c818b038d063e0c781f908420ba44f141f9831e130c0fc8055129907e626188a7031f07e40c742a192ea34320fcc1f905420b6627f899d0a210a8602a89cd098601544e341f98eb20a840fc418f85b205fc14c817f031d0b660bf805511de130c47642a597462eca150c7130e8a3acc45f4299955a242a140c17f110508d65d18b7883f30154452418980aa23ca0bfc17f031202240fc802a844f057427a8d65091a18145b1418982fe06240ae82268313062473d828109f63bac45682cb09f63bac1e5823501fa223a140c08904b712f4419425592b620d2126c79d02a20712119c41b16ad022666380888463311c4e740898672022210ac2550c7107e623484ac82ff05fc0fc8231003608544c589af07120b1c27e81fd125e279a0bfc21502fe20da118c1f9040732ac0c383390406133c0ac8b1903c5089e19c8afe842b05fc25b8214840732ac0c3876e82ff07e40bf8cab0ee60ebc19c84cf046209341ae82db0e1d05fe56984a501f2133c26d818502fe1c9439f8735003d07e610181f9044e3bb44c5422783f2) (ReplayFast.packedGroup 6 0x744041868f0d81027e41184b9104d027650c89e0812339ec043c00513d9020e2fe87010e8a196423f8425147901fe1cd821f02ba0604043820a80b30b241d087050d81015635683588097106c227402f8c321a8200dc35b03b9001600280a90036019c02a40058782016400d802f015204240028230805f02a402c802f0096001405489c110be19ec47940598782001400d80a91042270467483fd11e500be00280911149001600280a9005e016436c80a900fe13cc084804b0221016637080a9000a00bc556804b10dd00be04883a7000a02a402580911081001600280a900b2020c017892d1dda2e32041c00506cd01660488478800b02a4041801b18460164002812b017a12f400d80a9010609cc04e84f313b233a448183b1077e1c4c3418745067a027c236846b07d60fa411588c6813b02f425e80a90122018a02cc25b0179001609580bd097a13ec0548005025227ba002c0bd025612dc02c80a90106068400d8c23015213ec00d83870122065c2888713000a02743a2835515921fb41a8864301fa17e4107405981220162095c0bd097a04aa061c339018504ae04888b28187061c1a4824c812302440b180c30992271a061c01b012204d40a0812b018612fc018802a828302440a089a28187006c04881350c1e030c0c4812b064e02a43af84c502fe262a0c4c14101221314485417f85960a920a0c0a90122030c193837d0555030e00d857107c202460618091108e0ac400d4091818602440a0817f10ce325442982cb099505fe061801b07520e5469c884e828313fc0618091015209dc57081b88187030c05e84fb003602a404185d504e60e6c28887130e8a050447f8813105a16c42fc8cc101820a6c00d80a9010617541cd80bd03a612dc485800302ba158c24840c38366030c04841778182000e13983ad14ba064c00140c3815233a4061400384e60eb452e8ccd0496000c0de829a828302a461180828187074405e80a901d60efc16b87110186106c62f89e081871be427d86c3093e1fda048c0a90186012c00d8091031201fa061c7cf017a006c054808304e60e6c25b883700a713d40ae821f01820eb40c0891f145607e200dc0530342006c06182db1366066c2628619161a26ba029c01b00a602f442c8ef9018502f60548083009624b2029c8750037030c00d80a9031a014c08580bd097e24b436c80a9077e226438a80ed058e19dc1bd88b2817b030c0c68135017a05fc25f8176817b014c061801b071206340a083e080a7030c00d80a9031a014c43e81090db20882029cc6d031a030c029821310f9014e05480c3003606342628135034220dc4f383a1055e014c315854d0b6204241ad8671017a280a0dccc7310cd044643884fd07e604420c6c1df0186006c054818d10822ab443781b90062030a0efce7b0186006c0ef81fd071205020fec0a90096020c12d892c83bf02a40258083125a12f44ec4059815201fc02c802b09f627e43128129117d065e054807f115a2dc477481de831b030c00d80a9071207f4143818d032e088c084875306d621c2111c1410f9d065e0548867192a3afc66c88530f9e02ac16383bf1dce28da0c6c0c303fa0a1c00d80a900fe01643e78197031a2bc443341fd8186006c05481fd036621bc759874f07821b6c4338a25192a214a0fec0c3003602a403f8059005613ec25b886f106e06340fe89e6831b02a41d0818c828313f41d080a90e61030e0a080a90186012c5204141844602a4061804b14b62172061c0c3148202a4041892d01860502143c0a9054d030e27f80c305b20a1c16982db125a02a44508eeb12c50b660548083125a21d4169c2d9050f088c40b40c38186088c16982e5102e0b6c01580a9068221744b18567050e151c4d082d7073e0e540bc8d3914990b96061822305a624b416dc4bf10b90b4e05483e30bbd021e04381f8844702a411140c385b60b4c0548625106e12dc06142d385a60b6e05482d9135e12dc262892d0106217216cc0a908f90b4e1698837036613143e742d380b224ac01542ab89fe19f43c542a799ce020a152c58f069906ce0548c950105016605480590366020a151c2450c2e0c7a14cc3370cd9065e27d887081530aac29280a9032e0452149c0b314d90a0637489ee84eb0ce439042278b72082450f87b2843f13d459c421b84de1a22107c38705c2083c0248cc9043502a615580a9032e19244e2821f00b2116c11385a5148617b436f82618b7e14b212fccf90821087e0cb82e91389086e1788bb6815319240cb80c30436087c02c80a908b6089c2d28337148617b419f85850bd1089e2878224843f19244de821b832e27120fbc35d1761065e1e0819680d71004720806b03e907ae6d4840100d6049a0cbc4bd032d071e20d82370dde182a0d1c2271db90626427860f0b4a08f419b8265067e0da4338412b81f220fa084c04b005d02a622d80d10b8617c4097825f026101fe025813500b206e2025ce7b00fe020c08481f7015213fc02585110e2629941cb82a48213020c03f81c7043501fe03f81a3031101fe04180a903d6062406885c308b601fc6818c250256107c084418983ee02a427f804b0a221c443898c9d0d06086c6868188843702a427f804b0a221c4c3a2868301060e3c6da8645048e12cc2fc85b1027e02ac4af41f783ee02a2002c7130d06)))) (q (q (ReplayFast.packedGroup 6 0xdf41c3818485bb03ac076822a83b71b940c987c8837f171c337410f8342076c0a1810e816f02dc0df42db80f616740dc429380f60a4a16cc58308050b5e6778cf082e3395c0b84229822a08a2169c3ad1d2505860c5816114c20572147c3ad0cd5095613f828f04a907663c881d9008e326a163c0b510110ac6133831304d90abe6d585188557021c1d08128854f169404c42a58b36167c08a42a182d20b240dc415b838e0b240ad429383720614556822084d315443e041b18f8610642078c80834f1f2c0d881a717a1095e3148e5682f70dcc1b2417388d211c40b9402586560b541d781d5072e0be43f587db0c02041c012826882b30d0c31b414f891e1424278873902b21eb415d40b7852604ac05b88d70c9a22640a182e1034239e428e87e308ae03840a78beb02e2130476188dc816f193417081a1054213b472b8ec31cf2147426c8457005605ec05b8d1b07ca356c2ba40b781c222645f684c1016e095a150c98b098e2602149c12b1cf2142449a850905c206840b8889902860a0c0708293098e262a149c97b191e2012148c45d10050a3e4ad80af117503ee22b85ee81d303a4309853a80fb0eb411e818700fa29d418c82dd01f63b042d08192850f0e64376427787fe353442b425f8296148c1234005800a1da212dc0050f0104660028118849b00143a0423f800a2d22119c005078908c60028844845700144734227800a216a111c0051401088600289e4843f00144d6420f800a27a2101c005140d07f6002888083f3001447841e9800a23f20efc00510c9071e00289de837f00144b541b9800a26fa0d9c00510e506be0028976834700144264197800a254a0c6c0051261062e0028920831300144674185800a22aa0bfc005118505ae00288a282c700144a74161800a22320aec0051291056e00289a882a3001444f414b800a267a06ec00513fd028e00289f6802b005455f83ad029617343a380418b822b5a00ac7cd014601040e9839b002a187c00140418f9a08f402082910ade028c08f8a9a80831f340518abf04e60eb400a829b0c3e01040c980dd05be252a00ac5b10b82005400141418aaa1a6a09ac193042e0afa08ac63b0c7a00a2059c115110a02cc4444115815e02c448d40cf86b6377204fc10b00a500860438005004239e404f8a068043001473c802112ae00141908763027e05e409a80cf169204540b58c8a819f0c840b081510ec6023c06781850f5a056a08ac005022a241a09ac0051172045622d810c804339e408a80890041033e00280cf13ed00860028b49004201fa067c08f0ec63ae42d28e4104bd008619c81a102d6033c0028473017a281c112816b07022984150812902fa0084624854907f20fea010c00506aa1a3c490802101ce0352094c00513690436190810d0ec504560028e791185020e01d802b1de6020c77841098c92188a06ac5050d7d028621c8e2080ab0154002872a813b001449c4055800a20a440582c51029014e01d811480a31a94014403b807604cc02a403b80aa014c764805300a2014c04e84f1014200ec17f864d16ee136427c81a301aa23cc1d189cb12da02cc08440d5903a20043f3881b01aa207a050c053013a13c440c89b90252259417f88eb014226da094cce7137612e44db4109939629b44e3409d80a60154764803b0212014c3268b7709b2147422b81a309f213c417f809d0252242c1d189f313f20a4c4c5412988c612e44c0828f13dd042601d80530c9a2ddc26c851d08ae068c27c84f105fe0154084879f119204a44ed89d512e6028628580a08253118c2fe8129097206fc4e9412983a225c44b7841b0d960282084c82510061fa4413882301ab16d40e881c68077014c02a839b035e08fc1d68339031600ec0e4405380aa197404380550212014c30780d51ac1014e0028055010e04240488649067227fc0298225047a169419f893680a7001410189110a060744029841b0a860bf45024109800a0154101808702120244488860f01aa1eac002860f1241042602a8203010e024409481090f5604ae002899082530eb40e9839b04e62974074811080a709cc1cd8052822300144ab4109800a237c3c4890682070d2c17d40d589ee0ce411f82e3047a169478180d504ca0cfc3b2836914a6029c22240e9957e08f4258819280ab03a47698055132a39ec07484f11da601544e082ff01d2015476988210f0a23ca03dc00500f503a60028055017a01ec04840bd800a2742041c35b0e39015602a8573000a26d4002805501061e9c04fc09f1409020e0028055010602444ff86b1132102a60028a04813f12e44fb40839956133c77a81030672061c3948b1d0415015602a80830c9a2ddc28e84d908ae068c48584b91205020e02a807f800a244202ac09f00fe00144da809f0106015403fc64d16ee147426c845703450156002815d09ea0e8c28181d107120244074853d059201643608649064a1a3c34886ad0d6e358403f85a5132218e431b878d1aa2015430289ff0b8e02ac0838227088207a204fc083013a1e144d784b9134d027641b84b910650246002883a8107024465780910c9a2ddc28e84d909f2115c0d1809f0106279c2fe809d12b226644ee82328107115c05484f107360ef409f8082815323d425c88f88107027c041899b0972265a041c9e7010612e44e9408388c6) (q (ReplayFast.packedGroup 6 0x115c67e80e50af22a7c06c42718366046422b84ef108212cc28d80ab144107ee08c826110a606cc277845901a2170c67f80e5088615e420e85d1052e07ea130c84f0782219c130885d058a09bc0d9811908ae09c42e382b284c306cc08c84570c9a09c452185ab04c1097e12a81fd17bd08ce1ad8d8e84570d1c04c421f813a08bc0c44051837a01420f6c10505ba2ff20e4c93b0596248a0c2c1c9030a042c77c82de8393030c42741858222030c284818512a200c408581c584b600aa0c2c2830231056e1348bd682a305446068269182105460fe8231181d052e5ec81fd17ad052673d80058216028c0e482a1000a030c02a823304be04fc04f8185029208840a5810b013e06140f48ca7066a06043b381cb00560234360868f0d0607b421f81c6800b097c09f80c30216028c04f81c904660a8402a82c9000a05441158149043e329c19a81810ece07140e5802b02f2023434e868f0d061ad421f815a84bf030c0e4825f05c30b24094425f813e07a412f81848393021c165812b01d303a408841758326218a01dc03b0055029605282e0818739ac061406389da11a4740806309d5030e73d80c30592021a061c1291cd60ce403e810b0146027c0c380c3039205d40e242e188660f6216dcbd5035630820d1c077034506860d0809900ee2efa147c6390c6e0a3c2f642af819e3382148c5190bba145a147c5f50f5d0a161428c5703fa313a142c23104d2312a140c03d07de13b455b427d89a60bc2027c415009d09de20b804e84d3104c027425b8982013a12cc4b9009d0956207804e8463103402742198816013a106c409009d07f6203804e83e71064027417d92b605f20f6c6b505b505ee1ba817a835f0a440d7402f875a00ba0a7c2730cf105360a6814e83cb3bd42534037823e00da0edc53903e5075e1be86ba839f07e4118828903f906760ce80f704920a3a0e1c25b031506c6263804e835b184423741a78a0e0aba03bc077009d069622a804e8333118c170417d84aa261a042c08b010a007a08ec1cb012a046207fc1c3034d03ee6d4827681f30fe402740eb876233bc16b817d061e066205bc2ef034502d60d8804e807f0f0472c80f90e921dd40eb803f03da02b61128160807f39643ba8cc701f21d2408c82ef094a075c01f80ad017a2b7c0bf40ad8eea0ec407c8ca3094a396466381d7065e1d2418881190ab61624225827304f21dc446980b704a616642ed80ad024a098a056c04f024e010c208407d866a01f2053c411009d028e03d809080cf0f740274063814e09f2027c1cf05ca018c051804f134e20cc28383a10592193414189ef0d6203b420d8981023a22cc1cd82eb16f621a4082890303a2150c2828219193a1a542668a631c7a172c2e486d3090a02ac0568595138e180c4f787a1014627cc3bf846708ca0f7c6054063809e028c373806301d622cc4f784b50d0e1bcc03382811065019e03180eb116612d434386f314c219242da80b5142e1a2c03380a3009e141c0e8845d0a2a27cc282841b086202e2075c0fb009d019e0278903034a250a031c0ff1206028c027850700c619240e689ef092e074403380eb0a86141420d86910d2a09a4330845107ee332c25540639302019c07f8903035a271c0ed88b3009e028c03183b50d1e150a0edc3a30216014c5168868835b09cc000839703b622cc0e981ac83b70e5c07f890300ce09642a1406781fe20cc4c0890303b6028c74888b30746013c03389c705120ba443441db8146013c283864908ba076c17c85330c222be43c184ae81ff2604051850905060c0207dc357014503962e180fa80b30cac142404f81ca22cc106804f0876271a027c0a301ca22cc02785731205013e027886913ea07944ec832707ce1924027886913ea03fc64e86d30746028c07288b30a3a39e422b883313de016417e42698146118426c80b9039a27ba106c04f10d20bec4fa41e581ca22cc21a80a281cb03940e7c3c113b103961c7804f10d227d405182e5106608340e789c702860c9c29b86810d0e1a1464e86f30d8e03fc25d89030a120a0c4f7828101620394217863f09d20bda0e7c2fb039e028c27683090a12140414189ef144602c420d86810d0e1b0c379846103ca0392106c83310d208344818869106609a44e38943000200944c08c9101fa269a134c38f028609a44d380fd1285096612c868e841b0e3c1d180ff16760f9c106868f064a271c443898085cb39e4051404f93ea0c1418589d901460e0c73c82ff0dc600ec41984ed13de22cc4f9804f039e118c34582e486170c144ec89f5014639e401d883311660c26481830907020e8c051864d0f2a27bc27781cd09b6150c347868309663b8c055856913010c261c083a30146115c3ca89ee860b32bc05142fd8376260202cc42307063a44175802b023220cc17e8059134e0c0600a894285fb0c9c4e3843b05f712ec4f942f989a2330a17ac559116a02bc4c141a7834e0462178c4db0a310bbe04e832703190bb62cd86170b9e092c2c6422f85e20e8c177822f0da60bb463e42ef85e20e8c17742f180f602f2177c6410b290bb6165812b1ac216942a180eb0c921414085868f0d221a0c330853702fe325422f80dd155e17b2175ce9100a50b9628080b885c70fc468f83ee85c3106c354844685bf12ec015416b85be06e41c0816a85bf) (ReplayFast.packedGroup 6 0x1174088402d85aa0d842f0857f054a033c3bb84770e59009601685db0bae00940228ce508b600dc01685db066e09b2022c1250189009601685db08b60094092808b1b5e01041f88284804b00b42ed8024807300dc133402d805a169401c81250082116c04583f104fe048c08580451876315c5f98c5b18060ab402b80cb186609446154045808a08342b58c50808b31942268c04807300b401c85a5014d00e622d8337043a33e438c875504d900de67c80a6805b33940168337159500b601684030a6236a46cd8ce5066e0a7c132402d99ca1174016812305b20aa4094402d99ca1794012c33704d5007e054806701b9003e0b1806702b9002e1e08025010e003c005812b058a04a2005c00f003e021c012800b005a0244109817f025604a438180dc805b01ec05e8087005a007c08c800f055600942ca86d50d5a04ac094878d01b9003e00f802501fa003c056401f803e03f4088403192d2020200fc0250256007c04882ab010e00b4051802103761b5c33b8055039a04a403b88c4803f009400587d508b6007c3248225025a290c19b85a5107a16fc10386090581007e005845b0faa044419b85a500620b540ab806f04861eb405f8235003e367c104825d00b900c6005821302fe0aac0438025005a04ac01882c501ca1df405e403182d20a241134025805a002c3ea8295004a024401f8213006e046401885bb037a1704043810702fe0aac05e8327028600e41238337040209143428075063e19fc0db4031805a002c0128091006e0464109817f007e0aac14a8031008a169404380bd0286091c34086830df21b5463e86490bce171c10180dd0a0203e402540458232021c0bf82ab017a00e60a182470d061b546b08c7c806f0a543ea845b09e6170c068812f01ae34842af833704a60a8a012c02d0216021c005803100560a541d78037016e03f403580f918760b2401282a0806f042c005803100560ebc03580f918920cdc04c81a317b100b601680e9005a002c0448031007605fc0488037015602c401d80a30056024404380dd055605ac0948149067203b407c8039023619cc33b86f90dae06941dd85c70c9235842de85a5008209d201cc1110b4a03ec0f98c70806f002c0188089007605fc25986870cee02440a48a37025100b603e800b0112028c018803b02d605fc048802d015e04aa016c14909661a0c36a86870d5e0aac05e8087025204ac1db828b0435009619382268043073419380bc80170f04010800b0442077c77c84bb041d002e02f8025001605fc010802d044a039405480bd066e0c9c17984bb05a21a5c101402d80160934012c32902223be419583af0072286c02f82d5001635342d2806f03ea07743d684d909ba04f40128045016a00dc016404588b6048c18680a68073064402f832b0336169403787ad007207ac3a4830d050900e602f80210656066c2d2819105aa090c00583af017e00e4004816f0ff60fd4035828480730cac12985a500dd002e1d7800f15e2017c0f2877301e2002c0a986d103221c2a005c00f066e2bc402f81e501e21dcc00785a500160644129808504da04e4022811c80172bc402f8773075e077426c84cf0016078c2cb872480172bc402f83af03ba003c2d281e51df2002c045811f024607ac016c2611d4a06a4684400b801e008457885a500be00b477c83af00c2002c31782b106d22cbc338803902310186578805f075e0774267877303ca003c39287ad03ce01140fb85a5056100861d781871de20184010800f0076023c19a81c080c3057c51f805e80430f04010805f814602f404380a900c206cc1818d6100c2017c0d9809101fa0cdc155808305a21a5c16f408385c202a40e685fd028e075a030c0a3015202f404182ab0146024404f817f02d6052453486830daa027403083ba813b024404f80830526018632489bd00c1020e02f807d80fa0442030c2590055017e051809100be00ac030807f015202f40bf8087045e020c2d2824d02120362041c225155901860438091013e01fc048822f01b1017e12c80a8807306c412d8222806706240e88038801f003c088401b820e0c8a007c6e3001e00cc175850909e2020c0a68c85077a031c05d823b003500ce0078033013e017c030809080bf003c04f80910f7a03d438f8ae3007306340ae81630316065c28085fd0331003e08c800f022201dc085805f030a2f4a007c00f013a00e4088409d8ae60242030c03f0386027201cc0c70e6d003e00787fd0072003c02f8119030a01dc5e94039801e02440c2845f1879003e088850909e2390c64282bb06b603c400780391d51017e02f806107862824642405f8a1232a40ee805f06b62842066c4f51a761c3a04ecaf1013900ce029802d8736297c48c843d019a00b4267803300260b9c1d78ef90e66002c01c8047121a04c42f0806b014d07f612a823103fa2f4c61f8db91871052e0a5804f04aa312a159c6490a261ec2008c7bf090e149c159801119e10b0e7338d4f1c820b0a159c52907d20f6214bc23117b1056e0ad8bda8507088403381c680b302f402c811084e303e4228426198aa31341068c6083f709cc1d686cd0ac907360fd81b301b2211c28481cd023107ee32681b281cb036442381b30ed6046206cc1b30c9a098442983c110ce0e8c0d9811903f61f3c37d868f0d06170c138860f0b86))) (q (q (ReplayFast.packedGroup 6 0x10a462c4043801e0a9a013c043008e0132008c08717b500263c9804b002201b4004800719e2009c29383ed090201aa008c0111a110236672840304cd022e601820d180902260da8255035607cc63b8311184d01fe025804908d201fa027c15b03e6013a03fc07f0069013e044815a805f00bc637804f17c502260278c4e810f07cc14b40858096012404940838912072a040cc0104d23012014c029032603ca012c013006d0016012800480ff0acc002407d8522001203dc2810009018e031800480f30e14002407384fa0012038c307000901be0d3800480db0b8c002406b83b20012033c171000901864b3800480bf2dec002405d99a6001202dc42700090166721800480af3b0c00240559cae0012029ce6b0009013664280048097141c002404989da0012022c509000900fe22b8004806f147400240358a320012019c4f1000900be0f9826917bd00862be8ce5061e0af200dc6510009005e00284dd09aa1464273837709c60aca001c00509e20e6c1de802f002e000c00d8313000a125474880531a8e00ac6a6849c8037001424a80171d22014c0178d4700420e6c508800304e60eb4125801b06e20c7408a859f0c7a353400080a70c921c3431c401b8fa6082c00d402f8492000a00bc005073613c41de800500063a44029802f000e01c40368173002d00be002819f08e204dc30c80050a0e12ba010c23d000700141cd84f1077a00140178005075a3a44029839b03a6000c01080030026074c1cd82b702ee006e2fb8004802719340024003800a19340028e9103a6014c1cd801303f600cc27881e71962030430280028027001401983ad1d22014c27884e309ba004c12b848a802718f41b8833700f2004c6a0801b0646149c2cf861919be029a019cc9503a609cc1d6839b14ba00cc0de827307360cdc024829a8067149c1f8402f81a617da010c1fb1a8208b200ac01504be31aa00ac25f009e2f82005c613158500160888015000a002c0484015868e021a005c03f0366001404880330252002c324800f022208f419b85a503b6290c13285ed0aba064a005c111036600cc09483ad001601fc2828383006a0014048823d002a04ac01082d50656286c0bc81f10d1e32742d2802f0e8a0f34135803702fe112414340218706002c03f81b3006a00841dc8b3b0da6080c64e80d501ce153a00ac00b00fe00d40028091002a09cc3e680d101ce1d5c06a802108a500ce005807f070600140488d0d0d1e1d1408880450256012c01980bd00b201340bf404b800a0244007864914861b942d285b10b7619a414c40459a1a1a4435b80050122003c0778035058a0f446a88649037d00fe007810c806f00dc09540058782021c03d80bd001601fc002803f013e05fc2a1868f193a1b4c11288a8807f002c0e68005043d00d6005823e800b002c043807b007e05ac0bf80350c9208fc022800506960eec36986d5193a150c61b835503f101160e6822f039d00fe043810b00a60734117800b00fd00d6005810b006a028c0e685a500be1f5419b86390c6e181430b803f042e05d201fc10b020a0b740438bff045e00fa01ac5a50216017c1a581030c6e0adc2fc8609013e05fc0b580450b62191c3a68663048e04fc0e5808d1ca60a141f8843700690116085805f06960adc08585a50696355c0898005001607b201fc327001607e201cc075036a0b6a01ac6df051d009612d81b11072141c7618b770fb9007e28180ef083609c2007c45d001e05fc22d802502560f5c06e400f8782003c22e8086801f007c22e800f0251007e22e845b004a007c22e845b004a0e8409580dd017a09bc16285b515c60a34347800b1a1a01fa00fc43b02ca007c09582c5187100ce1d083270941003e01f802508ba116c1e08035001e194c174822502c204cc019400f88ba0094007812a806f343c06e400f8216117422d8025007e0f0401a800f006e00e42da80dc8073037400f80a902323a7c37b86f30d161d2c5178a3d02fe02f403f81950d46080a01bc1af038e0a0c11081e90b6a106c21581d10dde1bcc11b874b041e28f468784470c3206e4324839c801f116c01a83c1004a11742f085e5192616940ae8225001e137c0c54035875a00dc022803700720b641d687d505da04d429480350302012c0648144806b00dc01c82d905da0eb43ea813508ba00d41e0802508b602b401f811902fe042c11e80db0a9e022c19b823306da08e41bf8449017a050c0878c15182e306c5fc8327059d012e19c8214807300dc01a83ad004a116c0938bad0f3600e40718043014e01162ed82bd057e092c1b6835f06e61f542cf8228807300dc22d8035004a0f0422e827901b602b201bc035075a0f04022836d056a012c01c80370b0e2a4a025c45d004a116c2d280ac808b03dc01a83ad0782009422e845b05ae00e42ed8863015900e6091845b006e08f401c4037806a0f04012845d08b602b201ac4f5006a04844d581e2806b00dc1d682d305720afc06d85cd009601142348127018e02ec44b805b0069012e27a81251dba078c0b38096808b00fc22e850d09ea074c066812706c602946c48724806f13d40e9803f08b611741af837504f209ec1ec8045024a048406383bd019a055412485db006e0b0c2868487014d01161af8b32806f067444b84a300e500b6127800715060cbc0164025804a) (ReplayFast.packedGroup 5 0x3fc04a8d1b06220c541c9804b00e201bc01a84d5001100c62d28007005e002c01f8cf902320904133808d010e02245ed402f800e002c007865f0132153c016c00b001e00fc00fc1c50231001e005803f001e04140168033007a0104017804300d21f841cd801f0062001c03280130b4a00ec0ff82cd07e2179c2d685270ba1007e0078041007a010c3f0802f001600fc08c801f00ee00b40e98105141e16945e6823104d22f2c0048bc88087002c01f8119005a003c03c81c480830f0401e88ff005e007c005803f023200f403b802d023619dc36b800b023217cc2ca88f3087606c4485403d801600fc08c801f00ee0f040c7803d040a232a01ec02d0736007c42583c1031e002c01f811900ee1bec3488677022e02ac02c401f801e1fb4007803f106a002c08c83c1008200f44068751102e1a4464e81e10cc21b4c193801f144a20843fe88390c9216940c14041801e20aa01ec02f005a0e6c0e8800f007e20d401981050ea2205c34886950a0a106c05c866108c2114400f83f710721ff4025817b059a00ee2d28150805f003c2b3402d801e159c0078105001600fc08c802f005a01dc53d8a79178e00246cd8080805b00bc0078105007e002c53d8a790012300401d8be90aaa185467a802d04ee301201dca79007e29ec0048c01001e20d42148c070bc20202017c02f0076003c082800b007e04640358c03007a09545e3403d810a0032017c053015600ec005803f001e00bc04c803d07e2010402140538076003c0828053001600fc08c800f17d2028434f8b630a52029403f806b84b620e2029c00f020a002c01f811900ee2fa430a8bc6807700ec0078105007e002c5f48c031802185410c8bc68077003c0828053001e0414017803b02a1014e01f800f106a3004214808b0bc2301a021c03f001e05f201dc00b008500be005803f023201dc0078105178d00b65068a0f007e002467a8bc904d22f32015c5330f0606b2012c5e1005d002e012800f05d200ac0128083007e002c6dc85d31249002e0418e7b0b4a027400580250106176c2f082e9001e00ec01f8097028200b404b82e9004a003c01d803f0282020c61a85db0bc220d40298cbf00d500b606181c9197e0aba005c0830b4a009404185e500e6176c2f0800f01260ce473d809d0fe2154c14e80cf0b3600b40058050813b0ba40128083186a00fc0fe8c3a812f0ba40418c350295024e1748025010630d4007803b007e05040a5408385d2004c04983390c6e18e47338083014d024e19c8013004a00fc31c8093007a3a5a049c2e91b520a12048c0130b4a18dc20280a719f209b2047c0b3042101ae07c856d17e6)) (q (ReplayFast.packedGroup 4 0x3c00b81d5007e00ac0028007001207bc2f384051646056404c8025030a1ff2003c017000201140ea803f0016003c39e893f003a161c24c878700c612bc09d80fe800b00040228e2b170e361a001c001008a001401f85e5006a01cc0248c93005a0054037857b0bc2003c2ed8001008a167c2d28003000d00560008e0b1c0e1cf2003c00b01322be400a80510fe10016000803f001e001c41a83ab0036238c3d180e1008a002c08c80350092019c011822b177a06c41638004800f00041d5801b078e0d7c01f800f00b6017404d800b000e176c70583111d9a12643c38db70295001e00083ab00360f1c1af88e3007e003c3d1805b0016038402281d5023200d4268804900ce006400381b105e9006624c807b01d60a12003cbc5141608c41348bc300122f02000c001005e001c02785db0042052a001c04b0bb600842cf859b15f200a2000c00103a600bc003803f0016003c013806102ca0fc400185290032120c016804b00fe00c4685805880630d8c1ad800f007e00cc0a781d300fa13ac44e82be8033009c036804d01be03fa000c02f007e000401d8d148003003c005803f19f2001c08c8031007a0fbc1f880490a520714025806d00ae1924000801902da1a4c070808f04c606843f7403d805e00ee0078101008e001c005803f0232) (ReplayFast.packedGroup 2 0x4c01b800f007e000c000800b023201dc03a832f007202443fe400180020114002800b007e04640018077001e004c02a8067004601dc0d881f30ff2169460d400380060016000801300bd000e005803f001e007c0018001008a00fc0098055000a001c0068284800f000c00880058026000402280550016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24227 : (runProg 6 (evenMask 217) (s24227,get4 s24227 0) p24227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h40 h44 h46 h62 h63 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s24227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5838,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7072 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z167 u20 20),Z5068,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1099,(R Z6122 u88 88),Z1099,Z1099⟩,⟨Z2170,(R Z7770 u40 40),Z2170,Z2170⟩,Z3451⟩,⟨⟨(R Z348 u103 103),(R Z5270 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1349,(R (R Z6336 u16 16) u80 80),Z1349,Z1349⟩,(R u45 (R u39 Z2393 39) 45),Z3708⟩,⟨⟨(R u91 Z541 91),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1503 29),Z6554,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2612 113),Z4316⟩⟩,⟨⟨⟨Z35,(R (R Z4837 u63 63) u127 127),Z35,Z35⟩,⟨Z924,(R Z5984 u88 88),Z924,Z924⟩,⟨(R Z1920 u103 103),(R (R Z7296 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u1 Z206 1),(R (R Z5114 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1146,(R Z6188 u88 88),Z1146,Z1146⟩,Z2209,Z3498⟩,⟨⟨Z383,(R Z5322 u20 20),Z383,Z383⟩,⟨(R u91 Z1411 91),Z6384,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u49 Z2490 49),Z3773⟩,⟨⟨Z565,(R (R Z5541 u63 63) u127 127),Z565,Z565⟩,⟨(R u29 Z1555 29),(R Z6610 u40 40),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 Z2667 120),(R (R (R Z4585 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4920 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z6024,Z969,Z969⟩,⟨Z1973,(R (R (R Z7429 u16 16) u80 80) u88 88),Z1973,Z1973⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z281,(R (R Z5182 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1199 u88 88),Z6240,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u44 Z2251 44),Z3550⟩,⟨⟨Z460,(R (R Z5376 u20 20) u100 100),Z460,Z460⟩,⟨Z1453,Z6438,Z1453,Z1453⟩,(R u49 Z2524 49),Z3868⟩,⟨⟨(R Z612 u80 80),(R (R Z5607 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6721,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u120 Z2773 120),Z4734⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5002 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,Z6078,Z1035,Z1035⟩,⟨Z2083,(R (R (R Z7462 u16 16) u40 40) u80 80),Z2083,Z2083⟩,Z3335⟩,⟨⟨Z297,(R (R Z5221 u63 63) u127 127),Z297,Z297⟩,⟨Z1307,(R (R Z6300 u16 16) u80 80),Z1307,Z1307⟩,(R u109 Z2322 109),Z3635⟩,⟨⟨Z500,Z5426,Z500,Z500⟩,⟨(R u93 Z1487 93),Z6496,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2557 113),Z4136⟩,⟨⟨(R Z718 u80 80),(R (R Z5724 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1730,(R Z6820 u88 88),Z1730,Z1730⟩,(R u120 Z2878 120),(R Z4768 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5954,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,(R (R Z7078 u16 16) u80 80),Z1821,Z1821⟩,(R u124 Z2988 124)⟩,⟨⟨Z178,(R Z5079 u20 20),Z178,Z178⟩,⟨Z1114,(R Z6138 u40 40),Z1114,Z1114⟩,Z2182,Z3456⟩,⟨⟨(R Z352 u103 103),(R (R Z5284 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,Z6350,Z1355,Z1355⟩,(R u109 Z2412 109),Z3738⟩,⟨⟨Z545,Z5488,Z545,Z545⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6570 u40 40),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2616 113),Z4334⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z5992,Z930,Z930⟩,⟨Z1943,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1943,Z1943⟩,(R u124 Z3091 124)⟩,⟨⟨Z244,Z5142,Z244,Z244⟩,⟨Z1154,Z6198,Z1154,Z1154⟩,Z2235,Z3525⟩,⟨⟨(R Z401 u80 80),(R Z5334 u20 20),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u91 Z1440 91),Z6392,(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u113 Z2507 113),Z3799⟩,⟨⟨Z573,Z5554,Z573,Z573⟩,⟨(R u93 Z1581 93),(R Z6622 u40 40),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2688 49),Z4597⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4942 u20 20) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z979 91),(R (R Z6042 u16 16) u80 80),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u39 Z1989 39),(R (R Z7435 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3264⟩,⟨⟨Z285,(R Z5197 u20 20),Z285,Z285⟩,⟨Z1209,Z6254,Z1209,Z1209⟩,(R u44 Z2260 44),Z3589⟩,⟨⟨Z478,(R Z5385 u20 20),Z478,Z478⟩,⟨(R u124 Z1458 124),(R Z6454 u88 88),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2528 49),Z3876⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5619,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6738,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u39 Z2803 39),(R Z4741 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z6086,Z1039,Z1039⟩,⟨(R u109 Z2110 109),(R (R Z7487 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3352⟩,⟨⟨Z308,(R (R Z5234 u63 63) u127 127),Z308,Z308⟩,⟨Z1321,(R (R Z6306 u16 16) u80 80),Z1321,Z1321⟩,(R u109 Z2326 109),Z3644⟩,⟨⟨Z504,Z5434,Z504,Z504⟩,⟨(R u93 Z1491 93),(R Z6504 u40 40),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2577 49),Z4196⟩,⟨⟨Z722,Z5738,Z722,Z722⟩,⟨Z1755,(R (R Z6886 u16 16) u80 80),Z1755,Z1755⟩,(R u120 (R Z2889 u88 88) 120),Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u20 20),Z5962,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1828,Z7139,Z1828,Z1828⟩,(R u124 Z3028 124)⟩,⟨⟨Z188,Z5088,Z188,Z188⟩,⟨Z1138,Z6150,Z1138,Z1138⟩,(R Z2186 u108 108),Z3464⟩,⟨⟨Z359,(R (R Z5306 u63 63) u127 127),Z359,Z359⟩,⟨(R u91 Z1394 91),Z6358,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R (R (R Z2459 u16 16) u40 40) u46 46),Z3758⟩,⟨⟨(R u91 Z550 91),(R (R Z5502 u63 63) u127 127),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1527 93),Z6582,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z4388⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4862 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R Z6000 u40 40),Z934,Z934⟩,⟨(R Z1949 u46 46),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u124 Z3100 124)⟩,⟨⟨Z262,(R Z5151 u100 100),Z262,Z262⟩,⟨Z1169,Z6214,Z1169,Z1169⟩,(R Z2239 u108 108),Z3533⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5347 u20 20),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1445 91),Z6410,(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u113 Z2511 113),Z3816⟩,⟨⟨(R u44 Z580 44),Z5572,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1593 93),Z6662,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2734,Z4656⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4957,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,Z6052,Z1018,Z1018⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z7449 u16 16) u80 80),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u124 Z3309 124)⟩,⟨⟨Z289,(R (R (R Z5207 u20 20) u63 63) u127 127),Z289,Z289⟩,⟨Z1254,Z6270,Z1254,Z1254⟩,(R u109 Z2314 109),Z3613⟩,⟨⟨Z489,(R (R (R Z5402 u20 20) u63 63) u127 127),Z489,Z489⟩,⟨(R u29 Z1473 29),(R (R Z6462 u40 40) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2532 49),Z3881⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5646 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2839 u103 103) u127 127),Z4751⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5046 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,Z6094,Z1065,Z1065⟩,⟨(R u109 Z2122 109),(R Z7654 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3375⟩,⟨⟨Z328,Z5242,Z328,Z328⟩,⟨Z1328,(R (R Z6314 u16 16) u80 80),Z1328,Z1328⟩,(R u109 Z2359 109),Z3672⟩,⟨⟨Z508,Z5455,Z508,Z508⟩,⟨(R u93 Z1495 93),Z6534,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2588 49),(R Z4256 u20 20)⟩,⟨⟨(R Z747 u16 16),(R Z5768 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1761 u100 100),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2893,(R Z4785 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z920,Z5976,Z920,Z920⟩,⟨(R u44 Z1838 44),(R (R Z7191 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u124 (R u91 Z3035 91) 124)⟩,⟨⟨(R Z192 u100 100),(R (R Z5101 u63 63) u127 127),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1142 u88 88),(R (R Z6176 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u44 Z2197 44),Z3489⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5317 u20 20) u100 100),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u91 Z1407 91),Z6366,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R (R Z2484 u80 80) u108 108),Z3763⟩,⟨⟨Z556,Z5533,Z556,Z556⟩,⟨(R u93 Z1532 93),Z6592,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4893 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u20 20),Z6016,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1963,(R (R (R Z7424 u16 16) u80 80) u88 88),Z1963,Z1963⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z270,Z5160,Z270,Z270⟩,⟨(R Z1195 u88 88),Z6224,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u44 Z2244 44),Z3542⟩,⟨⟨(R u65 Z440 65),(R Z5368 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z6426,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,(R u113 Z2515 113),Z3850⟩,⟨⟨Z593,Z5599,Z593,Z593⟩,⟨(R Z1629 u16 16),Z6680,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u120 Z2763 120),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4973,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,Z6062,Z1025,Z1025⟩,⟨Z2071,(R (R Z7456 u16 16) u80 80),Z2071,Z2071⟩,Z3323⟩,⟨⟨Z293,Z5213,Z293,Z293⟩,⟨(R u93 Z1287 93),Z6284,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2318 109),Z3618⟩,⟨⟨Z496,Z5420,Z496,Z496⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6476 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2553 113),Z4015⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6784 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2871 120),Z4757⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5062,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1082 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z2151 44),(R Z7733 u40 40),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3399⟩,⟨⟨Z334,Z5261,Z334,Z334⟩,⟨Z1341,(R (R Z6326 u16 16) u80 80),Z1341,Z1341⟩,Z2382,Z3680⟩,⟨⟨Z512,(R (R Z5463 u63 63) u127 127),Z512,Z512⟩,⟨(R u93 Z1499 93),Z6546,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2602 113),(R (R Z4276 u20 20) u100 100)⟩,⟨⟨(R Z773 u80 80),(R (R Z5801 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u39 Z1770 39),(R (R Z7038 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2946,(R Z4792 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4802,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5842 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7073 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2982⟩,⟨⟨Z172,(R (R Z5072 u63 63) u127 127),Z172,Z172⟩,⟨Z1107,Z6130,Z1107,Z1107⟩,⟨Z2171,(R Z7775 u40 40),Z2171,Z2171⟩,Z3452⟩,⟨⟨(R Z349 u103 103),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1350,(R (R Z6344 u16 16) u80 80),Z1350,Z1350⟩,(R u45 Z2395 45),Z3729⟩,⟨⟨Z542,Z5474,Z542,Z542⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6556,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2613 113),Z4318⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4849 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z5986,Z926,Z926⟩,⟨Z1924,(R (R Z7298 u16 16) u80 80),Z1924,Z1924⟩,(R u124 Z3085 124)⟩,⟨⟨(R u65 Z221 65),Z5122,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z6190,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2229,Z3500⟩,⟨⟨Z386,(R (R (R Z5326 u20 20) u63 63) u127 127),Z386,Z386⟩,⟨(R u91 Z1412 91),Z6386,(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u49 Z2495 49),Z3793⟩,⟨⟨Z567,(R Z5544 u100 100),Z567,Z567⟩,⟨(R u29 Z1556 29),(R Z6614 u40 40),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u124 Z2669 124),(R (R (R Z4587 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4931,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z970 91),Z6030,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1974,(R (R (R Z7430 u16 16) u80 80) u88 88),Z1974,Z1974⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩,⟨⟨Z282,(R (R Z5186 u63 63) u127 127),Z282,Z282⟩,⟨Z1200,Z6242,Z1200,Z1200⟩,(R u44 Z2253 44),Z3555⟩,⟨⟨Z471,(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),Z471,Z471⟩,⟨(R u124 Z1454 124),Z6440,(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u49 Z2525 49),Z3873⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5608 u100 100),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1654 u88 88),Z6722,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u120 Z2776 120),Z4736⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5005,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),Z6080,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z7467 u16 16) u40 40) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3337⟩,⟨⟨Z298,Z5224,Z298,Z298⟩,⟨Z1309,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1309,Z1309⟩,(R u109 Z2323 109),Z3639⟩,⟨⟨Z501,(R (R Z5430 u63 63) u127 127),Z501,Z501⟩,⟨(R u93 Z1488 93),Z6498,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2558 113),Z4147⟩,⟨⟨(R Z719 u80 80),Z5732,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1735,(R Z6823 u88 88),Z1735,Z1735⟩,(R u120 Z2880 120),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5956,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R Z7108 u88 88),Z1822,Z1822⟩,Z2992⟩,⟨⟨Z179,(R Z5082 u20 20),Z179,Z179⟩,⟨Z1116,(R Z6140 u40 40),Z1116,Z1116⟩,(R Z2183 u108 108),Z3458⟩,⟨⟨Z353,(R (R Z5297 u63 63) u127 127),Z353,Z353⟩,⟨Z1356,Z6352,Z1356,Z1356⟩,(R u109 Z2421 109),Z3739⟩,⟨⟨(R u91 Z546 91),(R (R Z5493 u63 63) u127 127),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u29 Z1508 29),(R Z6572 u40 40),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2617 113),Z4336⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4858 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,Z5994,Z931,Z931⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z7402 u16 16) u80 80),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u124 Z3093 124)⟩,⟨⟨Z247,Z5143,Z247,Z247⟩,⟨Z1155,Z6200,Z1155,Z1155⟩,(R Z2236 u108 108),Z3527⟩,⟨⟨(R Z402 u88 88),(R Z5335 u20 20),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1441 91),Z6396,(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u113 Z2508 113),Z3800⟩,⟨⟨(R u44 Z574 44),(R (R Z5558 u63 63) u127 127),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1582 93),Z6654,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2708 113),Z4599⟩⟩,⟨⟨⟨Z88,(R Z4945 u20 20),Z88,Z88⟩,⟨(R u91 Z980 91),Z6046,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u39 Z1994 39),(R (R Z7444 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u62 Z3280 62)⟩,⟨⟨Z286,(R (R Z5198 u20 20) u100 100),Z286,Z286⟩,⟨Z1215,Z6258,Z1215,Z1215⟩,(R (R u44 Z2266 44) u60 60),Z3591⟩,⟨⟨Z483,(R (R (R Z5389 u20 20) u63 63) u127 127),Z483,Z483⟩,⟨(R u124 Z1459 124),(R Z6456 u88 88),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u49 Z2529 49),Z3877⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5624 u63 63) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6739,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u39 Z2806 39),Z4742⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5023,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u88 88),Z6088,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2115 109),(R Z7643 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3353⟩,⟨⟨(R u39 Z309 39),Z5236,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1322,(R (R Z6308 u16 16) u80 80),Z1322,Z1322⟩,(R u109 Z2328 109),Z3647⟩,⟨⟨Z505,Z5438,Z505,Z505⟩,⟨(R u93 Z1492 93),Z6516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2578 49),Z4219⟩,⟨⟨Z724,(R (R Z5742 u63 63) u127 127),Z724,Z724⟩,⟨Z1756,(R (R Z6902 u16 16) u80 80),Z1756,Z1756⟩,(R u120 (R Z2890 u88 88) 120),(R Z4774 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z905 u20 20),(R (R Z5970 u16 16) u80 80),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u44 Z1832 44),(R (R Z7173 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u124 (R u91 Z3029 91) 124)⟩,⟨⟨(R Z189 u100 100),Z5091,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1139,Z6154,Z1139,Z1139⟩,Z2187,Z3465⟩,⟨⟨Z365,(R Z5313 u20 20),Z365,Z365⟩,⟨(R u91 Z1395 91),Z6360,(R u91 Z1395 91),(R u91 Z1395 91)⟩,Z2475,Z3759⟩,⟨⟨Z551,Z5516,Z551,Z551⟩,⟨(R u93 Z1528 93),Z6584,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2651 u20 20) u56 56),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z6010,Z936,Z936⟩,⟨Z1954,(R (R Z7414 u16 16) u80 80),Z1954,Z1954⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z263,(R (R (R Z5156 u63 63) u100 100) u127 127),Z263,Z263⟩,⟨Z1172,Z6216,Z1172,Z1172⟩,(R Z2240 u108 108),Z3534⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z6414,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,(R u113 Z2512 113),Z3817⟩,⟨⟨(R u44 Z581 44),(R (R Z5576 u63 63) u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1606,Z6666,Z1606,Z1606⟩,(R u62 Z2742 62),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4965 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1019,(R Z6054 u88 88),Z1019,Z1019⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z7452 u16 16) u80 80),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R u120 Z3310 120)⟩,⟨⟨Z290,Z5208,Z290,Z290⟩,⟨(R Z1278 u27 27),Z6272,(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u109 Z2315 109),Z3614⟩,⟨⟨Z491,(R Z5403 u20 20),Z491,Z491⟩,⟨(R u29 Z1474 29),(R Z6470 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2549 113),Z4007⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5708 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2867 120),(R Z4752 u20 20)⟩⟩,⟨⟨⟨Z139,(R (R Z5050 u63 63) u127 127),Z139,Z139⟩,⟨(R u93 Z1070 93),Z6096,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2136,(R Z7689 u40 40),Z2136,Z2136⟩,Z3392⟩,⟨⟨Z329,(R (R Z5246 u63 63) u127 127),Z329,Z329⟩,⟨Z1330,(R (R Z6316 u16 16) u80 80),Z1330,Z1330⟩,(R u109 Z2360 109),Z3675⟩,⟨⟨Z509,Z5457,Z509,Z509⟩,⟨(R u93 Z1496 93),Z6536,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2589 49),(R Z4258 u20 20)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5773 u63 63) u100 100) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1762 u100 100),(R (R Z6937 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u49 Z2895 49),(R Z4788 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4828 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,Z5978,Z921,Z921⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7196 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z193 u100 100),Z5104,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1143 u88 88),Z6178,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u44 Z2198 44),Z3491⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5318 u20 20),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u91 Z1408 91),Z6368,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R Z2485 u80 80),Z3764⟩,⟨⟨(R u91 Z557 91),Z5535,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1534 93),Z6596,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u124 (R u120 Z2659 120) 124),(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4897 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z960 u20 20) u27 27),Z6018,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1966,(R (R (R Z7425 u16 16) u80 80) u88 88),Z1966,Z1966⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z275,(R (R Z5164 u63 63) u127 127),Z275,Z275⟩,⟨(R Z1196 u88 88),Z6228,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u44 Z2246 44),Z3545⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5372 u20 20) u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1450,Z6428,Z1450,Z1450⟩,(R u113 Z2521 113),Z3854⟩,⟨⟨Z594,Z5601,Z594,Z594⟩,⟨(R Z1630 u16 16),Z6692,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u120 Z2764 120),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4974,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1029,Z6066,Z1029,Z1029⟩,⟨(R u120 Z2072 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3324⟩,⟨⟨Z294,Z5215,Z294,Z294⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z6294 u16 16) u80 80),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R u109 Z2319 109),Z3619⟩,⟨⟨Z497,Z5422,Z497,Z497⟩,⟨(R u93 Z1484 93),(R Z6478 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2554 113),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z671,Z5718,Z671,Z671⟩,⟨Z1712,(R (R Z6787 u16 16) u80 80),Z1712,Z1712⟩,(R u120 Z2872 120),(R Z4758 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5063 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1083 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z2152 44),(R Z7742 u40 40),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3417⟩,⟨⟨Z340,Z5262,Z340,Z340⟩,⟨Z1343,(R (R Z6328 u16 16) u80 80),Z1343,Z1343⟩,(R u45 Z2383 45),Z3682⟩,⟨⟨Z519,(R Z5464 u100 100),Z519,Z519⟩,⟨Z1500,Z6548,Z1500,Z1500⟩,(R u113 Z2603 113),(R (R (R Z4310 u20 20) u63 63) u127 127)⟩,⟨⟨(R Z774 u80 80),Z5802,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u39 Z1782 39),(R (R Z7069 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u62 Z2952 62),(R Z4794 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4803 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5846 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z7076 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z2986 124)⟩,⟨⟨Z173,(R Z5073 u20 20),Z173,Z173⟩,⟨Z1108,Z6134,Z1108,Z1108⟩,Z2179,Z3454⟩,⟨⟨(R Z350 u103 103),Z5279,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1353,(R (R Z6346 u16 16) u80 80),Z1353,Z1353⟩,(R u45 (R u39 Z2397 39) 45),Z3733⟩,⟨⟨Z543,Z5475,Z543,Z543⟩,⟨(R u29 Z1505 29),Z6560,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2614 113),Z4328⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4850,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,Z5988,Z927,Z927⟩,⟨Z1930,(R (R Z7305 u16 16) u80 80),Z1930,Z1930⟩,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5126 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z6192,Z1148,Z1148⟩,Z2232,Z3505⟩,⟨⟨Z392,(R Z5329 u20 20),Z392,Z392⟩,⟨Z1413,Z6388,Z1413,Z1413⟩,(R u49 Z2505 49),Z3794⟩,⟨⟨Z568,(R Z5545 u100 100),Z568,Z568⟩,⟨(R u29 Z1567 29),(R Z6616 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u124 (R u120 Z2672 120) 124),(R (R (R Z4588 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4932,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z971 91),Z6034,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1975,(R (R (R Z7433 u16 16) u80 80) u88 88),Z1975,Z1975⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩,⟨⟨Z283,(R Z5193 u20 20),Z283,Z283⟩,⟨Z1203,(R Z6246 u88 88),Z1203,Z1203⟩,(R u44 Z2255 44),Z3564⟩,⟨⟨Z472,(R Z5383 u20 20),Z472,Z472⟩,⟨(R u124 Z1455 124),Z6444,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2526 49),Z3874⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5610 u100 100),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),Z6725,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2785 u126 126),Z4737⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5007,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1037 u88 88),Z6082,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z2089 45),(R (R Z7475 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3339⟩,⟨⟨Z299,Z5229,Z299,Z299⟩,⟨Z1311,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1311,Z1311⟩,(R u109 Z2324 109),Z3641⟩,⟨⟨Z502,Z5432,Z502,Z502⟩,⟨(R u93 Z1489 93),Z6500,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2575,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R Z720 u80 80),Z5733,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1736,(R Z6848 u40 40),Z1736,Z1736⟩,(R u120 Z2883 120),Z4770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4812 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5958,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1826 44),Z7128,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2997 u126 126)⟩,⟨⟨Z181,(R Z5083 u20 20),Z181,Z181⟩,⟨Z1117,Z6146,Z1117,Z1117⟩,(R Z2184 u108 108),Z3460⟩,⟨⟨Z354,Z5298,Z354,Z354⟩,⟨Z1357,(R Z6354 u88 88),Z1357,Z1357⟩,(R (R Z2433 u103 103) u127 127),Z3741⟩,⟨⟨Z547,Z5494,Z547,Z547⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6578,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z2626,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4859 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5996,Z932,Z932⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R (R Z7403 u16 16) u40 40) u80 80),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R u124 Z3096 124)⟩,⟨⟨Z251,(R (R Z5147 u63 63) u127 127),Z251,Z251⟩,⟨Z1158,(R Z6202 u40 40),Z1158,Z1158⟩,(R Z2237 u108 108),Z3528⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z5339 u20 20) u63 63) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1442 91),Z6398,(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u113 Z2509 113),Z3811⟩,⟨⟨(R u44 Z575 44),Z5567,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6658,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2720 113),(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4947 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,Z6048,Z985,Z985⟩,⟨(R u39 Z1996 39),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z287,(R Z5202 u20 20),Z287,Z287⟩,⟨(R (R Z1224 u20 20) u56 56),Z6260,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3595⟩,⟨⟨Z486,(R Z5397 u20 20),Z486,Z486⟩,⟨(R u29 Z1468 29),(R Z6458 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2530 49),Z3878⟩,⟨⟨Z618,(R (R Z5637 u63 63) u127 127),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6742,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2817 120),Z4744⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5028 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1041 u88 88),Z6090,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7644 u40 40) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3357⟩,⟨⟨(R u39 Z310 39),(R Z5237 u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1323,(R (R Z6310 u16 16) u80 80),Z1323,Z1323⟩,(R u109 Z2356 109),Z3649⟩,⟨⟨Z506,(R (R Z5442 u63 63) u127 127),Z506,Z506⟩,⟨(R u93 Z1493 93),Z6524,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2579 49),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R Z745 u16 16),(R (R Z5746 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1759 u100 100),(R (R Z6917 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u120 (R Z2891 u88 88) 120),(R (R Z4783 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z906 u20 20),(R (R Z5972 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u44 Z1833 44),(R (R Z7189 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z190 u100 100),Z5093,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1140,Z6156,Z1140,Z1140⟩,(R Z2188 u108 108),Z3467⟩,⟨⟨(R Z374 u16 16),(R Z5314 u20 20),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1396 91),Z6362,(R u91 Z1396 91),(R u91 Z1396 91)⟩,(R Z2482 u108 108),Z3761⟩,⟨⟨(R u91 Z554 91),(R (R Z5520 u63 63) u127 127),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1529 93),Z6586,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R (R Z2652 u20 20) u60 60),(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4875 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z957 u20 20) u27 27),Z6012,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1961,(R (R Z7419 u16 16) u80 80),Z1961,Z1961⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z267,Z5158,Z267,Z267⟩,⟨Z1186,Z6218,Z1186,Z1186⟩,Z2241,Z3536⟩,⟨⟨(R u1 Z420 1),(R (R Z5363 u20 20) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1447 91),Z6416,(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u113 Z2513 113),Z3823⟩,⟨⟨(R u44 Z585 44),(R (R Z5580 u63 63) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1624,Z6674,Z1624,Z1624⟩,(R u62 Z2754 62),Z4676⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4969 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1023,(R Z6056 u88 88),Z1023,Z1023⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R (R Z7453 u16 16) u40 40) u80 80),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,Z3317⟩,⟨⟨Z291,Z5211,Z291,Z291⟩,⟨(R u93 (R u91 Z1281 91) 93),Z6276,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,(R u109 Z2316 109),Z3615⟩,⟨⟨Z492,(R (R (R Z5407 u20 20) u63 63) u127 127),Z492,Z492⟩,⟨(R u29 Z1477 29),(R Z6472 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2551 113),(R Z4010 u100 100)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5710 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2868 120),Z4754⟩⟩,⟨⟨⟨Z141,Z5058,Z141,Z141⟩,⟨(R u93 Z1076 93),Z6102,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2144,(R Z7697 u40 40),Z2144,Z2144⟩,Z3393⟩,⟨⟨Z331,(R Z5258 u100 100),Z331,Z331⟩,⟨Z1332,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1332,Z1332⟩,(R u109 Z2362 109),Z3677⟩,⟨⟨Z510,Z5458,Z510,Z510⟩,⟨(R u93 Z1497 93),(R Z6538 u40 40),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2590 49),(R Z4259 u20 20)⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5778 u63 63) u100 100) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1763,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1763,Z1763⟩,(R u113 Z2921 113),(R (R Z4789 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,Z5980,Z922,Z922⟩,⟨(R u109 Z1905 109),(R (R Z7201 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u1 Z195 1),Z5109,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z6180,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u44 Z2199 44),Z3495⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5320 u20 20),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u91 Z1409 91),Z6378,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R (R Z2486 u80 80) u108 108),Z3765⟩,⟨⟨(R u91 Z558 91),Z5536,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1552 u126 126),(R Z6606 u40 40),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u120 Z2661 120),(R Z4555 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4906,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z967 91),Z6020,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1969,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z1969,Z1969⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z276,Z5172,Z276,Z276⟩,⟨(R Z1197 u88 88),(R (R Z6236 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u44 Z2247 44),Z3546⟩,⟨⟨Z455,(R (R Z5373 u20 20) u100 100),Z455,Z455⟩,⟨Z1451,Z6430,Z1451,Z1451⟩,Z2522,Z3861⟩,⟨⟨Z599,Z5602,Z599,Z599⟩,⟨(R Z1631 u16 16),Z6714,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2770,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4978 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1030,Z6068,Z1030,Z1030⟩,⟨(R u120 Z2076 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3325⟩,⟨⟨Z295,Z5216,Z295,Z295⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z6296 u16 16) u80 80),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u109 Z2320 109),Z3620⟩,⟨⟨Z498,Z5424,Z498,Z498⟩,⟨(R u93 Z1485 93),(R Z6484 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2555 113),(R (R Z4117 u63 63) u127 127)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5719,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1723,(R (R Z6792 u16 16) u80 80),Z1723,Z1723⟩,(R u120 Z2874 120),Z4761⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5064,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1091,Z6114,Z1091,Z1091⟩,⟨Z2156,(R Z7747 u40 40),Z2156,Z2156⟩,Z3424⟩,⟨⟨Z343,Z5263,Z343,Z343⟩,⟨Z1347,(R (R Z6330 u16 16) u80 80),Z1347,Z1347⟩,(R u45 (R u39 Z2384 39) 45),Z3684⟩,⟨⟨(R Z536 u27 27),(R Z5466 u100 100),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1501 29),Z6550,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2604 113),Z4314⟩,⟨⟨Z776,(R (R Z5806 u63 63) u127 127),Z776,Z776⟩,⟨Z1789,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1789,Z1789⟩,(R u62 Z2965 62),(R (R (R Z4798 u20 20) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4804,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5856 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1820 44),(R (R Z7077 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u124 Z2987 124)⟩,⟨⟨Z175,(R (R Z5078 u20 20) u100 100),Z175,Z175⟩,⟨Z1111,Z6136,Z1111,Z1111⟩,Z2180,Z3455⟩,⟨⟨(R Z351 u103 103),Z5280,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1354,(R (R Z6348 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2409 109),Z3735⟩,⟨⟨(R u91 Z544 91),(R (R Z5480 u63 63) u127 127),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1506 29),Z6562,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2615 113),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4852,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,Z5990,Z929,Z929⟩,⟨Z1931,Z7364,Z1931,Z1931⟩,(R u124 Z3089 124)⟩,⟨⟨(R u65 Z233 65),(R Z5138 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1151,Z6194,Z1151,Z1151⟩,Z2233,Z3517⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5330 u20 20) u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1425,Z6390,Z1425,Z1425⟩,(R u113 Z2506 113),Z3795⟩,⟨⟨(R u44 Z569 44),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6620 u40 40),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u49 Z2682 49),Z4595⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4936 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,Z6038,Z972,Z972⟩,⟨Z1976,(R (R Z7434 u16 16) u80 80),Z1976,Z1976⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z284,(R Z5194 u20 20),Z284,Z284⟩,⟨Z1204,Z6252,Z1204,Z1204⟩,(R u44 Z2257 44),Z3566⟩,⟨⟨Z475,(R Z5384 u20 20),Z475,Z475⟩,⟨(R u124 Z1457 124),(R Z6452 u88 88),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u49 Z2527 49),Z3875⟩,⟨⟨(R Z615 u108 108),(R (R (R Z5616 u63 63) u100 100) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6733 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2787,Z4738⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5011 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),Z6084,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z2090 45),(R (R Z7478 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3351⟩,⟨⟨Z300,Z5230,Z300,Z300⟩,⟨Z1316,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1316,Z1316⟩,(R u109 Z2325 109),Z3642⟩,⟨⟨Z503,(R Z5433 u100 100),Z503,Z503⟩,⟨(R u93 Z1490 93),(R Z6502 u40 40),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2576 49),Z4194⟩,⟨⟨(R Z721 u80 80),(R (R Z5737 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1737,(R Z6857 u40 40),Z1737,Z1737⟩,(R u120 (R Z2888 u88 88) 120),Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4816 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z5960,Z883,Z883⟩,⟨(R u44 Z1827 44),Z7131,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z184,(R (R (R Z5087 u20 20) u63 63) u127 127),Z184,Z184⟩,⟨Z1119,Z6148,Z1119,Z1119⟩,(R Z2185 u108 108),Z3462⟩,⟨⟨Z356,(R (R Z5302 u63 63) u127 127),Z356,Z356⟩,⟨Z1359,(R Z6356 u88 88),Z1359,Z1359⟩,Z2435,Z3756⟩,⟨⟨(R u91 Z548 91),(R (R Z5498 u63 63) u127 127),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6580,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2628,(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4861 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,(R Z5998 u40 40),Z933,Z933⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z7406 u16 16) u80 80),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z261,(R Z5150 u100 100),Z261,Z261⟩,⟨Z1167,Z6210,Z1167,Z1167⟩,(R Z2238 u108 108),Z3531⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5342 u20 20) u100 100),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z6402 u88 88),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,(R u113 Z2510 113),Z3813⟩,⟨⟨Z579,(R (R Z5571 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6660,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,Z2731,Z4652⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4951 u20 20) u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1017,Z6050,Z1017,Z1017⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z7447 u16 16) u80 80),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z288,(R Z5203 u20 20),Z288,Z288⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z6262 u40 40),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,(R u109 Z2313 109),Z3596⟩,⟨⟨Z488,(R Z5398 u20 20),Z488,Z488⟩,⟨(R u29 Z1469 29),(R Z6460 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2531 49),Z3879⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5642 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6749 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2820 120),(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5041 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z6092,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),(R Z7646 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3359⟩,⟨⟨(R u39 Z320 39),Z5240,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1327,(R (R Z6312 u16 16) u80 80),Z1327,Z1327⟩,(R u109 Z2357 109),Z3671⟩,⟨⟨Z507,(R Z5454 u100 100),Z507,Z507⟩,⟨(R u93 Z1494 93),Z6528,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2587 49),(R Z4254 u20 20)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5760 u63 63) u100 100) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1760 u100 100),(R (R Z6932 u16 16) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u120 (R Z2892 u88 88) 120),(R Z4784 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4825 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),Z5974,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1834,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1834,Z1834⟩,(R u124 (R u91 Z3034 91) 124)⟩,⟨⟨(R Z191 u100 100),Z5096,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1141,Z6170,Z1141,Z1141⟩,Z2189,Z3488⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5316 u20 20),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u91 Z1406 91),Z6364,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R (R Z2483 u80 80) u108 108),Z3762⟩,⟨⟨(R u91 Z555 91),(R Z5532 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1531 93),Z6588,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z4519⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4888 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z958 u20 20) u27 27),Z6014,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1962,(R (R (R Z7423 u16 16) u80 80) u88 88),Z1962,Z1962⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z268,Z5159,Z268,Z268⟩,⟨Z1193,Z6222,Z1193,Z1193⟩,(R u44 Z2243 44),Z3540⟩,⟨⟨(R u65 Z434 65),(R Z5367 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u91 Z1448 91) 124),(R Z6418 u40 40),(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,(R u113 Z2514 113),Z3830⟩,⟨⟨(R Z586 u16 16),(R Z5598 u100 100),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1627 u16 16),Z6678,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R Z2757 u56 56),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4972,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1024,Z6058,Z1024,Z1024⟩,⟨(R u120 Z2070 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3318⟩,⟨⟨Z292,(R Z5212 u100 100),Z292,Z292⟩,⟨(R u93 Z1286 93),Z6282,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2317 109),Z3617⟩,⟨⟨Z495,(R (R (R Z5411 u20 20) u63 63) u127 127),Z495,Z495⟩,⟨(R u29 Z1480 29),(R Z6474 u88 88),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u113 Z2552 113),(R Z4012 u100 100)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5711 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6783 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2869 120),Z4755⟩⟩,⟨⟨⟨Z159,Z5060,Z159,Z159⟩,⟨(R u93 Z1077 93),Z6106,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z2150 44),Z7699,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3395⟩,⟨⟨Z332,Z5259,Z332,Z332⟩,⟨Z1333,(R (R (R Z6320 u16 16) u40 40) u80 80),Z1333,Z1333⟩,(R u109 Z2364 109),Z3679⟩,⟨⟨Z511,Z5459,Z511,Z511⟩,⟨(R u93 Z1498 93),(R Z6540 u40 40),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2591 49),(R (R Z4274 u20 20) u100 100)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5782 u63 63) u100 100) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,(R (R Z6941 u16 16) u80 80),Z1765,Z1765⟩,Z2942,(R Z4790 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,(R Z5982 u88 88),Z923,Z923⟩,⟨(R u109 Z1906 109),Z7209,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u1 Z200 1),Z5110,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1145 u88 88),Z6182,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2204,Z3496⟩,⟨⟨Z380,(R Z5321 u20 20),Z380,Z380⟩,⟨(R u91 Z1410 91),Z6382,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R (R Z2487 u80 80) u108 108),Z3767⟩,⟨⟨Z560,Z5537,Z560,Z560⟩,⟨Z1553,(R Z6608 u40 40),Z1553,Z1553⟩,(R u124 (R u120 Z2665 120) 124),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4912,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z968,Z6022,Z968,Z968⟩,⟨Z1971,(R (R (R Z7428 u16 16) u80 80) u88 88),Z1971,Z1971⟩,(R u62 Z3169 62)⟩,⟨⟨Z277,(R (R Z5177 u63 63) u127 127),Z277,Z277⟩,⟨(R Z1198 u88 88),Z6238,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u44 Z2249 44),Z3547⟩,⟨⟨Z459,(R (R Z5375 u20 20) u100 100),Z459,Z459⟩,⟨(R u124 Z1452 124),Z6434,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2523 49),Z3866⟩,⟨⟨Z605,Z5603,Z605,Z605⟩,⟨(R Z1632 u16 16),(R (R Z6716 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u120 Z2772 120),Z4733⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4990 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R Z6070 u40 40),Z1031,Z1031⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z7460 u16 16) u80 80),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3328⟩,⟨⟨Z296,Z5217,Z296,Z296⟩,⟨(R u93 Z1299 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2321 109),Z3633⟩,⟨⟨Z499,Z5425,Z499,Z499⟩,⟨(R u93 Z1486 93),Z6494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2556 113),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5720,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1729,(R Z6819 u88 88),Z1729,Z1729⟩,(R u120 Z2877 120),(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5066,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1095,Z6118,Z1095,Z1095⟩,⟨(R Z2161 u46 46),Z7762,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3434⟩,⟨⟨Z347,(R (R Z5267 u63 63) u127 127),Z347,Z347⟩,⟨Z1348,(R (R Z6334 u16 16) u80 80),Z1348,Z1348⟩,(R u45 Z2386 45),Z3688⟩,⟨⟨Z539,(R Z5467 u100 100),Z539,Z539⟩,⟨(R u29 Z1502 29),Z6552,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2605 113),Z4315⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5810 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z7071 u16 16) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u124 Z2975 124),Z4799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24227 ok24227)
