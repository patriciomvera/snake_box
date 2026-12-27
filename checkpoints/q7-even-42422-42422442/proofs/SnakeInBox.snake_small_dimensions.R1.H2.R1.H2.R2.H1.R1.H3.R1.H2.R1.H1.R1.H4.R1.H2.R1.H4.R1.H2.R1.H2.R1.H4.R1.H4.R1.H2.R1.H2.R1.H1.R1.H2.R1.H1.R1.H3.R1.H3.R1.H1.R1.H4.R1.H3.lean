import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s24035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774695634173976) (lf 57349) (lf 57349)) (node (lf 1098979476296319140) (lf 8265006131814288850990) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 193520556818524) (lf 118758396182560) (lf 193520556818524) (lf 193520556818524)) (lf 3506497)) (node (node (lf 47832447049751) (lf 756691603917439006) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 8265042165009354391606) (lf 516123) (lf 516123)) (node (lf 15503777959) (lf 140751985213476) (lf 15503777959) (lf 15503777959)) (lf 3277173)) (node (node (lf 29140078370853) (lf 1080950779504345118) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 1080987063388209236) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248952557) (lf 1071975471724216388) (lf 17248952557) (lf 17248952557)) (lf 1080971124227833896)) (node (node (lf 59926672416805) (lf 1008901980485435436) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 17181638664) (lf 1761367) (lf 1761367)) (lf 3293449) (lf 1080969471201902627))) (node (node (node (lf 1543577607) (lf 8264925054926368129048) (lf 1543577607) (lf 1543577607)) (node (lf 101717107859607) (lf 1080959575597367342) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 1107986671322202144) (lf 1876131) (lf 1876131)) (lf 3490125)) (node (node (lf 118208171532423) (lf 1080950779504066590) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309023) (lf 8855446061760190873654) (lf 4228309023) (lf 4228309023)) (node (lf 16040960235) (lf 9076861025044543668262) (lf 16040960235) (lf 16040960235)) (lf 3539327)) (node (node (lf 100616656707719) (lf 8264925063722461151272) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512069) (lf 1108015258624950299) (lf 13490512069) (lf 13490512069)) (node (lf 2023543) (lf 9076870049835984470086) (lf 2023543) (lf 2023543)) (lf 123158389325868)) (node (node (lf 91277957943850287122169894) (lf 1080963973643681836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118211661586583) (lf 1107975676205760526) (lf 118211661586583) (lf 118211661586583)) (lf 3178785) (lf 5637767235))) (node (node (node (lf 79791760605869319544422404) (lf 8264961083723387158552) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339772715033) (lf 864790089602433076) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564549) (lf 135254426697760) (lf 7852564549) (lf 7852564549)) (lf 3408215)) (node (node (lf 12416393367) (lf 810734799982854174) (lf 12416393367) (lf 12416393367)) (node (lf 96716463925156082222497824) (lf 963875879145603136) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7584211023) (lf 127557845188656) (lf 7584211023) (lf 7584211023)) (lf 1080947480969371672)) (node (node (lf 26940786663433) (lf 864783492532666408) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285601153092) (lf 130849265942536) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7852597305) (lf 9076897092324469669996) (lf 7852597305) (lf 7852597305)) (lf 1008913530592428078)) (node (node (lf 35737416605737) (lf 123151745384492) (lf 35737416605737) (lf 35737416605737)) (node (lf 761939) (lf 140753461166094) (lf 761939) (lf 761939)) (lf 3506477) (lf 131948912214083))) (node (node (node (lf 1466515) (lf 1008889885857775640) (lf 1466515) (lf 1466515)) (node (lf 106115288719513) (lf 1080962874132250676) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047274567) (lf 1153012775078117412) (lf 7047274567) (lf 7047274567)) (lf 3162467)) (node (node (lf 35736342749209) (lf 7896071241543333707806) (lf 35736342749209) (lf 35736342749209)) (node (lf 1614019) (lf 8855401035659521736776) (lf 1614019) (lf 1614019)) (node (lf 1974385) (lf 9076680890955053170744) (lf 1974385) (lf 1974385)) (lf 1008913529518686238)) (node (node (lf 128104447402149) (lf 92364614516776) (lf 128104447402149) (lf 128104447402149)) (node (lf 1974497) (lf 108856349163528) (lf 1974497) (lf 1974497)) (lf 17248952545) (lf 1008906378532012067)) (node (node (lf 16308953267) (lf 810743596075876398) (lf 16308953267) (lf 16308953267)) (node (lf 1826911) (lf 1108004265656238102) (lf 1826911) (lf 1826911)) (lf 3506485) (lf 7895918115857467949080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83568521216024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772698647) (lf 900815588623450158) (lf 31339772698647) (lf 31339772698647)) (node (lf 193520556802080) (lf 101158828245024) (lf 193520556802080) (lf 193520556802080)) (lf 3293509)) (node (node (lf 87421443301523) (lf 8264898036627138740254) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564843) (lf 963870381587398710) (lf 1564843) (lf 1564843)) (node (lf 7047258153) (lf 828753594659766310) (lf 7047258153) (lf 7047258153)) (lf 3424633)) (node (node (lf 88255274414891845003001860) (lf 8855401012569777553438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044231) (lf 14495735816) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577896691) (lf 9076861041537218084932) (lf 16577896691) (lf 16577896691)) (lf 100059182366755)) (node (node (lf 11068532865974057410602) (lf 98961281417260) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12617996332616565440534) (lf 140753461166088) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3244303) (lf 109956263641155))) (node (node (node (lf 2617368583) (lf 7379508360984463310872) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 8265105211006091182126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 1044942872669356064) (lf 1892515) (lf 1892515)) (lf 3539279)) (node (node (lf 7895918115861830975622) (lf 7379481342685233922078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516127) (lf 7896107289032050409536) (lf 516127) (lf 516127)) (node (lf 16040943787) (lf 118759604289584) (lf 16040943787) (lf 16040943787)) (lf 878294296514854936)) (node (node (lf 127005875364007) (lf 7379508369780556333096) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 91262015356936) (lf 128107668906183) (lf 128107668906183)) (node (lf 974903) (lf 1108013066178445416) (lf 974903) (lf 974903)) (lf 810743601377476654)) (node (node (lf 104465350082726) (lf 105558753935404) (lf 104465350082726) (lf 104465350082726)) (node (lf 9076770979996205891734) (lf 140748628738062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195173) (lf 123151745384515))) (node (node (node (lf 25840603750411) (lf 864774696573861912) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737953542169) (lf 8855301945472603127860) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443580645) (lf 140753058463776) (lf 16443580645) (lf 16443580645)) (lf 3391835)) (node (node (lf 253979) (lf 7084369466302363254814) (lf 253979) (lf 253979)) (node (lf 11806208975238511067168) (lf 8855401031261475225664) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449960495) (lf 17181638704) (lf 7449960495) (lf 7449960495)) (lf 89620801224734)) (node (node (lf 57727112241161) (lf 8265006128515753967656) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153092) (lf 90163174998024) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 206715971502136) (lf 864790095440904244)) (node (node (lf 11216124826914795126824) (lf 123151745400876) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 778315) (lf 6125057705276382412822) (lf 778315) (lf 778315)) (lf 3457327) (lf 1080981565829988419))) (node (node (node (lf 1253523) (lf 1080947480969461784) (lf 1253523) (lf 1253523)) (node (lf 101716973658265) (lf 8855446060660679245876) (lf 101716973658265) (lf 101716973658265)) (node (lf 7449927719) (lf 1062939679261065252) (lf 7449927719) (lf 7449927719)) (lf 3342691)) (node (node (lf 1297071879269629976) (lf 900806792127774750) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 46734412161093) (lf 123151745400908) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722695729) (lf 1044953873154637880) (lf 62129722695729) (lf 62129722695729)) (lf 878297596123529256)) (node (node (lf 1044936279962468516) (lf 1008898681950863400) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7718215763) (lf 882806686598234120) (lf 7718215763) (lf 7718215763)) (lf 3162371) (lf 1080963977066709046)) (node (node (lf 64325255864357) (lf 7379517380278345973806) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510338079) (lf 9076870023447705403414) (lf 6510338079) (lf 6510338079)) (lf 3424567) (lf 6420223625954293252120)))) (node (node (node (node (lf 1335443) (lf 6641611576436974796824) (lf 1335443) (lf 1335443)) (node (lf 65424633159703) (lf 95662746730542) (lf 65424633159703) (lf 65424633159703)) (node (lf 17248821465) (lf 130849266073632) (lf 17248821465) (lf 17248821465)) (lf 3375433)) (node (node (lf 118208171548823) (lf 819741997224263710) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 963870381587415094) (lf 4362575917) (lf 4362575917)) (node (lf 108807456308923179341512744) (lf 140748628820006) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3219847)) (node (node (lf 125356406513826) (lf 900812289283031080) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466154191170060422) (lf 14495776795) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007157) (lf 1153056757691367492) (lf 2007157) (lf 2007157)) (lf 109962102112300)) (node (node (lf 26941189349415) (lf 1080962874132037676) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415315) (lf 91262015504398) (lf 135804250415315) (lf 135804250415315)) (lf 3227927) (lf 109956800512067))) (node (node (node (lf 13355901063) (lf 8264952076524132401176) (lf 13355901063) (lf 13355901063)) (node (lf 9076653868811560468630) (lf 7379517383576880857140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 118760543928352) (lf 1990851) (lf 1990851)) (lf 3342675)) (node (node (lf 1253401) (lf 7895990176750040891422) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 105558754033728) (lf 12819292335) (lf 12819292335)) (node (lf 62129722466349) (lf 140749836845104) (lf 62129722466349) (lf 62129722466349)) (lf 878307490654584856)) (node (node (lf 8486322021408760414342) (lf 7896017203845363302440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 118757322309640) (lf 15638143177) (lf 15638143177)) (node (lf 135805189939383) (lf 140753462034542) (lf 135805189939383) (lf 135805189939383)) (lf 864786790463569966)) (node (node (lf 130854635823270) (lf 109956397858860) (lf 130854635823270) (lf 130854635823270)) (node (lf 119311441666201) (lf 118760409694222) (lf 119311441666201) (lf 119311441666201)) (lf 3260711) (lf 117653516173379))) (node (node (node (lf 43433863667727) (lf 8855301930079440338968) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 8265042163909842763828) (lf 3825639449) (lf 3825639449)) (node (lf 15906676933) (lf 140753461166112) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 18144022421519) (lf 819741999237611550) (lf 18144022421519) (lf 18144022421519)) (node (lf 140750441922744) (lf 1008916274136842312) (lf 140750441922744) (lf 140750441922744)) (node (lf 132507192090799) (lf 140753058463792) (lf 132507192090799) (lf 132507192090799)) (lf 864777994370547742)) (node (node (lf 31338833158153) (lf 900812290088566824) (lf 31338833158153) (lf 31338833158153)) (node (lf 52232104501263) (lf 140748494503944) (lf 52232104501263) (lf 52232104501263)) (lf 2097396) (lf 1008913530995081268)) (node (node (lf 3557187603) (lf 1008923970718318636) (lf 3557187603) (lf 3557187603)) (node (lf 12765570287955020955674) (lf 9076536757075279380502) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3211569) (lf 6420178589958019465240))) (node (node (node (lf 1237015) (lf 8855401009271242670104) (lf 1237015) (lf 1237015)) (node (lf 833265998702641304) (lf 864791189650931766) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16040927463) (lf 7231952429390097743908) (lf 16040927463) (lf 16040927463)) (lf 3391851)) (node (node (lf 319523) (lf 86866653708318) (lf 319523) (lf 319523)) (node (lf 55530505150469) (lf 1008923970718318668) (lf 55530505150469) (lf 55530505150469)) (node (lf 1657386792662138928) (lf 9076870042139403075640) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 92369916117032)) (node (node (lf 1400875) (lf 8855446054063609479208) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1071957873766367240) (lf 14430134419) (lf 14430134419)) (lf 3293443) (lf 900827140743299136)) (node (node (lf 11363716799950764785700) (lf 7896026214343152943150) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 778319) (lf 828752495148040224) (lf 778319) (lf 778319)) (lf 3440955) (lf 756688305382555672)))) (node (node (node (node (lf 4630585349) (lf 783709903146827800) (lf 4630585349) (lf 4630585349)) (node (lf 93696104703966975552176150) (lf 1080959575597350958) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1892581) (lf 1044936275599491104) (lf 1892581) (lf 1892581)) (lf 3375437)) (node (node (lf 100615985488019) (lf 86866653446174) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592303) (lf 1008906378532257846) (lf 4362592303) (lf 4362592303)) (node (lf 1080992019110461608) (lf 1153030367398641702) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408255)) (node (node (lf 88859811084653856798556166) (lf 7084333443002902364200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 891820483057057819) (lf 40136939708425) (lf 40136939708425)) (node (lf 13724904574675183108148) (lf 140751985492038) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 5637693484)) (node (node (lf 25841409253391) (lf 100060793061420) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415303) (lf 135247849324558) (lf 135804250415303) (lf 135804250415303)) (lf 3408159) (lf 1008916280780783688))) (node (node (node (lf 40134926082057) (lf 819738700165857304) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339772813337) (lf 7896026217641687826484) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 140750776483872) (lf 7047258181) (lf 7047258181)) (lf 3473749)) (node (node (lf 31338296188937) (lf 7084360459103108497438) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738356228145) (lf 105558754050112) (lf 35738356228145) (lf 35738356228145)) (node (lf 131957302051044) (lf 140750642249776) (lf 131957302051044) (lf 131957302051044)) (lf 83568521404440)) (node (node (lf 31338833174565) (lf 819747496393097256) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181279307) (lf 107756703186952) (lf 7181279307) (lf 7181279307)) (node (lf 135805122822326) (lf 9076870068527682142312) (lf 135805122822326) (lf 135805122822326)) (lf 95668451000366)) (node (node (lf 62125695688749) (lf 1080973869248479276) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311374549144) (lf 130856380121102) (lf 119311374549144) (lf 119311374549144)) (lf 3375405) (lf 117653516222531))) (node (node (node (lf 9961593105864873598982) (lf 8855337958876459368472) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106115288719541) (lf 963869282075770932) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369543845) (lf 6789149506826970382372) (lf 15369543845) (lf 15369543845)) (lf 3473761)) (node (node (lf 12751986838) (lf 7379562407478526738462) (lf 12751986838) (lf 12751986838)) (node (lf 565315) (lf 1008916274136858696) (lf 565315) (lf 565315)) (node (lf 1080995317913796782) (lf 140753461166128) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 86866653634590)) (node (node (lf 57728186064937) (lf 92364211847208) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322920488879339945998) (lf 1044926379994693640) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 210014640652350) (lf 100060793167926)) (node (node (lf 12282405043) (lf 7084360467899201519662) (lf 12282405043) (lf 12282405043)) (node (lf 14899888330) (lf 8781478923887937257494) (lf 14899888330) (lf 14899888330)) (lf 3375413) (lf 7379409281792660979736))) (node (node (node (lf 30238650343447) (lf 6641584558137745408030) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 900819986133090358) (lf 499763) (lf 499763)) (node (lf 16577847527) (lf 9076626836764408348708) (lf 16577847527) (lf 16577847527)) (lf 3441009)) (node (node (lf 1368227) (lf 1080950779504328734) (lf 1368227) (lf 1368227)) (node (lf 13423386818) (lf 131948912214094) (lf 13423386818) (lf 13423386818)) (node (lf 16175194349) (lf 9076689904751377694788) (lf 16175194349) (lf 16175194349)) (lf 1008898686447255592)) (node (node (lf 128654538793122) (lf 95662612267052) (lf 128654538793122) (lf 128654538793122)) (node (lf 1531274456545771588) (lf 140750776483848) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3547567) (lf 107215269249088)) (node (node (lf 12416622757) (lf 864786791067549742) (lf 12416622757) (lf 12416622757)) (node (lf 15101321375) (lf 1071946878649925664) (lf 15101321375) (lf 15101321375)) (lf 3375425) (lf 8855193843688383250456))))) (node (node (node (node (node (lf 90119) (lf 900803493190008856) (lf 90119) (lf 90119)) (node (lf 1499191) (lf 8855301942174068244526) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348640) (lf 1044926379994693664) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522881)) (node (node (lf 84023517438318590189256710) (lf 756691604051656734) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417835) (lf 8855337975369133785142) (lf 417835) (lf 417835)) (node (lf 1908841) (lf 9076843009546522525732) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 29140078338053) (lf 1008893184392724510) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 8855446079352376918102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248952553) (lf 140751985475652) (lf 17248952553) (lf 17248952553)) (lf 95660598984739)) (node (node (lf 11068316686594672508964) (lf 864790088797028396) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 65426781003847) (lf 140753058463752) (lf 65426781003847) (lf 65426781003847)) (lf 3326217) (lf 1080969474624847936))) (node (node (node (lf 2617319431) (lf 8855220865286147522584) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 963865983540953134) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 140749836845088) (lf 1925351) (lf 1925351)) (lf 3539277)) (node (node (lf 118209782210711) (lf 6641611579735509680158) (lf 118209782210711) (lf 118209782210711)) (node (lf 516151) (lf 900825483691229248) (lf 516151) (lf 516151)) (node (lf 15906726091) (lf 9076870032243798425638) (lf 15906726091) (lf 15906726091)) (lf 711652308504789016)) (node (node (lf 127005875314855) (lf 8855220874082240544808) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125765) (lf 1108016358136594459) (lf 119310502125765) (lf 119310502125765)) (node (lf 974963) (lf 1153052359779008582) (lf 974963) (lf 974963)) (lf 131948911886371)) (node (node (lf 91277957943850287122169870) (lf 900825483422728236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653068487) (lf 118758396182542) (lf 135804653068487) (lf 135804653068487)) (lf 3244321) (lf 13086916684))) (node (node (node (lf 9740205152083657170950) (lf 8855256894083166552088) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3825655849) (lf 864790089736650804) (lf 3825655849) (lf 3825655849)) (node (lf 7852564517) (lf 17181638688) (lf 7852564517) (lf 7852564517)) (lf 3424599)) (node (node (lf 14563877015) (lf 7896017198347805163550) (lf 14563877015) (lf 14563877015)) (node (lf 11806208975238779568176) (lf 1008911876090396736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7584210991) (lf 129756868476976) (lf 7584210991) (lf 7584210991)) (lf 1080971123154092056)) (node (node (lf 57727649128487) (lf 864783492666884136) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495245658989871172) (lf 135247849324552) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1693418338862825528) (lf 1153056760375722092) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 1080959575597105187)) (node (node (lf 62125695672361) (lf 131948912148524) (lf 62125695672361) (lf 62125695672361)) (node (lf 761931) (lf 118757322391574) (lf 761931) (lf 761931)) (lf 3522861) (lf 1008923970718318659))) (node (node (node (lf 1728659) (lf 1080947480969445400) (lf 1728659) (lf 1728659)) (node (lf 101717107875993) (lf 1080962874132299828) (lf 101717107875993) (lf 101717107875993)) (node (lf 7047274535) (lf 828752495148138532) (lf 7047274535) (lf 7047274535)) (lf 3195235)) (node (node (lf 53328528793625) (lf 8265006123018195828766) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630403) (lf 8855446071655795523656) (lf 1630403) (lf 1630403)) (node (lf 62129856946281) (lf 1153029269094957112) (lf 62129856946281) (lf 62129856946281)) (lf 1080950779504255006)) (node (node (lf 128105521160359) (lf 1008898681950814248) (lf 128105521160359) (lf 128105521160359)) (node (lf 16107962568) (lf 14495907848) (lf 16107962568) (lf 16107962568)) (lf 17248952513) (lf 1008906378532118582)) (node (node (lf 8929043885775664726162) (lf 7896017207143898185774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510338135) (lf 140751985098774) (lf 6510338135) (lf 6510338135)) (lf 3522869) (lf 8264852997332330070040)))) (node (node (node (node (lf 1204359) (lf 963853888912719896) (lf 1204359) (lf 1204359)) (node (lf 65424767508519) (lf 7896107279136445759534) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101321433) (lf 14495907872) (lf 15101321433) (lf 15101321433)) (lf 3342661)) (node (node (lf 118207768879251) (lf 8855193846986918133790) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 1008906378532192310) (lf 1466539) (lf 1466539)) (node (lf 7584161865) (lf 118758396264486) (lf 7584161865) (lf 7584161865)) (lf 3449251)) (node (node (lf 98967322140834) (lf 8855446048566051340318) (lf 98967322140834) (lf 98967322140834)) (node (lf 1035945575462789314) (lf 3221487643) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443662547) (lf 1153051260133146692) (lf 16443662547) (lf 16443662547)) (lf 100066497314860)) (node (node (lf 11068532865973856059428) (lf 98961684070444) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12618104422856248672278) (lf 1071939182068416526) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260687) (lf 109964249628744))) (node (node (node (lf 4764852231) (lf 810731500911099928) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925142) (lf 8855401021365870575662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 1071964470836232224) (lf 1990891) (lf 1990891)) (lf 3195219)) (node (node (lf 7896026205551489900690) (lf 783713201681711134) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 1941613) (lf 1044936275599491120) (lf 1941613) (lf 1941613)) (lf 89620398571544)) (node (node (lf 127005338427527) (lf 810740297004122152) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564270277) (lf 108856348885000) (lf 14564270277) (lf 14564270277)) (node (lf 7986667575) (lf 140753059381352) (lf 7986667575) (lf 7986667575)) (lf 819750800632234030)) (node (node (lf 1071961176664260774) (lf 963875879145439276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 14495907854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309861) (lf 123158389325900))) (node (node (node (lf 43432789794827) (lf 864774696976515096) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362543157) (lf 900818886621462580) (lf 4362543157) (lf 4362543157)) (node (lf 15638241477) (lf 1071986461069115424) (lf 15638241477) (lf 15638241477)) (lf 3440987)) (node (node (lf 221203) (lf 7379517371482252951582) (lf 221203) (lf 221203)) (node (lf 11806208974138999439392) (lf 8855446067257749012544) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7449927759) (lf 1062977062656868400) (lf 7449927759) (lf 7449927759)) (lf 86865915248670)) (node (node (lf 31339370061861) (lf 8855301938875533361192) (lf 31339370061861) (lf 31339370061861)) (node (lf 1495254456089550916) (lf 828752495148040200) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 17248985325) (lf 98961684193332)) (node (node (lf 11216124835161333678120) (lf 131948912164908) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 778267) (lf 738672805482364950) (lf 778267) (lf 778267)) (lf 3506479) (lf 1080987068958376032))) (node (node (node (lf 1482899) (lf 1008889885857841176) (lf 1482899) (lf 1482899)) (node (lf 106115288604825) (lf 7379562420672666271798) (lf 106115288604825) (lf 106115288604825)) (node (lf 7986798663) (lf 1071946878650023972) (lf 7986798663) (lf 7986798663)) (lf 3178857)) (node (node (lf 1297089471455674392) (lf 900806792530427934) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 42336097181701) (lf 131948912164940) (lf 42336097181701) (lf 42336097181701)) (node (lf 1657386792662171752) (lf 1108004267937939512) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 819747502097350696)) (node (node (lf 127554691580068) (lf 1080956277062533160) (lf 127554691580068) (lf 127554691580068)) (node (lf 5704933395) (lf 891813885987192840) (lf 5704933395) (lf 5704933395)) (lf 3187075) (lf 1080963973643788342)) (node (node (lf 11363464596172608782372) (lf 819750794793762862) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6376054863) (lf 1153056754604359702) (lf 6376054863) (lf 6376054863)) (lf 3506487) (lf 6641584554839210524696)))) (node (node (node (node (lf 1597587) (lf 6715398552731947221016) (lf 1597587) (lf 1597587)) (node (lf 93694038668630720082395158) (lf 95663149383726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 140752589668568) (lf 135247849455648) (lf 140752589668568) (lf 140752589668568)) (lf 3424585)) (node (node (lf 100615582834823) (lf 864777994169057310) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074925) (lf 1008906378532208694) (lf 4094074925) (lf 4094074925)) (node (lf 132506789404841) (lf 8560118003799113007142) (lf 132506789404841) (lf 132506789404841)) (lf 3416479)) (node (node (lf 1368103) (lf 92364614238248) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 130849265942555) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852679253) (lf 1044953874094161990) (lf 7852679253) (lf 7852679253)) (lf 109964249595948)) (node (node (lf 26941189316623) (lf 864791188308672556) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 3221487630) (lf 119311441748119) (lf 119311441748119)) (lf 3424537) (lf 963880282359513160))) (node (node (node (lf 13356032135) (lf 8855247886883911794712) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 819754093328646196) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 1044943972181000224) (lf 1990819) (lf 1990819)) (lf 3375445)) (node (node (lf 18143619768329) (lf 8264925058224903012382) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292319) (lf 963875879145537600) (lf 12819292319) (lf 12819292319)) (node (lf 59930162339885) (lf 891820483057057840) (lf 59930162339885) (lf 59930162339885)) (lf 900827138058944536)) (node (node (lf 8486322024707295297670) (lf 8264952085320225423400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258756) (lf 1071939182068416520) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 135805928259798) (lf 140753864687732) (lf 135805928259798) (lf 135805928259798)) (lf 900815587818102830)) (node (node (lf 1071961176664260774) (lf 109956800512044) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709622395033) (lf 1071964470836232206) (lf 123709622395033) (lf 123709622395033)) (lf 3309863) (lf 123151745400867))) (node (node (node (lf 9961448981879698046982) (lf 900803493458673688) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362543145) (lf 8855337974269622157364) (lf 4362543145) (lf 4362543145)) (node (lf 15906676901) (lf 1108019656671526944) (lf 15906676901) (lf 15906676901)) (lf 3375457)) (node (node (lf 86441664369572614550798358) (lf 7896026205547059920926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140750441922744) (lf 1080973869248512072) (lf 140750441922744) (lf 140750441922744)) (node (lf 132507192058031) (lf 1071986461069115440) (lf 132507192058031) (lf 132507192058031)) (lf 878307491057238046)) (node (node (lf 57728185999397) (lf 7896107275837910876200) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197523471) (lf 91262686642184) (lf 61028197523471) (lf 61028197523471)) (lf 2097388) (lf 1080962874132037667)) (node (node (lf 7717953587) (lf 1080981565829988396) (lf 7717953587) (lf 7717953587)) (node (lf 1827027) (lf 9076545764274534137878) (lf 1827027) (lf 1827027)) (lf 3244337) (lf 6641539518842936737816))) (node (node (node (lf 17044108140563) (lf 8855446045267516456984) (lf 17044108140563) (lf 17044108140563)) (node (lf 864792845495894168) (lf 7896071254737473241142) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16577798375) (lf 7305739405685070168100) (lf 16577798375) (lf 16577798375)) (lf 3285391)) (node (node (lf 352291) (lf 86867056361502) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1080981565829988428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1657386792527921200) (lf 1153052358839484472) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 92364614426664)) (node (node (lf 3154485291) (lf 810743593928343596) (lf 3154485291) (lf 3154485291)) (node (lf 1089988771729391762) (lf 118760409694216) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3326211) (lf 105558217089088)) (node (node (lf 11363716799950966136868) (lf 8264961095818015064110) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6375989279) (lf 891802890870751264) (lf 6375989279) (lf 6375989279)) (lf 3506491) (lf 756688305516773400)))) (node (node (node (node (lf 4630814725) (lf 783709903281045528) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407757334) (lf 95663149400110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 1062950674377408544) (lf 1925349) (lf 1925349)) (lf 3391821)) (node (node (lf 118208171532435) (lf 86867056099358) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 1080963973643927606) (lf 4362592287) (lf 4362592287)) (node (lf 1080992019110232232) (lf 1071975469710950438) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3441023)) (node (node (lf 88859811120682653817520134) (lf 7379481348182792060968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 118760409694235) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662517) (lf 1153049061244076102) (lf 16443662517) (lf 16443662517)) (lf 117658683621420)) (node (node (lf 61026049810471) (lf 100061195714604) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441649815) (lf 747687700647411726) (lf 119311441649815) (lf 119311441649815)) (lf 3440927) (lf 1080973872671359048))) (node (node (node (lf 9740061028098481635332) (lf 819738700300075032) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825655861) (lf 8264961099116549947444) (lf 3825655861) (lf 3825655861)) (node (lf 7047258149) (lf 127557845188640) (lf 7047258149) (lf 7047258149)) (lf 3490133)) (node (node (lf 1261038684137005078) (lf 7379508364282998194206) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 35738356162593) (lf 963875879145553984) (lf 35738356162593) (lf 35738356162593)) (node (lf 1957999) (lf 118760543928368) (lf 1957999) (lf 1957999)) (lf 1008889885857701912)) (node (node (lf 22542605918217) (lf 8264961092519480180776) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996939) (lf 108856349032456) (lf 5167996939) (lf 5167996939)) (node (lf 1112522164304265398) (lf 1153052362060709992) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 95662746656814)) (node (node (lf 35737416622121) (lf 5235114028) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008925627905540248) (lf 135254426697742) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3391789) (lf 123151745450051))) (node (node (node (lf 1204243) (lf 83568118824984) (lf 1204243) (lf 1204243)) (node (lf 101717107974313) (lf 1008905279020564532) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892455) (lf 972868789983297572) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 14899470486) (lf 864777994974527518) (lf 14899470486) (lf 14899470486)) (node (lf 581699) (lf 1080973869248528456) (lf 581699) (lf 581699)) (node (lf 131957436268718) (lf 7305793459875714990136) (lf 131957436268718) (lf 131957436268718)) (lf 86867056287774)) (node (node (lf 57727649128457) (lf 92364614500392) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644899552838074382) (lf 140748628738056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 210014640521278) (lf 100061195821110)) (node (node (lf 12148170899) (lf 7379508373079091216430) (lf 12148170899) (lf 12148170899)) (node (lf 6510321749) (lf 972885281718435862) (lf 6510321749) (lf 6510321749)) (lf 3391797) (lf 711652309108768792))) (node (node (node (lf 47830836387863) (lf 6715371534432717832222) (lf 47830836387863) (lf 47830836387863)) (node (lf 499755) (lf 900819986267308086) (lf 499755) (lf 499755)) (node (lf 16040911047) (lf 1153022670682914852) (lf 16040911047) (lf 16040911047)) (lf 3457393)) (node (node (lf 1400995) (lf 86867056377886) (lf 1400995) (lf 1400995)) (node (lf 125357748953282) (lf 1008923970718318670) (lf 125357748953282) (lf 125357748953282)) (node (lf 17248952559) (lf 1153030369411907652) (lf 17248952559) (lf 17248952559)) (lf 1008898681950724136)) (node (node (lf 26941055131685) (lf 95662746484780) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531287651155091538) (lf 127557845188616) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3178761) (lf 105558753960000)) (node (node (lf 134702591025317) (lf 864786791201767470) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038111) (lf 1107975676205760544) (lf 14967038111) (lf 14967038111)) (lf 3408193) (lf 783709901133545496))))) (node (node (node (node (node (lf 155659) (lf 83567984345112) (lf 155659) (lf 155659)) (node (lf 31339772796967) (lf 900815588086579246) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585320401457348640) (lf 1071947978161569824) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 756691604454309918) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11584834534455200006170) (lf 100060793241654) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7584161895) (lf 9076861023945032040484) (lf 7584161895) (lf 7584161895)) (lf 3375481)) (node (node (lf 55528894341157) (lf 1080950779504394270) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 107756703145992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986896979) (lf 9076843027138708570180) (lf 7986896979) (lf 7986896979)) (lf 95668450738220)) (node (node (lf 90673421238059478307651620) (lf 900818886352863276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426780905495) (lf 1108015258624950280) (lf 65426780905495) (lf 65426780905495)) (lf 3162383) (lf 1080969471201927232))) (node (node (node (lf 4764803079) (lf 6715425574329711493144) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669463) (lf 1008901980485746734) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990887) (lf 891820483057057824) (lf 1990887) (lf 1990887)) (lf 3359055)) (node (node (lf 118209782145159) (lf 6715398556030482104350) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228243487) (lf 900825483825446976) (lf 4228243487) (lf 4228243487)) (node (lf 15906726059) (lf 1153052357631524902) (lf 15906726059) (lf 15906726059)) (lf 878288798956634136)) (node (node (lf 127004935774343) (lf 6715425583125804515368) (lf 127004935774343) (lf 127004935774343)) (node (lf 14564270279) (lf 140753461166107) (lf 14564270279) (lf 14564270279)) (node (lf 974951) (lf 1062977069904658536) (lf 974951) (lf 974951)) (lf 131952334995500)) (node (node (lf 131403384971431) (lf 105558217064492) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 1044926379994693646) (lf 135804116066455) (lf 135804116066455)) (lf 3277089) (lf 117653516156995))) (node (node (node (lf 9740205152083657170948) (lf 7379562404179991855128) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825655833) (lf 864790090139303988) (lf 3825655833) (lf 3825655833)) (node (lf 6778560549) (lf 1071984262045827104) (lf 6778560549) (lf 6778560549)) (lf 3490135)) (node (node (lf 14564139161) (lf 8264952079822667284510) (lf 14564139161) (lf 14564139161)) (node (lf 11806208975238779568160) (lf 1080969471202066496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129856700463) (lf 130856380121136) (lf 62129856700463) (lf 62129856700463)) (lf 756694358199435294)) (node (node (lf 31338833174537) (lf 864783493069537320) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495254455082893380) (lf 17180131336) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 206716105818168) (lf 1080959579020197934)) (node (node (lf 62126769446957) (lf 5637783596) (lf 62126769446957) (lf 62126769446957)) (node (lf 761883) (lf 1071939182068498454) (lf 761883) (lf 761883)) (lf 3359023) (lf 1008923977362178134))) (node (node (node (lf 12013723795) (lf 963853888912998424) (lf 12013723795) (lf 12013723795)) (node (lf 106115288703145) (lf 8265105214304626065460) (lf 106115288703145) (lf 106115288703145)) (node (lf 7986864231) (lf 118758262046756) (lf 7986864231) (lf 7986864231)) (lf 3260771)) (node (node (lf 53330676293663) (lf 8855301933377975222302) (lf 53330676293663) (lf 53330676293663)) (node (lf 1663171) (lf 5637783628) (lf 1663171) (lf 1663171)) (node (lf 62129856946225) (lf 972886383511781432) (lf 62129856946225) (lf 62129856946225)) (lf 92369915838504)) (node (node (lf 128105521160357) (lf 1080956277062484008) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728595) (lf 127550328537096) (lf 1728595) (lf 1728595)) (lf 17248821441) (lf 1008913531129298998)) (node (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 6510338127) (lf 9076843001849941131286) (lf 6510338127) (lf 6510338127)) (lf 3359031) (lf 8855148807692109463576)))) (node (node (node (node (lf 1335431) (lf 1008889885857513496) (lf 1335431) (lf 1335431)) (node (lf 65424767508503) (lf 8265042160611307880494) (lf 65424767508503) (lf 65424767508503)) (node (lf 141302345490649) (lf 127550328537120) (lf 141302345490649) (lf 141302345490649)) (lf 3162439)) (node (node (lf 87421443301511) (lf 783713199668428830) (lf 87421443301511) (lf 87421443301511)) (node (lf 12752142506) (lf 1080963973643862070) (lf 12752142506) (lf 12752142506)) (node (lf 7584161833) (lf 1044926379994775590) (lf 7584161833) (lf 7584161833)) (lf 3539321)) (node (node (lf 1026919682362613922) (lf 783718697226567720) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 963880284776317062) (lf 107756703186971) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443662515) (lf 9076870048736472842308) (lf 16443662515) (lf 16443662515)) (lf 105564055535660)) (node (node (lf 11068532865974057410596) (lf 963869282075574316) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12618104422856248573974) (lf 1107967979624251406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162391) (lf 109956397858883))) (node (node (node (lf 4765048839) (lf 810731501045317656) (lf 4765048839) (lf 4765048839)) (node (lf 9076626847213796245654) (lf 8855446057362144362542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925315) (lf 1107993268392067104) (lf 1925315) (lf 1925315)) (lf 3277139)) (node (node (lf 7896026202252887867526) (lf 783713201815928862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575599) (lf 8855337980866691924032) (lf 12953575599) (lf 12953575599)) (node (lf 59930564993069) (lf 1071957873766367280) (lf 59930564993069) (lf 59930564993069)) (lf 783709901133471768)) (node (node (lf 6715398561535624495238) (lf 810740297138339880) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012101) (lf 14495629320) (lf 15638012101) (lf 15638012101)) (node (lf 7986667575) (lf 1071986468182671468) (lf 7986667575) (lf 7986667575)) (lf 864786790262095907)) (node (node (lf 130853629149350) (lf 1008911876090232876) (lf 130853629149350) (lf 130853629149350)) (node (lf 123709622509769) (lf 135247849455630) (lf 123709622509769) (lf 123709622509769)) (lf 3162407) (lf 131948912148547))) (node (node (node (lf 25840603750407) (lf 7896071238244798824472) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638497305) (lf 900818886755680308) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638241445) (lf 1108015258624950304) (lf 15638241445) (lf 15638241445)) (lf 3473755)) (node (node (lf 221195) (lf 819741998700740638) (lf 221195) (lf 221195)) (node (lf 141300197744825) (lf 109956397891656) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927727) (lf 1071984262045827120) (lf 7449927727) (lf 7449927727)) (lf 783715955963707422)) (node (node (lf 26940786647049) (lf 900812289551695912) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197556295) (lf 118758261948424) (lf 61028197556295) (lf 61028197556295)) (lf 17181868268) (lf 963869282075697204)) (node (node (lf 1466419) (lf 123151745450028) (lf 1466419) (lf 1466419)) (node (lf 680011) (lf 6789140491931134230550) (lf 680011) (lf 680011)) (lf 3522863) (lf 6198817661073102192664))) (node (node (node (lf 1482905) (lf 1080947480969510936) (lf 1482905) (lf 1482905)) (node (lf 864792845495992488) (lf 864791189114060854) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 7986798631) (lf 1107975676205858852) (lf 7986798631) (lf 7986798631)) (lf 3309929)) (node (node (lf 1297089473536073752) (lf 8265042151815214858270) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 55531042086981) (lf 117653516222540) (lf 55531042086981) (lf 55531042086981)) (node (lf 13577312605488510992432) (lf 140751985377336) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 864783498371137576)) (node (node (lf 127555698237606) (lf 8265105207707556298792) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438002440724053245970) (lf 118759604289544) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3195139) (lf 900825489529700416)) (node (node (lf 93091568025198314593337380) (lf 819750794927980590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778327) (lf 747687700647411744) (lf 778327) (lf 778327)) (lf 3359035) (lf 7084306412609045069848)))) (node (node (node (node (lf 106663500726406) (lf 7084333434206809341976) (lf 106663500726406) (lf 106663500726406)) (node (lf 93696104730989123407855654) (lf 963865983540887598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942181) (lf 17180262432) (lf 942181) (lf 942181)) (lf 3457353)) (node (node (lf 118207768879239) (lf 900806791724892190) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564735) (lf 1080963973643878454) (lf 1564735) (lf 1564735)) (node (lf 132506789388457) (lf 9076626837863919976486) (lf 132506789388457) (lf 132506789388457)) (lf 3359103)) (node (node (lf 30239724216359) (lf 1008898681950535720) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 135247849324571) (lf 1646665) (lf 1646665)) (node (lf 7852564533) (lf 1062968272603676742) (lf 7852564533) (lf 7852564533)) (lf 10939383852)) (node (node (lf 61026184060967) (lf 900819985864507436) (lf 61026184060967) (lf 61026184060967)) (node (lf 122610110881991) (lf 14495776782) (lf 122610110881991) (lf 122610110881991)) (lf 3490073) (lf 963880284506996808))) (node (node (node (lf 108862792450183) (lf 7084369463003828371480) (lf 108862792450183) (lf 108862792450183)) (node (lf 35737953558581) (lf 819754093462863924) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929278100447367282850) (lf 1071965570347876384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391829)) (node (node (lf 31338296188951) (lf 8855220868584682405918) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819226783) (lf 1008911876090331200) (lf 12819226783) (lf 12819226783)) (node (lf 16175177963) (lf 118760409694256) (lf 16175177963) (lf 16175177963)) (lf 83567984533528)) (node (node (lf 1384489) (lf 7379517376979811090472) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 90162369658888) (lf 1663051) (lf 1663051)) (node (lf 135805928259766) (lf 140753998905462) (lf 135805928259766) (lf 135805928259766)) (lf 95668450983982)) (node (node (lf 26941189365801) (lf 963880277192015916) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008925627905540248) (lf 1071965570347876366) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3375401) (lf 123158389325902))) (node (node (node (lf 9961593105863866925062) (lf 900803493592891416) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543129) (lf 98961281613876) (lf 4362543129) (lf 4362543129)) (node (lf 16443547845) (lf 140753998102560) (lf 16443547845) (lf 16443547845)) (lf 3408225)) (node (node (lf 86441664369572614550798350) (lf 8264961087021922041886) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17181450430) (lf 109956800561224) (lf 17181450430) (lf 17181450430)) (node (lf 131957436268774) (lf 1108015258624950320) (lf 131957436268774) (lf 131957436268774)) (lf 900806791725080606)) (node (node (lf 57727112224777) (lf 8265042157312772997160) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339946054) (lf 828753594659684360) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1999084) (lf 864791188510081078)) (node (node (lf 7717969971) (lf 1080987063388209196) (lf 7717969971) (lf 7717969971)) (node (lf 1827019) (lf 1107967979624464406) (lf 1827019) (lf 1827019)) (lf 3195187) (lf 6715326495137909162008))) (node (node (node (lf 47830433718291) (lf 756691601769955358) (lf 47830433718291) (lf 47830433718291)) (node (lf 864792845361676440) (lf 8265006136212335362102) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15638257863) (lf 8560118002699601379364) (lf 15638257863) (lf 15638257863)) (lf 3375473)) (node (node (lf 417827) (lf 963857187447865374) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1080987063388209228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507192107241) (lf 1153056756886061112) (lf 132507192107241) (lf 132507192107241)) (lf 963862690173468712)) (node (node (lf 3020251147) (lf 819750793317302316) (lf 3020251147) (lf 3020251147)) (node (lf 64327135158341) (lf 140750642249736) (lf 64327135158341) (lf 64327135158341)) (lf 3449251) (lf 105558351282211)) (node (node (lf 12416622771) (lf 8855256906177794457646) (lf 12416622771) (lf 12416622771)) (node (lf 778271) (lf 118758261948448) (lf 778271) (lf 778271)) (lf 3522875) (lf 7895963151853741735960)))) (node (node (node (node (lf 1105927) (lf 783709903683698712) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 963865983540903982) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 1071957873766367264) (lf 1990885) (lf 1990885)) (lf 3440973)) (node (node (lf 118209782145171) (lf 963857187447603230) (lf 118209782145171) (lf 118209782145171)) (node (lf 532543) (lf 8265105215404137693238) (lf 532543) (lf 532543)) (node (lf 1080992018976014504) (lf 1098997067475222566) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473791)) (node (node (lf 100617059377319) (lf 783718699239850024) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 140750642249755) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547829) (lf 9076861042636729712710) (lf 16443547829) (lf 16443547829)) (lf 123156241842220)) (node (node (lf 34637770711055) (lf 963870381587218476) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415255) (lf 828752495148040206) (lf 135804250415255) (lf 135804250415255)) (lf 3473695) (lf 1080973874818842696))) (node (node (node (lf 9740205143286557491204) (lf 819738700702728216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737953558553) (lf 8855256909476329340980) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693637) (lf 129756868476960) (lf 7315693637) (lf 7315693637)) (lf 3539285)) (node (node (lf 1261038683667218440) (lf 810734799445983262) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35738221944865) (lf 1008911876090347584) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584211051) (lf 1044943972181000240) (lf 7584211051) (lf 7584211051)) (lf 1008913529116033048)) (node (node (lf 57727112241189) (lf 8855256902879259574312) (lf 57727112241189) (lf 57727112241189)) (node (lf 15705137346) (lf 14495776776) (lf 15705137346) (lf 15705137346)) (node (lf 7986913385) (lf 9076870070726705397868) (lf 7986913385) (lf 7986913385)) (lf 1008901980485435427)) (node (node (lf 62125695688745) (lf 5637767212) (lf 62125695688745) (lf 62125695688745)) (node (lf 123159866572952) (lf 1108015258624950286) (lf 123159866572952) (lf 123159866572952)) (lf 3440941) (lf 123158389325908))) (node (node (node (lf 3422740499) (lf 83568521478168) (lf 3422740499) (lf 3422740499)) (node (lf 101717107974297) (lf 1080962874132234292) (lf 101717107974297) (lf 101717107974297)) (node (lf 7449944167) (lf 8560036937906308562980) (lf 7449944167) (lf 7449944167)) (lf 3514795)) (node (node (lf 122058542669974) (lf 864777995108745246) (lf 122058542669974) (lf 122058542669974)) (node (lf 614467) (lf 1008916274136907848) (lf 614467) (lf 614467)) (node (lf 131957436235950) (lf 8560172056890246201400) (lf 131957436235950) (lf 131957436235950)) (lf 963857187447791646)) (node (node (lf 57728185999369) (lf 1008898681950797864) (lf 57728185999369) (lf 57728185999369)) (node (lf 1843401) (lf 101158828245000) (lf 1843401) (lf 1843401)) (lf 210014103650366) (lf 963870381587218467)) (node (node (lf 16308936883) (lf 810743595539005486) (lf 16308936883) (lf 16308936883)) (node (lf 6510321741) (lf 1044953870872936470) (lf 6510321741) (lf 6510321741)) (lf 3424565) (lf 711652309242986520))) (node (node (node (lf 47830433718279) (lf 7084306415907579953182) (lf 47830433718279) (lf 47830433718279)) (node (lf 516147) (lf 900819986669961270) (lf 516147) (lf 516147)) (node (lf 16040911015) (lf 972886382169604132) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 1466531) (lf 963857187447881758) (lf 1466531) (lf 1466531)) (node (lf 125357748953282) (lf 1080987063388209230) (lf 125357748953282) (lf 125357748953282)) (node (lf 141303419347177) (lf 1044953873959944260) (lf 141303419347177) (lf 141303419347177)) (lf 1008913530189774888)) (node (node (lf 59926672416811) (lf 95663149137964) (lf 59926672416811) (lf 59926672416811)) (node (lf 1531287650685304900) (lf 129756868476936) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3211529) (lf 1008911876090257472)) (node (node (lf 16443187381) (lf 864786791604420654) (lf 16443187381) (lf 16443187381)) (node (lf 123160269340830) (lf 140748494503968) (lf 123160269340830) (lf 123160269340830)) (lf 3440961) (lf 810731499300421656))))) (node (node (node (node (node (lf 286731) (lf 83568118562840) (lf 286731) (lf 286731)) (node (lf 31339772796951) (lf 900815588220796974) (lf 31339772796951) (lf 31339772796951)) (node (lf 193520556818464) (lf 1107976775717404704) (lf 193520556818464) (lf 193520556818464)) (lf 3195205)) (node (node (lf 84023517546408279848181766) (lf 7895963155152276619294) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564851) (lf 100061195894838) (lf 1564851) (lf 1564851)) (node (lf 7584161893) (lf 1153052357497307172) (lf 7584161893) (lf 7584161893)) (lf 3408249)) (node (node (lf 88255274378863047984037892) (lf 8265105202209998159902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 108856348991496) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986896947) (lf 1153049061109858372) (lf 7986896947) (lf 7986896947)) (lf 98966985670700)) (node (node (lf 11068532859376786292772) (lf 98961147199532) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104422856248672326) (lf 140753326931976) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211535) (lf 1080971125838446656))) (node (node (node (lf 1543626759) (lf 7084360455804573614104) (lf 1543626759) (lf 1543626759)) (node (lf 7010591510958326464662) (lf 1080959575597416494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 118760409694240) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 6715326495144419672198) (lf 7084333437505344225310) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516143) (lf 900825484228100160) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 882806686598234160) (lf 16040943819) (lf 16040943819)) (lf 756694357796782104)) (node (node (lf 100617059360903) (lf 7084360464600666636328) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012103) (lf 90162369511432) (lf 15638012103) (lf 15638012103)) (node (lf 974935) (lf 1071984269159415912) (lf 974935) (lf 974935)) (lf 131948912074796)) (node (node (lf 131404458746023) (lf 105558351282220) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061571222) (lf 1071947978161569806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178789) (lf 123156241842252))) (node (node (node (lf 2885804043) (lf 864774696439644184) (lf 2885804043) (lf 2885804043)) (node (lf 35737953542185) (lf 8265006135112823734324) (lf 35737953542185) (lf 35737953542185)) (node (lf 15906709733) (lf 1108013059601661984) (lf 15906709733) (lf 15906709733)) (lf 3359067)) (node (node (lf 118759605084310) (lf 8855247890182446678046) (lf 118759605084310) (lf 118759605084310)) (node (lf 11806208975238779502624) (lf 8265105220901695832128) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7449960527) (lf 135254426697776) (lf 7449960527) (lf 7449960527)) (lf 878294296917508126)) (node (node (lf 57728185999399) (lf 7896071247040891846696) (lf 57728185999399) (lf 57728185999399)) (node (lf 1495254456089550922) (lf 747687700647411720) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 206716105719864) (lf 1080959575597277230)) (node (node (lf 62126769446953) (lf 117653516173356) (lf 62126769446953) (lf 62126769446953)) (node (lf 778323) (lf 1107967979624333334) (lf 778323) (lf 778323)) (lf 3408175) (lf 1080981565829988387))) (node (node (node (lf 14161207443) (lf 1008889885857792024) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703129) (lf 8855401024664405458996) (lf 106115288703129) (lf 106115288703129)) (node (lf 7449927751) (lf 1044925280483147812) (lf 7449927751) (lf 7449927751)) (lf 3309923)) (node (node (lf 53330676293657) (lf 900806791993557022) (lf 53330676293657) (lf 53330676293657)) (node (lf 1728707) (lf 117653516173388) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 8560181064089500958776) (lf 62129856913457) (lf 62129856913457)) (lf 783718705078321192)) (node (node (lf 101166412513444) (lf 963862685006069800) (lf 101166412513444) (lf 101166412513444)) (node (lf 5839167571) (lf 17180262408) (lf 5839167571) (lf 5839167571)) (lf 141303352131776) (lf 1080963973643681827)) (node (node (lf 31339638579237) (lf 7084369475098456277038) (lf 31339638579237) (lf 31339638579237)) (node (lf 794719) (lf 9076861016248450646038) (lf 794719) (lf 794719)) (lf 3408183) (lf 756688303235072024)))) (node (node (node (node (lf 1597575) (lf 1080947480969183256) (lf 1597575) (lf 1597575)) (node (lf 65424633258023) (lf 8855337970971087274030) (lf 65424633258023) (lf 65424633258023)) (node (lf 17248821471) (lf 129749620228128) (lf 17248821471) (lf 17248821471)) (lf 3293511)) (node (node (lf 100615985504407) (lf 810734797835304990) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575925) (lf 100061195911222) (lf 4362575925) (lf 4362575925)) (node (lf 7047028777) (lf 1107976775717486630) (lf 7047028777) (lf 7047028777)) (lf 3187075)) (node (node (lf 125355601207458) (lf 819747494782402600) (lf 125355601207458) (lf 125355601207458)) (node (lf 1035937878814244998) (lf 108856349032475) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108019665060905138) (lf 1153052359644790852) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 105557613084716)) (node (node (lf 1433647) (lf 1008905279020367916) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 90162369658894) (lf 119311441748167) (lf 119311441748167)) (lf 3211543) (lf 109964249645128))) (node (node (node (lf 11208417415) (lf 7896017195049270280216) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651826838) (lf 7084369478396991160372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 140750642249760) (lf 1925283) (lf 1925283)) (lf 3293523)) (node (node (lf 7896026205551489900678) (lf 783713202218582046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575583) (lf 105558351380544) (lf 12953575583) (lf 12953575583)) (node (lf 62129722662989) (lf 1107986671322202160) (lf 62129722662989) (lf 62129722662989)) (lf 783715955561054232)) (node (node (lf 8486322024707362447522) (lf 810740297540993064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668906181) (lf 127550328258568) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805995245751) (lf 1108015265201700972) (lf 135805995245751) (lf 135805995245751)) (lf 864786796906020910)) (node (node (lf 130854635823274) (lf 109956263641132) (lf 130854635823274) (lf 130854635823274)) (node (lf 123709622509721) (lf 17180262414) (lf 123709622509721) (lf 123709622509721)) (lf 3211559) (lf 5637783619))) (node (node (node (lf 43432789794823) (lf 8265006119719660945432) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825639465) (lf 900818887158333492) (lf 3825639465) (lf 3825639465)) (node (lf 16443613413) (lf 1108016358136594464) (lf 16443613413) (lf 16443613413)) (lf 3490139)) (node (node (lf 1302559) (lf 819741998834958366) (lf 1302559) (lf 1302559)) (node (lf 12953567416) (lf 109956800544840) (lf 12953567416) (lf 12953567416)) (node (lf 7449731119) (lf 1108013059601662000) (lf 7449731119) (lf 7449731119)) (lf 864777994168983582)) (node (node (lf 57727649128485) (lf 900812289685913640) (lf 57727649128485) (lf 57727649128485)) (node (lf 43435743043599) (lf 1107975676205760520) (lf 43435743043599) (lf 43435743043599)) (lf 17181868268) (lf 1008905279020490804)) (node (node (lf 3691421747) (lf 131948912214060) (lf 3691421747) (lf 3691421747)) (node (lf 679963) (lf 8560027923010472411158) (lf 679963) (lf 679963)) (lf 3178801) (lf 711652306961285144))) (node (node (node (lf 12080840850) (lf 8265105198911463276568) (lf 12080840850) (lf 12080840850)) (node (lf 864792845495992472) (lf 864791189248278582) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6912794663) (lf 140748494602276) (lf 6912794663) (lf 6912794663)) (lf 3342697)) (node (node (lf 303139) (lf 8855337962174994251806) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 131948912214092) (lf 46734412128261) (lf 46734412128261)) (node (lf 1657386792662171696) (lf 9076861034940148318264) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 92369916100648)) (node (node (lf 127555698237604) (lf 8855401018067335692328) (lf 127555698237604) (lf 127555698237604)) (node (lf 16309215443) (lf 1044936275599491080) (lf 16309215443) (lf 16309215443)) (lf 3219847) (lf 900825483422752832)) (node (node (lf 11363716799950966136882) (lf 819750795330633774) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376054815) (lf 90163174998048) (lf 6376054815) (lf 6376054815)) (lf 3391803) (lf 7379454317788934766616)))) (node (node (node (node (lf 2483101701) (lf 7379481339386699038744) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407855638) (lf 1008901980485681198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 118759604289568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490121)) (node (node (lf 118209782161559) (lf 86866519228446) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592311) (lf 963870381587464246) (lf 4362592311) (lf 4362592311)) (node (lf 1080992019110461640) (lf 972886382303821862) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 6641611585233067819048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 135247849455643) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852433461) (lf 1071975471858434118) (lf 7852433461) (lf 7852433461)) (lf 5235040300)) (node (node (lf 61026184060943) (lf 100060658843692) (lf 61026184060943) (lf 61026184060943)) (node (lf 122610110881943) (lf 130849265942542) (lf 122610110881943) (lf 122610110881943)) (lf 3359007) (lf 1008916278633300040))) (node (node (node (lf 40133852209157) (lf 7379517368183718068248) (lf 40133852209157) (lf 40133852209157)) (node (lf 31339772813353) (lf 819754093865517108) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876069) (lf 1107994367903711264) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 31337759301641) (lf 6715425577628246376478) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 1080969471202000960) (lf 1581121) (lf 1581121)) (node (lf 16175177957) (lf 1044942872669356080) (lf 16175177957) (lf 16175177957)) (lf 107212584894488)) (node (node (lf 26940786663461) (lf 819747496258879528) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302231115) (lf 101158828113928) (lf 5302231115) (lf 5302231115)) (node (lf 135805928128694) (lf 9076861061328427384936) (lf 135805928128694) (lf 135805928128694)) (lf 95662612439086)) (node (node (lf 35737416622125) (lf 1008916274136809516) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159866687640) (lf 127557845188622) (lf 123159866687640) (lf 123159866687640)) (lf 3457321) (lf 131948912164899))) (node (node (node (lf 9961593105864873598986) (lf 8265042148516679974936) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825541145) (lf 98961684267060) (lf 3825541145) (lf 3825541145)) (node (lf 16443547813) (lf 747687701318516772) (lf 16443547813) (lf 16443547813)) (lf 3440993)) (node (node (lf 86441664369572064459407374) (lf 8855256897381701435422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17181450424) (lf 963880277192065096) (lf 17181450424) (lf 17181450424)) (node (lf 1080995317913796782) (lf 1108016358136594480) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 86866519416862)) (node (node (lf 31339370061833) (lf 8855337967672552390696) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322848423038629232654) (lf 118758396182536) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 210014640652382) (lf 100060658950198)) (node (node (lf 92487031301390908245950482) (lf 6715425586424339398702) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728715) (lf 972878684648570902) (lf 1728715) (lf 1728715)) (lf 3326259) (lf 7084261376612771282968))) (node (node (node (lf 17044108140551) (lf 6420223629252828135454) (lf 17044108140551) (lf 17044108140551)) (node (lf 516157) (lf 8855301946572114755638) (lf 516157) (lf 516157)) (node (lf 15638257831) (lf 9002839860469435924516) (lf 15638257831) (lf 15638257831)) (lf 3408241)) (node (node (lf 1351843) (lf 1008893184392658974) (lf 1351843) (lf 1351843)) (node (lf 125357748953282) (lf 123151745450062) (lf 125357748953282) (lf 125357748953282)) (node (lf 141303419363565) (lf 972886384317087812) (lf 141303419363565) (lf 141303419363565)) (lf 1008898681950502947)) (node (node (lf 15772016811) (lf 900815587817930796) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262509879364) (lf 118760543928328) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3482023) (lf 105558351306816)) (node (node (lf 16443154611) (lf 7379562416274619760686) (lf 16443154611) (lf 16443154611)) (node (lf 15101321431) (lf 1044925280483049504) (lf 15101321431) (lf 15101321431)) (lf 3350935) (lf 8264898033328603856920)))) (node (node (node (node (lf 1006706695) (lf 7895990173451506008088) (lf 1006706695) (lf 1006706695)) (node (lf 105015777091751) (lf 1008901980485697582) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876163) (lf 1098979471933243424) (lf 1876163) (lf 1876163)) (lf 3457357)) (node (node (lf 100615985488007) (lf 1008893184392396830) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309039) (lf 8855401025763917086774) (lf 4228309039) (lf 4228309039)) (node (lf 13355938164705535279146) (lf 140751985229862) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506559)) (node (node (lf 96218610196615) (lf 783718699374067752) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477237857281687620) (lf 130856380121115) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 134706416615604) (lf 1153051260267364422) (lf 134706416615604) (lf 134706416615604)) (lf 123151745310764)) (node (node (lf 61026049777679) (lf 1008906378532012076) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164807) (lf 1044925280483049486) (lf 135804116164807) (lf 135804116164807)) (lf 3490079) (lf 5235114051))) (node (node (node (lf 9740205152082650513412) (lf 7896026202248525037592) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362543159) (lf 7379562419573154644020) (lf 4362543159) (lf 4362543159)) (node (lf 7315693605) (lf 130856380121120) (lf 7315693605) (lf 7315693605)) (lf 3359063)) (node (node (lf 1261038684137005064) (lf 810734799580200990) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 35737953509409) (lf 1080969471202017344) (lf 35737953509409) (lf 35737953509409)) (node (lf 7584211047) (lf 140750776483888) (lf 7584211047) (lf 7584211047)) (lf 1080947480969109528)) (node (node (lf 31339370061863) (lf 7379562412976084877352) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710789) (lf 127550328406024) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986815033) (lf 1153052362329145452) (lf 7986815033) (lf 7986815033)) (lf 1008901984982138926)) (node (node (lf 62126769446959) (lf 117653516156972) (lf 62126769446959) (lf 62126769446959)) (node (lf 778333) (lf 1108016358136594446) (lf 778333) (lf 778333)) (lf 3457325) (lf 131948912214051))) (node (node (node (lf 1237139) (lf 963853888912982040) (lf 1237139) (lf 1237139)) (node (lf 106115288719529) (lf 1008905279020580916) (lf 106115288719529) (lf 106115288719529)) (node (lf 7986815079) (lf 9076545771971115532324) (lf 7986815079) (lf 7986815079)) (lf 3539297)) (node (node (lf 14899724447) (lf 864777995511398430) (lf 14899724447) (lf 14899724447)) (node (lf 680003) (lf 1080973869248577608) (lf 680003) (lf 680003)) (node (lf 131407344877742) (lf 8707746009480191049784) (lf 131407344877742) (lf 131407344877742)) (lf 1008893184392585246)) (node (node (lf 89464347826477860678582308) (lf 1080956277062467624) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1974473) (lf 107756703318024) (lf 1974473) (lf 1974473)) (lf 1720439936224313406) (lf 963870381587324982)) (node (node (lf 12282388627) (lf 810743595673223214) (lf 12282388627) (lf 12282388627)) (node (lf 6241820749) (lf 1071975468637208598) (lf 6241820749) (lf 6241820749)) (lf 3473717) (lf 711652309645639704))) (node (node (node (lf 47832447000599) (lf 7379454321087469649950) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 7896107283534492270646) (lf 516139) (lf 516139)) (node (lf 16577781927) (lf 1044953871812460580) (lf 16577781927) (lf 16577781927)) (lf 3506545)) (node (node (lf 1351717) (lf 1008893184392675358) (lf 1351717) (lf 1351717)) (node (lf 15302435010) (lf 1080981565829988436) (lf 15302435010) (lf 15302435010)) (node (lf 16175177961) (lf 1062968272469459012) (lf 16175177961) (lf 16175177961)) (lf 1080956280485314600)) (node (node (lf 59926403964965) (lf 963865983540641836) (lf 59926403964965) (lf 59926403964965)) (node (lf 1531287651155091524) (lf 130856380121096) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 3227913) (lf 1008913531800387648)) (node (node (lf 16443154597) (lf 7896071250339426730030) (lf 16443154597) (lf 16443154597)) (node (lf 1843297) (lf 91262686642208) (lf 1843297) (lf 1843297)) (lf 3473729) (lf 819738698689380376))))))
set_option maxRecDepth 524288 in
private def p24035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184a2eec68b0bb9127e349849e8c571a4c31545d58d26175230dc6930c3518be34b862e8bcb1a5c2f245ef8ce617ba2d2c6730b49168e34185a28be71a442f941d78d22075a004c68f0011127e338849e882f19a420b46498cce105a323c665082d0f4632583d08c6319341e8462f8c8e0f42316c64f07a118ae32483d086db18c41b645f38c560db22f8c62f06d917be316836c850b17cc14245d78be20a122eac5ef0509075e2ea81d68ad3175c0eb40098ad200222b8c571001115ce2b980089bdb11ec185430380560c0a033c2e700cd37460168dec9b930b946e4440987e6374217bc2e105ed05e607d8178825f03e4097433d85ca0cf217fc0e50811044607b8110821b03dc086410f81ee043a096c0f902590be617082f883c70b8417f40fd81fa078a1b9c2e706e504c601781308c4b00cc3124e1f85160a2411440898112005270ec45105f5386e0f2806e9c3303443e64daf828e36ba70bc21d051914ce23c85329b8f0f9c6e3464387a2190c1c54e158caa18d63498634862700cc18942f585b20bd208dc0f1023536be07884631b5d0eae07883aa9c270f44321c6430d16192a708c4631c0519be21c845d09ce12422c1c5830cde12421d1cde300750e7e1d1839e862300c418845858d1e16122d6c0f10b590bf622582fc8bdb1a5c2f68284800303c40c980011bc6045a701c0f10282380a181c46706a60c0a707c2af01b103a606882bf01d10cbe104832e9c1b142429a40af81f202ba705c3fb055e037a6efc28b035116b608c81cb1bbe16b22c6c68f0b1936be104811a85f70b8417d431188ea0b8c19483108b030b6c1088581065e36bc307439f873e0f62704c097018d173e2e781ca8cc71a443318416808b07f428f4043894212e2000c04300020112703c2d900320bd26dfc0c11b7d136627a847109b10bf617082fc9bc305dc14646079bc2181a702c5090a650cbe078846f023504c623b813085fb0cbc17e4de581e202dc1048de50085380e0c981189b5f19442d943d388f2365c21584d6872f10ac26f4393872e0e4c1ec43ab832a04621d4c3a907a60eaa6d5c0331b5d35be1708d6e8b0311ac1c28304845f19442c0422d845a0a1c1174083804e034404145898d061622188c39b06210c2e171830a815f00cc6d540ab815e002c0554b37966e380c5fb81511831380e0aa815d17e12cde59f8b3702a62cd2085c0f70215380614d83e90785181612b8253104d16fe33e85be8b8718142e14dff87f2037a6fec2b1044d02a602f80a88cdf17dc3374dfb80be01ba29cc867099e208229bc537084a14e26fcc6a10beb0a1430285f49bef085c6fac69b0bd31a2c2f44df385c2115417f4df185c2116417f453f8a7e33026eec0251bb937be15682ce9bdb11bc181c2db060537ae16d802d06091a0633986809bd307641464de781e202cc108803b1bcb046c6f1cd6d0af5019e033839306e516a601f85a91bc31a442be45d38d06174a6efc68f0b9d377616d83030c1b00fc306868f0af51a5634a86970c6518de34586369bb711c424c468985320b0a2bac5750d110bce16c82f298071a3c3064bed9bb62fb4601813717ed2fb60a7814317d9376e5f78c0d027a2ffa6eccaad11de038442c410781de041a6ebc471092d375619b83dd068535ce1598d729ba70324150807901a5374606482a500a203526e7c5270aad0f0e20282c70697196c32e8600868b0d141e1834a9b9b0f6c2004dcb8aa2154c284844f086915be2be856d801215bc2b64dc9894e0cf26e3c4050aba37166a886528b271a2c2c9453f995214fc66342f788960bda098c0f90442058c0984dc38876041a6e0c1d9045136fe02f80ac8c1319443044dbd8d2216a26ddc3271b7311d41874db780c20a326d9c1ff00dd0c36171830c861f0b8c1874daf85c636ca2cbcdaf0b2d358e25d81ae86af0d5c2cec5770b39189e6b186269b6b128426a4db389020c3a099c0f9026536c602f80a69b5f1a5c329431385c61204189462581f2120409945e38d2e18922bcc5790bc536b634886069b571204098463f8d2e18fa2bbc5770c4d16ee34985ba8c8b19743224da98aea190a6d3c48d0202319a6d2cd9509dd368e28583d89b431a5434b85d8893b11cc24b449b8936106424e4d9f82022fc26cec425085613526cdc419083613526ccc3f11ab1365e23c85349b2b1a5434b86748cf715dc33d4d9387e213042ab4d9184d60b3a6c7c267059d06ce118828b0365363607d80fd0519362e12583f1053a13046c4c2c51a9215726a6c4c11a99361e2fd85db8d26176a6c2c2e505ce0f626c1c23b1b03073c0f74d7f86ce0dea6bec367071535ee1b283d89af31f6403688ba9aef073c10b4d7584c6031a6b9c08f01b935c622484969adf115417e4d6d8d1e16b26b5c55b09bb352416444db89b6108c26e4d698d42359e16186038af2180a2e6c5790b99359626185290ab1198626083f10a52155a2b5c56b0cc2105a6b1c67d0d3935862ae8d5f83461a742e4c67d0b9135762618d5b87ea15726acc4c10ab9171634b85c49aaf17e46aac6970b2d354e34f859f8cba167a6a8c6970d29353e13282ce9a9b0a741f8855d1a970b1c6a4c6950d2e17e26a3c3e508093516215841b0aaa0b2e036851e85930b2c13b82c8881303241f4829b01a5101e0df84c509e10efe20483bf080d) (q (ReplayFast.packedGroup 6 0xea08dc05f018601ba084c46f023103a66f4851e810f1834182400380c203f2000ce2100023894001403d8bda17640f7400380062e145de801f0212342400c803f0af635b401e8ca101d200040018b85177a007c0848d09003200fc2be8dbd007a328423784631a3a34dc15c8c8505ee002c6dd40839b1a0052000ccef00062e145de801f007a328462680b901062f9c10480008107000c5c28bbd003e04246848019007e15ec6b6803d1942020c68e846f01d1020e041808700be00c41cd80ac810f2e146778c4d0172000c5de801f007a3284101800180023352041ccef00062e145de801f0212342400c803f0af616346b6803d1942389c5f3832f0412196c6d78d1d08b634dc62680b101a2031c043832907020c2a002c42b0a3d000e0018b850212342418e8d3708e20c6468e831506160e04697831117ce00f46508bbd003e046c2bd85850b1a313405980d101060014029819319a9046e0848d09170a0c6468e8d2f063a34dc1888be700322ef400f8436821300f46508b85177a007c5908e211a5e0bf469b8df1190a005c084803f062a0be2084c43b002e118c00f857d0af636f46b6864b0212193c6f3811b039e0a4c0cc819d0bda16e40c440e98d22335201ec5d31a6e03a46778cd5170a0ae4642814d0ba634dc0748cef02c60c0c69e8b85177a007c01e85ab045e38b401f403d800634f42e98d3701d233bc71b8d41088604c45f38303170a041c71185d31a6e03a46778163007a34f466a80030ff206e43f481a70ba634dc0748cef02622f9c0b1803d177a313406c8e1881d3174c69b8b85177a335400f815703ce321400b8e330afe168c7008be7016e03a2700c02f0ba634dc5c28cd502ae079c6428017177a007c719857d1b7a00f407c805f1c62342417bc4451c01079e2e982f71a6d00f62e98d3703ce174c69b8d3d170a2ef466a801f007a35047148e2519dd38a65c280190006055c719857d1b7a011c714403d970a00645de801f19aa02c4001847d1a7a174c69b8e35007a389c71b8cef0afe168c5f380e981d2313271bc44902c6376a71ac449062a125a286c50d01f938c617080149c53321422681611bb5389e0618d2e9c4b031469745d3800611f42e98d1d00660c3c1928d2e9c3719041c34d4386460bea2e9cd2f0ba634241958d3d1a8636e620883628ba711845c2831b19aa056c5de801f1642006401f8ddd0afa15ec1a783511b5a300c2e9830487370e6c6974d3d800613ec6a1469782f20a32318c0190081160e215841b0a3d117600f803e88b3160c01f44379c4600ea190c395071e0f62001c0031a6e2e141908315063a0be4684432188b238845c28bbd003e00fc3188d1d1a7a000c69b845d1c4208bc3368cd509ce19a42488d09086e0c8222cc6311a3a2e1400c8d09002e321422c832186420bea318cd3d000634dc22e8e21170a1a5c3188ddc8d2f0d4c5de45d38872174a318cb85002e00646428df11a110cb6225832d05f5174e17a82f308d30f7c1b38415868e0eae30f863085ef11dc22681611c35072e23483aa8007335469e8b85177a065c0018cef05ee35b42c281cb194204c45f3869706a634740198dba85ef000c6778303170a007c710857b007e00ec17b8d1d170a34bc1888e2486072e1400b8c850573059422681e983f20432001cb85000600640f3cd0905fa34ba001cb851a7a007c7108e330af6300c0f380031a39079e17b8302839711a4326404783d238c2001ccd51a7a2c847108197170a007c719857d0af615fc2e98db90b0a000c02a8007000a011c0e58e291ada12fc3488e271941072e6de81c903960a4415f82b907ea156c34c869f0b7617542cf818b03ce034c0848207082a075a6dcc3271b7138ce5c2803f007602dc6978be706220bf468e83191a1136e65c28cd5003e388469e83531c6634745f38db9016e00cc01d8ca10af611a46b6864c9c670d4c68e80311b7138c622181089c5f07641154e2d862a126a715c331093538a61948d2e9c4f00cc6dc4e259c462f9a710cb851c4232140a68cd485ef2e1418a831905ed388e0598c4c9c432e147108ca102823352710c135170a33540ad8d37089a11dc70dc4990a06350a34bc69718990f4631b83d09c23115c08645ad855a353a014c0290326118c2d642f785ee3422701cdf90ab1380600d8e1b0211379e2318149023137962ea85e7042d375e13082ce9b9f0a346e1c4a502f10b4615582d080b3100c315865480af05dc21a400380b2000c02b45a58a4e21922c5c5a50b151a5e01386969a9b0abc16a4c5d9b36376a27ac471088e13d424c469781a20162349c2ad05a51a460c981188d1f31640a18c628d1707146a6468387f2036a0d9c2b1036519f614582308ce72f340688bf08ce300a40c98463023119a621c84908ccf366c6eb46659b3a14ca32ecc67027e3172010c0211bcd00060a080008cb705146f2465181ca3802327c01f1c2119360118e028b0300b42c0432f805a0cba325c0ef1b85045e1f68dce81ab032406a410981de042206bc0c901ad034e06480d281e303c408b430585b60c1208cc0f1023118b632e862c8c77197432d46218cba18ea30bc65d0c4117de32e86168b2b19742ca45698bee15a22b9c5f70ae517c632885f08ae319442b8460f8ca2183a30fc67d0c3d185633e86148b6f19f42db46138d16) (ReplayFast.packedGroup 6 0xd1c1e6837a8b9b0a9452883e91a110d6602881a30b9a0d623f7c2ad1b1d0c0e43f88590fde038c1818d5f1a7d369e2b285529abf15947384d3f90b221fc3f780e30606159427087e91a0a136c69f8551089e33e625c842b15b3011416b4303936e2b4425889b707ea0aa41818cf915b20a0c13c8437150214a42ad86990b7639940c48a0d03860ab46a7895499f3091467c4ad995b233e621b8a8095b30fd4154852900f237d2181c3f5055229441288303150214a403c81cf1be90c0e1558a51136e1384167825f0606255408588378386369a414c529039e37e42ad4817868e0cdc56c47ef9abe215c429880309620fa440180c90552342440b82ad059e08cc67c81c30fde097c13288371052192c14981cf0d321a842fa85db1cf305ec0f54cf999f233826d8c221005e36c2684c1b91a11357e40182a90aca1fa442a8d05102e36640b981b900a2357a73bc527071539d62a2843b0ab539ce0408de58abe354c06b485990fe069c42c8ae310ae26dc15480c90ac615443f482d705aa283411981fd055605cc5288a81052614a403c81cf1bc9216606480e31006216415485630aa21fa416b82d5102e07f41558173105220dc149864b039e37e22e5c5cb034539c625585529cdf0a4c0e78237020207ac734818c9c9b114c0864d798bd2175a2e5c59f0b9523b61a383c9080123ae0e18101030a0a0c0f648a989c204d40e1848d049e393243fc8eb11b222544768293117635e4036887f04ca39b447788a9086e0b5c4658565077a09146544e6d8ac60b5a43fc89511da0a4c45d88eb11b221fc4778e6b8ac6399e2a88e4183fa0b5a43fc87f112a23b414988bb11d6236403684e1038639041de849b1ccd39062b2855103fa1a4c72048a983720b3c15688a89c8323bc4548e6d10fe126c24684db1a7523b647588e71c821a6473588ed11b215942c288cb054614a416a82ad11521564736c4cf11d139ae72086551cc30f741f38400879f07bc2ec85e10bda18841e7837a8c970f9c3254e41912a23ac46c861b1c8215942b188ed11de0f742588e609ccf12346604e6582e606e40c44e418aa214442ed88eb11b20b5c11981fd117607bc0e78e409cbb35446cc4e598a2e390e1488e5891d7225472180b11cba23b447583db1af2092c28b88e71cca399a72cce590bf60b0c13f827d031207bc734c5dd0b7939662dd85db1cb1399e1ed8291053a0f9c1618cf10c01399614888e907ca0cdc20086550bb6186c0f98181068d398e141817b03d939861a3833711d1397e19b83469cbb2254474836111ce23bc72dc1c51c9f12c472a4e438fb2039c4768e4f0fb2095444a82911cb6158472188ee9cb715442a98e5b03fa32c272dc44f0a3e10ac1b084b89cb3062414181ee9caf113c0214e55853a1304729c3f119c1393e15b87d901ce23b444a81c51c9d39461fb83b89c9f0d846ec468d8af21a32721c29d1c85393624d8caa9c870b0c2fc8d511c85392e0938dfc9c9315c43244d4187da3502723c5271c8b0a742ad4e439b3223a26ebc2ab1bad39062c288ca9c7f33c434f4e3d8b460e2a71dc25f059d38e63298e379aa238d61f3864e9c670d9c293837b0d2a156a718c3ef1aa238b61548d409c5335446acc3f305523562713c477092d3896261855c9c470fd43274e2187e60a8429484c10ab61a6c34e85e90aee085c06883589beb085c6fa855a9c330cdc1a04e01891a151a6f8cd9509d536ee1f780811b5f14ac6be4da5822608522a1c5290ab610ec2a14d7b827632326a0c5270ab534f63b880e50f3134e613580c69a6f1a6c2ba85469a5f145c2a24d21822a085268ec1cf0a52045410a85e90d36193a0d3c361034d34461fb83af0825343619b83589a13130c6704d05898613045034cf989822152678c63b080133be0288ad899c336942ae4cd58b3a0d62650c3f91ae52ede29681cf176d321615a8dfe989b189c1aa4be787e20cdc5c24bdd899e15722c6c58d06a92ef64b284cf12452e162ae862706b1069e2b281a68b1b189c2af41a786ba16345de87e9034d2c862a2843b8aea1a6a17ec6170d3d069e2a885530a36147428884ab09720bec21184a3094214d424b8b8507ee104c1d781a715062b4c56d8adf16420a8c294833707be0fc4591855f07b21a641b2862a834f0bf454a8aeb15f221a429482e9048a341467081a704ca259217ec43b17ba2a3450c88630a52133c1228d3919e2099417e4bdd866e2f7221dca27153621b42678529048a34e4678826508752f761ef82e90682187431b8d7b06ed2e161858bdd05462e145698adb15c22b7c5908529066e0fc41ef83670abe2c8c316c62d0d3d2e165c28aeb15f214a41748d10970b2e1457f8af314560ba429484cf1a192e162968301170a33e450c82e9144d2f765418a9513ea2a7c2938b84977b1594002c5510aa6113c00284b8976f37e42af4b85899e0c046904b2195b6133c50747e9855a0b52348c3f1060214b41b383868cb714b42ad464f8546192e294855a8c5317740f745d384d60b5a2e6c5cd0c51168e322869e8b1b15942c2c2ab05a915fe5db8c3b01a22f72221c33d07b110ee56f848f12d510de1558259059d0e6e038852104550ca608e81a88607097c24d42fd95a6123c4af42f7889a04320f3c0511245069e2478ada833b00c4186403b85560984169401f803e))) (q (ReplayFast.packedGroup 6 0x5249ac1ff08ad22a61ee8e5e896f12dc25a843490ff146c28e843490af0f9c71a8dc50805028e15983fb01460372429c4250832147a40bc1e31be612dc2aa408f8566023c06c479787f6024406d46a587f6024406e464b8566027c06c459787ae0f541d3427b81aa06362cb8402830f063413d8186808713e4021430381ca1a920d1c11d035905fe43f879701c205fc40181a30c960c0c42a885306c2396c6ec479790fe068c0bf864b06060d8443f81a302fe268c6ec8935154d1db608e82748c97038c072884486072aac070885682ff068c43f83031a7a05fc072864b136e0a6c0368a5104961444148879715a2115c0348add002a0f7c3b68955038225442ed85fb05851db6064829b04960a440908a81039e07bc2ef85db0c3e17ec40b82c302fa0fd4414464b82fe03940d889b715c6071456884b100da294456e8623849639620f8c291036e188a0d8c5510a0215520bfcaa3134622a455583e90eda34f406481b1095601b42aa8069147e144400a82a902fe115c0f88a6b0c9617844a88121127d192e1ee8cf083e3073c3258da103e1115e22b811082ff03fc0bf8101105224fc0908a6a91530a4c0368a3e83632aac1ee8aa5066e0d1c30d86551abd0486131812102cd06b60d88289035919ce0da862382e606222e1c3ef1c590c0e18181a30ce601b43b8876d00d22a9c551801507be268c51f829306c22ab455284b1066e0d1c31185c31cca27dc454893f023e34ba4d9c11d0459254e6d18372929f0f7c1a34795849608fc51847938a22390a388ce1f035519ce43f83f50536253c4d986730a4e10ea339c67310fe0324181829b07ea253c4d985170f26156c34c86a10bb61e543888713136a01a400a879b812a031a3cac94f051e092c30182c3038a06dc73188290bea073452583610f3a1e6c5418a0f00d2025c72580148f2719cc43f83030536253c147824b00da14a43c9879514fe2b5c56782c3036e07045058953023a34be0b3816d089a0442567c5f91aa23664525c36115c11e567048a7906c229ec72d8a828f27265470489b48ce726cc43f829b07ea253c1d7843b0a42149c2948a7f136a21fc1d7824b00da0c0c3c9879500d2030c11680150242042c4a981010ce62e7221dc55b087628324d9c36115be2b3c4d98e5b15a9253e0368361129e37e2506c24b1a5d26be2938d7c860701b4181494d8d36156a181c1a3060621fa314c52706ce0cdc1ef862d0ab50c0e1b08a0d0c5212ac14d8d450aa61554034840f0a2236144a7894d06060cf44dc879b1b4606dc0e080150a3e283c4ab844908ae047c0b5494f930a294c2588a4a929b08cc14782c30bf217ec6a885db03de073c4a689b91b3226c24a6c951129a12c4541826312ad253653c8263129918a650682331bf20a3c4a7830313722b6c56981c1066e2b7c4ab851707be098c1a38a830c3a073c31443038466071418189b1135e098c19b8995039e38824a7c28f053608cc1fa82c30bf217ec2ff8d510b7619ec2ae855b0a52253c54189b904c634ec4ab494f898213cc53d848d04c6253a6fcc98514a629340e28e54941b2a9c1b08aad134624d65518aa509620cdc1ef83471c521862181c1c5038e24420d1c87f0606068c49a8a0d00da37e4119826106c203244dc895715be294c54182a907ea0a4c28b89510a52073c2ec85dd0bae35442f2817102e6157c10a8a0f0976044c15681aa9bf3159416b4df588fe04ba49acdd71bea283449a8ae312ae2a0c15082430a52192c34d8adf0aea01b42a2851714a524d62b182d704ce1fa46eb85510aa6031425b851f0a1237e44f48935036a33226fcc5291a6937d650689b9122226dc6eb89950552090c32585290d3615d42a285110ac61542506c26b141a39b44dc4d8f9c7e193a506c26b141a39b40368a52941b28342b285d2941b0aa45068d0507d20a4c0648d5b141e05cc6eb88291505356e1358e6c941b032415483f5052634146eb8a0d150205cc4144d3f8a2e254269dc101031934161568d90949f159401d491b820207aa0f6c3f5055214b473941a3860621fc0f681a309c215943f485d309b6126c4888d051235068e69f803b0fd2174c52781a305420a944f44a4f8b921a74527491b891a34ea0d1c7e91a0a1fa427084db09c2126c69d848d1236253c0dc817300a2068a69fc56503d933be24681c309e5293e68289db8552356a0f6c1ed136e26cc4d783df1abe194c32b8d510aea276c6f78977054a375c325899493b708cc133826b130a2444475c5170b9b12342a441ed8b9a12c40f68def11d6283415281b902e60fd4261855d0d3a172467781a291d737bc2e684b1095603241f48a05054a05cc6a2817900da130c525855d052620a434c85d514f20734155828c8b9b17344758ad107d237bc50282a5037205cc261855d0d3a172433d81a109da044c241848d02da2532475c5cd03db0984135826704662b3c525894d14f2145c149848d0202073c0f6868d0a911736475806d149e29441ef8d5f0ca635442e682a90c96276c51882611bdd23ae14988eb1a7e39942dc8d511abb0a946ae49518526040412781f291d707942708def1bae08cc135849b021620dc4aa895107ba145c6c788eb0ca9363e4aa8d5f87d21002475c2930b76176c0f788eb039e24d269fca0d14120fa41ee85170802195430d863510b3) (q (ReplayFast.packedGroup 6 0x73c7a240938126049c116421d851a08740d4450f8a1e3bec74e4f299e523d045234f4f8b76060a74ac11504863a546904f4d9ad2196a5dbc173176d34760408f16846f08dc1538d1c9d430fec750409f8546027a7a5c2b11e253d264b8810113a9153e7088e4d0a9d3d1e0cf8c909e830adc7a04f31851e07ba141cd511d6e0a0a327cd511e620f2c3274f439d7a166c2f48f429e8b05cc14985d49e8714a47554ebf8ba228ea755c1cf04723afa1cbc425072d398e1498da49bfb0aa47318d4084530ac408e82a907ea37f475582289e833ca412a88309e7f0fc447f4f3d858a388e6a48e229e433cf47908a469e7b092c11d8a749dfb0aa477e4d89853a36226fbc2a3013e14b403f8df69ac735446b14afb87da0fc457d4f3b851e3cba71dc2ab1c75027e1f6809e9e63073c7984f3981ee03e40b44f378982287a79ac2af1b213cce03f8f168457077c1154f318a520a0a78acf150bf13cbe14e8f189e5b17e4795cd511a8136962948da49e53092c128884e9e4f01c429084bb03653696151823b039e03241fa8e8310521a6c0b885e91b4a06a2792c51703dd3c8e1b383789e4308fc51d45098a12214c29a4f1f855e38b22ebc5dd0bad3c7608e81b28e230ac408e825f1e3a167c34f8e8313b6148425d87109e3b097c15483f501a601c478dc21b051637f278cc24b05892ede14f84c307da2eda78bc2a30a5a37dc32d4f159aaa37e2789cd5107360a2c6b14f11852e0b12787cd510a423912169ceef05a53c3615a82ce953b14a454e4e719ce217e2785c2ad1c593c2614e8d989e0f14a45904f05852206226b5c2970a520fc46b54f03821e1552142c2851d793c061fa82a901a537e61548df89dff1f2c26087b49d873bfc7538ec29dff3a9c53a4efd858a355c75e4efb80fe01e44834ef9897606b277bc02f03593bd609381ac9de719ec2764ef18ba2267a04fc52d0abd026604f809900293bbe0fe8550830b06147744eed8b460e1a775c37107b13ba614882c68f57166c2c980ba8f4f1e9c3d580149dcf0fb4772c52d168f196c1b3807f1c790e6e1fa82a91aaa35441cd445382e62d1a142c59f0509043e1008453021d3b8e34f855e9cc71a7c2cf8e629ce3354474145c5854e17147384edd854e3b72141c29f1aa2179414185ec9dc3157c26789c89dbf0f341c54edd97ba27225a3c4c50b9511fe23f85348adf15bc020415396aa2d1c0a98b589db7095435e4ed18ace154a6bdc1fd0aa9319e7688c671af62d92768ced10292055462b4b8587e22e1276cc0931c953a8e751894904ae213a76bcc1307a6304276acd511acb0a7c6b24ed396ce324409d8c6e9da32d2409e8b529d9f109c21684d49d9b090c12b88409d5714840388eaa841711cc105853482af055c0ad814119253a4e15483f51d26276a54ec527153939761518e5c844f07641134ecb8ba229d2102cbff1726067c6084199840a0662764c4cf189d3b1e1db8d349d8b0fbc154865b01023a4a701c2a71a81082e20e849883330a7c10581991c053b0e122884e9987331466084e319853b061f68e249d7f01e410b4ebd87ea374a6facdf50c4a04b401783a89d7701fc75cc52d0431028605080da9d6f0f2c2ad4eb589b630422acc4c309b63142141c2830ab13ace1f8855a83e312ac0c441859abe07c207fc4ab0a96061407f82009d6312346064bdd87e22f72757cdab07513ab604a830707513aae7418e939aa6034a1cdce830736034a6b1cd6313b539c673881a09d033a047494089811a0222141c28303360852754c06b00293a9e12a823f10813a9614d82551bb2398a751c25304aa1fda750c09b01b93a7e14580569d3b21bc04087e28a1f210454e807b11a907760ee850e821f043c10044358e3a1c8421a4e9b8b2a18020edc1db0029172e20482a50b953a6608f81ac80af363402b828c9d2f0a6c14b88d49d2b0a0c0d04e938c060b12748c25505893a3e30b85c09d1b134426984349a130a9c68445438546150a1d1c141074503c601180f09d170f6c1bd4029828600a2712c2a71c493a261f18d7c8be30b7c2f845ef85be17ba2f9c2df0be50db616f836c8ad303d42b441d781ea075a741c3f51d05196e151865a821300b40844db1818236c2338c1430ce13a1e1578dfe8a1b114c08841f783ee14321d3c2a91aaa35441d346a5855e1a921d3c3f51d06034c2908071074d3a161ee84049d070aa42ad4dfd823a37f232dc3ed0cb53a061fa8d551aa2034c106855a9cff0f9c2014e7d823e059a73dc653080539ce12a82c89ce335442ae85590796083c2f64e6387de01ec0694e59837e1a22716c56305a90ca62018dc50ab5086e15883288433086c13e82188a1b01842864de78046379a714c01b088a0bd2710c01b088a041a193c475088e13fc19384969bc710e4179464d88de193269dc4471a7511b607180e10efd0086236802081e305040c980b70412007c6f180f08b53111400d85a9020d38261d983af061537e61fa80d49bb3355c1624da18bf60b026afc5bf0bfd17461fa8e231aa6374a0e4c5d1039134f6216841f06be12e269dc4fd0931136625084d895bb11dc24c43a380460e8c0e54ad19a8e38a43294acf88f636d2528c0250609292e17082e3066528c622384ff0662125a303c607007d17466de85d094170fa413d49b585360b1204dc09b0142) (ReplayFast.packedGroup 6 0x384c6be479998b2318c0a08b4a8f273b3c27c877f89f6154a3b2c2a31b8d1d4614d8f6a8da70aa46e343038da60c0c35846d381ce1b4a3a0c30106a91c861db8c428dfb0c5466e46e186960b1235ec653077d068e2b18551083e10c456c401383461dfc009846d80da3d4c2a885550ac63e52009c46d03461dfc2b187cb0026003c7ca87a70e42155425889350d7a068c3bf82ab0f96109c20f84370ea20b3c12f86fd093220da35ec42708621d9429a8529000111b635e81a30efe109c009800f0862353416a86e1055614d43b280a70a5201e45f541a38e821d4415b81a30f261b84236806d0d791e4e009800f0f4e0a743c98d8507f61ef43e283df19151e4e288842d083e15442aa850109711d06125842d083e004c00787210f4e1d043e584b9038a12c43c985548e83079420f81111b0a1d041af879916c21ed40628f5302de154427e85548f6b1e645b081a30d7a0eec07083fb0dc11d060f2841f02221c8412582b70dfa07040808eff03ca1d0413a8c628e83079406287bd1ea6145c63b44358a2e35fa0d1c1a3183e004c037439b8202070463141a3834615441cd8e410efd0e6e60f8edb07361c841488f8e8737312c009800f0f4e068c3de83df0aa214442fd863506fe0ba466d41a39b0a0f8460f86bd1896158c3bf8edb034610d42fc85fd1aa20e6c2c98e450a521d9412d86fd017e00e466d44359896158c3bf829d183e3b6c2168427083e10c421a82c487370a741f08d511c8a350429487c50eca0fec0ec87b50dc20e6c7c882b10e81068e62585630efe0a741f08c1f0d7a1d441478f2d1e5e1f143da85f907f63e446aa8d510dc21d042ae80d300f212ec3b281a3056209d47894c1f98963bfc0368751018a1ef47a985170aa2307c2b1824b0efd3bfe5b08cda99bb0ef45b04cbd997a33745b745cb82e601442e54c4b8f96004c0078ecf1dfe3e543d38c4b09621c8221ac29108693e56216841f09713e4e13282d69e5b0a7479642d184b20b4266dc35f0f3132f665e831b063a336a7c0c319167d3cb61478f2d1e5d3d7e2948243022a325267ec65508010b9e2938d371a810b9617282e719f93d0e1ae84969c433544784478f86c20d745b0842d084e0b94173879d0f1e13542608e2119fa05fa710cf9318a134760e78d1c9c2b0a847a1443f887e3e026f5c1811c4133f61fc83d896f738541bc4b6185c20b8c5b08cfd062a109c20f849705c20b8c5b08cfd0a0637aa5b0cb7b1f2a140c17182e116c12dee17082e3062a109c20f8f5f092e2dea7cac2e305c237aa06fc2b501bd3e4e17282e7081e0f6207ac0f301ea17527c8cd5117b910362068d849f1f0a741624e178816361210fc21f1c2d326e25084a5035d2d7e20c842309712b8e5fa8c0b029a2cf24aacc9b16bd041e21f81068297052c4b8848b12a9052e246848f15c5041e0c0814b020d3e361a6862e8c870cdc1ef86428197032c06680089f170e041db4f89899e130c56d4f8788720c747034f85856e09ba3cac79514d608ec51f4f838982283a318c31d0c611a0629389f08b631a042d84f818302041a23ec47108fa05aa771c3f5054e1024267859f1dc53dfe1ed8e7e9efb130c6e3445380a2114a7bdc23f1e213de61fc82af01b9384600c843d05e907ee0fd8e109bd734645c083191a0511be2378dea9e933d245344f7787d210146e28e829eeb0ba44aa4ea1855e3a827b9c0791ee30a840c64f6f8aca15427b6c1cf1e653c5678a82c89ed707147744f698cf619627b3c1c505853d96162834b077d3d761ff85669e3311d41854e33877e0d2c7974ce79b8a0efa662c24b1ad132de1478f1881af0aa406b438d8a4e0e32659c2a702b1326e65b831d063632ca57dc3e715f52f761538bdc99170fb47194829854620a221dc29d08752eae15189e6969b2d340ab46d381c61b4a5d1cc8b17462ee40ca8baa9917326c6628c8a815300bc05441ff83fe155265ecb69062e2daa65bccb7063232f266eccdd0632339a5b2ccfd16c32dcc7ae8b7a96bf2d945af831716c13d8e1f38e449ec30f9c7abc29d0785344e1df834b0591323614e8dc6827f04fc6464cfd9eae33f418c8d129ebf3d5c5b98f5d862e2dda7abc31b063a33da649c3dd07b62ac2509c3dd07b6284a226c07107510806224844d0401316e2958be08c430ddc300c6210c011e8e1ee83db0f450ca643f855482b30f9c194415798ca322c09d8b62827f055c09f814302b22d5209fc15716b204fc5b74b4d98b62d5c09b8b4c98b705340a08c5a90fb0a940c6468f81ee03e40b3445188a2078a32ecf5710f906361f4818d01a5054e1f18402828f19740a3868f027a05540a941478cba05740a381528cbb1974649813902a2054a649cc9302762dba32ec65d18e932367ae8c89191a05745a94f5d9eba2d940a38b5c9ebb05240a28caa9eb710941b941db9b1a076c1464c05832e064c6024c9b832e064c64d4cc5833e331243ec87d114e06d44494f59854a282a690c29f1a413d5e7ab8877036e21d27abc1bb0382223213dc3e9053609ea7aac3e3070d35a614e8d691a813d4e218841f0a3d3bf60708efc98332fc417b8c189ea306d47a84ef39de61a7272bc5511cae154a7a8c17303413d060de81c313013bee490893b0b8f130c1fa80c9039e0a8c0dc8f4502e61a642cc85c70abe034c10881a09d3b)))) (q (q (ReplayFast.packedGroup 6 0x3241fa81731051306e1328f38980b10a4210849917d709943474bd781ee03e40a38135175f10a4210849896a32d440a08c6096c302e40598bd6969706dc5ee8d490d112cd60388f16963b322409d8b5c8fd70fbc03d87ea953717546d049a1832a157a49ec11d1b81235e040823b0a560a846bb476b9bb2034a3b4c1d91c9510561a183cd06f10f0e1f28400825704ac0d6405d80f60632007c05d11ae003c53b841515420f0c07388430ed202242b789f5151a0f7420a8aa107ce2a543b3ce3f17b915be15a80d887871054550800f14ee2a541f283c313420a4454683dd1ead0f0e02e88d7078627d415a84151542003c53b876913422a3406c81c107ba24f464684bb1d32017c00a43c3801e29dc1e181b713410f0e20a8aa1151a0f740078a770532268414883e707850176546800f14ee2684148841515420fa4072829b01921dac3b38a9b0ca6195432f8d550c36180c06a80d31dd226d401381c1152a2d2c0258dd5115215540c0817d126a17541b1825500ba2cd418a80190add2a6e20a8aa107ba0fa40078a7701ca101251ec2e907be0dfa4a7cd5708111e2e1478cc4894306dc344445187be0ba41a4441589420d74208840b152a2a0c546833707e2154c255845109462a6c1ec83df05d20d9458e84148943003c53b84a1053a2a5442189a105221da412a8a8d066e1e2c54f8a3d11ae038460b82c51f0a35ec2fd84ab0c36253c54d4a3d81361a0a3c5c25505221e2c6b488d7036e32144fa44a195361da40348a8d03c600540f488d709422a7c1d7809506ba2a0c1748c2717b603445d844a1951a0f7c0078a77053a01b451e842d8a2e322a0f4c3f90112036a007cb61001e235c15481e915362a341ef84a10ed201b40348a3d1342005428b8c8b153e02546e686550bb618d44a8837f127a0ba469c83b1150507a6421800f11ae07a455080e3151a0f7421689f5054a282c0288a94885b37bc11983dd01c60fa43b587670806194c32a86571aaa354430d8593017602fc03b80731bf23a0c4ed85230a4a2a540258dd51152131c00c843d1c9107a62b2800f11ae10b40f4884301c62d860d38aa083d30b5c0f480c5170107a616b8a9b04ce28f428b826b127a0314699855310a6113c0f48499190205540a68cd0885b003c46b87e9152a1adc4fa400f8ed23a1c5508a951536003c2168a9e96b30f8c3e2437b8a2e0dea5a5c4ab15420f7454a83e5080a195430d88a894973c3c2fc4927817e3a6c162487f899e2f9a3f5c0e105361eae3d580d28f1701ec06780b1070202ac1c085370a4e2f82250c3f3152911e66aa8408841b0a740ac4209841a0824647420788f2154c250878a83af017410381d70b1e02123e2c3db08051ef61b383e30711078e22881e308aa1552251c4a30679003e0078ea08653003c19441db801e076a3d1c00f1d51026600780988113003c0444057801e015a3cec00f1d3d1e4e0078e8c8137003c04d44b7801e12da3c7c00f10fd020e00780828f17003c6e54787861e108c19e477981c23b123b8c23d1df91c4e36286cd036a1b2237ecf891f06281a0c3c101030d005600780148d871b0c3f6824b0fd51b0e1288255124d1ade5ee8d5308111ace1478e328d6303bc222801b1c91003e007806d0f8a3d4c2a885550a022d62337c527087516a66128c2906362ce2218c6370c3910b6293842787da0d9c1ed84010ca6354431f855b0aae0e1c1408f8c883f0a3c12482c4881b133c6e343038c060ac44da82331e250b8e13d8651032e371a170ce3f1c49004e1fd80de801f003c009878f05c21ef2007c3ff0dfa003c17182e10ee21acc0738255085a107c218879d0972306c172c0450aa90b8e170800f06c2004c17187710d66039c12a829d0f160f7473f865f0c060b14148871285c70d8437e42e18f260b941ae801305c20c0c1af82e319e6103407386c309821ada206c00f0f0e13043bc42e387ce003c3c987a30802194c6a882e301ce02e43c3877909822e22171c00f0d621b0c78486b685c30c0c17182e1084e103419944278662310a181c35d001e0c0a206c00f06ba0b9418a879305c60b841af83310ace31246288c2f18722d14611815d003216a2181c35f0acd0b961af800f05ca09cc213841f05c60b8424c833306ba0c0c05183b686070b9417182e1084e107c24c833306ba2d640078013060619bc5a28c4902b63052172c35f081a292c1728b58949734f42a945a9804a119c01f857b18063e2c182440d8b5204d4206866f06ba004a337c315001e1e4c17182e1060631446178c39168a0064012803f045e19b41988c490cde3052206c5a9149610340094a4b86be003c7ae45a986be04d418a8a4b02c605943c780130f260b8c1708b5916962d8407386c30d6e13046528b89190e348c6878cd9005a07142d44b61801e1e4c3c38779098234c25acc00f0acd2d2e007878f0ace310a09fc2ab027d1c0612c8dc08dd30f9c71246c7854e3df2354cbaf1e8e3362236cbad191e067c66b4205980a08120d1c35f077904fe12c8e2e801f11b43e28013085a109c20f800f03461e8c25c85551ea624d40fe8def086e0b3c0998295055e059c24c813f0d8e1c0435486e901c63df256ccdc51b991f2e0e18c668f3b1c4c3c584b10f391f1670b878e8f7b39446c247b58a4e0fb421d414f829a04dc0a78b588f4f) (q (ReplayFast.packedGroup 6 0x8e23080250cd619b4601822f14a218c41c080b10771007e21584b8802f2d0c00f8c07002e008c15c8c208047007c6038023039230b400c8b15028a011c5fd80f1020e16bc2d98dad045e183c0208c41016202dc5e3805f062236cc61b8c5308de374422083eb05e6381c19b83df06ea1e9a078c1c9185a006400f8c07063230dc620831101e22f1a083c01f180e051401181c9185a00643038107186e04645e383111881046600f8c07039230b400c80f1982603c45cc4107803e301c0a28023039230b400c860d003e301c0a28109031e0cbc2378dd1020e000426c8ec8820f0fac0e48c2d00322c5421e8e1105e60d9c32140478232007e0e48c2d08ee0c9c09a816102c62d0c5fd8c210032041c18a8319186e31041888bc7173202dc00f857d1b7a011c1968d7118a5072e00c8714820f07246168327168600640b18c21182605845fd8135087e15f46de8107008e00040e58c52887f072461683271686006409a8714865b072461684ff182600040a68dea864f0c9c2818c54864f38ac62041cb8a9631520e4c1c905f1005e00b8bfa83930cac6204119802e301a01fcdab180d00b621f81810391005e6098b43002e00b46168119173100b60118137005a311c01f8671173100fe00b85af1ada36f401f843f062a3874000402d988200b461b844b1a8504660c9802d186e04dc08c843f00020c9c0e58c46864f008c09b831d1bce35b401f41cb805a0c9c61b41198326008c2d385ab1ada08bc0e5811908ba313c22d831518823724190830a805b19340168b4306320cb4616471588ba2e62326c02d188e0c6c5a1402d805a04dc5a1803f1ada19345cc403f802e15ec01f470d88220cc41dd470b849611e21c6c3ed071906160db81848e0f0f9c72344538372114a382c2391ed91c06155870081af0fd406b428985121e72370c23b164106660cf8198843b0ac410e46cd853e3a52141c29f05051b261498bb6830b0a640c2427b81ca09ea357c23f1ad51aae1508eaa8d1f0aac71645f59e9617e226bce310ca511e63708402885f11e4329419197522f040c98ca48187029c38680c30dca071c0dd87250e0a029c38686e50a7e064413386c901f2094c15e80e506c21c7215ec73f1369099e0368266857703e407d81a88323029c38686c901f203ec35580e10d9a0ac40d440c3814e1c3426b871b0186064435580e706c21aba0c8c0a70e1a135c15d82bd0e361c14347826304d21c1c07c870b039e10bc21484330e2a14d426f852917ba133c5918ca30d4206442fa471b89ae029c38680f901ee14fc36480e50e3a05ac214842106c23d0a26bc68f01f6135c385821b09ae1c2c12d8707014e1c341338c050e0a0a6416285f91aaa3544796871b01461b2437fcdf9032e276a26bc4d7014e080c13786ff0e0a080c217842901f210cc29a8529180e065426f8c4e8dff080c07d800d0d9a0ad40ed44d7814e1c3413182690e16099c38380a70e1a3dec2fc8d51039e0a5c60284d70e0a1bbe294828289af03e429f8bd685cb186c72f42cb814e0b9416587450dd90b2e172842f08420b2c5f584b90ddd0b2e39c82e509ae14fc21784210972155416586ef8dde1a3a165c6c501c20b2c35346ef8aaa108439a44d7885e10a426b82e50e5210843a286ff09861b9425c86ef0962334a3a2c68f085e108425c8555084210bc25c873588662e5a394c42f08421d14373868f0e0a12e439a82330aaa35ec25885111c861ca239cc42f085203e426a81ad085e10a426a80f90e7208161028b908e7310bc21484d5014e1ce40618c10980b08cc3474beb8dfe07143724bd78e261b2239cc74509821ce2172c42f084210cc5eb84b905c92e5e6bd851e96ab03e407b8799026e05345aa44dd837e13746ae4b93846a073c7984b9197222e5c0ca8b9283fb07f413742cb884210cc1654bd1847e1baa27cc4f9035911b6294846c96bb12342764b539de6276a5a4ce370bf124f612d893c93430fe406e478381c23a9239fc5f91aa21c4a395c1c11ad10b060db82c08e273be44ed46cd8d561c2c2e886c88d5f1c740db873e8a7f03e407d82b50351099e14782910e0d08261f3855c82a305cc26185c48273095465440c381861c1439781c50e89030e061870d037e1c92061c1b703721e0a053c4331b1a0aac21485350272316415682af052a03e400680110186099413380a702a21c4c1fa82090dce1a9c294807917a6064c0ca8de4841303e407b852904121abc03c8bd1026e2f4a104c0f9036a0454355807917a505460a8852901f2323c5ea81150d9a01e435741518d8a1a9c294807917a9030e2198d8d055610a429a813902a21cac3478429084203e42948caf041209145ea86a7018614fc16b856309311cae2948243195d05466c68433055610a429a8139055a03e40a889a10e563d7c37249a181f203dc37385290486325409b8c788e5706e40da8e6d0dfd054662c8c1b1cda301209ccc591b1a0aac385813917d61baa09cc2ab055a1cac0da813901f203dc62b8c6f059a318c0a28b4882730aac156872b036a03e407b8151027604e476982cd16b9054607c8c91059a32240a88b52879735442f285ed042a0f2c4d041ed899e01440f64c59884210cc28f8c590aa92ea625d86a9032e06545d44c59885e10842a885630971312e14988289893038c2e84c1f8526) (ReplayFast.packedGroup 6 0x69c16a829508661874309835702fe0d3a219c2d905ba0d0c1a283df09621c6218fc42906ba0b6416d84330c7218543c4831f0916069a219c7a1065210a617d877705f610a436880a30eaa0fc417d8dff05b60b7414a82b50e6214a4267858c88530bec1ae876f08520d843c2442987e60b6c16e83570c22178c260835488430dd41fb835086eb0bec1ae82d90ede1dcc1b0870f0f0a1ddc258848b09820d1421984ea86a3159420942fb85f60d441ba43b98c020c421c7c51706210dd617d835d05b20b6c3d6829d075615842a987a5094638741fb83d919f60e3c1ba435785b20b6c21e43518f3e0fc416d82dd06a10d3e1ab86d485f70bec1a7842885f711541a783b905f6158421087970f910bee17d835d05b20be468143b985f60d7416c82f90772309a22ac34f06c21f0437183f505b20f7c16f82dd01920f42225c63306f10dd62b0841285730ae470d42fb869e0bec1ba83af077210a61b087c087730d3c1ef829d05b20b7c1b086c10e4e038412a82910dc632141bc87470c7a06dc6b34375869e10843e4856106ba0ee416c806d102e1d34062824b19c50bee1ba842905f50576101815c88530ebc21483f91ae614dc00b84210a521d7a17dc375053a0d3c16c82df05f61b8c35186db0ac209541ef86cb0522154416285110c410bee1ae83b9069e0b6416d80a305f630bc61285610732041c00742fb869e0d7417d8e1d083a106422a85350a9a005c2b084398a52003a1e8c3d106f10dd61fa80c9069e0b6416f82dd06ea10e4317863306f2116c35c437587ea032414e834f05b20b7c16e8375087218bc2fc8633083e0de43a5443986ba0b641ef87c10ac2154c70e8c2e86eb0d741fa80c9069e0b6416f82dd06ea17e42fe8d550c5e15d475e83df0eb61f043c882550ac2154c2a88e1d0a22338c2a4825b091e1bca1bac29d06ea0f7c21c437587ea0a741ba843984aa0b14148871886eb0b7416f80c90c5e18cc16c8378869f10e414d834f06ea112a22dc3af08421ee2225c2d905ba0b7c21c83f501920cba220c4ab0a22155221fc34108620dda1abc73306ae1e3221ec48b063d10e621c8dff056a0acc14a834f0e761d6438b81bf02e6130c25882911cca17142dc434f85b60b741f8834f1b3110e636c835d0daa0b6416d848b1e120c7c2fb869e8867185c33f435780a20d5a214c6dd08430a741d5415d8a6e05721d5c2df05b6149c6a083ed1dd90cb6315832c86fb190431a837886af0b6c16e83f306ae03521bac3df0f5d0d46784834f89823132197c3ab06850cb634c8d4084cf18ac133432787de0b7c16d8527064e0e1a194c2d91ede144418843279b521a6c2e142678c82099a188c37d07820dfa179c5110a910b2e0e382c8858f0a740b98291153506ae158811d03560af4145823304510aee6aa8d510dfd0ae616e82df0c55099e2938386845f13c4108cd9513b5083e11f82450476209a103c069002907ee1fc809901b907a61488f6683b70a447b041418282053462f41cb993e08445f1415796be154a09bcf09098237c2006c00d03d103ee006820681f3003419440f7801a1e8a04cc00d013102260068088818700343c9409b801a026a053c00d096d011e006878e802b003400a401181c63dca006c00d01f6004409a8503175d003600880f7001a03e4633400d826e029c023800d018504de008813501f203dc0a38429084203ec2818498808f00440ab8253002204dc0234157814e01b43a48011026e093c02340c382ae030c397413780da04da0e4c2910579030e00881b5018504de00880a7026e055c06181b50e5e04d413682b11b1904de06281368333133c2e54157802207040614137802203e407b815681f7004407c80f71da6004407c80fb026e05345ad40fb802203e407b8b50801b004409a80fb001a09cc13a82b103b504661538d6080230b2c08c819901f2004407b806f02ce05ac6bd84fd1ddd066621080f9086603dc036851f0aaa154427e816a82bb14ac00b41198232029c0e4815d16161bb40cc853f0dce0a6437281731dd217e42f680f917fe10a42198d8d05661bac1078535002d07260e480a70dd90726362811901f206640e480c3036e1b9c15e82bb05622f420e4c6c503320a6c08c80f9058e17e46a887130dce1adc378419985221b9208cc11906c20b2a0aec6e50dda06dc29f86e682330574053811882bb057437682af1b19057637c842901f210cc073829d0d4e14fc133808f0f2e1b9437386eb0a761bd40db852d0cb62eb458b8c8f0d4206646b3414581c2374a08cc6ed0d8a039437c41078a52005a078c527002d011e07c80f70f322d5458e4041816e2cf2011cc9d0a96327a00bc017188e07246168023063a2d0a011cc1300822d0c0e48c2d020e005c6238c4100460c9461b8461008e07246168b430032010458a8b9908ba15f42bd8ddd1b5a300c1a8834f1f0e378c2348a50808f31040208017188e07246168023087213a42488461064a30da020c017188e304c0ad8b42807f36ac0b64023804630dc01f81c9185a005c623843900822d0c0238c5301e21244083c66d045e072a078c017188e04d40ae8155184207ec5fd4047802e311c2a08c411842315420880c5077900fe00b8c4708c600fa020c0411881008e6098017188e11840e48c2d1686056c62080230cd201062708db918a9))) (q (ReplayFast.packedGroup 6 0x12c435846c190922054423821307ba0a9c20646bb847e38d46a484a185221282109c21301ca039c1cc87d10fba0f940fb87de8c0f206c31d82b88427181c051821301c6237445388db0d730f9435ac3dd0ecd084e4238815109216bc3eb419b8336084a358c1b909dd181e35880e30c0e0e6446d460787ce110e1ee8e3f07ce110c30346b1908e20d41ee84f08d5314a441a46a79c6a1ffa351c4c3157d1a5e1ee86c68d031634099467185b2125a336c1910d51198e71a883a8c9b130440d43d387a6005a324c271059d191e42b89ec8c870c1c01a464190ee1b1c44546398af2197a217c42f1a8d18c614e847886930f9c1a445a98b5218c418b8f808c6330cc18e8b3a8c430a6c65b4615833e3002308c5830aa9083e30a820f0c2118561078612813b029404e80148c27095412588248c2320d41288a2e8c1f0a743298e810cbd18361de8c42883f0a7420f46078aba181c2678e3513cd110e1538baa86e30dc422146079c6a29ba045c095011518061ed83dd11e517de1d88eac8b9714a43664243848634822d9c3d31959022e045801487570eac71a45af854a014443f45ab87ce0b822cec3b10b39169e6eb88cc8b3b1e6c00a42b987ca37320fbcad917b9007e15c88a8800707dc0018555083a007a2c6c00b00dd15f671a883e8af7018434b445788ae14342aa45738a2e15222b8c4bb0a4215b609381b28ad70474118406580ca06a22a6c24906b50d2e1a58e7e8a830f6c1ee8aec8a7f040c08284548a7b12c41a3453b8a2e3a2a28fc3b7199112be24384af09e5140e2948a7289ff14a454f44f187ce363a26cc2e90685115622a8468896f14a44ce44918a521a02133c5291511032e13380ca88df099c358446b84ce15ca004c267001111a6133864888c7099c331441784ce105a22ec2670c8d116e133856a88ab099c2b8444b84ce15b2224c0710d05111e2458546887b104461344338996155c2358354886312ec3b24429886e215c54443d1876e302a1dcc81f0d6e21921dac52911a504b6096802f1c1d02a609f80a90e0107ee15981fa875714a437043a587e6131402884090b3a34321c4c3e7066e102402884cf19a90de614e81bf1a963892056c2551a25019603280ac86ef095423c4375853a0a445ee81b71a9502b601780ac86af133c646434f898232321a4c4050cbe180c79d422983b2096c11443418202057c29e8950864f0404191c10b17dd0c7e0b981011e9e1a6217dc36f03b90b7623982db89320b6622484470aa9099e133834907120c8c1a482db1c160b6416e86db07ce0e9216fcce71ab10b7670582d9063e0d5a16cc3e705b20b7c16e83750192038c35a83dd065d0b6e1918349064e0f9c17d82d905be0b6c16e834f07ba100432986550c5e186c1a084ab0aaa37cc58d8b19064a0ef21a7c6b501ce0e943d0432786921dcc193877a86470d2413382d905be0c8c3dc83db06f218e430f87b11baa1e92191c37707ce0b6416f82dd01920c8c1a787a10c5e18646ea87ae874b0b6416f83db16f61f121c4c7a5064e1ee21bbc79706eb1b6c19386d68693099c17d87c306ea0e2435d83770efa0bec16c82df05ba01b4103874f0f761c7c3d4831f06f218e431e861f0af20d2425585550a22115c5c989510ec6048437d437785f6099c3e1837505f60e2435d86a506ed0e2617d83890efa038436f839987f6026c06d438985f6382c1bb437d8d5617a4214437585f61f0c17d837506ef1b7c3dd82d905be0ddc18f837886ef0fd406482df05ba18cc18f862e86eb0bec051876305b60dd461882fb01461d8c1fd8529002e0e9406d437583c60b6416d8c250732041a1adc28f0a2e0ee4162435785be0b7406483e900b10c9e1ee82d905ba0d0c16c82df06ad0ae630d8cfc84cf099c193831f06b60ae416c82df05b60de431986390c7e187c7aa83750dae375436c437585b2023c29687571baa1d621adc2fb05b20b7c16d87bb0dbe0de404786330ec618fc1f6852d070d0c7e17d834f063e1eea15cc6db011e1d6c29682b8869f0f6c1ee87a086470b6416f82dd07b60f42133c26705f61aec1d583dd0d690ae61f182df05b63d5415c8da905022532133c32304ce1e841ee83aa8653144429384308647099c17d87ba84cf078c17d826706520d3c18f8322869f0b64582432985f6099c18f83ed07020c8c19482d905be0b6c059837d07110c8e16c82df0866112a133c38105b2099c191834f16090c8e133838105f60c8c1da8b09069f0d3c194432384ce0f6c1f682db06460d3c20182d905be2dea1a7c3db05b20b7c16d80b306fa1ef2191cb0706462c22133c3db04cd0ca617d82d905b62c445878b0d06460ed218fc3df0f510bee194831f06ea3dbc2888da709560fb417d82d905be0b6c16e83770c6618e431f84330c3e0e24064834100e23de436b4329863e0bec1ef83ed087a0dd416d82dd0f3e3a1c3f483290dae1cdc3198051099e178c1ad431f86ea0bec18f834f08aa0f7c3d24455863e0dd474386dd01920bec16c82df05ba0f4221ec56506e90eae1338281075510ce16f82dd07da18ba15cc2df05b60ae217dc31f0f720bec19386da85f73a1c17d877a886309442a244298d363a0a1a7c31f07da0fd474386dc84cf0b7c16d82dd07da099a18fc34f063d10861a1835788620de21a7c421082210a4743835d0fd2) (q (ReplayFast.packedGroup 6 0x2ec03b85750caa18d430d85db07020094178853b0dca0f3429e42f187ba038c1f484030cb219ec32a861b05e212c44548cef12c10bc61ee80e307d2100c32a85db12d61efc57c8951066e0caa012c0e307ba0fa420186570b2602ec03b85750caa18d430d86531aaa0a2c1ff86f50a2e14ec2a28549079a0da4290845f046206941b18347004a138c4e5872305e237e237ac9cf15a22712378c4b119dd1b4629884d48d03049c27d45c19e1600f21d4c1a3075113ee27d81ac8a2b2b444cc44c593222b444c4429f8b362262069c4b10c2e17047324087853e145201ec08701a6131401e881901c6382c455403d81a6382c01e4515822a3d4201ec0d30a2a13143ed80c9054e0f9c4028173007a218c26181b90c170464028885a807b20142b18e2d05ae154415582331dde144441c882b039e0a4c01e4515898a021c071851511f21ba434f863b07ce37344794515898a021c07180d30ac638b42a882d7112e0aac28882331dde233445e81cf052607bc36285d8898b034c70580d3010e182c26285150d021f443fd84b110360bf66ac82fd11511a0606980870c16131428a83e707ba038c44684b1003e22b228ac82301c6382c45a44c581a6382c28a4359837205cc1528337098a0d6228ac51507ba16aa28ac5150c161f942d788688a2b034c70585148c2f0f7431d861711d914561f383dd05c2021c071860b07ba1452336c2ab0de636dc037451587ce10043298d510a29182e04380d30c16158c2a985510956144434087fb05aa0b5c15582331dde204c4088293039e07bc2ef861f0cd91a062b185510a22154c2558e0b01c6223416a82d7055608cc77788a511460a4c0e781ef0bbe187c45488ac8cdb22a440d46479e0e38d2305c0d30ac638b416b82ab0aa6154477784b510a61a0426f866c8c130f74306455787ce38fc2ab446b88d6182a234c2a71d3910363048468810f191c043840d142228641df86531aa2356471a88ab014627aa206c40d07b62b946738bdc881b0a9c20682a71efa2baa356c10b17d9191e04380d30c8e206478f88ab0ac617442c289ea8c8f021c0698f1f054e158c32386b70d59191e42d88f10ba21614542461590b623c45728a8507b60042306c4f11121166e4cc8011100d14565ee8900889b36ac226446189e2233a195c51506550c565ca8615187d021e18a80d30ac6021c1ff860c86570efc32985e31aa20f9c21980c90552276c741818d00b2131c28280730be10c5604383ff06c5077602381dc810f034c18a835f1a9a021a18ac0d30ac61bd4043c6d1010e0efc3298d511aaa195426d83dd0702009418a8437065622d43a18a2107d23c046fc84cb1d06009c039852305e10cae1df86550c6a194c6a883dd054e2f7465984c9099a24043db8a610a46282c0c6804d009201cc3788af8862b35442cd4087877e195c2ba84db07ba0e040128647055610dc167823304be1b1c260891f13be12342a485171435009618a8c3f18220c941958331168230d46158c45004a118400c815b010d1bd670580d28da30f7437a86f90da2194c37fc3e51d091bee26088ac8c8f1b1c323459b8b362f7437d46478982191a37dc8b5002227d237ccd510dea2f7436846f58fa2206c5688822815b039c05646f3855637a2377c2910d150b2e12982ca82bb0e040ae4041816a010220fc0e7083d1bb6158893c87970a9c1e546c5853e1bba360c29b0ed50176071805c8d7b18041f383770522225a356c8ab0c0210322f7c0e701ca1f722cdc90100222a5222ec29106ed0d5e11e8a8c83370a940648ebd00f2073c11c85990b363a4c2ea85e9033509ee023855084270e9442440d386ae284c2f786bd08ba0a6c1ab821301a61b6c4bc40d384260d5c35e845d0bde034c14d86d9052225ea069c20d07d2101432a80c9066e18ac282829b0ca63554069807304f6009c30d8c8d08ca1b64148897d0e0610222f7c6bd08ba0a6c1f480c906ae084c40c86ad07ba101413d8c8d041a194c32a84650a46355430d881d01a6009c40d833708120dac315445d8d7a0d5c1cc82130fa20a7436c829111190db6174838e85e3186c06483dd066e012c26384090c560db42f7846b08ba0bc46ea46bd86ae084c1cc89f9114e0aa41ee81590a4620541f384050caa186c3298d5501a601cc03b8dc708ca282c39689fd13f6102602584c708aa37521abc3570732084c20486c10c0202b415d86bc8d83084c204835707ce101432f86030daa194c64684cf0d820e6444c46c1857639ca204c399042610241ee88db0d6e2aba204c2130d820a941ab83e7080a194c6aa84091416013436281591b8e133426482bb01a601cc02483ff0a461bb2378c455071d1bb6557877503c62ae422a835f077a32d222ac2ef05da1152375c4f70aa91b9614982510a2e0e3c2a2854903e602fc4a8801b05da0ba422f84588d8b1b0410983e7080a194c6aa84090d891b06109839907ce10143298d5117ba23721abc6c10732084c1ab86e507ba1b9e35b885a8dcb084c360839906ae0fa4202865f0c061b5413d8051100d0d5e3ed83dd06ae1f72371ca8d15de01e41ed8f708dbf0f741ed885c8dbb06dc40746db85221b6612a8f648dab0a6436a46d785220a7474846d5836e3ba2368c6c710d11b361ee83568d970a447bd46b1898a1ac22f8c5f108d11b163638abe8d63) (ReplayFast.packedGroup 6 0x194c3e28ab085f7194c181865e85bf00f416f800700261f6c1f482fb0d3e18ec6e6885c85f700f42e0800705be004c3ed88631ab2216a16fc2df01c600f400980070b82225c47c82fb05be038c01e80130c010bee1f3840105f6195432c8e3b086e176c33d8881117a25442208cee85bf0b7c003885d07b600f42e082df000e004c3ed886315a2216a16fc03d00260f9c01e85c1055a001c167823305be23e44788897077e130432986551aa2176c330855d119a09dc13e8e3b086e220448d88bc85bf170401e800706821b8c16f861486830ab416782331c7610dc1df86530caa19646a885db0b6e1c4c74181130682356452e895f138634fc577434195d626ec52a895903860d0217ec85711990bee27888cc853f0d94317425f852200920edc2450526073c79241d784f6021627b80f8800f001c1fd80df007900961f3829d06ed001e0128007010a1f5c0eb87e503b61f3c25881c51caa17ba0edc007004a02140eb87e50fae0f741a787dc83af0f9c1ee84010caa186c3ee87df1baa0ba41af87d8810b170400380250f9e1f9401e8def09620f7427886170faa19fc12f8cef0f99007e1f383dd003d001e042800701ca00940eb8851100212c417e884883af00f43f48085004a0f740ed829f09620bf40eb84f11075075e21b8e3b08ae20b43f981d7106e0bbe5af8d3a853f0f74434829f05db13c4421429f807a1afc6f78381086e38ec41987f90526040410e8171053e22a4747818a853f0a4c19b82a907d203241ee84ab096612b42aa851112a217642f08d510bc618bc2f6863b1d0610cc28381d11b9a17c20edc3e907ba203c4038e3f1ab1075e43487f3105a070c0808c68810b001c0728025007a3c2c4008f0b01ca0f7404284f11069021678583e91096373432986551aa2176c4ed8e8309761484042817d9dea03da042c84b0562209c0378dfb0a2e01844a8856b0fd9011e40786cb001d001e012804702fa194c6a88e830cbe180c003803d09c61a9c35482910ea2183c0074007804a011c003405b9dd601ba003c17d0ca600f432b85750caa186c6a88e8307ba075c003866315a210e2003cd511d06276c2328d551bf23c04013871307d203241ee818f0702080c093801500b602142c785910b12001c02a8ad11baa1afc43682ef0895001e003833b0c5e0d0c1a385050be60bb4256846283af0ab416782331aa23a0c2908d551e0201c440786a70e2204fc3f387fd11d620220bec3e91d09011e01e85c1004a011c15483e901920f741c0840502b2282c32986550cbe35546a8861b0c063c0401384e30d52076c14889b50c1e184c0f2852303ae17b4331817d1151011e1ee880105520fa420281590692194c29487fd008e1ffa06ac11d043606b40bb86d11c3d02b61588de8804b009406a80ad07ce0a741ee80e708ba1832012c025015a03547308e391191035673080d5053e02b417d80e707ba0d3c44c436d84fa07aa14fc0d501ce197c30180ad007a1b5c45081dd083e223a06ac655015a009406a861b1126117c46e40d5815a009401e88e511ba0cdc1f386531aa2178c21986550c36224c45484ab01aa154c45c868101ed077615881d90a7a378414f80f9014e0dbc29781dc853f134c0d640d584a2195436786570aea18d42ed84ab096612b42aa85110a8a1524291845b0cd6237c1b6838f12a219a2056c3dd07d2038c20180d5053e038c1f486531aaa374c007865f0c06195c2ba86550c360f7429d875104aa02b42e688a90b35173625584e905e70bcc2aa453b853e009407183e90ca635546e980d5001e0f745688a6e8813047433e821a853f009407183e9053e3a121d4cde10ace0bfe2a98b5f04f50a7e01e80e30b990356012803d0752038c1f483dd0a76100c32986551aaa0bfc039807701c60fa414d80d51ba6186c6a883dd13b63a0c232852306ee0a44384899b08120a7a2e6c4e30ca514f609380f68a77038c1f483dd09c639ea1d4c0250751138e6a8871308c33d2c093811d01ee09d21d4c03d09c2038c1f483dd07fe0aa40088403031a371c0ac86530caa195c0388077097614842ed86350b2615d40d68461132629c43728a2f01ee00cc1d444619e963c74023827485f7071405640479aa20ac46b18e830e2605dc2908129008e0bec05380f8865709d461186c3049a1812012c03d055a0b3c2e080250656138c6bd84ab08c114563068e3519de21ea230c3dd08c20f9400f44e3804a00f42e0832b055a01bc0308de107ba0dc41f084c50802195430d8461115212c430444c587ba13c4007432b807a0ab416782331c7610dc336806f02ee0f741b883e10656100432a86570bb6186c2ba84c5115212ac258855510ea14442e644c5917e23ec4418d3f1131117e25888a88657231c450888b120a0a4c0808dcd0a2e18e40f94025807a170415682cf004a0cac1328d7b0956038c1f483dd0022100c00786550cb2186c33d88a90a2a33bc49c432b81c60fa41ee80110806003c32a861b0c6a145425888a9068e28d454783cd0a750bc633d8cee804b170401e82ad059e08cc71d84370cda01bc02d8dfb01c60fa41ee803d0806195432c86570c3619ec2c980bb00ee009426282f1096222a4677892c85e30f741f484030caa186c3298d511aaa1d4c5318a6113b63a0c6fc85250a461022012c0e307ba0fa420186570b26))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc50a82ab0526066c544433b8d3636a46be433988522aca17dc05d05f90b06148829905810bc603f8dae84fb22840e0888a84bf096c113422b916a0714446420d87fe1c820a6c14d1901077632580f68023004407383dd043a004400381dd01ce0f741a580e707ba1b5c07384b7041907760ee8011000e039c1ee834b04560a7407383dd1b8e12ec0be80e704be25fa115c0e70d9a1b544e341dd8022039c1ee8007043a07741ee80e7004a0a444c6421d8a4e08320eec0e707ba0a3c01241879bf608ac037413f85560874167411b96be36d203ac52d1c79010e03f852b071500f61788658802301d41ee800707ce004401e80430236100432986551aa2178c1bb865b14dd046e5398abb0cc21a644d5861b08bd010e0078ac90cb614b403f869b1b5235f4562403d802201d4003834107ce0f7401e804300ba100432986551aa2178c1bb88dc817f070c0c3404387ce0f7447080e305523ddc74286c71b8e1484329865913fe12ec6aa867b1e0226ac03884b11e3a33bc4a3403d91ca0174564401187ce01d41ee801101c600f405f84c50086100432986551aa2178c31f861b0dd20ddc32d89ed133215bc2588071068e149c76f4043800e00f403a801101c602fc15783ff067215bc6f78dbf005e00c41b181ad035212a46cd804309aa11c42aa8d7b1be6046c19940bf87ce0f7400380bf027e100432986550cb2195c6a885bb0cf615d4374865b114a0ab444884b10a2a09f46a788b6827f001c1ee833a817f003c484865b0a5a01fc34d8da91d12241201ec00700ea004407183411c760f9c1ee803d017e100432986550cb2195c6a885bb0cf615d4374813f1bde10dc1198388827f0f7420086590cf622343788876817f38ec1f3889d110e12c40e18d0911621fa421b88c30216040441b870d18c900f671d83e707ba2424450888b007a37bc21b8233118e0a4c08085270802194c32a8d510bb60db42ad403d87ce22d435a890080230f9c03a83dd000e00441a0803d1d0a1b1c32986550cae35442f18593017e0ddc32d89ed0ade37bc0388233017502fe1f38e850caa186c3298d5107ba1b1c0ee856f1bde0bec2588dbf005e22a40d68431152100f61a084c480230f9c003803d00223a1432986550cae355430d859301e20f7436383e7000e04fc6f78233017e0cee27888d2817f0f7436383e715a2374c6fc8f010eba2674013807309620d1c1a2833b017e015400c844b0b0d04fe4f88dd3116100461ee800f05460044296815880230f740088908807b0f9c003803d1d0a194c32a86590cae35442dd867b0aea38ec09f8def086e08cc094838307130e24258827d19de21e21c4c8750a4e38021c1c89d0de2221a094cdef0fd238ec1ff89db0e2604a411083d1076e13942738c3d1a7615fa09fce3b07ce3a1432c867b07ba1b1c09f805d111a1bc4320427d8526149c6a0811704a2151c13f84e7031104fe1ee86c711622b4450e403d87fe0f9c1ee8007007a37bc71d84370466042c20186530caa35442ed813f00ba228444588c702020a4c0f5827d1a8104fe71d896f076e2b8a01ec3dd000e04fc02e803d116904fe1f389090f8e274c51580c9055205cc659887d1eb2100c6e3852100e201cc03b80490caa13242668197027e16ec53382931e8a060c283853e86ef0cdc2608d931b320d541c182810c550bee4ce8661138d077617d8661143902661bb80990add01d60ee807507ce0e242b7805f002a00bc1dac1ad09f21dfa1c4c37708850d06159809901b101d6003807501c607741a080e30a4e237421388de868323841ee83410ade02642788a7286830f9c4ff86b51575077603a80071e16077215dcdef0fd215bc04c83411b7d077607182bb1e3e1a3c1f183dd01c638fc32d81dc85773c7c15d433987ba0f9c71f8e3505f50aee45886b911f901d600382bb1e1601d42b78339013203c219cc3dd10ae02645394075800e0aec78583e700ea0e2203ecde1035a134c0eb407587ba100c3298d5100ba149c6a0811705021b3c1ee80070806195431a86530c7e0ffc1db81e311be309c1b38d7d1afe144c02c838700fa01d419c833b08ce11521c4c3dd07ce100c3298d5111c2215c389846114e50d0601784fa8577001c15d83dd06820dde159864b002a03dc2bd84b50c210aee1ee800705760f9c20186531aa20ddc47089ff07122aea1bbc05d1c06229a15dc0071e3e0aea1a0c53706810aee15d868f01e10aee1f38e850ca6158c7168c15055614dc00b849105760ed2078c53701e10176154805c86830f9c42b84030ca6354407882fb93e22f7454841dd9c06229201ec5271965001e1a0800705be0774423880505220ddc00381dd007a004c3ed834105be211c17d8f7f10b90dde1c788388683001c16f81dd108e00f407280130fb50c0e148828f130d077601e80130606001c0ee83410522265c44b801107b626f21a0c37706810e3e5a48f7a86ef0a5c14d88cc83bb0ffc01e82df03ba0c0c0738007053a159c2a88553089e12e40bb80ad0db6039c359898683bb00f418180e705be001c14e81dd052209547c785f909c61af20eec03d0606039c16f8007112e138c2fc81dd083e261a1a4c4e30bf10d0607386d886070b7c003803d0606038c00988da860700f400982df000e236c16f8007060617445364303807a0fa416f800709c6) (q (ReplayFast.packedGroup 6 0x4c038886f15f6039c294869b1b520bca0bdc84f10820a5c753880d05221f8c2a880c90a2224d40fe8cb118f607040bd87f71cfa03dc41881cf0bae2e4a0bec3410fc60fd40be833710cd089e0008277109e2034148829d10ce0fc411388411d4e14a4722869b0d4236a430182c303821fdc16582c90ade004c038886f05e735f443542c9909e0a4414e85291c8a1a8430182c30d32176c3f180f701920b2441842cb823e13ea164c829039e39e2113c27710ce0fc44308337068205f6158884f053a203414887e3019221ac1ef81b310de05f434d86a10aea180c11382c303821fdc08e82c901ee029412f42c990d620c40c385170a421512113c2b1109e08cc1258ea31062047407b80a5044d05f64ed8e83097614840be8187856201bc6fd818700c21db4118429f89563c1213bc80d1042219c42781b702e60a441f88bdd099e1a8408c860300a21a243f183411d85066e0288b8481db1a742e4869b0bd2172a000c86110e6219c19b829f056e011c07685a1180635b416482ad059e08cc0c7880d0962066c009856f068221bc29b8dbf0a4e00bc000811b0359066e26083f10fc60aa46ac8b8519c21a6c34e804f038617a42bb867b0fee0d542758e3b021209dc1c0819a85932034410887310c212c414f82c90fc6382c57d8d08859321cc43083f506b2219a163c3f306b10a7e427887310c2203425881c51caa219a10ec527103d084e1fa80c9053e0e9a0e3c2f3061506ce1b3832c81e7193c2fc404781e60d84023419b908221bc2878eb881e7011c0798f0b03361f8c0798f1f008d066e406882101e6011c2b1819b10620b4442085291dc6219a0cdc821054a032434788410476073c29483f508d21a642cc85e70abe37e40cf8214833306dc11a81cf058d05d60db819910cd05767118f3a81e7213c406829101e6063c0ae834110823dec2fc8d5103350576427880d05221f8c14d815d10823b0c79e415d8fc603cc427880d0522057441882290a7a3a8c15e415d909e0d2479d40f3901a208442781b701e60d0442086af10cd03ce41087e30d6e219a023c0f3008e05d4705834110de05744204175808e1f8c4308873101a12c44338d590d32186c72f83df10d503ce0238873109e03cc40681c5182903ce2b38047808e01567b78da7089e159467c404780aa203c023882310a20dd4434404780aa214464287e5008e35546a88f0113b63a0c03884bb0a4214a442182b11e3a06cc09380f704ea061a023c29d101e17e477480471e76070441982290ff1015602a80f31002205426181b902ea1f5c0fd86a91dad05d6109884681e701540798819100a071414882990daa17e46a88173098617146a08d5d1072217c05187da81e701540798174830b304429483d282eb1fec26181bf1d6903ce02a81c50962061416a405580aa200464287d7108e12c415488491b32130434e867b09d6122c1ae884480ab08746428055038a071c3e787e701e617e479d87fd01ee08a408f87ff035a14a46ce8d97002d03ce6a88f09100d015602a87cf0dde1f7202ac29d00aa3dac79d82c905961ff411f87e704521ffa02ac18f0bf217ec2ff8d551aa216ec33d8f011bf23c244ed8e83004e12f425f8523100e12c478280f302ea01542c384af08c50bce23d8dab03590b5640a8e5510350a0641d823f109109fe261864c84ef12142458304843b2014377885a8337004c073c19b0cb6039c420419b90de321440f40e7990a204a03fc1c3064d01760128011000e0f9c02e807f0336039c16a8ab283370044003819b043a2a34536827707b62a1a13bc011043a0d3c542421d87ce0a8c2968059078205620cdcaf3156626fc3778ae680ff004402e807f01ce038c1a088da825337ec2b7407f800e017401283ff0ace1c8202ec0250022001c02e812907ce0044003821d03361a6c6d4827707820f6c73b807f150d09de00882768337149c0cd427787ce149c71f819b8cb6364c542412995121504278405d86820044003805d02520f9c008827701c6066a13bc3e705f60f046fe8059119904a647a8c4915110176012812900220bcc02e80e31c76225c29388810386095c24682e70a8e09fc13b86870b76060c21b81011179017600882f3050201740a980110ca635442938d9311e10bce47c80e31bf904a60128011000e23d4579854101c6001c1f3801108061b4c32984c31aa204a450a42d594da196c03f852d0d3636a46be8ab0843b2bcc546865b00fe14b434d8da91afa2bba0cdc8cd0cb601fc296869b1b5235f44794025804a004416a80e701c6066c10e8f1f19250b56003802505aa150478f8c9319ce1c1a16ac025000e1504140cdfd0c0101d624184fd05e5016632d807f00e90096008800707ce009407380e300b2066c10e8f1f15620d042938b4714d9087673588da8337001c00880e701c601640cd8f1f14820d043828a6c8337038c073801111b622f43828e2d0556233202cc2d511e9009602c821d00b200440038025052226fa02cc3e70022001c0cd833902a6194c6a8863f05fa3c7c2938d41022e2ac4140836700b23d541a68aae85fb054c3298d5100ba236c17e856304b2380c34988aa83370044003819b05aa054c3298d510cb60d0478f8a6c85ab3c7c559419b833601740a988db117a195c2b18575065215420cdcab314b223d42b18f0b05aa) (ReplayFast.packedGroup 6 0x7f4462445f891a2222215c04b0092287a1b6c92108a6258a17fc27517e105460f781eb0202145c4b44145815a05144e040d584aa1faa05fc0bf020203520a2c1c505220514056829d05fe23dc1a08a8b047a0ddc0f48af10bf2004c0a88a1685ff02b4148814501c21a2c57442fb93e6114c54941fd93ca114c52f4145856e0d3a06ac44103e502b615b834f016205140568ec301aa2a840fe890a81ab0adc1a780b1015a3b0c0a280d5133e227c0fec5670a5203a62a883990a6e07f467a40d5856e159c0e284b1069e02b40a28551056e02c4761836d07320edc0fe8cec815b051415b856701aa02b4002890a81ab0adc2b38145113e001632580f7000902b625882b70ace05141a78255038a154c2a88511089e12e406a8e430856129407488b3015a2312074c2b301d1035614880d4828b0adc1a780e105f605142e88aa0828b0adc1a780e105f63bc414d8f6b0bf20fd46aa81450dde2a4a17dc45f056e0d3c070856705f6275457e8a6906ea076451682b105fd0bee15b834f05f60de62b382b10aa615442278c9b09710bee14d80e105f60a447b5825506f217e47108a1e85ff378417f4443896202fa0ccc0e1051e092406480cf08860664549445f856e07941b244098562102222ecddf04610de61fa80cf08860de457e445b8d6e297a0bec09f0c4e05f2221c94f01cd0f4e34485f91aa22f7447f432d83ca042c1cd41bb88860d3c0dd8055065a0f4c02a834f0376110c196834a88970a44444872b120d10a679f8e4486970d2c036835911890d2e214806d052e0a4429484491ce20d2a196c44b139a0cb42ef861f06be272417e89b688970794790844904da07940f1810b06be116c1cd844a88b731c46538ce30302140466f444b9eea25a2224c2070596047c27c8552888701541a783b5037510ce2fa82c4876b081c09383b4837701540dd8433087327cc294829d00da28944f283df0a2e2e4c64585d9145235443cb8e83116510ce02a840700da2792203c29d03ca26041488a2508ae081c28b812112420b0c6c38950837701540dd840708630f4c214806d1e4206dc14885291ad2128453285f90f2e354474188c4885301b451d44078376101c20fc99f046a073c14786c50bb20cb2203c1bb080b0a3c12584a10bf235445ee864f15250f062ed83c087a31adc4e443c18bf612820ddc05503760f441e0806d011e23121e8c08f113d0f060b981b7051e079414c8457040e023c090888902020f040c141bb80aa06ec1e883d380da263a1e8c055048f01b412343c18b7617ec16142478232297a0ddc1e5051e0f0422b8207024224540dd82470d1217e46a88edc8783079422b82070242092c0b981b7051e12842fd85bb0306040408c896287170404635438986ce18b404f438389860dfe0768d6486ef0a747a6410f8a96043a1b6ce5511fd0d962b38004869f0d3c02a4359811215ba1a7c56706510d3650082c715790d2e16189328693263c4f282c714bd0ce60e28622865b27344cf851717250ca60368004864f098c78d42fb93920e944c040e7936a0b1414c88b280ab039c1b0804700aa039a179c2c710c9011e023836101cd0b0e0e0825305850b56294883e823305cc0db83f502310b265ee85a51c890a0629b8cd684f308fc6b286a10c061a6c2f485291cb209e42248216844f0cdc2608b8482f7350434a8f22826f122c275404781ce011c09b8c85101e208c0b982fb10a20a446ff82b310d2003c267823f0b8a17e42504137990a04dc423880510320a440e2829902e6130c0fd88390b8a17e411f81e8826f04dc642881509860a9c17d88010962394c4244137990a04dc25887fb100e2f7434e867b080e122c1ae8802826f32140bd81c505aa0a646ff82b3026d05ee3fd82fb044d04de14881c505aa39942dd85fb0cee07a4358828081ab05ec732404785e6011c40c87db108e218c14d880510b63c24350860303d208cc1258253047e20ac3f8883901ee1bb477a80d50cc9011e02380e7026e1f941fa80c910a20a741ae817f10da21a419b83df05d20b2417e88710c3218741fb862f0c6e0d941bf83d90a22128c2aa430585d232e42088cb485fb0f7c19b84d885930f7c0d9413781ce011c09b88010962212426087d70552366434e867b09d6122c1ae817e826f04dc3e781c5059104de17e829d100e3664260869b0aea0d740bf848b026e08bc15f85cc85fb12c40e283f5053a0bcc17e835d19c205fc17c84bb035a36ac4aa84770ce10bf625881c505a90bce17d82f310c620143ed817309860fd430542f385f60b2417982fb85f61b7442842fb837e06e440042f3854e0bcc17d880f100e066e261833703350bee1fa817309620bea179c3f5044e05cc17982fb90d20466267805102310bce1fa8d0885931f943eb87cf1c9e1f72113c80f10023954403417b9abe1282073c0e702f63c7c000417b901a1f8c073800107ea38b415588410ac60b5c11982951e162084064852902f606d43fb8f93106211a40e786990bce157c0ca821482f7039c0008e2d05562104294880d0fc60fd414a856305ae3c2c410817b106209943fb822704ef03b42af422781ce0004785853882f7039c0008e2d055621042948f0b10421f8c1fa8295019211a434c817b0abd05f61f583370e8105ee267886681cf218413b8227031e05f4420817b0ade))) (q (ReplayFast.packedGroup 6 0x373a035c0fb0002013c0f1807f00d603dc0b6818505ae0b3c1438f03021e36cc0c084db075202d40558031005e066c4c0889f122a12340e8c1bd045d066e1d4819b09060cc45d188b31242070c117419b86661f2c1ce8921127606e423641818296126c1de8d2518fe33a466081811d9a24520c5c5b3195d05b603f80fb009e099407b800109b60ea405a802f02da059c1b18483066207fc5d184ab1166084427540b5831602e405a8b3283172dc40598bd8830b03ec21b804e825309640ec820109322b742398700820b06e42948cd71c1614da05fc37f1475013e00080bf009e263c082899f0e0a14a44e8801306fa227a082c0fb017e013c6f782331c7624542468105002627444e485271a6e364a082c0fb017e013c71d8915091a263c6f78233113e27246ac869b0aea15cc4e6404f81f602fc1568def009e004c2b7810504e2115c0018dbf1bc204a474c41058682013e07d80bf1bde0ab402782710466000422b80031bc204144628a3b05520fd403c85290ab61a6c2f48219022606b4094c47d09a9041607d80bf055a013c001828d02e20a4c0ab810509820612082c12902090616549813711fd04162588293020a23fc46a83f10cc220a434c83c505c9041625882930192276c15483f50d321a7407a85d5105216ec30d867b03a62a4c0c58e5f068a13ac19b8103020a0f7c17a8485093e10320abc8f7151604de06483f5105104a607d8def046612c409b848b0cea19e46a8857513b6151c29488d4809f02fc22b804f0982297c07d8e3b12c62ba40e18101106e12c4634811b96be0b6a027c45701f638ec02788c514b624cc15483f50962070c670404f809e25740e18101025220da027c4b1009e070c0808c6b023631a2027c4b10526222437b89630192276c15486990d3a2f9c2dd861b0cf6013c0258e5f068a04dc09f83df02e2062c2ea81031c520744235412985b2376c63540bf817e0d0409480fb017e0abc324412981f602fc1578e3b00060a346e1861102f102fe00080fb017e227c462832b116502fe05f89c113020a940cd89c8817f04a400083a913b61a6434e867b0bb616ec0ab89e512420a4c12880be82af06e40ab8a5b126612c45ae41578bb616ec1498251017e3994258895c8253000407d8e3b02ae0ea40944157931e26044cf8d650a521a6c2f486aa8253000407d8e3b0252276c294869b0bd21aac1a48a5a825327cc54982c7151503ee17d80ad025203ec53a82a302ae037c009856f07c22b1c0388abd0a5a13042af869b1b5235f45614157815a04a450084db0732130c0c240fb815a04a40518ac7157a13042b381850a4e03ec7634129815a04a40ab8ed116be086a11ccac3109e3b94563421b94ea3b0c2b385290aa23bbc10d4157909e29d452382390ace09bc294855102ae086e7068cf482530de4094415f83860e2a094c0ad135a2ad41a688e280ff04a40af807e830b159c1db8d3082bf0e6407b864b028904a603f812902be1a946eb814482bf0bec094c07f0252057c705814482bf0d0403f412980fe04a40568a010ace156203fc07f015a26b40c2821b0fde057a10dc07f131e02b44d68185113e086c6828def1bae2454119899f091a0fd4191c5430a2e273210dc07f02bf086c44f407f830a01b403f41458a6e2a7400b407f830a02b40a288e3118a057c4598d0500fe22220afc8c503720c8c444848d0202093c1b6826111aa04540af8ed50b690c8e1358c091c7608ec46a4145830a051417d82ad0fd234146eb834f064624ca1a7c29300fe369449d42fb81620d3a0a2c185079e051419483231df624ca0fec1791b8635120a2c3cf030a051413581fd09b60bec11d83a918390f4622b816702de081c09282d9005e125c19880c6879f06146eb814486db0404127848d18310a1665582f718c506160c2889f050a02b44d6880d086e3bc2142c80d04363bc405689ad0e222454246880d131e09444e484c11ab21a6c34e822f0aea19ec2e684ea84370f444c0418586da0614142821b055a1fa416785ad1af6110c444436d850a1f8c46282510526086c0c282ad0fd223dc1b68e3b11aa000c0e782a3051a05c4481851707be0f3a1b6c32311110616142836d1166130c0dc821b086e061446a436d850a231445987e304360cae12888f70526130c0b981b9096206242dc85bb0c9e19dc46a84ed1c76117a142c21b06da0a141958001055a1fa416785ad1af62d7c69d85d11276114e0e18eb088872d7c0e1848d1a7630321b6c32b00aa174417d42858656086c22184531d7e0ab4001828d02e2114c15480c905260db40e7828486db0aa454584b115320f7c1b68a9288a70ab44188e631081110e19584430812114c2618e9300f22a4a221c8311082171c410440993e638544f2432b843610dc19543a989863cda195c21b1c760cac3f482a907520c8e0e183230202296c258848d181e0bbc60643a992d225741ef84b112c60db66cc83370d32186c1a3432b843638ec19589e500fe2482195c4531aba1a642dd81fd15d2110c1b6421b815a213c4718ecb043602b447181d9028a0ac41d44145815a051210dc0ad11c6213c523821b1c2a29d210dc0ad08c2213c47185670656051455e84c118a23a4c6ce8d9b00e2086c1448531081105160a28a0088c3238c4278dfd158d05162298abc815b05140568af483fb) (q (ReplayFast.packedGroup 6 0x263c40689ad113e03840ae4049805201241378ec3073214dc1db8a9d19d501364f98b4b152501260248029008e013452380e1118901360268a7511c62b0c29485170dc23a0a026c0e111aa240c29481db0d1a2832024c029009a012452388311476231414887708093000401484571d8609bc0268049009e0134149806b11aa238c14b8f110a5217e46a88eb311fd01ae1498e1505520fd453a87611b121b0416282bd00ee01cc2fc8a931aaa354426384cb1bf23a0c02583530a4614fc639835f1b55013e427884102ba1f8a024c0291d8609bc0268049148e27940db8c08809b0e640a2404980aa0a4c0148ec30092235447188b301e63c42024c0291c2a10240cc8a74805300043478049005226b4523804d12920404427824d0682115c13a88e31bf62f340688b9c809300a44d68a47009a2524080884f049a115c17f4029809e203401480e10682227a014c029009e013414e898f051e20341248275009210cc051889e809f013413a8ea300d60d0422b804f01c2011a035c291005201341a084571d4609d414e8433009f22241cd88c4809b000401482b1023a0d0422b818700de077c0318de1067a0f641fe85310a5e015c24a816a8093263c79689d080533ca41a080470052012455a8abd066e280426788e300a20a9c5c2404986820384459889f036e0a441e94029868200a450088e30d6e2af2014c0291166227c1ba88fe805300a41fa829d009226044f28a2505223cec28b85f90bf61eac21d835b1b1235542ed807700e614942918a1f1bf207cc263842b08dd012635b89c90d6e0fd414e81b705220b0478a8d890d8217e42fd804d0092133426480731aa2176c741852308b62bdc2a6851708de07ca014c80d02ea2082000c02900da00044ea8873009e25c40358aa100fe28b4056890b01be004c1f08b0300b20d9c58040ad8a52090403c8e830d36164c2f48575043202f40a4854680ff25c40da8aa1054614a457e83f1099e09da035c0ad00022b2c21b8028809f00a400080ad159609940278aa11a9e16b41578a2d048a14a44858e8300f21a6c34f85e90b3e086406b819f0326062a014c00114d227540568acb005201ac4b88f49049e01fc55081cf017e28b407d890b0d4a15bc59a8b0281f7073c294824f05263a0c34c85db03d502fe0e78529052606d40b982431e9e179a03fc001015a2b2c6eb802880d702b40008acb00d600a600089d514d202b4565887304a201fc4b88029154209c429482a3039e37bc5168d210bce17a4234869b1d6d00a6000807f1e9202b456580bf1bde03ec48580a30ade2c0c0858221044a04142938c6d18be320c0148ba081f700040568acb13aa29a403f89711e9202fc07d887308ae0944149813f02e22c0428b89510bbe17842ed85bf0b2a1a1c0c1857302b602f40688b2681f7115c0008afd015a2b2c05f807f1e9225c46f780fb17f22e3c1a98bf306c60c945fa40fb98ba1ab40d2821e817f000403f8f4912e2275451681b515fa136c267810b18d501fe0008a6910e609444ea8293015a2b2c71d8aa10a520a8c0e780bf145a05cc03f890b15fa133c6fb8e0b160502fe3828b0300260df4485407f839e03246bc86aa809f02b40008e3b1595000607d8001009e1fbc6828def1bae08cc03f898f122a267c24689c907e20c8a03fc07f038603ec02780011bae1fa468287ef017e130452f8a93020214a4084810d05ee082c636410d891a070c66584b115d1042608081c31c9a20dc63684731a7502fe03f81c301f6013c0008dd71a0a1fbc05f810905ee31740af8cd30962296a084c48d038633346cd8d9d021a365c41b8ccf0a5228ea05fc48d038612ac05f84ed1476297c72e8674817f39340af84f5106d01fe07d804f1bde08cc0008dd71a0a0ab43f7893b0a5202fc34d85e900fd02fe32d8e8312da1a94444407f92760a8c2948131042a085c08980710ade066c0b881a8809f00040368109000203ec0278261017e03ec000804f04c208cc084807f124227cc7a0848d0a5205b40a588b282db1a9426d83a90501052e4f9814b13c901fe07d8001009e098408481b902e601fc0b68383147505b607d81090002013c130817300fe136c1d4845702bd01fe0cd84db00fd013e084800101f6375c16782af009e02fe4c08915037a05b2027c0bf13ca248402781011e82060205fc1b902e6130c0cd80bf030a066e4448933127603241fa8c4a830b093c0808181891a0a120b6c981122a0e0c4cf414b87ea150c28b8a24826324cc0e7893a8213000403680fb000201ae13583d0809f279411d89f2800303ec02781e500020abc6a7806b031e37bc06f80130ade10dc11983e10a6e01c40828109153a123466781c3133e274415182e682131fdc49d896312da2a7415186611e660164173869b03aa0d9c24385e91b5215d475d838d0a8a04242d88518820b317409881ac80ff0ea448a8921020a24ea035c0fb00020ea426d804f055e353c70580f703c60edc707803100d60ccc16d82cf16be35ea035c14b0936349a000c0fb00d60ab402784370b5a37bc6bd800103f212ac5af8c9b05b612e420e853500fe12340b681c3113e267c03c852917ca320c6d8814e82db333c29488d516a61304549407f911224ec4ae896905520fd429483df0ab61a6430d8e5f12c501ae02780fb00d63bbc6bd82cd03ea) (ReplayFast.packedGroup 6 0x1cc1cc82af1a9e0ffc1a08f1f076e04b426d8ba280e7017442583e703ee21241ff8f1f055e21a46a784db09861ba43f981bd091a03b441d80a302520edc6934005800a01cc4ee83dd010e0f9c3cb89e3011b38fc383408780e6001403cc05d102101ce03c82b707fe159c194807280f3001403980790f2e2f7435086030d3a1724267829900fe0a440db81730d76128416181a1011e249411981131a5d01fe4c689870a4e01f61ee855680f302644c486bb146901ce00282b7000e01744178e030d420d04301820f09421ff2035ca33010e24aa02fc3e7098612c46704005800a01b4003805d103e207438386070d3d009611f8646800b01b41ff82b7004a159c00383b7000a395c29b8d311a6a130c29384fe804b009400383e705921a7c31d809900be1aec40481f7100d017e41e82b91075013e0a98f2b0ca50136296865b0b463a22024c08d1c1d011e0a48b9a8053011c2d1809e804f1a342b94001805200047358027135a013c024899f009a227c1cc89d11dce2732026c0e11de101260008099004e227c01380010052013c4d680e11bfa27440ec82550162272435b8981056214f42718de10d0a027411885210a62012413d404787da0bc2013c029000239ac0268027009e011c1cc8a7501622b1c1f68238809b013c0588047009a009c7618399153a03a2023c047004d01360278027008e02c4761800100520e6407b8537153a0edc02681b700be0b2c1398cea80bf27cc5148ee7144901361db8cc6808f0264000402780520004013805f1402011c2a8855301ee147428d80a7018604aa023c02700be28040268a7511c614a41fa82a1005200042ad869b0bd201ac0238ec300f2085c10c81cd022603dc16581ad04e6043c26884d301f101ae036802880bf009c0268a7511c614a4150804f00f20fd42ad8abd0d3e01442cf80d6809f00a40368054809b009c471802903b22ad4000804d14020ac429e807c809b16bc55e40498a8a144437581ac804f00a4036805f1d86011c01480010092009c07080f711aa22cc294804d0aa2154c777851b19ea11fc27c404d9d860b2c13988890382068c65440279d2e0a4416285f90bf635440278d510c36355414880c90ba237e47808e8313b603d4545802700e614942918a9915260f7c19b804b00fd0126761818f009217e46a88bdd052201343b888fe80bf017c0238029000202b42a885530a3a146c053806b1d4602f429e80c3035902f645980e1017902b6014805f00020a740ec8047015a3a8c05e80e101ee112c4598127014a06b472584f71af502f6014829d052202f447f88b307e214f477c8d88817b0a4416285fb0c3617e46a88d55005203241fa86c11bf2276c74180f500ee01cc05e853d057902f62328a17144a287c215852307be0cdc03fc4c700fd02b605680e101ee0b2c45940ad852202b447f88b304aa0fc43768a4b058902b614880c904520fd450b8a250e7a287c12a83df066e039c6c486c10bf217ec26584c700ee01cc6aa862f0c3637e41b4842b00ff11541a1406b84b6048c249893502d1017e0238029053a01242fc85fd0aea05cc101829103ca017c751806b0aaa14446a88bdd1aaa23fc4b187b30192038474189db1e0217b42918525099201cc2a485690912105a035c047009217ec2dd81b702e60a7a02fc1b70052000412d835f077a04e2024c1b705220954344402980520004024898f00be3c7c2b182d71c5a1fa46eb889f0ba608cc14a8981133e245408a83f5039e14a410a85e90d363b8202fc049005202c44d681bb1381013e46a852908510126014800108ae01242b182d71ab6154c3f48dd70aa208cc255851110a61424097804f147627944998529022a06d4647404f809e27cc4908529020239bc0a08b4e809f0a4c02781cf02a217642ef85bf00d5013e149893b12a239a4339404980520004024804f148e0d2c21889e4809f00a4024804f00fe00a4058804900be3c8405e80ac809f00a4000845700923c840f180b1089209b4027835f065a04045558ac3156a0ba463840bd8546073c1498207003a02c40b9813701d6168405e87970a522bec141855b0bb21a640f5846901de040c06540bd82ae06ec47140ad805202c4000804900be05143cb80ad089201fc60f840511c502b6014845700923c84058826d1b3e013a03fca010872285a024c0010132012202fca7503762a2a024c457005200041da8049148e231412389e4809302c400082070242013c1da8293009205cc080824f036a060c2de85dd03e614442a8855518c613f46e1821f18cd013e4a481bb12b901262038a00805300040248055009e00a44cf8f1f113e01e42b187e90aa2154c03785090b1a2604429805f0a52029c0998bd317aa0e5c0ca8be8809f013c0008049005201542b18f1f0fd215442a9850905ae144442984ab0b1a37ec119813300fe23144f280790a522f4c5ea8193171901fe14981cf03de17642ef85e50b7e01ac45985290d5501ae0b981890a520f2a027c001009200a42b18553096a15446f987e913e60b5c5458f1f11aa14241388853153201bc2c68dfb026a04cc0278a9309be0dc402884cf17462efc1ca8b8b176a2e9c5d982e90b01013e1db8a9d0a1e2f82024c029009220344c7899f00d6013c009870513a1013e014804e80d701244c78029135a107c4c0404f933e)))) (q (q (ReplayFast.packedGroup 6 0x195430d82fd117d0096103802500260a4403280e50d65019614d80e514ae0f6c1c782e3146601ac09380e6804b001400988bd08ae23cc103824b0a2e009445583c1017e2544466812111010096002801301de081c04a88bd11e6145c103845707ce10ec0128521119a01940498127110203145a640878536039404340ef81c600141ff806907fa03bc2aa8d45067a254c1ec40ef80d2128c1ec83730a1606c2071c01307fe0d9206bc01301ad037e65b898881b30a4432840d78f8a262a047c9db097606aa046c48d049e151a044cadb0d6e283a043c3e90e150126039822a800b0f9c1ac8005010e022403480490029022664989fd0ece2ae2043c3db000a1e5c1f3808f011203647078295010e38fc2ad40058f2e0d6406b808d056e00141f3801307fe0d9404c80df138a1ad44de40df836e02fc3c58a96811b0f9c5118a130119035e3cb80df01ae0d6400283e70cde07dc4e340df81ae0adc1ac80050f2e0f9c00983ff06ca026405f866f03ee2a4206bc2b706b200143cb83e700260ffc1b28099092210ea05fc173036e0a3c11a83c109422e4c2fd85110b7607c42aa406584c626ca027c4c10aad004e00983db07ba01b402e885c8027079403680110026013c02e800701be01943eb87cf0fc203dc07780bf05960a7438387cd0d42180c06b406583ca01b400880df000e0ad42b781dd01ee01940778ef71bc2075a06fc06d000e01740f280110026013c06f87d70f9e1f943f087db038a0f8c20084b1007a19643e6867b09de03dc25d8e9881bf07741ff80130ace01b4003805d0a6e03ec16a80f881af0a44161401383ca0ffc03680110b5a035c0098def0ade10dc15d83b700ba041429b80df0a4e0bb46638d2909ce155a06fc80b10e220fc07687f5038614a466740d783ca01b40088f0b03ca01b400885ad009e01743ed83e70f9e1f3401e87e480f3037c6e6404d81020132027c079009e039407183e9019201b442380071096035c07fc2a90366170c0bd869f067e185a03cc04f01c6033c0f283ff00da004478585ad055a0b4c6f7843700f235ec055853705de0edc2bf80ed0a4e2f840688bba81db21c424687f4807b12c401e840081bf3da427940bf8aa612d413d40859d063c0438985210899013e036801780ba079400b8085000e037c07683e70dbe0a7402780bf0a7a039e6e381591e4e063205fc00701ce0f7420181590ca6149c6a8857c809f001c05f8601009d03b604287d7109a0aa407640f180e2097a073c05d000e039c06140df886e017400380f10a6e041c41f40cb81be3322042c0cb0702021410640fb870214dc29380f987fe3b1a06fc14d170102160f2801701f2037c15a81d91bc214f40d684d3010903e606580f1870203c207ac177035d03be269812a81bf037c06583810419037e1ff856701be07942d6801681bf0ffc0f2801701960e042b380ef1c1e0edc1b180df020a078c19940ef87fe03bc2b340f3998603cc27284e71a4903ce69684e91a4d03be0f28f0d002d01961458064819703cc06580ee81e70b7c077c0070186017442683dd053a05642948341107d037e15a80a9862606b40d48d9d1b3611ec1444011802201ac002801700ba037c735838107fe0edc07782a500ba037c05480ab0a6e03cc41c87ff00be210a079c08118b503be02e82a71a821a7c31d83e31b9a1f7a06fc3e301be0394649807e81bf1f5c30087df0f9e0a9c6a08c8b02e606dc14886bb0d3214446b487d50b7615442aa823303b203fa00bc0ef086e005a054c25903b238ec3798f0302f203cc054401780ba03bc008806b000a005c1c0853701560ffc2b183b701be147c5f18d3516b20e143298d191aa2189464f8195022d037e06f87de802f0e0429b80ab07fe0edc5e18017070a30c431284db062903ce2118e0481df01ac008805d01de1b7c14c804e81df01ac02e80050fae004415280ed90960f6c02740e79d8a20e206fcec51079004606f8e6b0021032e21b854100ba215c41f401180f201ac002801101ce038c036880b10e20bcc42f401180d601e4065806d00221a5c43840e791ea01b407340e9899e130c48040e780221f8206fc07900d6001406580df00da0f7400887e101ca10bc43240df80f2032c03680d780222132065c07900da030e02e885e817f01743f040bd80ba213203cc06d000d01ce03981bf036e2282039c8e50372224a035c079000a228c05e80e513b201cc5098dd700d502f603c8073017a276450980051146115c10382a9009e215c0ac89e313ae1484130803b1c7617dc2b1891709362cda05ec07912e60a4400288a3053601cc1f484571426081c23c823f04a6275c0908916815b135c0a9407980da01ce03c800500e601743e883ff086e001c409881f043a0edc055853701022f8203fce3f0b8501ce002800700e6017440f87d11032039414d807d87ba013a035c4f113ad0016002806b00fa01b44ec86a513c6149c4ef842713c101f6035807f000e0174411881904fe087403e407f9e3e01ac002807380ba2052035c0ad017e02f403986a50186133c065807f17ba1a742e484cf054e017c0478f3500d5032e1f386b514b9030e1538a611312017c52a40bf80e60f9c02e882b0d6a20b205ecf1f015b01cc00283e714821ad4521407380da01ca053c4cf0d45021e293850280bf06e402f4073800a) (q (ReplayFast.packedGroup 6 0x1c002809906be0044107853704de0ffc1dd8ca919d6149c40f884d036e202a011c0e9004622d202eccbd12aa0afc2d44059800e02f202bc2510ae5013e1f68058809b0394307403d87ba0f0a01dc007018500961f689ae80371b7c02a401183ca0042002c0b100b9000e00d8005007a226c1f480131316009400185631e1600ec2e9897d133608dc4894003803600f44e7800511360fa4012801307fe26f41ee84010ca6000c6a88e2512f900f60128013007a158c2e9854f05ae00ec785801b0aa2031406088530a12032c0978d350396243a01ec04d007a0f6c00d804f13860aa428b8079191626e407389d2809f004c012801b007a0f6c1ff804f15a21b1c001897a809f00f41548025002601341ed801b000a0ffc28b8c8b0006013c07389bf12fe16bc4e3404f87b616ac0bf807912f1000e6f780c500060d8a026c03d07d2006c00989871b9a194c6a880f90b86039c4c6403d80360014009888f0a2e006c0028013111e00946eb83ab112100be1f4807e804703a437d402181fa015a001c1e30652039c03480150042098413580c1059a000c14681fd01520ccc01a847705b50086034801503c6115c063802f00620ccc0b382db0236214c2aa401b809a0094009803d1e16158c6eb82d70ba6153c0f185530aa2031406085110a12310c5f18df50046340c6408b81019634d400d8020807b013c012804d000a004c22b80e700d601d424d808707ba00f40468adf12d6123c080824f09e231d4130800e811b145c03c83ab150605fc4ab8261166d00f61ee83e9096200f400f84010caa186c31a8347079a0dec4b04087810e2bbc4af802715a5021e41b895b0a2e0eac6eb893680eb081c135816702de0494338406b87d20aa40358a6314ba01e4529406b80ea0f7401e805f09e201ac6828dd7124901d652b83db09e2375c519404f804a013400280130c02013c0738087011a01e403a88ee811b241403ac3e700e9021e30088f911e6239c2d5802711563414440404f918e021c02788b6810f0f9c1308def05c201aa027c529009d02061f483dd00fd01360128013009a3c2c2b18dd705ae174c2a7853703c6154c2a880c5018214444298c431a06320469a8b8101962f8c097801b0042008a026c025009a001400983e701020234069808715fe145c1d58dd7153d021e1ee80870b861a7c31d83c315f1034e14983dd096200f406984010c2e195434f861b0c6a0d1c1e685c306f6259c6828a22811b03241ee808d14ce03fc531408d87ba12c401e86170d3e170c49884f11c7628e2040c3e707ba020403a8909120a145c21a8c8b0c7a0a542bc8d9112a2222a03ac29307ba12c401e80d30802195430d8635068e0f341bd807481030f74463803d09e221e471d88b680eb22bc6828884809b0094002801308ae01342b18d5b1bae0b5c29b80c5018234d40658be304ce22040408936809b0094002804d00ea023457685170756375c544408d81ae2bbc2e185270d3617a42ba88d7150e38ec046895a81af0f6c043c4351c6218ca03ac8f30a2e0eac2d3404d802600940028dd7146622f452b804d14b1013e02788be804b009403a89a9134a0f7404386350caa0f0c4d34087804a01d44d283dd0026260c21a80791356039c4d140758206009464980ef000a004c22b820701ae039c04383e90806195432b85db0c3618d42ba80df01c6291455384f114e204844a2824f091e04045fe807517ed038e03c8a3f0526145c4a8893f024229ac3ca8d8081bf037c0828ac481bf01e45568a3f0962145c42c40d78206009464980ef000a004c06b84030caa18d4071835f01be28fc5548435154d040e0778025000a004c46d8a4115620fa414985170f8a195422b85db040e25444a081211b0629b2077c10307ba03bc01280050026115c073820702fe021c03c83e9148a100432a85db020a2b142788a71024225144a88511036104161ee84010caa186c25888a91571040e0778025000a004c46d8a4107d20a4c22b80e719262ac4103817f0a2e009c4a0812114da08ec0e781ef19e21782013c517049e123c013895081bf035c1ee84010ca6354403c80870b862b0206bc3e307d22382043c8df00f22362032c31d02aa1162012c065004a040c1ee80d7051e021a06bc02500ca040c1ee829b01ca0fa400980d7131603e432a865f01ce186c31a8603131a35fc2888555095622a406f410380260c0c4c389bd07b6021a07cc013131601e44c24065804a0014032889d000a225c073889b00f22252032c025000a225c1ee80050026223c44d84350c6a195415c8898804b009407782910026115c103808b00ca039c07c83dd010d03e614d80e507d20f7414880f90ca211e40e081b7046608fc497806b1e3628da07cc29b01ca0fa41ee829100f2194423c81c10f2a04844944065840e03bc0458025000a004c07380650206230412580f9077d040e1ee829100f222ec12583e70c6101960778005004a081c073808b07ba01940bf8079049603e41e188fa81f3194c32f8d510c0612844578e35053a08247b1857111a1039e103808b00d2078c1d885f706be1674183833305ba058c321407987ba0ba403c865508020f241e3842080f3186c31a841480cb004c00280ef004a078c03283e5117d0196460820700ca05fc1d8835f060e231c19981c50962120c03c40659b9a) (ReplayFast.packedGroup 6 0x1a84301868903f60d5a01dcaef003601540708aeb04aa00a42e880030d6e2a3450c80f71386009e09381c88037006c012c06d0005006e01288f90f2e009c00d402580360094013c00f15e5009600d806b13860a6c1ae8aeb15a60fcc1038aef0232092c04a80270a2e28644af8e75064e14a4546401b80d62adc012806b156e006c5278a8c80372bcc0e7803b11f208ec00d403b91ae17ac3228dbb15dd006e0358b351ef1003e000801b002e00bc0018055007a24144e78ca1190a003c05f8a268037006c00b803a803700f400b801b10d900f600b802f0f6a000a00dc01b120a0034034401b802e0fbc0178003040e092c33789cf003634743c580c1001e07046ba896a807700ec017800280770fbc02a8207018a19bc00dc24b051e0e044e78d691a3a06dc007801b144d00be0368054802f005c017800f0ef23b9c482402f802e0adc12a80d511420a441f685271ad2012413e82b1023a241421d808d01e2000a00bc03b03f600ec017800f047a321451389cf0522005a01dc069005f149c0468ee700e2003c15989a1000100a628b824901c20a6c14783f51e7610ec3d585fb0bfa1534493852500ee176c2ba801903e6015c2228064804b0fdc1d78350800b0004002802b00e2009414c8341073209e453f8527011a29f2012c3410002001402184c3005629ac012884501362aa40148aa6804b010c0158091155201c45528025154d00ae3418000800b010c0028c85005600bc40e89fd144600ec0fd89ee80770a7411e865b0d42180c0f4897c805f00ac64289fd000a00ac0178c85103900be64280a313de321411e829d143600bc4be402b805600ec1cc8005190a207c14e897f007a00bc50e403d847a07ec4f8403b8076001402a8367190a013c0fd89ec80770d9c0158c8509c20fac26d803b07be0cdc2608f090d3218ac58f8411164900ee1fc803d0076037201ecc85056600f4260802913d500f60028054805700ac1fc82b301ba028c64289ff13f600ee03880258a4e00942d18d92805732144f38c85000a20541cc8ee713fd00160158c85019e01640028797142900162608c85194227ac002809f0d3636a4348835d140900ae6508c85005627b402189e71cb625d2015cc8509c2136c015803b0f2e287201dcc8509c2136c015804313f60a8c650852d007a1a6c2ba835d0076281a015c02b1d0e023a015c33707e21304151800507be02c40678f091cb6089c34e85770f2e0d54015809307120334589807d0b16014a049cc8512fd023e2608c85011e1e5c4ff408f82fa0d744fb4005990a286c642808f194227bc15180050f2e288a047c35d190a2822046c3ed06763912043c5c30b460092002c527000901d605a8c1c80873a1c000401f8aa214442a984ab003e399c55f8ac5156e2b241b383eb00ea2ab41d98055010218fc0218a77004a01ec0fd88e481030f7c3198d7e80eb0cdc1ef82e9087d016e51381ed001d007e2a885110aa612ac1d681a7157e2b1455b8aad07be0ba470c861d0c6e0c42001c05b0162007c46380751bf61a0a000c00300010156001805480ff000c540407d800603aa03cc003159501d60018a6880d7000c57a406980062c0200fc069003d016e02d883280d3000c0d38a6880b7000c534805b118e069c00f405b80060034534401f803e29244c8829110661e0c533800310660384531825514d20fdc02d833507ae000c53483f71322297414889b50bf217ec1d3861b0c6a0eb45298451088228f200fca63003e299c0018a69075e298c1ae8a5d14a60ba40f18bb1184e022c0688bda803f0aa41fa80c9003e2972002c4c106020fac2af869b0d3a36a42bb8005070d017e31f802480bb01740bf405994223214478403d9d82366432d89ec807708fc223402f9b321a8430181e8803f18a4530401b85623b64049828b03c214cc0d74017836e0dda009c0a7140613044fd401188ee08b2003cbcb1792050c5e74005879a0d52001c02f0006001c0028011007621c440584b1003e2192008c003002e004400d803d0a4e004c22b8def0466033c00383ff1d061a6c2ba85470a8a120c288816b0aaa0ff4251811f009b0f640318014807b000c017801308ae001401e882b10c61fc44028527020220dc0e182dd18d90046008800300360014154802f000e207c01d887100be202a008c04d00060044017801b0192001404088191056218c41c86c91009013601780170036000c00380051c76013440f88710fea03b426181d0809b005c71d8003002200bc002803d103220ac43187f1100a380c0de8293063d00f6040801a805f005c0018f0b0036001c002802f103e00ec2d78864805f000c00b8e2d0556158c07d4017805e0014001804d007a005c41580071e5a217a026c059000600f400b8007000a0134034882e809b006c0018007000a0a3c034880b10ca0f7406c86ff0382194c02687f51aa2023c41f406987ba02b400d40598036000c01e8007000a0ee4001803d0036001402c86e71031016600d82a900fa00f600d80e5005f006c0018005108e0f7401780588037000c002801b00d200f4001806b00060abc008806f1b6e15ec252861080d3000c002801b00d200f63ef8003000a00f400987d2807b000c00280070fc20d9c3ed87dd007a195431a837a80d3000c034806b8ade004c6fd4069800600441ff83650006))) (q (ReplayFast.packedGroup 6 0x2445af806b0ce10056035800900960f640f180910046395c2a8893500c600546d1844f008a0dcc033816f011e0c841c8805500e201a402e801300e600f400d825700f1008e02580db004e1542010c06b09ca139c17c806b00420214004807a80430244035807f16be021c0008a3100332e0c02c8d068013021404880211c3a003c004803f1b5605ac0fc850c8013021424d800901622d7c00c830f061600bc006401d806e3302004c0850012387424d800f16be0c2c028830e8013126c0428009187600240428e1d012a2cf2004c0550092008c03284a307b2018c037801d0011008e24d808500922d7c251804707b20c2c6d583a100a62b3c0d68022813b2cf461d80958006027a010c4fd16be19c200fc05916fd00360478097012a031c00c8309001636ac04880070096007c00681ad1b920f641b7816b1b360274010401f811e00cc085400d811e025400c82f9001a007a04ec2cd04d9007e6d5816b0122025c04e801e806700cc00c80c1007d00ce00c80c704d200cc20c8481022205aa019c019061e031c13480190066115c0b5401985f2003a000c0190001016e02d8000813f10f4000409d86a20002006c00d0001026e7b7800081333824000409787ee0002049c40b0001023e1d7800080a71594000404b88260002024c40f0001011e000835d1c3a003a01bccb500062d8a007c333001d0046008803680832cf46188059184d00de0208b3080232d8460b80b71785001e00082f9012e024400883af1aea328400380c7001e097413080470126042c00f82b100a6023a00fc4db00460074025801f006d008e26d857f0092008c666409381220c3c5af85548023126c13182d90021011e1118eae8023011c0088496808f0b6424e40078002011c2b28001075e35bc0368047012e35d408588530ac235c42c184d50a9632840078dab035a024c0798037003e319c0a780070cb900de0078dab006e2ef45dc4093835a08145f6891d123e24644868e5b1245011e688800080332de40588361197e031417c8cfb0006006468d849b05b2199c0238d2302c20e8c64c409186c20002047c03d013a0e7c01a404180822db2043cd03010e2e0203ccb69028e2dbc0578078811b343c69180591711022e5b18b7d09ca2dfa044cc9700b22d5a043c0591a310216208800080eb01d465d4081968a30bc02c8c3880ff2e1c68f80591a1501f65be8cff0006349203dcb7d19fe016468a407980ae2daa03bccb9197e01645b3404380861614055407596c6016465a407180e22ce459f8057167501ce4a584c1128501c60388c2900b230ca038c05f00063092035c35d000101a605a8075168202dc5e24065809600744454003863a000a030c2eb0005017e18d800280b30c640014057862e000a025c48f000500960128c3e807b0294093803c809301cc02488a680732ddc05c8ce480533d6c001849706162d9200bca2b002e280a013cda300cd00965ef80b316fd00762458002803700e4001400f96ca000a002c2e90007000c0078001000a0d84556400f809e0016000800509c2000c2b2800f00be05fa007c003000a159455184e1001e27dc02f801d11b1003e00280030aca2a8c64288d905522a9c1ef800f00da28fc032842d1551003e00285650006321446c89a300aa015c6fe82b115520fdc007806f00c2012a007c4e1000608a449f849b08a500162708e57000a05fc270800318a2130437e87e91549000e001829d00d6006c7b585f91aa21bbc007802f000a3504000885511d201a456b401b801e00bc001806b130a0a3c6c589b0801f000c00284e1053a01ac12a800f112a0fd42e884dd0f5601644bb807100360a3c4c280f704521da4093849b122207e45f6401b80d6000c002889507ea362426089b0801f0954001829d00d63dac2fe8593017601c4001829d00d63dac2fc8d510dde095400288e9159a2b542e884dd1d06276c258833900b2281c29084bb149a15b407b400380020d84035800100362b6c19b800f07ee01dc477800300aa0ebc56f83df042617e43108024800701dc477806b15be09542e880290112016400180f7004e26e203bc399001d01ae03b817f000200140354077873205fa035c361001d01a6067817f075e0d8404580c7046601a42fc8d551aa2276c04286fc80d3033c0bf89b51e760a444c24065875e0fdc067817f13462a9c1ef8361154a2ab419b84b10426186472f405f800a2ab202dc3d50825016603f805902fe00141b08a8280b3016c02c8a6a80b701fc1b0807f150600140bf85650fd227a453c800511960e9453d405980fe0d845418a7b0dde265202bc84514d6174446c4053867a129c07a400781a2001a028c3fb0141012e6f08370808f05bc7138166807b0ac422e401f803e259201bc037165e2e9409d8b9e806f00dc594813d164d00de0aa8046803f079c445401380460384009401d874a2a92007c00f15c100260008009007a03840d38ac907ee007c209400981c200ec0278ac501ee00740f183f507be01e43c080c908220d745568abf060a0ba419b8b7317620cbc01c803700a2012c1b580090b9d00f6070803d0002159403d8087158900f603d80e1007600f42a8851100be0202027c1a7000100f656282d10fd2016c57c403b80362adc0d3806a8037006c02a806b15d600ec47c8c851432270c5ee8291036e) (q (ReplayFast.packedGroup 4 0x274002800700a90016048802509ca013c00940018016000400481e3012201ac338847508e211dc0d6800d000a015400880850726010c03f807703220234272801680230244035867108ee11c424d813508ea078c03a807b0032139400d803b00c2007c5d18039005a059463e400587b20034000809100d619c423b847108ea109400481e3016200440428015000a006e00c8cf7035a2ec45d1801a800b078c0358019012200ec03a81ad000a018400f802107460222010cb2b032e289a00fc1ad00b22e8c596801b86a6288200ccd17003e340200ac1e300d601d40108d171a020164045401180ce012a006c001012201ac338847708ea00d4026400b8002078c048806b0ce211d402080850101000600080850012154a000c0910002015400483d903c601ac03e804b003a003c005819d1bda071c015802509ca013c009809c8017078c007806300aa0e840378d7b0021001e036800d040d00061ec81e3012201ac000804b00c6002c00a837300d6078c00783a1000e031c019806d04d9005603581e3001e018c00a83a1018e01b4166800d010500560318372801710741b780288003078c03580850016109404c80008017023c04281e300d60dcc005830d0003000400c805700be2dd2004c06b0012006c00a82d70136368c22780448037) (ReplayFast.packedGroup 2 0x6b0002024c0f1809700063c64024808680070004024809303c601ac5c08d2b0006340a000c001094600140428552800b0cf421181e3012201ac0028671001d001602d833d0846106c6e484a303c6024403587871b560c2c01881ad0b2e014424e807d003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24035 : (runProg 6 (evenMask 217) (s24035,get4 s24035 0) p24035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h63 h64 h72 h78 h80 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u71 := (R u104 (R u72 (R u70 Z383 70) 72) 104)
  have u68 := (R u104 (R u72 (R u70 Z392 70) 72) 104)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s24035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4955 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1355 u94 94),Z5537,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z7416 u44 44) u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3618⟩,⟨⟨Z531,(R Z5199 u102 102),Z531,Z531⟩,⟨(R u29 Z1475 29),Z5667,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2617 113),(R (R Z7551 u44 44) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3847⟩,⟨⟨Z894,(R Z5288 u103 103),Z894,Z894⟩,⟨Z1770,(R Z5843 u106 106),Z1770,Z1770⟩,⟨(R u104 Z2880 104),(R Z7750 u44 44),(R u104 Z2880 104),(R u104 Z2880 104)⟩,Z4300⟩,⟨⟨Z1108,(R Z5426 u86 86),Z1108,Z1108⟩,⟨Z2189,(R (R (R Z6868 u44 44) u64 64) u68 68),Z2189,Z2189⟩,Z3357,Z4537⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4974,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1394,(R Z5562 u103 103),Z1394,Z1394⟩,⟨(R u113 Z2510 113),(R Z7442 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3677⟩,⟨⟨Z556,(R Z5218 u86 86),Z556,Z556⟩,⟨(R u29 Z1565 29),Z5698,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2708 113),Z7625,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3886⟩,⟨⟨Z970,Z5335,Z970,Z970⟩,⟨(R u104 Z1845 104),Z6681,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2999,Z7792,Z2999,Z2999⟩,(R Z4352 u86 86)⟩,⟨⟨Z1170,(R Z5450 u86 86),Z1170,Z1170⟩,⟨Z2230,(R Z7093 u71 71),Z2230,Z2230⟩,Z3469,(R (R Z4595 u102 102) u106 106)⟩⟩,⟨⟨⟨Z165,Z4997,Z165,Z165⟩,⟨Z1421,(R Z5599 u102 102),Z1421,Z1421⟩,⟨(R u49 Z2530 49),(R (R Z7472 u44 44) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3718⟩,⟨⟨(R u74 Z594 74),(R Z5240 u106 106),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1627,(R Z5732 u106 106),Z1627,Z1627⟩,⟨(R u63 Z2795 63),(R (R Z7667 u44 44) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4107⟩,⟨⟨Z995,(R Z5364 u102 102),Z995,Z995⟩,⟨(R Z1945 u40 40),(R (R Z6789 u68 68) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z3067 60),Z7846,(R u60 Z3067 60),(R u60 Z3067 60)⟩,Z4404⟩,⟨⟨Z1212,(R (R Z5476 u86 86) u102 102),Z1212,Z1212⟩,⟨(R u45 Z2298 45),(R (R Z7169 u64 64) u71 71),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3533,(R Z4659 u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),(R Z5024 u102 102),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1445,(R Z5628 u103 103),Z1445,Z1445⟩,⟨(R u49 Z2578 49),(R Z7500 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3765⟩,⟨⟨Z783,Z5262,Z783,Z783⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5775,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2840,Z7695,Z2840,Z2840⟩,Z4236⟩,⟨⟨Z1019,(R (R Z5390 u103 103) u106 106),Z1019,Z1019⟩,⟨(R u104 (R u72 Z2076 72) 104),(R (R Z6820 u68 68) u88 88),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,(R u126 Z3304 126),Z4493⟩,⟨⟨(R u93 Z1293 93),(R Z5514 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2382,(R Z7381 u44 44),Z2382,Z2382⟩,Z3569,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4959 u86 86) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1368,(R Z5544 u106 106),Z1368,Z1368⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R Z7423 u80 80) u88 88),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3639⟩,⟨⟨Z539,Z5203,Z539,Z539⟩,⟨(R u93 Z1490 93),(R Z5674 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2643 60),(R Z7567 u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩,Z3860⟩,⟨⟨Z907,Z5299,Z907,Z907⟩,⟨Z1811,(R (R Z6001 u44 44) u68 68),Z1811,Z1811⟩,⟨(R u113 Z2921 113),Z7761,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4321 u86 86)⟩,⟨⟨(R Z1119 u6 6),(R (R Z5435 u86 86) u103 103),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z2211 u44 44),(R (R Z6880 u64 64) u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3385,(R Z4555 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4981,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1408,Z5572,Z1408,Z1408⟩,⟨(R u113 Z2514 113),(R Z7447 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3688⟩,⟨⟨Z560,Z5225,Z560,Z560⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5711,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2720 113),(R (R Z7636 u44 44) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4060⟩,⟨⟨Z980,Z5342,Z980,Z980⟩,⟨Z1852,(R (R Z6735 u68 68) u71 71),Z1852,Z1852⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7821 u44 44),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,Z4370⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R (R Z5457 u86 86) u106 106),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2239,(R (R Z7106 u64 64) u71 71),Z2239,Z2239⟩,Z3489,(R Z4603 u102 102)⟩⟩,⟨⟨⟨Z314,(R Z5004 u103 103),Z314,Z314⟩,⟨Z1425,Z5604,Z1425,Z1425⟩,⟨(R u113 Z2550 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3735⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5247,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1631 u64 64),Z5739,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u63 Z2802 63),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩,(R Z4194 u86 86)⟩,⟨⟨Z999,Z5368,Z999,Z999⟩,⟨(R Z1949 u6 6),(R (R Z6794 u68 68) u88 88),(R Z1949 u6 6),(R Z1949 u6 6)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),Z4426⟩,⟨⟨(R Z1224 u8 8),(R (R Z5483 u86 86) u103 103),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u45 Z2303 45),Z7307,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3540,Z4679⟩⟩,⟨⟨⟨(R u78 (R u74 Z486 74) 78),(R Z5032 u103 103),(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨Z1453,Z5643,Z1453,Z1453⟩,⟨(R u49 Z2588 49),(R Z7507 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3774⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z5269 u103 103),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1723,(R (R Z5791 u102 102) u103 103),Z1723,Z1723⟩,⟨Z2853,(R Z7712 u44 44),Z2853,Z2853⟩,Z4260⟩,⟨⟨(R Z1037 u88 88),(R Z5398 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z2089 45),(R Z6829 u68 68),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3317,Z4498⟩,⟨⟨Z1322,Z5522,Z1322,Z1322⟩,⟨(R u45 Z2386 45),Z7393,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3575,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4966,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1380,(R (R Z5551 u102 102) u103 103),Z1380,Z1380⟩,⟨(R u104 Z2478 104),(R (R Z7430 u80 80) u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3652⟩,⟨⟨Z545,(R Z5210 u86 86),Z545,Z545⟩,⟨(R u29 Z1502 29),(R Z5681 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2651,(R (R Z7577 u64 64) u88 88),Z2651,Z2651⟩,Z3868⟩,⟨⟨(R (R Z934 u66 66) u86 86),(R Z5317 u86 86),(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨Z1815,(R (R Z6321 u44 44) u80 80),Z1815,Z1815⟩,⟨Z2946,(R Z7768 u64 64),Z2946,Z2946⟩,(R Z4330 u86 86)⟩,⟨⟨Z1149,(R Z5439 u86 86),Z1149,Z1149⟩,⟨Z2218,(R (R Z7069 u71 71) u80 80),Z2218,Z2218⟩,Z3425,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4986,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,Z5588,Z1412,Z1412⟩,⟨(R u113 Z2518 113),(R (R Z7454 u44 44) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3706⟩,⟨⟨Z565,Z5229,Z565,Z565⟩,⟨(R u93 Z1590 93),(R (R Z5718 u102 102) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2750,(R (R Z7642 u64 64) u88 88),Z2750,Z2750⟩,Z4080⟩,⟨⟨Z986,Z5346,Z986,Z986⟩,⟨(R u104 Z1861 104),(R (R Z6772 u44 44) u68 68),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z3045,(R (R Z7829 u44 44) u64 64),Z3045,Z3045⟩,Z4379⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R Z5465 u86 86) u103 103),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2277,(R (R Z7130 u44 44) u71 71),Z2277,Z2277⟩,Z3503,(R Z4627 u103 103)⟩⟩,⟨⟨⟨Z320,Z5008,Z320,Z320⟩,⟨(R u60 Z1429 60),Z5612,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2554 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3756⟩,⟨⟨Z729,(R Z5251 u106 106),Z729,Z729⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5756 u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2817,(R (R Z7677 u64 64) u88 88),Z2817,Z2817⟩,Z4211⟩,⟨⟨Z1003,(R Z5375 u106 106),Z1003,Z1003⟩,⟨Z1995,(R (R Z6805 u64 64) u68 68),Z1995,Z1995⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4452⟩,⟨⟨(R u29 Z1260 29),(R Z5494 u86 86),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7318,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3546,Z4923⟩⟩,⟨⟨⟨Z512,Z5043,Z512,Z512⟩,⟨(R Z1463 u124 124),(R Z5656 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2602 113),Z7512,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3803⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5277 u102 102) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R Z5802 u102 102),Z1731,Z1731⟩,⟨(R (R Z2865 u40 40) u64 64),Z7728,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,(R Z4282 u103 103)⟩,⟨⟨Z1042,Z5408,Z1042,Z1042⟩,⟨(R u109 Z2122 109),(R Z6835 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3325,Z4516⟩,⟨⟨(R Z1332 u10 10),Z5526,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7400 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3593,(R Z4943 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4970 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1384,(R Z5555 u102 102),Z1384,Z1384⟩,⟨(R u113 Z2506 113),(R Z7438 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩,⟨⟨Z550,(R (R Z5214 u86 86) u103 103),Z550,Z550⟩,⟨(R u29 Z1555 29),(R Z5688 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2676 u124 124),(R Z7604 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3882⟩,⟨⟨Z959,Z5329,Z959,Z959⟩,⟨Z1822,Z6533,Z1822,Z1822⟩,⟨(R Z2971 u62 62),(R (R Z7781 u44 44) u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩,(R (R Z4343 u86 86) u106 106)⟩,⟨⟨Z1160,(R (R Z5446 u86 86) u103 103),Z1160,Z1160⟩,⟨Z2223,(R (R Z7080 u71 71) u80 80),Z2223,Z2223⟩,Z3462,Z4572⟩⟩,⟨⟨⟨Z161,(R Z4993 u102 102),Z161,Z161⟩,⟨Z1416,Z5592,Z1416,Z1416⟩,⟨(R u49 Z2525 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3712⟩,⟨⟨Z582,Z5236,Z582,Z582⟩,⟨Z1611,(R (R Z5725 u103 103) u106 106),Z1611,Z1611⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z7651 u64 64) u88 88),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,(R Z4095 u106 106)⟩,⟨⟨Z991,(R Z5355 u103 103),Z991,Z991⟩,⟨(R u45 Z1879 45),(R (R Z6783 u68 68) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7838,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,(R Z4390 u103 103)⟩,⟨⟨Z1205,(R Z5469 u86 86),Z1205,Z1205⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7154 u44 44) u71 71),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3527,(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R Z325 u8 8),Z5017,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1440,(R Z5619 u102 102),Z1440,Z1440⟩,⟨(R u113 Z2558 113),Z7490,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3761⟩,⟨⟨(R (R (R Z771 u71 71) u77 77) u80 80),Z5258,(R (R (R Z771 u71 71) u77 77) u80 80),(R (R (R Z771 u71 71) u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5763 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2836 u103 103),(R (R Z7684 u64 64) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4223 u103 103)⟩,⟨⟨Z1007,(R (R Z5382 u102 102) u103 103),Z1007,Z1007⟩,⟨(R Z2001 u40 40),(R Z6812 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4483 u103 103)⟩,⟨⟨(R u93 Z1281 93),Z5510,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z7349,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,Z3563,Z4927⟩⟩,⟨⟨⟨Z518,Z5195,Z518,Z518⟩,⟨(R u29 Z1469 29),(R Z5663 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2612 113),Z7520,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3828⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5281 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R Z5819 u103 103) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨(R u104 Z2869 104),Z7739,(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z4294⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (R Z5422 u86 86) u102 102),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R (R Z2158 u10 10) u44 44),(R (R Z6855 u64 64) u68 68),(R (R Z2158 u10 10) u44 44),(R (R Z2158 u10 10) u44 44)⟩,Z3339,(R Z4524 u103 103)⟩,⟨⟨(R u74 Z1347 74),(R Z5533 u102 102),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u109 Z2412 109),(R Z7407 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3614,Z4948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4956 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1360,Z5538,Z1360,Z1360⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7417 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3619⟩,⟨⟨Z534,(R Z5200 u103 103),Z534,Z534⟩,⟨(R u29 Z1477 29),Z5668,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2628,Z7555,Z2628,Z2628⟩,Z3854⟩,⟨⟨Z900,(R Z5293 u106 106),Z900,Z900⟩,⟨Z1788,Z5853,Z1788,Z1788⟩,⟨(R u104 Z2883 104),(R (R Z7753 u44 44) u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩,(R Z4313 u86 86)⟩,⟨⟨(R Z1116 u6 6),(R Z5432 u86 86),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z2203,(R (R Z6873 u64 64) u68 68),Z2203,Z2203⟩,Z3359,Z4538⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4975,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1395,(R Z5566 u106 106),Z1395,Z1395⟩,⟨(R u113 Z2511 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3679⟩,⟨⟨Z557,Z5222,Z557,Z557⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5708 u102 102),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2713 113),Z7628,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4055⟩,⟨⟨Z971,Z5336,Z971,Z971⟩,⟨Z1846,Z6693,Z1846,Z1846⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7793 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,(R Z4353 u86 86)⟩,⟨⟨Z1172,(R Z5454 u86 86),Z1172,Z1172⟩,⟨Z2232,(R (R Z7100 u44 44) u71 71),Z2232,Z2232⟩,Z3471,(R (R Z4596 u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4998,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u60 Z1422 60),(R Z5600 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u49 Z2531 49),(R (R (R Z7473 u44 44) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3719⟩,⟨⟨(R u74 Z595 74),Z5241,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R Z1628 u64 64),(R Z5733 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u63 Z2796 63),(R (R Z7668 u44 44) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4108⟩,⟨⟨Z996,(R Z5365 u103 103),Z996,Z996⟩,⟨(R (R Z1946 u6 6) u40 40),(R (R Z6791 u68 68) u80 80),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7848 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,Z4405⟩,⟨⟨Z1214,(R (R Z5477 u86 86) u102 102),Z1214,Z1214⟩,⟨(R u45 Z2299 45),(R (R Z7300 u44 44) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3534,Z4675⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5025 u102 102),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1447,(R Z5634 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2579 49),(R Z7501 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩,⟨⟨Z784,Z5263,Z784,Z784⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5779,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2841,(R Z7696 u64 64),Z2841,Z2841⟩,Z4239⟩,⟨⟨Z1024,(R Z5392 u103 103),Z1024,Z1024⟩,⟨(R u104 (R (R Z2077 u102 102) u103 103) 104),(R (R (R Z6822 u44 44) u68 68) u88 88),(R u104 (R (R Z2077 u102 102) u103 103) 104),(R u104 (R (R Z2077 u102 102) u103 103) 104)⟩,(R u126 Z3305 126),Z4495⟩,⟨⟨Z1304,Z5515,Z1304,Z1304⟩,⟨(R u45 Z2383 45),(R (R Z7382 u44 44) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3570,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4960 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1369,Z5545,Z1369,Z1369⟩,⟨(R u104 Z2466 104),(R (R (R Z7427 u44 44) u80 80) u88 88),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3641⟩,⟨⟨Z542,Z5204,Z542,Z542⟩,⟨(R u93 Z1493 93),(R Z5675 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2645 60),(R (R Z7571 u44 44) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3861⟩,⟨⟨(R (R Z930 u66 66) u86 86),Z5303,(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨(R Z1812 u103 103),(R (R Z6301 u80 80) u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2927 113),(R Z7762 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4322 u86 86)⟩,⟨⟨(R Z1120 u6 6),(R (R Z5436 u86 86) u106 106),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R Z2212 u44 44),(R Z7064 u71 71),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3386,(R Z4556 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4982 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1409,Z5573,Z1409,Z1409⟩,⟨(R u113 Z2515 113),(R Z7449 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3699⟩,⟨⟨Z561,(R Z5226 u102 102),Z561,Z561⟩,⟨(R u93 Z1580 93),Z5712,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2734,(R Z7637 u88 88),Z2734,Z2734⟩,(R Z4062 u86 86)⟩,⟨⟨Z981,(R Z5343 u102 102),Z981,Z981⟩,⟨(R u104 Z1855 104),(R (R Z6739 u68 68) u71 71),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u60 Z3009 60),(R (R Z7822 u44 44) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4374⟩,⟨⟨(R Z1196 u88 88),(R Z5458 u86 86),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2240,(R (R (R Z7111 u44 44) u71 71) u88 88),Z2240,Z2240⟩,Z3495,(R Z4604 u102 102)⟩⟩,⟨⟨⟨Z315,(R Z5005 u106 106),Z315,Z315⟩,⟨(R u60 Z1426 60),(R Z5608 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2551 113),(R Z7479 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3737⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5248,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1632 u64 64),Z5743,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u63 Z2804 63),(R Z7673 u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩,(R Z4195 u86 86)⟩,⟨⟨Z1000,Z5369,Z1000,Z1000⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z6795 u68 68),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,(R u126 Z3195 126),(R Z4443 u106 106)⟩,⟨⟨(R Z1226 u8 8),(R (R Z5484 u86 86) u103 103),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 Z2305 45),(R Z7308 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3542,Z4696⟩⟩,⟨⟨⟨(R u78 (R u74 Z491 74) 78),(R Z5037 u106 106),(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨Z1456,Z5653,Z1456,Z1456⟩,⟨(R u49 Z2589 49),(R Z7508 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3793⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5270 u106 106),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1725,(R (R Z5792 u102 102) u103 103),Z1725,Z1725⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7716 u44 44),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z4266⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5399 u106 106),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u45 Z2090 45),(R Z6830 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3318,Z4499⟩,⟨⟨(R Z1328 u10 10),(R Z5523 u102 102),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u45 Z2393 45),(R Z7397 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3578,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4967,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1381,(R (R Z5552 u102 102) u106 106),Z1381,Z1381⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7432 u80 80) u88 88),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3654⟩,⟨⟨Z546,(R Z5211 u86 86),Z546,Z546⟩,⟨(R u29 Z1505 29),(R Z5682 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2661,Z7582,Z2661,Z2661⟩,Z3875⟩,⟨⟨Z936,(R (R Z5320 u86 86) u106 106),Z936,Z936⟩,⟨(R Z1817 u103 103),(R Z6333 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 Z2949 60),(R Z7776 u44 44),(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z4332 u86 86)⟩,⟨⟨Z1154,(R Z5443 u86 86),Z1154,Z1154⟩,⟨Z2219,(R (R (R Z7070 u71 71) u80 80) u88 88),Z2219,Z2219⟩,Z3434,Z4566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4987,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,(R Z5589 u102 102),Z1413,Z1413⟩,⟨(R u113 Z2519 113),(R Z7455 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3707⟩,⟨⟨Z570,Z5230,Z570,Z570⟩,⟨(R u93 Z1591 93),(R Z5719 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2753,(R Z7643 u88 88),Z2753,Z2753⟩,Z4084⟩,⟨⟨Z988,Z5347,Z988,Z988⟩,⟨(R Z1868 u68 68),(R Z6775 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7831 u44 44) u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,Z4383⟩,⟨⟨(R Z1200 u71 71),(R (R Z5466 u86 86) u106 106),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2286,(R Z7133 u71 71),Z2286,Z2286⟩,Z3505,(R Z4629 u103 103)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5012 u102 102),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u60 Z1431 60),Z5613,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2555 113),(R Z7486 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3758⟩,⟨⟨Z747,Z5252,Z747,Z747⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5757 u102 102),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2820,(R Z7678 u88 88),Z2820,Z2820⟩,Z4212⟩,⟨⟨Z1004,Z5376,Z1004,Z1004⟩,⟨Z1996,(R (R Z6806 u68 68) u88 88),Z1996,Z1996⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z4453⟩,⟨⟨(R u29 Z1261 29),(R Z5495 u86 86),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2318 109),Z7330,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3547,Z4924⟩⟩,⟨⟨⟨Z513,Z5047,Z513,Z513⟩,⟨(R Z1464 u124 124),Z5657,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2603 113),Z7513,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5278 u102 102) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R Z5803 u102 102),Z1735,Z1735⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7729 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,(R Z4287 u106 106)⟩,⟨⟨(R u29 Z1044 29),(R Z5418 u86 86),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2133 u106 106),(R (R Z6841 u44 44) u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3327,(R Z4519 u102 102)⟩,⟨⟨(R Z1333 u10 10),Z5527,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u45 Z2397 45),(R Z7402 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3595,(R Z4944 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4971 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1385,(R (R Z5559 u103 103) u106 106),Z1385,Z1385⟩,⟨(R u113 Z2507 113),(R Z7439 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩,⟨⟨Z551,(R (R Z5215 u86 86) u106 106),Z551,Z551⟩,⟨(R u29 Z1556 29),(R Z5689 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2679 u124 124),(R Z7614 u44 44),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3883⟩,⟨⟨Z960,Z5330,Z960,Z960⟩,⟨Z1828,(R Z6541 u44 44),Z1828,Z1828⟩,⟨(R u126 Z2979 126),(R Z7786 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩,(R Z4346 u86 86)⟩,⟨⟨Z1161,(R (R Z5447 u86 86) u106 106),Z1161,Z1161⟩,⟨Z2224,(R Z7082 u71 71),Z2224,Z2224⟩,Z3463,Z4574⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4994 u103 103),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u60 Z1417 60),Z5593,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2526 49),(R (R Z7468 u44 44) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3713⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5237,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1614,(R Z5726 u103 103),Z1614,Z1614⟩,⟨Z2787,(R (R Z7653 u44 44) u88 88),Z2787,Z2787⟩,Z4103⟩,⟨⟨Z992,Z5358,Z992,Z992⟩,⟨(R u45 Z1880 45),(R (R Z6784 u68 68) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z3051 u127 127),(R Z7839 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩,(R Z4391 u103 103)⟩,⟨⟨Z1206,(R (R (R Z5473 u86 86) u102 102) u103 103),Z1206,Z1206⟩,⟨(R Z2293 u124 124),(R (R Z7156 u44 44) u71 71),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3528,(R Z4655 u106 106)⟩⟩,⟨⟨⟨Z406,(R (R Z5021 u102 102) u103 103),Z406,Z406⟩,⟨Z1441,(R Z5620 u102 102),Z1441,Z1441⟩,⟨Z2575,(R Z7494 u44 44),Z2575,Z2575⟩,Z3762⟩,⟨⟨(R (R (R Z772 u71 71) u77 77) u80 80),(R Z5259 u102 102),(R (R (R Z772 u71 71) u77 77) u80 80),(R (R (R Z772 u71 71) u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5764 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7688,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R Z4227 u106 106)⟩,⟨⟨Z1008,(R (R Z5383 u102 102) u106 106),Z1008,Z1008⟩,⟨Z2003,(R (R Z6817 u64 64) u68 68),Z2003,Z2003⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4487 u106 106)⟩,⟨⟨(R u93 Z1286 93),Z5511,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2330 45),(R Z7355 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3564,(R Z4928 u102 102)⟩⟩,⟨⟨⟨Z519,Z5196,Z519,Z519⟩,⟨(R u29 Z1470 29),(R Z5664 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2613 113),(R Z7521 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5285 u103 103) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z5823 u103 103),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u104 Z2874 104),(R Z7740 u64 64),(R u104 Z2874 104),(R u104 Z2874 104)⟩,Z4295⟩,⟨⟨Z1096,(R (R Z5423 u86 86) u103 103),Z1096,Z1096⟩,⟨(R (R Z2159 u10 10) u44 44),(R (R Z6863 u44 44) u68 68),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,Z3351,(R Z4527 u106 106)⟩,⟨⟨Z1348,(R Z5534 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2421 109),(R Z7409 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3615,(R Z4952 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4957 u86 86) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1362,(R Z5542 u102 102),Z1362,Z1362⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z7419 u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3620⟩,⟨⟨Z536,(R Z5201 u106 106),Z536,Z536⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5672 u102 102) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2633 60),Z7559,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3858⟩,⟨⟨Z901,(R Z5294 u106 106),Z901,Z901⟩,⟨Z1789,(R Z5989 u68 68),Z1789,Z1789⟩,⟨(R u49 Z2907 49),Z7757,(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R Z4314 u86 86)⟩,⟨⟨Z1117,(R Z5433 u86 86),Z1117,Z1117⟩,⟨Z2209,(R Z6876 u68 68),Z2209,Z2209⟩,Z3382,Z4539⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4979,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1396,(R Z5567 u106 106),Z1396,Z1396⟩,⟨(R u113 Z2512 113),(R Z7444 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3680⟩,⟨⟨Z558,Z5223,Z558,Z558⟩,⟨(R u29 Z1567 29),(R Z5709 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2714 113),(R Z7629 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4056⟩,⟨⟨Z972,Z5340,Z972,Z972⟩,⟨(R u104 Z1849 104),(R Z6697 u64 64),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7818 u44 44),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩,(R Z4354 u86 86)⟩,⟨⟨Z1187,(R (R Z5455 u86 86) u102 102),Z1187,Z1187⟩,⟨Z2235,(R Z7101 u71 71),Z2235,Z2235⟩,Z3472,(R Z4599 u102 102)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5002,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u60 Z1423 60),(R Z5601 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u49 Z2532 49),(R Z7475 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3722⟩,⟨⟨(R u74 Z607 74),Z5242,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1629 u64 64),(R Z5734 u106 106),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2797,(R (R Z7669 u44 44) u88 88),Z2797,Z2797⟩,Z4190⟩,⟨⟨Z997,(R Z5366 u106 106),Z997,Z997⟩,⟨(R (R Z1947 u6 6) u40 40),(R (R (R Z6792 u64 64) u68 68) u80 80),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4406⟩,⟨⟨Z1216,(R (R (R Z5481 u86 86) u103 103) u106 106),Z1216,Z1216⟩,⟨(R u45 Z2301 45),(R Z7303 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3536,Z4676⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5030 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1450,Z5638,Z1450,Z1450⟩,⟨(R u49 Z2586 49),(R (R Z7505 u44 44) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3771⟩,⟨⟨Z787,Z5264,Z787,Z787⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5789 u102 102) u103 103) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2844,(R Z7698 u44 44),Z2844,Z2844⟩,(R Z4254 u86 86)⟩,⟨⟨Z1030,(R Z5393 u103 103),Z1030,Z1030⟩,⟨Z2083,(R (R Z6823 u68 68) u88 88),Z2083,Z2083⟩,(R u126 Z3306 126),Z4496⟩,⟨⟨Z1307,Z5516,Z1307,Z1307⟩,⟨(R u45 Z2384 45),Z7386,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3572,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4961 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1370,Z5546,Z1370,Z1370⟩,⟨Z2467,(R (R Z7428 u80 80) u88 88),Z2467,Z2467⟩,Z3642⟩,⟨⟨Z543,(R Z5208 u86 86),Z543,Z543⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z5676 u102 102),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R u60 Z2646 60),(R Z7572 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3864⟩,⟨⟨(R Z931 u86 86),(R Z5313 u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R Z1813 u103 103),(R Z6309 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2928 113),Z7764,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4326 u86 86)⟩,⟨⟨(R Z1121 u6 6),(R Z5437 u86 86),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z2214 u44 44),(R Z7066 u71 71),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3422,(R Z4559 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4983 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1410,Z5577,Z1410,Z1410⟩,⟨(R u113 Z2516 113),(R Z7451 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3703⟩,⟨⟨Z562,(R Z5227 u103 103),Z562,Z562⟩,⟨(R u93 Z1581 93),Z5713,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2744,(R Z7639 u88 88),Z2744,Z2744⟩,Z4065⟩,⟨⟨Z983,(R Z5344 u103 103),Z983,Z983⟩,⟨(R u104 Z1856 104),(R (R (R Z6741 u44 44) u68 68) u71 71),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z3018 63),(R Z7823 u44 44),(R u63 Z3018 63),(R u63 Z3018 63)⟩,Z4377⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R Z5459 u86 86),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2273,(R (R Z7116 u71 71) u88 88),Z2273,Z2273⟩,Z3498,(R Z4607 u102 102)⟩⟩,⟨⟨⟨Z317,Z5006,Z317,Z317⟩,⟨Z1427,(R Z5609 u103 103),Z1427,Z1427⟩,⟨(R u113 Z2552 113),(R Z7481 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3738⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5249 u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1639,(R (R Z5753 u102 102) u103 103),Z1639,Z1639⟩,⟨(R u63 Z2805 63),(R Z7674 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z4198⟩,⟨⟨Z1001,(R Z5373 u102 102),Z1001,Z1001⟩,⟨Z1989,(R (R Z6799 u44 44) u68 68),Z1989,Z1989⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126),Z4447⟩,⟨⟨Z1254,(R (R Z5489 u86 86) u106 106),Z1254,Z1254⟩,⟨(R u45 Z2306 45),Z7309,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3543,Z4921⟩⟩,⟨⟨⟨(R u78 (R u74 Z497 74) 78),(R Z5038 u106 106),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R Z1461 u124 124),(R Z5654 u102 102),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2590 49),(R Z7510 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3799⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z5272,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1729,(R (R Z5796 u102 102) u106 106),Z1729,Z1729⟩,⟨(R Z2862 u64 64),(R (R Z7717 u44 44) u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4270⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5403,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2107,(R (R Z6832 u44 44) u68 68),Z2107,Z2107⟩,Z3319,Z4514⟩,⟨⟨Z1329,(R Z5524 u103 103),Z1329,Z1329⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7398 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3589,Z4941⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4968,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1382,(R Z5553 u102 102),Z1382,Z1382⟩,⟨(R u49 Z2492 49),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3656⟩,⟨⟨Z547,(R Z5212 u86 86),Z547,Z547⟩,⟨Z1553,(R Z5683 u103 103),Z1553,Z1553⟩,⟨Z2667,Z7586,Z2667,Z2667⟩,Z3880⟩,⟨⟨Z941,(R Z5322 u86 86),Z941,Z941⟩,⟨Z1818,(R Z6341 u80 80),Z1818,Z1818⟩,⟨(R u60 Z2961 60),(R Z7777 u44 44),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R (R Z4338 u86 86) u103 103)⟩,⟨⟨Z1155,(R Z5444 u86 86),Z1155,Z1155⟩,⟨Z2220,(R (R (R Z7075 u44 44) u71 71) u80 80),Z2220,Z2220⟩,Z3437,Z4568⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4991,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1414,(R Z5590 u103 103),Z1414,Z1414⟩,⟨(R u113 Z2521 113),(R Z7457 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3708⟩,⟨⟨Z571,Z5231,Z571,Z571⟩,⟨(R u93 Z1593 93),(R Z5720 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u126 Z2762 126),(R (R Z7645 u44 44) u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R Z4087 u102 102)⟩,⟨⟨Z989,Z5353,Z989,Z989⟩,⟨Z1871,(R (R Z6779 u68 68) u80 80),Z1871,Z1871⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7832 u44 44) u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R Z4386 u102 102)⟩,⟨⟨Z1202,(R Z5467 u86 86),Z1202,Z1202⟩,⟨(R Z2290 u106 106),(R Z7141 u71 71),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3508,(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5013 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u60 Z1432 60),(R (R Z5617 u102 102) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2556 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3759⟩,⟨⟨Z748,Z5253,Z748,Z748⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R Z5761 u103 103) u106 106),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7680 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4215⟩,⟨⟨Z1005,Z5377,Z1005,Z1005⟩,⟨(R Z1998 u40 40),(R Z6807 u68 68),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z4471⟩,⟨⟨(R u29 Z1267 29),(R Z5499 u86 86),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2319 109),(R Z7341 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3555,Z4925⟩⟩,⟨⟨⟨Z516,(R Z5193 u86 86),Z516,Z516⟩,⟨(R Z1465 u124 124),Z5658,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2604 113),Z7516,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5279 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R Z5807 u102 102),Z1736,Z1736⟩,⟨Z2867,(R Z7732 u64 64),Z2867,Z2867⟩,Z4290⟩,⟨⟨(R u29 Z1050 29),(R Z5419 u86 86),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2144,(R (R Z6847 u64 64) u68 68),Z2144,Z2144⟩,Z3333,(R Z4521 u103 103)⟩,⟨⟨(R u74 Z1336 74),Z5528,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7404 u44 44) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3596,Z4946⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4972 u106 106),Z88,Z88⟩,⟨Z1388,(R Z5560 u103 103),Z1388,Z1388⟩,⟨(R u113 Z2508 113),(R Z7440 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3674⟩,⟨⟨Z554,(R Z5216 u86 86),Z554,Z554⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5693,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2680 u124 124),(R Z7615 u44 44),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3884⟩,⟨⟨Z967,(R Z5331 u102 102),Z967,Z967⟩,⟨Z1834,(R Z6565 u64 64),Z1834,Z1834⟩,⟨(R u126 Z2990 126),Z7789,(R u126 Z2990 126),(R u126 Z2990 126)⟩,(R Z4350 u86 86)⟩,⟨⟨Z1165,(R Z5448 u86 86),Z1165,Z1165⟩,⟨Z2225,(R Z7084 u71 71),Z2225,Z2225⟩,Z3464,Z4576⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4995 u106 106),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1419,Z5594,Z1419,Z1419⟩,⟨(R u49 Z2528 49),(R (R Z7469 u44 44) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3715⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z5238 u102 102),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1620,(R Z5727 u103 103),Z1620,Z1620⟩,⟨(R u63 Z2789 63),(R Z7654 u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z4104⟩,⟨⟨Z993,Z5359,Z993,Z993⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z6786 u44 44) u68 68) u80 80),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R u60 Z3054 60),Z7844,(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4401⟩,⟨⟨Z1208,(R (R (R Z5474 u86 86) u102 102) u106 106),Z1208,Z1208⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7165 u71 71),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3530,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R Z5022 u102 102) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1442,(R Z5621 u102 102),Z1442,Z1442⟩,⟨(R u49 Z2576 49),Z7495,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3763⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5260 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5769 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7691,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4231⟩,⟨⟨Z1009,(R Z5385 u102 102),Z1009,Z1009⟩,⟨(R u104 (R u72 Z2074 72) 104),(R (R Z6818 u68 68) u88 88),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4489⟩,⟨⟨(R u93 Z1287 93),(R Z5512 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2331 45),(R Z7377 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3566,(R Z4929 u103 103)⟩⟩,⟨⟨⟨Z521,Z5197,Z521,Z521⟩,⟨(R u29 Z1473 29),(R Z5665 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2614 113),(R Z7532 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z5828 u103 103),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2877,(R Z7748 u44 44),Z2877,Z2877⟩,Z4296⟩,⟨⟨Z1099,(R (R Z5424 u86 86) u106 106),Z1099,Z1099⟩,⟨(R (R Z2160 u10 10) u44 44),(R (R Z6864 u44 44) u68 68),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,Z3352,Z4535⟩,⟨⟨(R u74 Z1349 74),(R Z5535 u106 106),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7410 u64 64) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3616,(R Z4953 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4958 u86 86) u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1363,(R Z5543 u103 103),Z1363,Z1363⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z7421 u80 80),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3633⟩,⟨⟨Z537,Z5202,Z537,Z537⟩,⟨(R u93 Z1489 93),(R (R Z5673 u102 102) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2639 60),(R Z7563 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3859⟩,⟨⟨Z906,Z5298,Z906,Z906⟩,⟨Z1800,(R Z5993 u68 68),Z1800,Z1800⟩,⟨(R u49 Z2908 49),(R Z7758 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R Z4318 u86 86)⟩,⟨⟨(R Z1118 u6 6),(R (R Z5434 u86 86) u102 102),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨(R Z2210 u44 44),(R (R Z6877 u64 64) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3384,Z4540⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4980,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1407,(R Z5568 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2513 113),(R (R Z7446 u44 44) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩,⟨⟨Z559,Z5224,Z559,Z559⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5710 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2719 113),(R Z7633 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4058⟩,⟨⟨Z979,Z5341,Z979,Z979⟩,⟨(R u104 Z1850 104),(R (R Z6734 u68 68) u71 71),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7819 u44 44),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,(R Z4355 u86 86)⟩,⟨⟨Z1192,(R (R Z5456 u86 86) u103 103),Z1192,Z1192⟩,⟨Z2238,(R Z7103 u71 71),Z2238,Z2238⟩,Z3488,(R Z4602 u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5003 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1424,Z5603,Z1424,Z1424⟩,⟨(R u113 Z2549 113),(R Z7477 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3733⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z5243,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R Z1630 u64 64),Z5738,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2801 63),(R (R Z7671 u44 44) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z4192⟩,⟨⟨Z998,Z5367,Z998,Z998⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z6793 u68 68),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64),Z4407⟩,⟨⟨Z1219,(R (R Z5482 u86 86) u103 103),Z1219,Z1219⟩,⟨(R u45 Z2302 45),(R Z7305 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3538,Z4677⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5031 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1451,Z5639,Z1451,Z1451⟩,⟨(R u49 Z2587 49),(R Z7506 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3773⟩,⟨⟨Z796,(R Z5268 u102 102),Z796,Z796⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5790 u102 102) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2847,Z7699,Z2847,Z2847⟩,Z4258⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z5397 u106 106),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3315 u124 124) u127 127),Z4497⟩,⟨⟨Z1309,Z5521,Z1309,Z1309⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7390,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3574,(R Z4937 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4962 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1375,Z5547,Z1375,Z1375⟩,⟨(R u104 Z2469 104),(R (R Z7429 u80 80) u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3649⟩,⟨⟨Z544,(R Z5209 u86 86),Z544,Z544⟩,⟨(R u29 Z1501 29),(R (R Z5680 u103 103) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2648 60),(R Z7576 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3866⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z5315 u86 86),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R Z1814 u103 103),(R Z6313 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2942 u125 125),(R Z7765 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩,(R Z4327 u86 86)⟩,⟨⟨Z1148,(R Z5438 u86 86),Z1148,Z1148⟩,⟨Z2217,(R (R Z7068 u71 71) u80 80),Z2217,Z2217⟩,Z3424,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4985,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,Z5587,Z1411,Z1411⟩,⟨(R u113 Z2517 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3704⟩,⟨⟨Z563,(R Z5228 u106 106),Z563,Z563⟩,⟨(R u93 Z1582 93),(R (R Z5717 u102 102) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2746,(R Z7641 u88 88),Z2746,Z2746⟩,Z4066⟩,⟨⟨Z984,(R Z5345 u106 106),Z984,Z984⟩,⟨Z1858,(R (R Z6742 u68 68) u71 71),Z1858,Z1858⟩,⟨Z3041,(R Z7825 u44 44),Z3041,Z3041⟩,Z4378⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R (R Z5464 u86 86) u102 102),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2275,(R (R (R Z7117 u64 64) u71 71) u88 88),Z2275,Z2275⟩,Z3500,(R (R Z4623 u103 103) u106 106)⟩⟩,⟨⟨⟨Z318,Z5007,Z318,Z318⟩,⟨(R u60 Z1428 60),(R Z5610 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2553 113),(R Z7484 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3739⟩,⟨⟨Z724,(R Z5250 u103 103),Z724,Z724⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R Z5754 u102 102) u106 106),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u63 Z2807 63),(R Z7676 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4209⟩,⟨⟨Z1002,(R Z5374 u103 103),Z1002,Z1002⟩,⟨Z1990,(R Z6804 u68 68),Z1990,Z1990⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126),Z4451⟩,⟨⟨(R u29 Z1255 29),(R (R Z5490 u86 86) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2308 45),Z7314,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3545,(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),Z5042,(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,⟨(R Z1462 u124 124),(R Z5655 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2591 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5273,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,(R (R Z5798 u102 102) u106 106),Z1730,Z1730⟩,⟨(R (R Z2864 u40 40) u64 64),Z7725,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,(R Z4278 u102 102)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5404,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u109 Z2121 109),(R Z6833 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3320,Z4515⟩,⟨⟨(R Z1330 u10 10),(R Z5525 u106 106),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u45 Z2395 45),(R (R Z7399 u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3591,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4969,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1383,(R Z5554 u102 102),Z1383,Z1383⟩,⟨(R u49 Z2505 49),(R (R Z7437 u44 44) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3658⟩,⟨⟨Z548,(R (R Z5213 u86 86) u102 102),Z548,Z548⟩,⟨(R u29 Z1554 29),(R Z5687 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2675 u124 124),(R Z7598 u44 44),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3881⟩,⟨⟨Z957,Z5327,Z957,Z957⟩,⟨Z1821,(R Z6485 u88 88),Z1821,Z1821⟩,⟨(R u60 Z2962 60),(R Z7778 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4339 u86 86) u103 103)⟩,⟨⟨Z1158,(R (R Z5445 u86 86) u102 102),Z1158,Z1158⟩,⟨Z2222,(R (R Z7078 u71 71) u80 80),Z2222,Z2222⟩,Z3460,Z4570⟩⟩,⟨⟨⟨Z156,Z4992,Z156,Z156⟩,⟨Z1415,(R Z5591 u106 106),Z1415,Z1415⟩,⟨Z2522,(R Z7459 u80 80),Z2522,Z2522⟩,Z3710⟩,⟨⟨Z573,Z5235,Z573,Z573⟩,⟨Z1606,(R Z5721 u102 102),Z1606,Z1606⟩,⟨(R u126 Z2771 126),(R Z7646 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R Z4092 u103 103)⟩,⟨⟨Z990,(R Z5354 u102 102),Z990,Z990⟩,⟨(R u45 Z1873 45),(R (R Z6782 u68 68) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7835,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R Z4387 u102 102)⟩,⟨⟨Z1203,(R Z5468 u86 86),Z1203,Z1203⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7152 u44 44) u71 71),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3512,(R Z4633 u103 103)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5016,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u60 Z1433 60),(R (R Z5618 u102 102) u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2557 113),(R Z7489 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3760⟩,⟨⟨Z750,Z5254,Z750,Z750⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R Z5762 u103 103),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R Z2835 u127 127),(R Z7683 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R Z4219 u102 102)⟩,⟨⟨Z1006,Z5378,Z1006,Z1006⟩,⟨(R Z1999 u40 40),(R (R Z6811 u44 44) u68 68),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4479 u102 102)⟩,⟨⟨Z1278,Z5509,Z1278,Z1278⟩,⟨(R u109 Z2322 109),(R Z7346 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3561,Z4926⟩⟩,⟨⟨⟨Z517,Z5194,Z517,Z517⟩,⟨(R u29 Z1468 29),Z5659,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2605 113),Z7519,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5280 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5818 u103 103) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2868,(R Z7734 u44 44),Z2868,Z2868⟩,Z4293⟩,⟨⟨(R u93 Z1083 93),(R Z5421 u86 86),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2157 u44 44),(R (R Z6849 u44 44) u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3335,(R Z4523 u103 103)⟩,⟨⟨(R u74 Z1343 74),Z5532,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u109 Z2409 109),(R Z7405 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3613,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4973,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1391,(R Z5561 u103 103),Z1391,Z1391⟩,⟨(R u113 Z2509 113),(R Z7441 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩,⟨⟨Z555,(R Z5217 u86 86),Z555,Z555⟩,⟨(R u29 Z1564 29),Z5694,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2705 u61 61),(R (R Z7617 u44 44) u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3885⟩,⟨⟨Z968,(R Z5332 u103 103),Z968,Z968⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6637 u44 44),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7790 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,(R Z4351 u86 86)⟩,⟨⟨Z1167,(R Z5449 u86 86),Z1167,Z1167⟩,⟨Z2229,(R Z7089 u71 71),Z2229,Z2229⟩,Z3465,(R (R Z4591 u102 102) u103 103)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4996,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u60 Z1420 60),Z5598,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2529 49),(R (R Z7470 u44 44) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3716⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z5239 u103 103),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1623,(R Z5728 u103 103),Z1623,Z1623⟩,⟨(R u63 Z2792 63),(R (R Z7659 u64 64) u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z4105⟩,⟨⟨Z994,Z5363,Z994,Z994⟩,⟨Z1930,(R (R Z6787 u68 68) u80 80),Z1930,Z1930⟩,⟨(R u60 Z3061 60),(R Z7845 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩,Z4402⟩,⟨⟨Z1210,(R (R Z5475 u86 86) u102 102),Z1210,Z1210⟩,⟨(R u45 Z2297 45),(R Z7168 u71 71),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3531,(R Z4657 u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5023 u102 102),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1444,(R Z5627 u103 103),Z1444,Z1444⟩,⟨(R u49 Z2577 49),Z7499,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3764⟩,⟨⟨(R (R (R Z774 u71 71) u77 77) u80 80),(R Z5261 u106 106),(R (R (R Z774 u71 71) u77 77) u80 80),(R (R (R Z774 u71 71) u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5770 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7692,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4235⟩,⟨⟨Z1011,(R Z5386 u102 102),Z1011,Z1011⟩,⟨(R u104 (R u72 Z2075 72) 104),(R (R Z6819 u68 68) u88 88),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,(R u63 (R Z3237 u61 61) 63),Z4491⟩,⟨⟨(R u93 Z1292 93),(R Z5513 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2334 45),(R Z7379 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3568,(R Z4930 u106 106)⟩⟩,⟨⟨⟨Z522,Z5198,Z522,Z522⟩,⟨(R u29 Z1474 29),Z5666,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2616 113),(R Z7546 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3831⟩,⟨⟨Z883,(R Z5287 u103 103),Z883,Z883⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),(R Z5839 u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨(R u104 Z2878 104),(R Z7749 u44 44),(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z4298⟩,⟨⟨Z1102,(R Z5425 u86 86),Z1102,Z1102⟩,⟨(R (R Z2162 u10 10) u44 44),(R (R Z6865 u44 44) u68 68),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,Z3353,Z4536⟩,⟨⟨(R u74 Z1353 74),Z5536,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2435,(R (R Z7411 u80 80) u88 88),Z2435,Z2435⟩,Z3617,(R Z4954 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24035 ok24035)
