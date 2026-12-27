import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s38900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 6789149506826970382372) (lf 57349)) (node (lf 1302683) (lf 8264825971336519286800) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 7895990184446622285868) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 1130533261190987832) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 4899086345) (lf 3244369) (lf 936849883469054008) (lf 4899086345)) (node (lf 2617548809) (lf 116557896908816) (lf 2617548809) (lf 2617548809)) (node (lf 118210990497927) (lf 9371900848231422787630) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 7231871349203642138632) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 3539325) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 9371846792941266337816) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513262256791027728) (lf 7896161336625625464904) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17248886961) (lf 17181032462) (lf 17248886961) (lf 17248886961))) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 123155772080156) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106505241) (lf 1130511268676403222) (lf 48934106505241) (lf 48934106505241)) (node (lf 135256306679992) (lf 11812519974) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1335431) (lf 3326251) (lf 1153049058962374692) (lf 1335431)) (node (lf 10551816850382935736334) (lf 7379409277394614468624) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 7379562415175108132908) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1130531063107223622) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3539291) (lf 936857580050448454) (lf 1006739467)) (node (lf 3020251147) (lf 8264843990133075312664) (lf 3020251147) (lf 3020251147)) (node (lf 48933703852101) (lf 8265042163909842763828) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 7305739390291907379208) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 734173610880778264) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702673) (lf 86871887822876) (lf 11879702673) (lf 11879702673)) (node (lf 16309215443) (lf 1130480481410842632) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 17181081620) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 900825483422752832) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543157) (lf 8264916051025648255006) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 16845946950) (lf 1810635) (lf 1810635)) (node (lf 140204310257855) (lf 15839133804) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 8560226090190170095654) (lf 11074084997)) (node (lf 1351843) (lf 783705503623921680) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151792) (lf 9371900847131911159852) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 792710509358055432) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068316684945203691532) (lf 9371720692151699734552) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 1144019866924613686) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648378493627318318) (lf 1153035862943596552) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 783712100693688348) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 1130537656016338952) (lf 134705007206549) (lf 134705007206549)) (node (lf 134705544077493) (lf 17181098006) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963857191877664914) (lf 963880284506996808) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11584834534455200006170) (lf 864777994169139230) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 2097403) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79187223900077411688054791) (lf 3178821) (lf 1044942877501489220) (lf 79187223900077411688054791)) (node (lf 1026919682161262724) (lf 900799095143579664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907571875973) (lf 1144009971319881774) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 107761266884616) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 900803493190090776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027382927) (lf 8265042170506912530496) (lf 14027382927) (lf 14027382927)) (node (lf 17114718383) (lf 17181016076) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465157) (lf 1008895937332641822) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 10469425180) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 1130485979774369812) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 140749300744214) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573028832560988168) (lf 1144030862041055267) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150015983770) (lf 8265042151815214858270) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 1130537658029604902) (lf 1843423) (lf 1843423)) (node (lf 3162383) (lf 16375513176) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 828759099465728036) (lf 155659)) (node (lf 10478020865789331144716) (lf 6641530507245635469328) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 7379508371979579588652) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 140754334187576) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110510650499207) (lf 3490133) (lf 140749837107256) (lf 110510650499207)) (node (lf 7046750217) (lf 7896161305839299887120) (lf 7046750217) (lf 7046750217)) (node (lf 8486466154191170060422) (lf 864790088797044788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059760200) (lf 1153012773199069192) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480967) (lf 3441023) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 139648178307096) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843409) (lf 9371909869724328706120) (lf 1843409) (lf 1843409)) (node (lf 1153052362330144944) (lf 1044931880103510030) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 6641530511650192507012) (lf 105564055535670) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 9371900838335818137628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287234073) (lf 11006148635) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056435) (lf 11140792358) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3359023) (lf 96768164036646) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 8264852992934283558928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019871287591070) (lf 8265006130714777223212) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892547) (lf 138004279394392) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3440993) (lf 140750776631366) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 7084261376612771282968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 123157382692916) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 1153022668803866632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316510998665) (lf 864774695835664408) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544912) (lf 9371657643955939688476) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 9127026696) (lf 1744981) (lf 1744981)) (node (lf 7852679253) (lf 96766956077076) (lf 7852679253) (lf 7852679253))) (node (node (lf 84023517546408279848181778) (lf 954868679756505152) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 106115288703129) (lf 7379481342685233922078) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 2056280) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 2097328) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 1153049059096592422) (lf 13221601413)) (node (lf 1351717) (lf 7822203192758487072784) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 810743594062610478) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 6124958618387998687240) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743115) (lf 3244397) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292621) (lf 95667712540696) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 14227767350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114718439) (lf 1153049057083326472) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 783713199668355102) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 7822203199355556839452) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 1130484879725854732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975260727) (lf 792724803948953622) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1253401) (lf 14227767363) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 963857187447685150) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 1130537657895387172) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 13288276038) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 114361021169744) (lf 13355786375)) (node (lf 3154436103) (lf 1143993478645465104) (lf 3154436103) (lf 3154436103)) (node (lf 1026930679425286276) (lf 8265006131814288850990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 127552476479496) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226311) (lf 3211639) (lf 25839664226311) (lf 25839664226311)) (node (lf 8707709976289488437388) (lf 1008889885857595416) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966907023) (lf 123158187999296) (lf 14966907023) (lf 14966907023)) (node (lf 17248936169) (lf 81373390077966) (lf 17248936169) (lf 17248936169))) (node (node (lf 86321931657363) (lf 810742501865848876) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 7379562406379015110684) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 138000521658388) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896681) (lf 1107967979624792086) (lf 16577896681) (lf 16577896681))) (node (node (lf 101715094462601) (lf 1144031961552699427) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575901) (lf 123155906297886) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 138001998282822) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 130857453863016) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 1107982276363206692) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 85771570872336) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 8264952087519248678956) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130531062973005892) (lf 843877) (lf 843877))) (node (node (lf 110511187435657) (lf 3490135) (lf 8560181070686570725444) (lf 110511187435657)) (node (lf 7046897673) (lf 9371954874934276915216) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 1144013269854765108) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 936845488643768328) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187857) (lf 774698303698001936) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 8265105198911463276568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399313) (lf 139652204838996) (lf 14027399313) (lf 14027399313)) (node (lf 1153051262549885104) (lf 82473304375316) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 7822230220957683957892) (lf 1335350) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 6420241643651337650206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778333) (lf 16845684774) (lf 778333) (lf 778333)) (node (lf 208914457788476) (lf 135251071254566) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 872488965) (lf 3277107) (lf 140749300875302) (lf 872488965)) (node (lf 999903581552459926) (lf 774698304369164304) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 8265042159511796252716) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 1130538761970434152) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3539297) (lf 140751447720016) (lf 13624270987)) (node (lf 11745452171) (lf 7895918115857467949080) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 9371900851529957670964) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639370194860933164) (lf 8560172030501967134728) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 792713258540826760) (lf 10201096216) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7717953587) (lf 7084324429206577840156) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610133) (lf 96766150270984) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 101165136543766) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 1008913531800387648) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532881048) (lf 8264925058224903012382) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056403) (lf 15838961772) (lf 2056403) (lf 2056403)) (node (lf 17249067201) (lf 127555697705016) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 101166881636408) (lf 7231862348606289805445)) (node (lf 3557072901) (lf 810727101388193808) (lf 3557072901) (lf 3557072901)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 81372987424776) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 3211631) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511141) (lf 9371729699350954491928) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 963886874261880886) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 90169349013516) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 864777994370547742) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 810733698457960476) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254355) (lf 1130531059214909452) (lf 65426915254355) (lf 65426915254355)) (node (lf 13798732086116386390102) (lf 747680007421476886) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 48929945346057) (lf 15033720928) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 105563719991326) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 828753594659684379) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 13959364688) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 17181311064) (lf 11208417415)) (node (lf 56628540203047) (lf 7896071233846752313360) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883271) (lf 8265042160611307880494) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 7822284261949826400280) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074081079438) (lf 9371900858127027437632) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040730801) (lf 91268994875406) (lf 16040730801) (lf 16040730801))) (node (node (lf 117108525670547) (lf 900815587817930787) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 8265006121918684200988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 137998642118676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577798329) (lf 101166076067876) (lf 16577798329) (lf 16577798329))) (node (node (lf 101165338640532) (lf 6420151563962208682000) (lf 101165338640532) (lf 101165338640532)) (node (lf 499765) (lf 9371900839435329765406) (lf 499765) (lf 499765)) (node (lf 17114587295) (lf 138004682637422) (lf 17114587295) (lf 17114587295)) (node (lf 3522833) (lf 135255768875116) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 8560118002699601379364) (lf 1335429)) (node (lf 990895282651873428) (lf 6420178585559972954128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 11543167020) (lf 8523341871) (lf 8523341871)) (node (lf 942147) (lf 1130538759554515012) (lf 942147) (lf 942147))) (node (node (lf 900803497552822404) (lf 3277145) (lf 1153035866970128452) (lf 900803497552822404)) (node (lf 1333122668064718856) (lf 7084252369413516525592) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 44535120453641) (lf 9371810779537410097204) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 1071953477465128968) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361882121) (lf 9663963152) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524526737) (lf 6641539521041959993372) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839151123) (lf 8265105231896812109908) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 101165002326036) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 123151745204259) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 7379472335485979164702) (lf 31339772813337) (lf 31339772813337)) (node (lf 679963) (lf 16845832248) (lf 679963) (lf 679963)) (node (lf 1720444884563640382) (lf 13288996934) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 8781478932684030279718) (lf 4630683653)) (node (lf 303139) (lf 7822194185559232315408) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 123156845821996) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852597349) (lf 1130537662861443182) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740152582155) (lf 3260771) (lf 24740152582155) (lf 24740152582155)) (node (lf 24741897609229) (lf 774702702415675416) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 12885426230) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 1008895936929988632) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12148170899) (lf 7895981168451274506268) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 137997836812296) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 129752439291926) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 13423370312) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 98966650126366) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 16510050422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2105537) (lf 17181376568) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 1107986675215024184) (lf 2617368583)) (node (lf 125906229436549) (lf 7822230214356251344912) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940559313576148996) (lf 11677384750) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041038983332) (lf 90169080578056) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774698310208405636) (lf 3309935) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 98966247473176) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027415751) (lf 1144031961552699446) (lf 14027415751) (lf 14027415751)) (node (lf 16040943791) (lf 9395961868) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496389) (lf 963857187447529502) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740197) (lf 7896017197248293535772) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 1130504671069667342) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783987) (lf 1044931880640380950) (lf 17114783987) (lf 17114783987))) (node (node (lf 48932092846101) (lf 17046986878) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056371) (lf 9371810767442782191646) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 137999850078246) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 134154378182736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3244363) (lf 7305793459875714990136) (lf 1122313)) (node (lf 1035923583015338118) (lf 7822320286348798918672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504384708614) (lf 123156980039726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956871) (lf 3391869) (lf 9731956871) (lf 9731956871)) (node (lf 97318524510375) (lf 109961363914776) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 116561655005256) (lf 1712209) (lf 1712209)) (node (lf 17248919761) (lf 9530179598) (lf 17248919761) (lf 17248919761))) (node (node (lf 117108525703317) (lf 1008913530592428078) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772698647) (lf 8265042150715703230492) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 1130537656821645332) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248886969) (lf 129753378816036) (lf 17248886969) (lf 17248886969))) (node (node (lf 237595) (lf 7379382255796850196496) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 6641611587432091074604) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 1130511270958104632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 135256305746036) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 747687704002871332) (lf 286725)) (node (lf 1269907) (lf 9371630615761105649680) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 8264925065921484406828) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098192) (lf 1130534360702631992) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 4899151881) (lf 3293521) (lf 8560226100085774745656) (lf 4899151881)) (node (lf 7046750245) (lf 117657408552976) (lf 7046750245) (lf 7046750245)) (node (lf 15503909063) (lf 8265105211006091182126) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 3359103) (lf 10671480971) (lf 10671480971)) (node (lf 105015240155279) (lf 116558433779736) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513262256791027728) (lf 8265096218100487585864) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 15638077617) (lf 8560036925811680657422) (lf 15638077617) (lf 15638077617))) (node (node (lf 117108525670533) (lf 963869282075697204) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258007) (lf 139648446742556) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 1130531059885998102) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753999036600) (lf 101166210285606) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1597575) (lf 3375405) (lf 828759099599945766) (lf 1597575)) (node (lf 10551960965571011592206) (lf 86871082516496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 105564659515436) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 1130533262130511942) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3318163) (lf 8560226107782356140102) (lf 2885787659)) (node (lf 7181017131) (lf 9371648634557661675544) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874309) (lf 9371846808334429126708) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 7674674271766769500168) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015053) (lf 711652308504789016) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460909) (lf 7822131141761518780444) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 1130481580922486792) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 792723704303091732) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836371475) (lf 12885426211) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 9371720695450234617886) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 16846028880) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 15973351534) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 1153035864956862502) (lf 13221568645)) (node (lf 1368227) (lf 7084333429808762830864) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119024) (lf 8265105209906579554348) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 6789032397843495747592) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888517) (lf 3309929) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856059428) (lf 6641611576436974796824) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 13422362678) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718443) (lf 1044909887320686600) (lf 17114718443) (lf 17114718443))) (node (node (lf 82814444134824463330082835) (lf 10469531676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579237) (lf 7084333436405832597532) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 1130538755527983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 792723704437309462) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963853893275631750) (lf 1008916274136809539) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564861) (lf 900806791724974110) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 138000521789476) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 135253084520516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 140750643134532) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 9664118800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 105564793733166) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 108860778528776) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 3228021) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707655931444491223180) (lf 10200989720) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 9371846814931498893376) (lf 16040730767) (lf 16040730767)) (node (lf 16040960233) (lf 6789149493632830849036) (lf 16040960233) (lf 16040960233))) (node (node (lf 46731190509573) (lf 1008893184392585246) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 954848888547098652) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 9932333076) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 8560117995003019984918) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028832560971784) (lf 1144030862041055299) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548349) (lf 9371846796239801221150) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 140754334040102) (lf 17114603743) (lf 17114603743)) (node (lf 3211535) (lf 16509747288) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 891809494249029668) (lf 548875)) (node (lf 10478164998020038606868) (lf 702640710331105296) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 98967589650476) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1130512371275055172) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370119) (lf 3539285) (lf 8781695115361749106744) (lf 110511187370119)) (node (lf 3825508361) (lf 8265096187314162008080) (lf 3825508361) (lf 3825508361)) (node (lf 1646665) (lf 12080037940) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 828759097586679816) (lf 1908967) (lf 1908967))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 7896161310237346398232) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206673) (lf 9371954905720602493000) (lf 15101206673) (lf 15101206673)) (node (lf 1071986469257216176) (lf 140749300678670) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 7822122132367603810436) (lf 105557613084726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 8265105201110486532124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565912) (lf 11007123492) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056427) (lf 127554489745446) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1044931881714122790) (lf 1335443)) (node (lf 105014031999119) (lf 9371657637358869921808) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 138005084799064) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3473761) (lf 1153049061244076102) (lf 11476770955)) (node (lf 11745468587) (lf 7379409281792660979736) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 139650057355316) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 900803493189935128) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 10402988040) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679221) (lf 828743701202665492) (lf 7852679221) (lf 7852679221))) (node (node (lf 84023517546404981246148614) (lf 963875884313002048) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526453) (lf 95668115193886) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 15570108443) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 108863999754296) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 882806693846089784) (lf 11074183301)) (node (lf 3557138469) (lf 7895990169053459496976) (lf 3557138469) (lf 3557138469)) (node (lf 614467) (lf 7084360467899201519662) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 792711608869699592) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049483) (lf 3260781) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119232770189) (lf 7822203197156533583896) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 14362001462) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1958119) (lf 78074720927756) (lf 1958119) (lf 1958119))) (node (node (lf 12013723795) (lf 810734798842003486) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 7895990175650529263644) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 1130494775330652172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975162455) (lf 6789149499130388987926) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 13745439023113) (lf 14362001443) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 1008893184392478750) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 140748494503963) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 127556637229126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 1044949474571255888) (lf 10134610055)) (node (lf 6912598055) (lf 7379562399781945344016) (lf 6912598055) (lf 6912598055)) (node (lf 8412670170696942895236) (lf 109962840309806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 130851011411976) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 1143997876691976216) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 139650862661696) (lf 16040648847) (lf 16040648847)) (node (lf 16040927409) (lf 82472901722126) (lf 16040927409) (lf 16040927409))) (node (node (lf 99516071190675) (lf 864785690951942188) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 105563585773596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 1130504671472320532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896633) (lf 140747555405846) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094446217) (lf 1144031961552699459) (lf 101715094446217) (lf 101715094446217)) (node (lf 532541) (lf 139648580960286) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 16845766744) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 135255500439656) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 140749300858916) (lf 1106053)) (node (lf 121508719730837) (lf 7822122127965194256400) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228309023) (lf 9371756731943835041836) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 1130533261996294212) (lf 942183) (lf 942183))) (node (node (lf 684626317392527492) (lf 3178841) (lf 1153030369411907652) (lf 684626317392527492)) (node (lf 1333096278577676296) (lf 5829873772398985314328) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 40136939708425) (lf 7379562419573154644020) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 96766150770696) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 9371954879332323426328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 123159664394326) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 792716007721582612) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309060) (lf 548918) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 6641602572536254922782) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 1441947) (lf 761883) (lf 761883)) (node (lf 1711431637323710524) (lf 17181229094) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 7231952430489609371686) (lf 4630585349)) (node (lf 999903581552459918) (lf 7084324422609508073488) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223028284) (lf 9371846803936382615596) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 140754334580840) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 140753058463832) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 8264852997332330070040) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 8265105214304626065460) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 1153029265873731592) (lf 15906726061) (lf 15906726061))) (node (node (lf 936828446616682632) (lf 954846689523949592) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3691405331) (lf 7379472334386467536924) (lf 3691405331) (lf 3691405331)) (node (lf 64327135043605) (lf 138000521560072) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 114359276273686) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87421443301511) (lf 1144019869408149568) (lf 87421443301511) (lf 87421443301511)) (node (lf 516157) (lf 9371729702649489375262) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 16846258284) (lf 1728667) (lf 1728667)) (node (lf 17249067233) (lf 129754720993336) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1044936280431722552) (lf 1105927)) (node (lf 99517413499013) (lf 7084360451406527102992) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 9371756733043346669614) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 792714907404632072) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 3244399) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 810731499434704920) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246156182241290) (lf 1008922871206674486) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1958063) (lf 91268860657676) (lf 1958063) (lf 1958063))) (node (node (lf 46730922074131) (lf 900806791725080606) (lf 46730922074131) (lf 46730922074131)) (node (lf 93089501971846011145191444) (lf 7084360458003596869660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587159) (lf 1130537656284774412) (lf 48934106587159) (lf 48934106587159)) (node (lf 13798732086116386258998) (lf 828759098526203926) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 48932092846103) (lf 15033172035) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056383) (lf 7822284265248361283614) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130504672680280102) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 127557308317776) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 1108013063494090856) (lf 13355901063)) (node (lf 56628003266567) (lf 8265006115321614434320) (lf 56628003266567) (lf 56628003266567)) (node (lf 12027736550504451858498) (lf 9371846805035894243374) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 792723703497785352) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142112669538808283150) (lf 7896071238244798824472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978771065159822) (lf 8265105220901695832128) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17248919785) (lf 11812323342) (lf 17248919785) (lf 17248919785))) (node (node (lf 117110136283283) (lf 11678277678) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 9371810766343270563868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 1130531059751780372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985321) (lf 114360215797796) (lf 17248985321) (lf 17248985321))) (node (node (lf 828746454143238280) (lf 6641512492847125954576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094009373) (lf 8265105202209998159902) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 138005085290612) (lf 1843297) (lf 1843297)) (node (lf 3391763) (lf 17181802604) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1153022670682914852) (lf 1597573)) (node (lf 990895282651873420) (lf 6641539514444890226704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 954857684640120876) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 140754334285892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803498022609030) (lf 3359067) (lf 1044942872669519940) (lf 900803498022609030)) (node (lf 1333122668064702472) (lf 7379400274593406222360) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 57730333745223) (lf 109963242962996) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742763) (lf 1107982274484158472) (lf 7315742763) (lf 7315742763))) (node (node (lf 1224988445433233416) (lf 10939924496) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11879702701) (lf 711654506655629340) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 9371909876321398472788) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 114359142055956) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 123156241842230) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 94568603549726) (lf 4362543159) (lf 4362543159)) (node (lf 12765570287955020955674) (lf 13153894427) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1720444884563509310) (lf 13960085584) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 9002839861568947552294) (lf 4630814725)) (node (lf 319523) (lf 8264916043329066860560) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 139649520484396) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 140754334679156) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888523) (lf 3309923) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964965) (lf 7084324427007554584600) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 954868679756480566) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324271) (lf 1153030365385375752) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 936845489248239752) (lf 1008889885857701912) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308936883) (lf 8264916049926136627228) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319253) (lf 1130531058946473992) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 130851950936086) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171532423) (lf 954873077803057219) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 7822230222052832739358) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 16846340214) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 108864805060676) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 140749837828152) (lf 4764852231)) (node (lf 810742502000967812) (lf 8264952072126085890064) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 954858784151748654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 91268592222216) (lf 1892455) (lf 1892455))) (node (node (lf 774704907479523466) (lf 3342703) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130303739076749) (lf 8264952076524132401176) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415695) (lf 1144037459110920246) (lf 14027415695) (lf 14027415695)) (node (lf 17114718439) (lf 127552744914956) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004497941) (lf 963859941058854942) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 8264952078723155656732) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003799) (lf 1130511268139532302) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880279) (lf 1071953478404653078) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846089) (lf 17046683715) (lf 48932092846089) (lf 48932092846089)) (node (lf 1400987) (lf 109961766567966) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 1130531060959739942) (lf 6376054815) (lf 6376054815)) (node (lf 3358983) (lf 135253889826896) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1140924423) (lf 3293515) (lf 882806687940509752) (lf 1140924423)) (node (lf 126455045701766) (lf 7896107262643771342864) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430052551) (lf 139649654702126) (lf 14430052551) (lf 14430052551)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 7822320290746845429784) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750363153) (lf 117661166649416) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248919729) (lf 127552879132686) (lf 17248919729) (lf 17248919729))) (node (node (lf 99516071190661) (lf 1144009973803499566) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 9371846795140289593372) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603545) (lf 140754333892628) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753999134952) (lf 130852890460196) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 253979) (lf 83572547584016) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 783720896786710572) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1130512370469748792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 17181868148) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155655) (lf 3440925) (lf 8560036937906308562980) (lf 155655)) (node (lf 1269899) (lf 5829873768000938803216) (lf 1269899) (lf 1269899)) (node (lf 864795044384964764) (lf 9371729710346070769708) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214564942032) (lf 1130537659237564472) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 1044936275599753272) (lf 79791760533807327459983364)) (node (lf 3825524745) (lf 123154966773776) (lf 3825524745) (lf 3825524745)) (node (lf 14430036103) (lf 9371909855430677545006) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 747672310840082440) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222795) (lf 3383707) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 117657945423896) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712329) (lf 9371900862525073948744) (lf 1712329) (lf 1712329)) (node (lf 17248690353) (lf 828759097989333006) (lf 17248690353) (lf 17248690353))) (node (node (lf 117110136348821) (lf 1144013269854871604) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 7896161312436369653788) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 1130537656955863062) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753864818872) (lf 107763280150566) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 1204363) (lf 3391789) (lf 882802295128490022) (lf 1204363)) (node (lf 10551960982613777399830) (lf 7822131135164449013776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 7822284272944942678060) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 140754334302278) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3375457) (lf 1153035867104346182) (lf 5033271307)) (node (lf 3154468875) (lf 6420178589958019465240) (lf 3154468875) (lf 3154468875)) (node (lf 44535120437257) (lf 116560312827956) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 828737104132898824) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 83566507876376) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 7895918118056491204636) (lf 11879686289) (lf 11879686289)) (node (lf 16309182611) (lf 1130484879457419272) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 792724803814735892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825639449) (lf 783713200205316126) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 720923) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 16376004724) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 1044926379995103270) (lf 10000375941)) (node (lf 1400995) (lf 7379481334988652527632) (lf 1400995) (lf 1400995)) (node (lf 1153027620096901296) (lf 9371909854331165917228) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778560549) (lf 8559919828922833928200) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652990688889487364) (lf 3178861) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532865973856059404) (lf 783709901670432792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747652) (lf 963880277192015926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1958123) (lf 140746615881736) (lf 1958123) (lf 1958123))) (node (node (lf 10134659219) (lf 954848888546943004) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 7379481341585722294300) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 140754333794312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 6789140491931134230550) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664902) (lf 1144024264971190339) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548467) (lf 10603642910) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 828752495148040219) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 17181474884) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 1044943977013116998) (lf 10134560903)) (node (lf 1368103) (lf 954842291477331984) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404162) (lf 7822284274044454305838) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986864231) (lf 114358336749576) (lf 7986864231) (lf 7986864231))) (node (node (lf 25839664226315) (lf 3277173) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709976289488486540) (lf 954846689523843096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040681671) (lf 116561118134336) (lf 16040681671) (lf 16040681671)) (node (lf 17248936173) (lf 936845488912203788) (lf 17248936173) (lf 17248936173))) (node (node (lf 46732801187861) (lf 1008913529518686238) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 1008892084880850972) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 1130493676355878932) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280365782) (lf 936831191771381782) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 84122774184073) (lf 1008923970718318627) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 116558836432926) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 138001058758712) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 2097240) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3359007) (lf 96768029818916) (lf 286739)) (node (lf 10478164998020038606860) (lf 7084252365015470014480) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 7822230229749414133804) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668560) (lf 1130517868833275972) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 84122371432581) (lf 3359063) (lf 1153049060304551992) (lf 84122371432581)) (node (lf 7046897701) (lf 9371900831738748370960) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453701) (lf 954862082686631988) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 882802293115224072) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745353871) (lf 3539327) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 8265096191712208519192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712273) (lf 117661971955796) (lf 1712273) (lf 1712273)) (node (lf 1153052362329948336) (lf 8560117990604973473806) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 7822230220957885309074) (lf 109955995164726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104703966975552176150) (lf 9371909845535072895004) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691760790363645214744) (lf 16845668388) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 208914994790460) (lf 129753513033766) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1597587) (lf 3506479) (lf 1098975077242667046) (lf 1597587)) (node (lf 855771350710796430) (lf 6420241635954756255760) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 109962706092076) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1130533264412213352) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3490145) (lf 1044949469739286608) (lf 13624254603)) (node (lf 11611234443) (lf 86871619387416) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 7896161325630509187124) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 7674728314962298044424) (lf 7315742765) (lf 7315742765))) (node (node (lf 114910844559501) (lf 900803493190197272) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691421747) (lf 6641602571436743295004) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 16845438984) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852564565) (lf 140747421188116) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517546408279848181766) (lf 963875879145463872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416622745) (lf 7822203200455068467230) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 15570526312) (lf 1826971) (lf 1826971)) (node (lf 2105599) (lf 114361557975096) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 891813893100847160) (lf 13221666949)) (node (lf 3020201989) (lf 8264925050528321617936) (lf 3020201989) (lf 3020201989)) (node (lf 680003) (lf 98967723868206) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 6789041405042750504968) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720901) (lf 3342701) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 7895990173451506008088) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747592) (lf 15033172022) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911023) (lf 792711609138135052) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 86865915330590) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 8264925057125391384604) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 138000521592844) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975162423) (lf 7305658333195195957270) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 31337759301653) (lf 14362001475) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 1144001175226859550) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 96768163627035) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 135253218738246) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 140751448440912) (lf 11208351879)) (node (lf 3691307015) (lf 105562780467216) (lf 3691307015) (lf 3691307015)) (node (lf 1026937276495052932) (lf 7822320302841473335342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 135249057988616) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750407) (lf 3277175) (lf 25840603750407) (lf 25840603750407)) (node (lf 25841409253391) (lf 7379562404179991855128) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978771065159878) (lf 7896161332227578953792) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17248936145) (lf 792716007318929422) (lf 17248936145) (lf 17248936145))) (node (node (lf 117108257235091) (lf 11543085091) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 7822284264148849655836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 1130511268542185492) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001705) (lf 91270471270436) (lf 17249001705) (lf 17249001705))) (node (node (lf 828746454143238280) (lf 5756068777307456864272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 7896161313535881281566) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 138004279984232) (lf 2089183) (lf 2089183)) (node (lf 3457297) (lf 17181769832) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 7305739405685070168100) (lf 1138821)) (node (lf 846763051944411276) (lf 9371648630159615164432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 864785690750533676) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 1130534361507938372) (lf 843843) (lf 843843))) (node (node (lf 7379382255801213173892) (lf 3211609) (lf 936856480538820676) (lf 7379382255801213173892)) (node (lf 1333122668064718884) (lf 6420169582758764707864) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 48933703852103) (lf 105565196386356) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908937) (lf 1044931879700856840) (lf 1908937) (lf 1908937))) (node (node (lf 44531361898509) (lf 864770297789153296) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 6346391615862070296604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 139652339056726) (lf 5839167571) (lf 5839167571)) (node (lf 7852679219) (lf 675621313871790100) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 116553870237750) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 774706000950558750) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 2056368) (lf 778323) (lf 778323)) (node (lf 2089087) (lf 12349472824) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 828753596807315494) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 7379472327789397770256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028280) (lf 116559775957036) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 1130534364192292972) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3195235) (lf 140753863868504) (lf 1155085)) (node (lf 8633859947400709554314) (lf 9371657641756916432920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 9371909858729212428340) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 7674737322161552801800) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638247921714299016) (lf 963853888912908312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7717969971) (lf 94568469331996) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 1130504670667014152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 10067050518) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171548823) (lf 1144019866924638272) (lf 118208171548823) (lf 118208171548823)) (node (lf 499763) (lf 7084360459103108497438) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (node (lf 17249067201) (lf 130854232637496) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 1062950678941237304) (lf 4764803079)) (node (lf 125906229502117) (lf 7379508356586416799760) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 864786790262161454) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 6124994647185017716744) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 3260783) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 7084360455804573614104) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925323) (lf 1144030862041055286) (lf 1925323) (lf 1925323)) (node (lf 17114718443) (lf 11812306956) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465171) (lf 10603749406) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 7379508363183486566428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 1130485979371716622) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 936845489583292438) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759285257) (lf 15033983072) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 7896071241543333707806) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1130511269750145062) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 129756331606096) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 140753461706862) (lf 13356032135)) (node (lf 95668720124038) (lf 9371810759746200797200) (lf 95668720124038) (lf 95668720124038)) (node (lf 12027736542807803314182) (lf 116559910174766) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 6789140484234552836104) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852390) (lf 8265006119719660945432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978771065127054) (lf 9371909865326282195008) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15906709713) (lf 101164599672846) (lf 15906709713) (lf 15906709713))) (node (node (lf 86321931657349) (lf 954858784151683107) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 109961632350236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1130533258775068692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985273) (lf 11006574628) (lf 17248985273) (lf 17248985273))) (node (node (lf 101165338640520) (lf 684626311821590544) (lf 101165338640520) (lf 101165338640520)) (node (lf 499757) (lf 9371909846634584522782) (lf 499757) (lf 499757)) (node (lf 53332690018385) (lf 138005219508342) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277077) (lf 135255903092846) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 1044925280483475492) (lf 1138823)) (node (lf 8117414155484147122316) (lf 711647909585862672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 1008900880973873196) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130517868967493702) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609028) (lf 3391835) (lf 140750642413636) (lf 900803498022609028)) (node (lf 1400875) (lf 85772107743256) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 7822320306140008218676) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960523) (lf 140749300629512) (lf 7449960523) (lf 7449960523))) (node (node (lf 1225023080250851336) (lf 9664225296) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106114751783057) (lf 7084261378811794538524) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 9371954912317672259668) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 9932832788) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238247673863) (lf 123158389325878) (lf 30238247673863) (lf 30238247673863)) (node (lf 35737953558553) (lf 7822194193255813709854) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 16845930564) (lf 1827037) (lf 1827037)) (node (lf 1720444884026638398) (lf 1441880) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 1153022670817132582) (lf 9463472261)) (node (lf 352291) (lf 9371720687753653223440) (lf 352291) (lf 352291)) (node (lf 9445602264933595545776) (lf 7896161321232462676012) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 94568200896536) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 963875879145439286) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291503) (lf 936823495189987336) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 1143997876692082712) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 9371720694350722990108) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 1130533257969762312) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 134150485868566) (lf 16443547829) (lf 16443547829))) (node (node (lf 711652314142883974) (lf 954873085252239432) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 417835) (lf 8264952079822667284510) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 2097179) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 114362363281476) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 936856486444400708) (lf 4764917767)) (node (lf 1026919682631049378) (lf 9371756716550672252944) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 963865983540707374) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 11812274184) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907278172292) (lf 3482023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884109) (lf 9371756720948718764056) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966988999) (lf 109964048269376) (lf 14966988999) (lf 14966988999)) (node (lf 140203773452463) (lf 129751768203276) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190542357) (lf 963857187447791646) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 9371756723147742019612) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 1130512367651176462) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783975) (lf 1098975076168925206) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330428896601853558792) (lf 963886874261880899) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056363) (lf 7822320294045380313118) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 1130533259983028262) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 17181573200) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1677860873) (lf 3178833) (lf 8560172056890246201400) (lf 1677860873)) (node (lf 1035923583015338118) (lf 8265042144118633463824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 7896161322331974303790) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 792724803009429512) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671497359) (lf 3441021) (lf 10671497359) (lf 10671497359)) (node (lf 105015240155303) (lf 7896107267041817853976) (lf 105015240155303) (lf 105015240155303)) (node (lf 184724396580936) (lf 123158724870216) (lf 184724396580936) (lf 184724396580936)) (node (lf 15906513073) (lf 129751902421006) (lf 15906513073) (lf 15906513073))) (node (node (lf 117108257235077) (lf 900818886352986164) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508503) (lf 116558702215196) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 1130494776001740822) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153056760913526968) (lf 135250937036836) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 221203) (lf 7822104113566684741648) (lf 221203) (lf 221203)) (node (lf 12953559197) (lf 95669054717996) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348696) (lf 138001058037816) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408153) (lf 17181884534) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548871) (lf 3473693) (lf 1153012775078117412) (lf 548871)) (node (lf 1286173) (lf 6346382602065745772560) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 1130538758749208632) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 84122371432583) (lf 3424597) (lf 1098979471933505592) (lf 84122371432583)) (node (lf 7046897703) (lf 139647641436176) (lf 7046897703) (lf 7046897703)) (node (lf 15503777927) (lf 9371954891426951331886) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3408255) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 123155503644696) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027399313) (lf 8265105225299742343240) (lf 14027399313) (lf 14027399313)) (node (lf 1153052362330144976) (lf 936845489046421518) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117110136283269) (lf 105557411676195) (lf 117110136283269) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 8265096193911231774748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972287513) (lf 1130538756467507222) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089211) (lf 114360350015526) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3457325) (lf 936845490657034278) (lf 1335435)) (node (lf 10551960982613777399822) (lf 7895918111459421437968) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 7896071249239915102252) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 138002668650576) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3408225) (lf 1044943972181147718) (lf 5033287691)) (node (lf 7181033515) (lf 711652307632373784) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745221) (lf 117659824472116) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 8560117987306438590472) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059465) (lf 83567380447256) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460881) (lf 8264852999531353325596) (lf 12953460881) (lf 12953460881)) (node (lf 8929188018558074372242) (lf 1130485978969063432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 828759098391986196) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 12885450816) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543129) (lf 7084333437505344225310) (lf 4362543129) (lf 4362543129)) (node (lf 1827027) (lf 1269848) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 16510222454) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 140748629147686) (lf 11074117765)) (node (lf 1466531) (lf 95667175669776) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 9371954890327439704108) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 78074452492296) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321394720907) (lf 3195245) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390292645) (lf 7084333434206809341976) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 1008916274136809526) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943791) (lf 8781695088973470040072) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 774706000279396382) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 95667980976156) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 1130481581190922252) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975260759) (lf 738672808166719510) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963857191810515078) (lf 14227767331) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548459) (lf 954849988058726430) (lf 1548459) (lf 1548459)) (node (lf 761885) (lf 1130504672546062372) (lf 761885) (lf 761885)) (node (lf 3227907) (lf 114362497499206) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 140750777352262) (lf 11208302727)) (node (lf 3691372583) (lf 1008885487811084304) (lf 3691372583) (lf 3691372583)) (node (lf 954873085387358340) (lf 7896071250339426730030) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927751) (lf 9127526408) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204103) (lf 3309941) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709974640019669132) (lf 963853888912801816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 117660629778496) (lf 13624729743) (lf 13624729743)) (node (lf 16040960177) (lf 140746884317196) (lf 16040960177) (lf 16040960177))) (node (node (lf 83418980840614172431630340) (lf 1144001175226966046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 1144000075715231772) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 1130494775867523092) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249001717) (lf 1098960780235833366) (lf 17249001717) (lf 17249001717))) (node (node (lf 101715094462613) (lf 1008923970718318659) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 117658348077086) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 138001864065092) (lf 1827031) (lf 1827031)) (node (lf 3326223) (lf 129757942218856) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3408159) (lf 1044931881579905060) (lf 548883)) (node (lf 85837127663780156267462668) (lf 7379400270195359711248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 7896017206044386557996) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652176) (lf 138001863344196) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110511187370117) (lf 3424599) (lf 891820484265033796) (lf 110511187370117)) (node (lf 7046733833) (lf 9371909838938003128336) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964805) (lf 1008905279020384308) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908965) (lf 891809492369981448) (lf 1908965) (lf 1908965))) (node (node (lf 6420178585566483398790) (lf 1335363) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 9371900836136794882072) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206729) (lf 123159530176596) (lf 15101206729) (lf 15101206729)) (node (lf 1153052362061512880) (lf 140747018534926) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 7822230218758660702340) (lf 442403) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 9371954881531346681884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792317210304249880) (lf 11141341222) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 208914994659388) (lf 130853024677926) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 1107982276497424422) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 6641602564839673528336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 7822320301741961707564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 1130537662458789992) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3514795) (lf 1107999865461997648) (lf 11476787339)) (node (lf 15772000427) (lf 7822131139562495524888) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 8265096207105371308084) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 882780299661443080) (lf 7315693613) (lf 7315693613))) (node (node (lf 114910844559497) (lf 10200834072) (lf 114910844559497) (lf 114910844559497)) (node (lf 3557187603) (lf 774704901438930972) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 1130494775062216712) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 11812388886) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421443301523) (lf 1008911880586788928) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 7895990176750040891422) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 16846225512) (lf 1728715) (lf 1728715)) (node (lf 17249067233) (lf 12348751928) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 936849889374634040) (lf 13221798021)) (node (lf 6778363941) (lf 9371729694952907980816) (lf 6778363941) (lf 6778363941)) (node (lf 1614019) (lf 7896017207143898185774) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 8559928836122088685576) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3162479) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 8264925054926368129048) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249731208) (lf 17046683702) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2089199) (lf 81373255860236) (lf 2089199) (lf 2089199))) (node (node (lf 7748434236364146507923) (lf 864780749256523806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 9371729701549977747484) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1130512367516958732) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 7674593214670058078230) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945346069) (lf 15033172003) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 123160135106716) (lf 138000521805862) (lf 123160135106716) (lf 123160135106716)) (node (lf 3318163) (lf 17181491270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 127555160834136) (lf 13355835527)) (node (lf 30239724199943) (lf 7822284257551779889168) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 7896107279136445759534) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 17180983304) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961376916589078724614) (lf 3342711) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61026049810471) (lf 105563317338136) (lf 61026049810471) (lf 61026049810471)) (node (lf 999913480043151502) (lf 8265096213702441074752) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17248936113) (lf 90169483231246) (lf 17248936113) (lf 17248936113))) (node (node (lf 99516339626131) (lf 11544059948) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 7896071240443822080028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 1130512368053829652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001657) (lf 11812503588) (lf 17249001657) (lf 17249001657))) (node (node (lf 84122707067016) (lf 5829855753602429288464) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094074909) (lf 8265096195010743402526) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 138004548419692) (lf 1826975) (lf 1826975)) (node (lf 3490065) (lf 130857722298476) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 828752497295687716) (lf 1204357)) (node (lf 990878240020267148) (lf 6346391609265000529936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 900814488306368556) (lf 4228243487) (lf 4228243487)) (node (lf 942187) (lf 1130537660042870852) (lf 942187) (lf 942187))) (node (node (lf 900799099506311300) (lf 3227993) (lf 8560226106682844512324) (lf 900799099506311300)) (node (lf 10920940896786177097736) (lf 702645108377616408) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 57729796874311) (lf 8265006135112823734324) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 1062946278210371592) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 900809545336029200) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751783085) (lf 6420178592157042720796) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 139653010145376) (lf 5704933395) (lf 5704933395)) (node (lf 7986896947) (lf 11812372500) (lf 7986896947) (lf 7986896947))) (node (node (lf 30238247673875) (lf 117653516083254) (lf 30238247673875) (lf 30238247673875)) (node (lf 3825655861) (lf 7084324430306089467934) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 12348489755) (lf 778267) (lf 778267)) (node (lf 69826975227999) (lf 13154779204) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 8560118003799113007142) (lf 4630618117)) (node (lf 1335331) (lf 94567664025616) (lf 1335331) (lf 1335331)) (node (lf 175926223011896) (lf 117659287601196) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 1130537662727225452) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3228003) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 6420241640352802766872) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 9371954894725486215220) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 891787498916200456) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248256140) (lf 1008889885857439768) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 92487031301390908245950482) (lf 7822194192156302082076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 1130511267736879112) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662517) (lf 127553416003606) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879239) (lf 13423108168) (lf 118207768879239) (lf 118207768879239)) (node (lf 499755) (lf 7379508364282998194206) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 16846323828) (lf 1663131) (lf 1663131)) (node (lf 2105569) (lf 135252279214136) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1071957878195994680) (lf 1543626759)) (node (lf 125905692565637) (lf 98965710602256) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565910847266882) (lf 900815587817996334) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15369543845) (lf 792716006916276232) (lf 15369543845) (lf 15369543845))) (node (node (lf 702640716170477700) (lf 3285391) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915728511117) (lf 7379508360984463310872) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663115) (lf 1008923970718318646) (lf 1663115) (lf 1663115)) (node (lf 140203773485231) (lf 114358605185036) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190509587) (lf 954849988058832926) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 98966515908636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1130494775464869902) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086115580952630) (lf 96767090294806) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 48929945329673) (lf 17046683683) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466523) (lf 8265006123018195828766) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1130512369261789222) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 130855843250256) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 140753998577782) (lf 7305658333200028598407)) (node (lf 126455515504802) (lf 109960827043856) (lf 126455515504802) (lf 126455515504802)) (node (lf 98531217821732469624815622) (lf 117659421818926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 738665111585325064) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567594852366) (lf 9371810764144247308312) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770662473870) (lf 9371954901322555981888) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906709681) (lf 114358739402766) (lf 15906709681) (lf 15906709681))) (node (node (lf 99516339658901) (lf 1008901984982138926) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796951) (lf 7822320292945868685340) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 127554355527716) (lf 16443580601) (lf 16443580601))) (node (node (lf 101165338624136) (lf 7084234350616960499728) (lf 101165338624136) (lf 101165338624136)) (node (lf 499741) (lf 9371954882630858309662) (lf 499741) (lf 499741)) (node (lf 53332555800657) (lf 17181925552) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162391) (lf 17181818990) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 140748494929956) (lf 1204359)) (node (lf 1302559) (lf 7084261372214724771856) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1144008871808253996) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 138001997561926) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3490139) (lf 1153049061109858372) (lf 1138699)) (node (lf 3154485291) (lf 7895909108658213191704) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7896107282434980642868) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 7231952413996934955016) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023080250834952) (lf 954852740864573456) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12953460911) (lf 7379409283991684235292) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 9371954913417183887446) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 135249863294996) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447000599) (lf 139646432993334) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 7895981169550786134046) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 13288128539) (lf 1810643) (lf 1810643)) (node (lf 14093884494345342271550) (lf 15570698344) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 936839987864404006) (lf 10000343173)) (node (lf 417827) (lf 6641611572038928285712) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 8265096202707324796972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 6124949611188743929864) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582149) (lf 3178857) (lf 24740152582149) (lf 24740152582149)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 1008911876090232886) (lf 128107132035269) (lf 128107132035269)) (node (lf 1648386740300103782) (lf 8560226073697495678984) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1543675923) (lf 10469269532) (lf 1543675923) (lf 1543675923)) (node (lf 1089970077883973778) (lf 6641611578635998052380) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 121510330671253) (lf 1130534357481406472) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 135249997512726) (lf 16443416757) (lf 16443416757))) (node (node (lf 7895918115861830975622) (lf 963880277192015939) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417819) (lf 9371756724247253647390) (lf 417819) (lf 417819)) (node (lf 794717) (lf 2097307) (lf 794717) (lf 794717)) (node (lf 3162371) (lf 13154058308) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 107763951403076) (lf 4765048839)) (node (lf 1026915284114751620) (lf 864770297587744784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 1008901980485500974) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 101164197019656) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907479523460) (lf 3178869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 6936768500368374268044) (lf 864774695634255896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730823) (lf 7822320312737077985344) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 135249326424076) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 1008893184392323102) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 864776894657511452) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1130531059349127182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 1107982275423682582) (lf 17114783959) (lf 17114783959))) (node (node (lf 10330573028832560988180) (lf 963886881576763476) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056347) (lf 7896107270340352737310) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1130534359494672422) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 15570108504) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3211601) (lf 8560181064089500958776) (lf 40133852274697)) (node (lf 3825524773) (lf 9371846788543219826704) (lf 3825524773) (lf 3825524773)) (node (lf 13490512007) (lf 8265096203806836424750) (lf 13490512007) (lf 13490512007)) (node (lf 16577781959) (lf 6789149491433807593480) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745239183) (lf 3506557) (lf 11745239183) (lf 11745239183)) (node (lf 97318524477583) (lf 8265042148516679974936) (lf 97318524477583) (lf 97318524477583)) (node (lf 184723389874192) (lf 139651399532616) (lf 184723389874192) (lf 184723389874192)) (node (lf 17248886993) (lf 135249460641806) (lf 17248886993) (lf 17248886993))) (node (node (lf 117110136316053) (lf 12080021539) (lf 117110136316053) (lf 117110136316053)) (node (lf 30239992635415) (lf 117658213859356) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 138000521674774) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753999134904) (lf 17181212708) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1286299) (lf 7895891089861657165840) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 7822203208151649861676) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 1130531062167699512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424537) (lf 792724804888477732) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p38900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2a431c86311ea017c8fe47f791e61fda909c37d0ea948462d7856aa41f113c0248468a41b0bac360520b86c20d6c1f052098d2e1ac2903c5610b7148163338474a4071d64319520180aa47e28ffc85111dd21a647a88b50c351f3e3e78868a3fb21b48ca475783ce452a3a9c803101d184e3ab86130ea547ee0198572a3f31124335855508ed47de21385f122c10b5e16b82c907c147d6890886ca3e721cc8f986888f831f0443051f39146230a8f8d183117d15ce22386430a5a116a2b8c5710b4e15ca8f7c51b0add47b638c86530c6547ae297845aa33b011401280ab233a0f828f4c0650131479e33f80690911479601e812123651f9647587e4a3c7005c00981bc837f004c0df47f991ae1fe21bac75f03810dc61ba83c506e147860fd85d508361e6c8668224a3bf179c23d856aa3bb17242ef8606a23f01d488f51db836a17ac2b751d982f217342a451d78a1247562f0860aa3a7186c3a888b511ea23a28e8c5ed0d9e1e8a893c425224d473e1f583f5180d075601e8093003a03620e2c1c51e32075c7d741c583aa076c78e41c1838a007c0e051cda39a473c7bb828b1f61473e14782911ee147367348e5f051a39628e5c241008e096a8e4c40d0bae45ba8e3c3a5072e0e8456f51c5828a06228e1c50f0f6e1832413c8dd104d470627a84ed0162043a8dfc29f05ed098e32b82628a7314e42dc51bd81520352119c3c90786179411951bb820600ba13ec42304f945ce0a281be846308048b98230a37306141b751b78152043a8dac5e70b7146ce05480d8a35705c48d551b184861a0413e460f8b3a168427642318bde08c2306c60f0b3a1832427c3c110be213a8d7c38b235b2424420c8f1108111b6227865308da17342a18434a357173421a51a985c20ba415680d6a253108c894421b83fe086a8d3c5e50c0d469605480d6a347147439251a191c221b28cfc8c111c323d4470519d86b606228cdc245055a00ba8ccc41d087521ae07c81388f831f044358474a32f008431951958cde11d62248474a327112402f847691cb235c4725191809a062a8c7c2430cfa18ca8c6c67d00ce09e28c5c06322e9220e4518882a313460c43e47dd90d623cc3ee51879c0a0d2c6bc488791e2221a38fc6330f121c7c2dc48f9881610ba3e9c8f90fa6229c2fe518587d210c222cc44708b111ce2248472a30723cc43551819ede3e7c1418f80a2ff019404a517d93fe27d40d389eea2ef1e248bb517b888e18ec2518458a2f3178430351778e3616e28bac2ab015e043a8b9c145031545c60da85eb0469037e2f884270f51036e06d801501bd45be8b285fca2db07ec2098199044945ae2058898a2d30fac2df85d322cf17fc8b2c43322c722b4457885aa2c30804118515f8abe1f54408515d83f217f4298820a888b13543c585ed0daa1ea41e786a883270c7c384418d831a005c0c944438482010432a836504c1027622283c30885026e04e80130135456e032809a8f8b013423347c380221f143e151598f0e1d643d385a70e49455e2ff91558f3a454e48188a48fff23c43ff513f800e000489f5151884a1eaa29ec64908c909ee121827a8a6f14dc29e85b8a29f090c33b8278860b02bc182810ea29b1cfc3c0489987d610ca3e5c7cb113216328a5c14503851eae3c387aa84eb090c13a5149889e11b28a3c44f0482013c01751458c9e1192473c64f08d9233e47988ce8f9f1f3c47344dd89b213742b185b8a287195c0278468a28314bc57d42fd828e0f82059c20501650be617e82f907c144fe2c6911908b544be46b88988fb3205c2ff87d911612036897880ca27b1ae4188513b8d0209ea89cc24304f944de0a581bca26b05140de50c38b96430a899c10d062144c62018218a25f2414452512d830605c4017512b82da05f401742198b9a0862894c5ef0402043411951278f0e17b437087a8a24b090c341827ca2470ff422047df91d61f7a3fac8d70fe9232647588c8907b1f6441e512191ea218a88fc68304f5447646488eb10c92236482888ca237200c453482591f62092448d0d3114d223e45788908fab1f544474843912222bc421511990c623d444a5117907223c440247a58f0e1e9288ac86311ea2302863c61b218e2312889c83911e223f2888c2ab0619443e85e88fea21b02d43559100a217240c47b510987524322883c51f005d44161ea8314a207091412383e0a2030aac17250ff878e0c3287ec2831ef9438e20490e2a1f72154401c8fb10051fbe875842e8faf1f5c3f750f9820e08ca41bc8fb106d43de22984550b7143d628a855ea1e70544878c7270a9143be15583ff07c143b60fc85c7041543ae8698854a1d31004873c1770869439610d82170802063a62bc40b0812315a871c32d071543862e3878ea1bf05fc0fb50dd921a436e217885d8fb22172459c7c11166186a415c8dd105520a64828828a1b3051401750d7840208ca86ac51b0a91434e47d88f8a1a3214c867c905101943364858815915e2052481c9051205432e05a82e4a1930fe421d50c791e622ca862c903120a214a861c4030435430620590bf87d207e421980c110b6083485ec7d7101110de40188fb0fd508660ff8179043110d60ff8218876710dc1d98434a17707e42e083e90415180e0fd85d7081a0892300c6030b22180285cc39d081210d285bc4d509d9) (ReplayFast.packedGroup 6 0x1f761ac82f904e9199e168835f04b512de25b8468810b0b1c1f040318cce0154018811908ea1f7404252c18caa098295fc59d0add44061ff9100a57b06c40a752bb8c96097a8dac51b2369116e297845aa573019404952b78e7e152a95ac1e501254ace885879ca563195c13052af879e0b92956c0430982025a955c65704bd4aa6169825ea54f073c952c05d0aae1f2e3e58870a47f04fc0508035247d4a8e03281e9012548fe224923f00b94a86020825aa53f019c049529d8bce15aa94dc069097a025a94cc5ef22c1494e02184c3012d45ce031809291eb0514929917286130c2447a44778a4a1c840a7405d80ba11da308c0370c212086413882090ff17f442488a68c2313fc43f887d2242460c3085297856618ca94ac5a70b5e13ca949c5590ea947d68fa9204920b019c48245438a864522055c6a701560ad2948d1150d114a3e20f8440a51b107c46e52578142495c93f528b900642ea944c6390d114a1e31b8688a50b43143ce5283909a2002808d0110ede404a573c1d306fa15645735119a232115a940c173029d49fe01b917a8c87190c22d4cc5a4fe2f7c0cc8cc4a4ff067c0cd8bc2a4fb40342ac90108fcb1f94078527b808649a293cc069013149de1fe8434a4eb107c11652738da613c2938c0ad01ad49be19c814ea4db00f404b526b80ce025a934c64908d1438e87190088fcb1f943e347c18cc21f028c6c3012319499e2f2822ea4cb22fc344526380d222f2930c5f10469489e9138f72a4bf17bc11746118c22116292cc0170385495e92b80eea4ab135c27948839106230a926d1890a01489e7bb84ad1ee91c663c287190f0547b63278468a3d7169c2d784eea33f135c017519da33e1cca8aec0c7005d43e62f290d6a1cb172c10b50e3a01e0a1c7ff490589e223ee18088f58cfa44e2479caed11e31ee404e48ed8bde109c86b48eb8fea004246ec5ef21ad235e3418488917b19d424448bb8b82457245cc44f244d22de102919c915f07fc872427d840209f2456c06d24b1228e01e92549143018c926489f889e47b2105c1f9041508860fd8220844f07ec113420d83f20832107c1f9041d08260fc820888af111c22b489d872a438a114c1fb045108960fd8224844707ec111489b884643e223cc44908f1217e25391ea902f217c40b480b90be202a3f8c85f0fe1212e457884a911322bc4564851915e222240ec85110391f2642887c88fa321443e847e790a21f9a418c8a310611f3645187cc90e7228c439481b91ba206a3f6c8dd0fd920e64788838909323ec424481f91f6207a0a1c8fb02852136482884c80c32414030483f920a20fa3f9c8d70fe5220646b88ec89a723ac26942a991d60aa243dc8eb1101211e47a8846866f23d419b47db91ea1f6a419c8f310651efe47987be8c3722f430d48799176186a43bc8b90c3521d645b861a8b3722842cd484d9136166a425c89f0b35212644e859a89a721e4269484790ee134a419c87509a520c643d84d2878321341e0482f90920f02410c84b0781207e42383c0866f20bc19b481d90660cda3f9c831066d0aa640f82a88fb7207415447c990420aa20a1c7f3028501863ed806080231f2400847c78f8e00423dfc7bf00211f363e680108fa31f44008521783fe485a902c05b2409469e2e591a6a3cf11448f35201893a4802131c24104c54636121918ca3471e248d151d18f0e47428cac05f232945c610091708f8b113c3e25145889e4512473c44f11cd14f6227853c860b01b418250c383fe430a0a7c203029d1c963c48724856b091415a47a38f0e1e8a3d3c7870f4d1ea63c387a884ef090c13b421583fe085210bc1ff042d08760ff821c84c30904130425d8482097212fc24104bd119e22784668d531e2c354448988a2122219fc247067d149e22a852684b7090412d422f840208ba11ac201046908b6100822ca1c30fdc8704469889e11a2232c44f08c94976038913aa46317b4918522b8cfe48aa06fc78701bd449603a9124a287113c8a14279805e18a413c525b835e00ba92cc125012d495e3f08860a4ab04a4049525381e600ba8adc06503d20262174c1e922b50b8e17183c705d149462d084f2a49f1b4c385524d824a024a8f5c03923d5492e02184c4a49316742d084eea48f193c907480990120f04457884ca48b019c89d5243821e0ca48db80af0df60b9a8a8c5e922a147fe3aa87fba3fe1fea920c067013109f6121827d045948fe3e1886ca47b179c2b7523b84861a0413b513b848644ea442c8fb110947ae223863b23d514fe87d842c88ef112423b45398a7e14e222dc44708b548e603891b0a46f198423a5235820a00ba23bc55708ed48ce05685b8a4631b848a8522f827e073c0d5521983d64862903c567240d48b627485b8a45711440398569091148a634b88b58d82186c46888f51169002600480f0a44f0134234522591da235c46a5157881e231e2ea9156801b199434b875511d223bc47a8851116a1fec30d800d035513d647a88c689e313c42d484f4a447190c29987328fc323cc3f048d391d6234a422c905108a0f02910c4210f6a110290fc52f0072059a90ec8510ff518463088474a43705dc06e511f8486447a2a6c1e50131152e2a5859f0a99486601f809888d7113c235486f88ea03c43f2886ea42f173410b52158b5e16a42b551fd87aa)) (q (ReplayFast.packedGroup 6 0x862475c0a1006a23aaa35c5db03360892a34c0fd0265519e2f7946581fa435aa31c5fd22a7454c3cd54618aee43d23d3c5f1084e1e9a9aac73f26a9517e8b185fea8bb1b3c06f545b87fe4c3c1b654598b8e0832a2bc6db0eba1e8aa2ac80b12021e42a29c75f0efd51463af87a2a89f01b48d85449a89213caa26c3f70419512e2108cdca89346dc03784eca88f109436887a4a88b1cdc31952038eba480aa21c4270be2037c3d386c9240549860b7919a871f109c930438d871e0ee41c654418c764a448fd543f897649b22a1c04d0a8512f625e927aa87b01940a281e50385465e0119196a283075c8a0543ba87627cc0ae8a08a87705940af89eca87322443c854378916450aa1ac3ad038150c60239430a867013ca134db19b7e36c2911c8e50e65002600481aa8f9f1f3c91154318ca20b6c12f542f824a13baa16c065037950ae0209426a827080c1029412a853363c1418daca84f0b549c652d18caa4b42a12c6eb09ed508e1ed83c903fe081406b80db008e0b8223ac49308e949b6095926ca8430384277541fa5a20984a0ec3630a91506e2ee8226a22b1a2488a927e9b7f364c37d8dbea833171c1fb8790a82f4344218541590aa10b2475c8eb02cd504e31194118c4a00baa07c64f00861304234540d88a213b2a05c62f0d6d5026120802e90df016c4375407809a4712a02c20303fe012c0c554038a0e04eaa00c44f08a2132a313c6270d6d4fce32a93f2a7ff1cdc1b753fd8eee1c9246cc87311b14fee2eb93d084f3090c13c53f988a213da9fbc40d08614fd6311825e8447066c11147cb8aaa1f2c8fc53f386ca09729f8ca490b0629129f7c45508a215b29f6c64f0c9a15129f5c5bf26b949ce282847b021a49ca9f4c43127cf210442b40b18b9a02c405485b90796086a9f2c5c126254ade0c392b6a7c706e40dd802ea7c317540fc85c110914f7e1588310a7bb17ac0da822ea7b717ac0da9160a7b317049e253d78b824f1488d85fca7ab17049e2911b0bfd1fc63f888b0a7a716bc2d4856ea7a3089c9e7c80d0bf94f3648190cf08364e5411386b901c213da9e5c51b0bce11ec8ef856d27931d149e3c19523c14f161f980c104194f0e2ea85d717b14f0607c848509e14efe05a80e1026d4ef6242802e8a6b14542bd8534a77705dc1b853b98b3a16849bb53b78bce121427b43138ebe17a43d3430f86260f3c18753b58bce06c42b753b382f2485a9c7c401271d4ec63d6875f23a14ebe3af92308f671ecc9d4c6d127514eb60bc8546a75721742cd53a9884a1ea29d3c5cb21d14e96862879a906b20fc41a53698f7a4da29d1c82905e54e861b5873d25c54e7e291814ea73b00fc04b4851875e2142114c5dd08361d3c114539b87f20ea421f539980da09d29cbd11f09e1221e44388fca72b106c2ee879ca72720e41aa539189ae02ca9c7c17704294e36328825ea7170544995537f883a4dfa0a3c721028d08a60d3879f219a08a289ec0e1227947562e591d4a7130eac21f53878ca20972416c81510594e1613382f2a3af172c8eb53838b924c029c0c7b1224d21461fe843e9077107418f84408b330d5c41a883b108a21442cc8534a6ff0c7488453478b964d1a9bec50d02714dee3989352a6ef14349bb537987720d5a9bbc6d301fe13ca443c8870a694d8e26b9362a6eb1f3443c53738d6a1acc31953718e4e43829b7c40f0f354db61d088f8a6d71edc9b4c5090c194c6e3dc931aa6cf0fc4398878ea677100c068821502d205d497c85a1010e00bc8cd933b024a02ca9b2c6cf0e191b86067936486330aac18c80ff0dc210941885365819200ba9b1c0f501654d8642588fea6bf1fbc3c7535d885e4d6e8758790a6b30e2c8d6879aa6af1edc98f535582fe15229a9c3f122261e3a9a8c84110214d3e3298468a69b19f413b534b8da21094186806d06214d26434886ca68f1784303c5090c0d4cfe201933ea68b240c3ce53438a3e053a9a0c28120554cfe2e592f8a67b0ebc21d533b81a2085417282df02ea4ce63288260a66f0fdc2e386ab0f214cd60bb836ea60f0fec18b9306a667146c2b6533184ce1e6c8d68388a65f143409d532d890618ca995c72706dd4ca61338388a64f034410a532586464c8e3dc9321875e027298fc50b0c19475628591d4a63b05fc1b753198b964c6298dc3ab01394c663de91d6a62f106420d8ba8a62b106c3cd90cd044d4c4e0ad820aa227444c1ab531186e64c3e1ea82e0a61b02d4171530b830a10d2984c84b12154c1e20e8440a60b1d3c3cd47bb8f764bfa981c32d10894c062ef8608a5ff172430446778cee09da97ed2f703b94bee0208098911f223c48552f981a2086a97bc8030ff94bd62a48545009a47b2979c04b04b54bc6325825ca5df097412d861d002644e2976c5cb04354bae3f68812a5d3192c973c04104bd498e25e9262a5cb192445c50d980d643620a3c147067d190e2998642861301b418452e3808e097a970c65504b94b3e32b92cea593012c96452df808e04d296ec01304c11c7638e833e86cf012c1b3825b0806471296dc04b0caa0da413052d98092119a96bc65725ab013c8a442b58d4e0ad2969c14506c6063a968c36504c14b3e027846aa59b445422c52cb85960f8225bc649096d48b6273922ca593192c963c36304c14b163228458a587199c13d861d04c2) (q (ReplayFast.packedGroup 6 0x53ccac28853199a0facac3c39b0859561686794fb1796532466b54fb907e20a4133839b29f5554e62f8bb11906550c0d395530859560e2f687a8ab03146c8ec557f8b22089c5f448cd8b8e1e423e4c69b0f922334358557d90aa214c0fc938b06562112abdc3bd05de0e22abcc417044d55de8698790aaeb435c02391b2a46b042c91a557384060ce4877557185e60ef41c846938d26041e39e87808203041c080556f84a605ec1b8556d9e0a4e64811556b873e559aa64c0eb082e5322ab4cef527323e0aab3c2671f05559688790e0aac7209c4035561a96e2d92a7dd329077a0bcaa7bd54b1a2e1a34ab086cf0a0a53dc4b083289df746dc00991b292c31eb48e887590a0a1b3c34a870728ae17b4a0686b30d6a4dcca7d896112ee03ac77d8ef50f061d7413b82871de15586a7a8d16aabf0b9c37d82deaabb0ffc35a825505cd556e9c5880ea747102c8b5829f2746214a2dbc5cf0b71081610285b709da13cc23f810eaab3171c860511da23a1ac2aabc16f030200baa11c31b284555568699370aaa743441105551a1f610caaa7d0d1086546e620091b8aa9b4344113554ba99e345aaa4c40b081a2ec2aa3cc032a763072aa0c3eb2a824cd4a95d52b16c95516666953b18f1550e1cd8c5eaa831c9c39f953faa3e1e3aa9ec071227154ee133839b20454a5e1ea83c707b64a5aa9ccb11034e2acaa9bc3d5078e0db2080c101005d54d60b5802ea7f3114c9fc5533aa260f541e3952caa632ba466b819b179554be19d87248f9f1f3c321552d86da0dbc025825eaa570e6c7ca5529983a0e7455f515986761cdc8ac55278e4e1cfc3c790e10b862e1aa92c5c7170145463af9150aa471354354542385560ffc888831122020b8412180a900da508c129827b21de18a4a90c339005d26761cd899caa3f170c687551d85e60dfc110545587ea171ca2a94b6aa372154a8cc803296d542e1f595090862214c42a90cf21a61e442c885c72a162d923ebc7d710b51a3668b8ca90d1a533c3678505065253daa8bc5af09d954560238372aa270c34a828310aa233b6c1418ed2aa1f3f4c7b982831f0d3bbe7788eef05063beaa86c049099d540e21a950304354a5e881929707c1542e550916d164d54262068409179553ce20594f2aa0f01b489d550580da09eaa81c04501b1540620094f9843610d402291b2927343ec1d9468d927226c44d7868d0d661ad4a7c86fb24064742a71cef3294731a465f93990ec7099c7c0468d92720e4ca718c6929ea2f5c07587ad082e1b3c28289af136211148e887070e8a1a443468cbf0c66099c3b18cf30bb6069c11393510719266e1338ef092730e4c1f594a30d661ad4a7c86e70dfa1bec18d80df0bda4744a0687a9080e10b442990cf075a480c49c896112ee53144cd54fba8ae1d64901919729f553fe7778efb051e0a0c72394d91de153f676a8f9b022a3bcaa7dc027021d53e628286cf29ef1a543d6870ea9eb1eb4a2e54f38812317aa78c1191da953be19d83e0a9db113c22884c4a9d703ac11354e9834e08823a0c45d0e821962a58d4b106e55036229940ca9cf095417154e5a82e45b2a71c3ff0f0e1094368831b055644449a582e106b244ec87785ad0f55528e3d686950d9e528a042c3ff06b20212a70c0492291537e01281c2a9bb099ca6dce5d1f0253660338274a9af0d641f054d58be2109c3d554d38e66239443b54d18dba18caa4ac5cd2929533e3d69126a99b10243f754cb82a21c9c2a554c98bb6089aa63c40d044d531607581990441530e429842ca98306540f854bf87260eca954c04725514c2e200930aa97b069c2ed8224a97705fc2a554b980e600ba44dc89b005d52de2e393c4a96b4aac12f8041099d52ce1d383b2a9630f5417354af8e5221a2a56c6c50d9618caa55c401086952a623d84c4a94f179c27954a587fe0c6c12a82ab05c1528e28287068d9b11ec2b846c78d8e1b34319533ba8fa4cea308c48d0c21495e08a92568c0b17843025441896651028a0c4a9228102c60ff80b0a7d70fac9f554a18ca61192a3fc5cd28fd51862e99460a93f1974943447580aa11d29dac52327694eb628d93ac8447176c11153158bba4c5299ac40126694c4e1f7931280631264018445b8072116a0a1c1fd0285207611f881c8fe708fc3f94337847e0cda3e4c23d0f910aa611e82a88fb708f43ed44d38896134a423c44b108d20c622588309067112c419548d8bba5232982c415260951661fb9458a8af17b4a2b543f80d250fa962c03b25894d9e2e19366a3f712a48fd46438072190a97cc40325f14c2e2e6930aa1f3107c87c489b8402226aa4ec3fd0431520e2f794828a87194c2a152ab809e4aaa93dc4c324f5235e03a88d684c7013c13154998836433c4819498a937107c9ed54998bba52341128745032a15baa4bd143248e0b7aa4ac435043602a4896549383060872a48c901291f21748b5548d88361e6a9c5c3f70b8e200c869820b27164382a45c5c302ba0fdc10553058bb24c12a44c3e70859521e2e293c4a90b17748678903044a0df43cd54838846043411a54818baa17f2a3fc1850e7e1522a3ec0d1271d51ee2d1821ca8f3174c2e085fca8ef1b44a3ac7ad01bd457e8af8224a8e7240c3ce87990b2e0e04422547187360ecaa37c22725d60472302c50909e61684302546d8802) (ReplayFast.packedGroup 6 0x3334124829304ce31e2ae3c903081e57245a68b6504ce4c14ae385eb171557261f5840f21da522c0a88ccd18f2240c98282672b8e169c2ce85eb0a923462771c903219e0ffc5678ae9154253ac982945921da099c5598b1102a217acae383cd06e6092414980790226046477193991ded571e41f882921ae458407081952b8b0bcc1de8386ab87028cae195c11f71570e05182b72b823e5437d87010dde3ecc7d88fb50c6e197434b954b118213d4358554b82224a1c24580812a9557061d3839b15d156fe03e808115fd552e04d8e5e86eb552c1ba550b876610cc1f4896195420e745b243758222028c68b87ad29ea1b3c8e8923b1f260dd41c987711fda542c14487071cde141404d43758f5a47441ba8f4124763e4c0888fb912c20de4663809b010239baadec3d506e556ee1f5878eaa171aaca8547ab8d9e1eaaadcc5970f3556de5d094eb180544ce3699132ab6b1d14a4655b39742521c5f755b187d20f9c59d55af879a0ce4ad6d1bb21ad56ae0ca86ccaaf755ec3cc55a98bce235aad3c73f02fe0dc2a22d597288a0dc2ad2d4d92079568634a84ccab3f06bc8dd544381be1b0ca2142b38566548aac7d5170ad955fe811867720a50ae618d82ab057153fea7f86771de155f63a291d0a6971b3cac1513d81d645c2051c3ad01454446024854685731b4c9a58425057248c2771cf811cb61c141698f8702323b4a1bfc06300d607ba15cd13b2221028eabe837f0da655fc207913d02ee028c1f581110866214c42a8859219e240c869881b2776563c5f48cfd199a0e6c04081fb0bba506ca469305044a03843a28d13032a0e141c185e703e615c49e98293108a13cc88f8069057249b4771558f8da6103c60e8ba1260a0e6c2ee941b291a310c11280e10e8a179c0ca83850ae24f4c88f84f3061e1c1481e557d8a0a0dfc369957f081e44f405183eb022210cc4298855219e240c86993bb17d2506ca4680e109e233343a7847b1a2555ce23d84f0aa8b447c2b854fb836e12042b850cda19a089289ed13d081e028c1bf83eb0866214c42a89031006434caa9952729f656141cd948d1f723e543a287010f0153ee20783eb0866215440188531206554c982889b29f555060bf8339268554ae1248370a27b028c89e837ea9f7563c5c5542390aa10ca89ed4cf19b6551487d9470a1df091ca9050e7a60a344a4cec40f29f525969ca913d2835226e0da948281470dfcabf840f05d6044405183eb081e10cc42a90d32a5605dc4298903219e0c6cacb889b2a820f341ec81ff07fe43bc881833b133a1ae4363939512c9267618d82ab0622508c07086ab2af9226e0ff83ff08464e3c8738f951b2a032c069859d133a55cc881889aaa570c6ca95559da21e5162acad0d31006171ca2c8791016a1aac880557faa960dfaabed57f0f21028e1f580a2aaeb16ec87455438f160abc1f0551d87fe095439e836c92f3566c4bc517183f6433c414951d10891f2635c84f286ff31e4a7987c907d610cc42a90d32a8604448b893bb2b2a53cc1f5843310a6433c1bf941b17d10dfe1f5843310a6433c66d8c4706fe2fda9ddc401271e439c2ce85bb0f1e1c9c99a93bb079a55d28b8d4f30f920fac21988551006214c86795432a8a45c4ac294eb8bba53aaaa3d47305e94e8e35c870aa2e3550c3e494f307d610cc42a88032a8a554c86981110652549c9d1917102a243b45c0517181c20dc4124959d22e20f341e1836ea74753cc1f5843310aa200caa9954704ce4e8aaa3c39b2a8e4e647825545988e52dc5c747d78fae04723e4c7c918f153ee47b890112ef521486d47c98f9256541f5916b10aa434c42990cf0f9253ccaa1957f0f1e345c4bb872722d6214ca7994fb0e8a1dfc3c087010d1609dcaa2532b8d2a1e024bcd41b164d25dea0d8bca8f930ffcabe80e1265625dc4bc87c9271e439c06580d30b3a08bc92dc1b324b51f26a7983eb0f914caeabe80e107fe0fac8b5885521a6567c0bb90e70b3a16ec86b878f079a4caaacfd16b10aa200c42989032afa0384aa183eb2b3e05448768b8f16ca4c149ee8b8aab3f45ac42a90d32afa03841ff83eb2a4e0dbc1e688dcab3b45ac42c881b10aa200c4298903260a2e2ca2c839b04ce044c149557da9e655f40bb938f016a0fac21988590fda046c03c81f6aafb53cc1f5959d0f932d34051c4330b8e0ffc15b88552afa200c869945921c21e44051863f0f915676a79954307d645ac42988551206200c869959d02a243b45c78b65260a549c5c581b529f60e6c13387450efe1e042b88701224a408aaced16b10b2206c42a90d310a6240c1ff954307d60444ace95272ade0dbc1b883cd04925684ad28ccd260a099cacf55a5a2e206d40f995a380c6025aacfcd070736567aad0ccdb1a160e6c133959f81020a4aaced16b10aa434c42994f307d61a54a9387810e8a53ec666437f83f6088414f837f2745566e59380eb16995666aa890ecaa871b3caa1559784aa1cf41b8559581d62fa2ac9d4c92762335aac8c04701b1563ea5b8c4286ff0dfc4225585974252dc5935561980652dc5a65553aac230729a1c1af268546ee08491baaa87550c3d691d0aa8751d4a7983eb0eba1d7c13b95532b0a317c5d88c832a8656360d385db2b1710b4ac4d0d1044956160758bcb0736559aaa9c75f0e8a51d4a7983eb2aa6)))) (q (q (ReplayFast.packedGroup 6 0x595413395691eda57dc14680632be2025a4cdd66107f20f341b5817f080e0dd4126824f2caa266c13a923b1dea581c775424d86ea566c0fc8c792ca6595407580e901ca0932127cc5f190e105412754ff87ee0a7c400884502fe573219ac26729fd093e6438bb12ac21d4ca0d424d8472099c5d0896317ee56cc1fb829f049a093c400884510520ccc19a95d705ea1f4435e861aacc30dd432a825f06d201040fb565fabea3ec4ab482891cbd59762d885a30a8d596e1fc96598f7210fab2bc7b526955956aa98cdb1796200420c90cf29d5594eacd80eb2b0a2e841fb88070182594614f882705815936afa8e5f1f060a247d8515f8a2a176c8af52f7a5ee078aa71c5c52c99528e8db801323491d8e65f8c692946538c3b180eb04ea2f5c9a0c1b324bd39ce739900f26823a52739ce7305120a3c7ff564f8b8a0fa4b26c15d0415592e1418f8286171b7c13d830aac9309d4811562787fe0d64b134e739ce60a0c73e5647a2924b5c02482dea1eb0ffc12990f4aba70ffc12995d2805b006c016818aac8b107c21f5643879a10fab20c5a92c7f032c059562bac562042b1ec73f229158ee9cc827500e2497a1bac8f106e958e68dd925eac6f0fdc876563588fa13c2478c3ab064623c2b19c5210eb61cdca975631a6e61f1ea91863285530aa43e3562f84ce3e4a866c41b0bba43349ca562d8b4652aab15c7ff03c158a61338e7cac4f0b341f056258bde588e8b0806b21ad58861ff818101a60852b0fc0931e0e587601f8214ac3723dc4819304ac333e0477982f11f453c1e01e80929d9b46ec1164e4b9c963b3408c8f06ac2f16742d084f69e13467c27b4f059c963c2478256159a6637941488dec9c83392c72081151d213c261488f08ac2737946e782851a6558468ba91b705c9583e23d960d8bce13b2b05c2911f3d572601e80949dc73b8c744558f8bce563aa3dc3ff010a0b4c1b1947aa35b2bd408895d119e64c148d695c8ac13241c982560786fa3bfab02c0630126580e00a810eac030e7c0cc8f311cbe4ae68f192b8abff1ec421f55fd8a4e16e221bd459086e046aafdc5db08364c140d390ccabf336446cc82871b5d57deafb828b050a3db2afbce5b04fe3962afad5f5050e0a1473455f59f160a4472d55f3851a3e2a97ec3f725fa43b2af8c6951f150dd61ba8ce8abdf05440f955ed8bde46ec11a84f30366467aaf5d03d1d120a2c803559f8bde4584acf90d6abd30a347b64eeb80da01c477555e78d721ea2af2c07f19c1578e03281c2abbb21041c655d3807a0b7aae3c7450f3d570e210843e910b01ac8ba47a5a4761e923fec8850ff95696033827aab2756947544391a6a20e421bac42b06e9547e298878eaa173a74a6c9030a94b161c0f1530d863644ce155913293871ad4a5243758146570408880a306ea270c1f5831b05560ffc1d9885521a62c1c03e930b1f2a3974986836304a63c5cae38f9ca61b0b84355951f0f2144ce2119132a1eb034c16f41538af643d20a1c19702a6050a932c1990715341e0ca916093870fac051811129e65704216885310b2433c4818829107e1fb440d959315fe577404d8c7900fa3334982826705320a4caeb8249047218f4683950b13864992683c6871a0e4c3474491252b854c36ae984f90e0a1be4986811eaba7574caf0d34d2b29577603e81112bba317c9828c832ba22ec4aefc5dd22d9577608894eb199a576e245930504ce0a6414982390c7a575c93289632ba2279a932d5d90f324ca435e833524c957663a4874d24cb22cc93255d7854e1aec17a4aff82222b3c57494eb04ce4c145598b112ba2026c57f80812bab0a64a85d50b2b963a22a85d5cb2a161c1473e55d3aa163a1aae8c5eb0d2a141423d84cd098a010c04980650212573e8f5856cab9b0cac1b555cba476449413a80710ae1564ea7983eb0146570421688570ffe214c867837506820444a7b809b26162c1c03e8d1729ea572cac98c5f18fe2ec42c3819903c1564e3d695cd2b262f2aae6c07d04ce396c91d91d0ab97331c63894c517c1570e13b82751d761874009849108d23acaacad125273213c2a85ce83095a3a12771ce7b05063b224bcc7ad26952586204839d08610dd64bc811101460c6c1558375081e0ffc1a083eb2a163ea442a90d32b2a549c55089611f4a3e543bc876f1f3e3e747d3807d0c72197c3898e5d0136122c34488c111c21ccc2e185310f223c5c355836305c125e6ae1837512f23b8aae4c19f0e9e0e32a6dd4d91cdd3b8e1c9840f0222028c1f5842d1f52214c42a90cf1206434ca938ffb1dc601f4737809b09161a547f6863929b23e4c11d82830cc63dfc344836304a60b4c4608f2111424a8c0498ee11e023d040298069006a02847e7813f08921f0a771cacf15d253ac982826715662c447c985eb04ea4e640dd822e92f3570c1ba80a30ef21dbc3ba840f2a16214c48190cf072604444bc8f9d1dc601f4a6d8e5d04ca46041b182531e2e571e95181cf1e5d3b8e5678ae929d61d8c9828ab3224a09d458881bb0ae125e61f5840f2a16215c3ff885910361fb442a880310a6433c37d87051dc6571c4bc83eb07fe43b4ae4815107aa0b1c1b955c780fa240c1ff95c7079a0f3cae48b4d16ca099c9828293171609242f583732abe054405a81dd02360654070822eab9301f4a2c80b505ce) (q (ReplayFast.packedGroup 6 0xe0c112532d8f1253ba89ec045008e0dc2185c30b062139ae7348e5b05063962725ced31db60a2471e47638b42135ca81424d9c9604441ba832904990e067238e5b05e239aa126ce4b0ec60e043ca824d0682044457f8e5d0d1a026a57fc1110d1a56fa15ac0af05690e061c08e4b02220dd4126932d06523ea43b78afe9dcb01f455f438186ea392c3b1913d18d230a465f8cf717ae56cc14f83f507011d8e1ba811101460ca43b14e4b87560932720ce411c96044c08b8ee4a35b4e6c81741fd83fa0ccc4224d318d9e13ca57fcc79199a345c12683752b66087c9dd83f515fe01f414f811106520e4c8d6842d10a621644818829107e206caed809b1a6258a474d884504ea0e0c0388e56a35b099c1c981112c7646b404d962895ff0e4c57a8b13085a214c42c90cf1206206c57f53bbab660e4c0888c4718522afc60e83eb085a01f4133885310b2240c414883f10364c14aed8c431862026caea539b87062112996c3ad049946e629185b8a1ef54a46144ef58bde43dcad649d587ce10ca126c24d0f5a3bd2138c4f309e21354996424d9a2e4e6c63c95f32b6e0fd4126840106ea044413885ef22c2588c86b810313aa46e49dd81c3002e0514873d1b3042927561fa81b921ce53dc4e889d5005d439e200872719d245ac42a90d30f1e16eca814271abe656dc138953f21ce3332a9fc3f510a6237467451b99202570c42e88dd197d09c612695f318f24e6c4ea95b7079e0f3420091b906de0db4a7b816f048209248dd8ccd0bd60fd414f822f19d206ec8b5885310aa09c441286b905824fe405a93a0a37331e4af995b707ea09341e691b919d25244a9f51b98e7e46e2873c90321cd54fe393953eab8723dc480890310ba4c1446e8cf2a5d71cfc2e692eaa5c756bc971836a870307ec07594eb262a203c409881f10560e04179539b86ea56dcae180a3227b55249cd954907ce10cc42990cf2bca0a7c89e8be8abcb2ec46438acf2bbe317aae1d5b719d12b9e5738f9cab6f1ee477a55af86d619541b755698e4e1e12ab1c7450ae9558626b84f6aa8f17bcad754f7880206041b880470429531603981c2a7434e440174ef586ea3bd408889aea73730a462383eb11ba4344adb52eb830a435277ac24d0802570c77a43c1902a0f028b9c36d0ca254b277ac24d1dea4bac5839173049a1004b228375087e2ec41e6952d17961874133839f04ee3e0a8b9d39b01d60934200964513363bd49759173160d4e6e1268ef525d62c1c64385dd049a100403e843f079a0dbc62f8151033245b41cf81dd90221ffc0ee52eba66a0f349cd4ef5aad20934200964517d231e41268ef5080259144cd80eb22e74bac4098811105621048b98ccca5d753aca628cdaa2e70664133839f2b893bd61ba8b07080205dc9c7939b079a4e82778d2eb02350b16ab182c4849b09345c049af86523ea2138c4191052551a126c5c7049a09c486095f284e310ac051837507d20d0460195610182201c40187ed10aa23746438acf0856044413894f711da31c4070807f02352376207843284e35524219424d83f209341ba8341135e3bc46348c2907ee030414f94b722e6581c77a83c304e2038407588dd17ad09c640387ed022257c408d94f72bc909be138826f26e9590e03581bca2e70fcc4008823041245cc1604ef587e60db41b7824902a23bd2abdc411120620fcabd8844ab2705cc1b7552b8842595a778c9af1de1549e14f82c09deb3bd41044ef18f720fe4a938ef1083e09340fc83f72a56030414f94b71002201c41382c104920db41958845269656caa95c375157e307403e839f04ce564a8b9c1512a553bc63dc83f9049a0dd4088843f079a1084b2a836d06de54b4133824900961874347965304ee597c8b98ef0aa4f0fe43dc96432a4d566e2f58234aa4f1ee41ba9561100a1ffc56783f9049a0dbc0a8843f083e317c5d88199073e26c603e81dc935f07e412683752a4e31a461483f5296e030414f8801100e209c160824906e205ecb03836d07860a7ca5b8801135e26c4acd959f17ad566e86780eb082e53ac67b87ad2b35581e1958845082232faaf3c4210f6a4e6aad8c6950f09549e1fc824d06ea1ee421f83cd06da54b43258784849b579c126837516e256c45a6840b16e210cc42a90d32a4d57fe8758432abcb579457a55f386ea30e2af8c419053e200440388290fda209c179811b05020b02af3c24d0e4e0dd4ab28c2918060fa420584332baf43ac87055cd883e435aa7fc7272ac9432639e87372959093e89284f0849b093c1264b3b883e4322127c41f2cb509361fc824f18f209344cd8b3b0e4e559459394ff16c92cee1ba8abf1676311cadb880f1006522c39f8c3eab67104420c8cdaab37105c8678829044e0bdc2e895e6a27b433c89e94eb19b555a6210934aaacb5594a5b54ff87ea0a7c89e88f72a4d3bd6ab182c09cff0a34815424d87f2093420f9658886f030421b499b882e10645fb424d87f20934127c4212bfd0936b30837507f2266c12680e12732093cb2a82671cfd3bae28295a09cff10ec21f95691eda1c04af94e718dfa42da19ace7f1ce20a34743424dacc20dd41fc824d049e0cd4b2a424d86ea566c0fc8eeb2caa03ac2088ba12b0a53fc1264eeb98be321c20a873f0499266eb30837507f204441e6836b02f6266c0709399049e) (ReplayFast.packedGroup 6 0x59f216bc2d7251d51962f7841f28c95b569dd95deada7433c41f884504420bb41c356d1865a5a4ab67d1cb25e60852b5fc179043954c6a9c9530ad2f104cb4b53ad8b9a4eb2b01c5cd043500a6b4180290c65025603196030129590eb5f83e0ab675b04b215539ab6654e2b66c3b11f295b2e06996c982ea085244ec40911390b5e3d383fd2c8a109c2f891612c4623b406f81ff0f0e5afc1f082b505ae08541898756ad8f0a3c72e56c59daa39740898ef2ad470204b5156c38082024ab60c025003e043a014d1970052043a271c4eb09c61312b5fc14b0e431c8419f5351865a104c9a841ed84ea536403881ecad7b07e40fd8b26ad77167c8ef56b9a1ba4c12b5bc3eb072a4d9c87588f8a63b1cfc98e56b5834e46ba1a2c1b700c607d21a1c3cd25c5083e0fc8343068a083aa49c5cd0806034ca4956b384ce53647c956b1883e4a623cfc4150f3d5abe075946ea9d71064a754b8782b62e1aab3c3972acd5ab62f591eead57092c7bf41dd882a17740cc81dd04495aa61258f6ead4f0bc481847998bce5262336c3e507ce3042334c6690cda1e62adcd6a50e8555ee48195b92af501de2428076ad230fac3c85113a2265a42b52c75b0a4215aab51ce931d2a126c74756a18e4e1deab4fc75b0ec24dcab4ec5cd23695a6e57f95c8a68346ec9a0802ead33148c0a783d90b711c7e33f871e8a6b057c29a56979022210493256958826106c66d5693853e0fb440f528f87fa4a3a932c32d07324992b48c3f10f255a3e407883706ad5a36069821cad1745dc3a15689874624e498953e7865a1024af293e707115a1e1ca9416ac033dc4876d60121d922761ca889ca22f0fbc88b95f0ad0b1d4ca645683804e008408756818ebe47bab3fc399071559f635582e2a6071044981567b87de056cac293128e471c8c291833eab87106cae14355865a0d52b3cc6d30e1149462ce9250aa7f103ca9f45258a4a1c92b3bd66b0f3959d632e9440ace71e2419e83e092cb433c4818964a6a71cc42e1815f26a51e7e2ec879e835b1aac3938792835306b400281a8ace311ec266566f8e22138c38453e9a1da43840a893e8970f057c5c3510fabe2443c9b3566b87ee59aab36c3a30a7e4c4ab35c907121a59a618390daa67b107c99e511782ca445ab33c03d01ad59960cf91aeac7758ec42956638812103c66d565ba19e240c126939501c2596a9c9c2bd108920be9c9882eacc30594767565b8d720c52410c6750c650d2e1e190d6868b0d2c1a2882105810d0e1f68342a7d31c9c86a430787ee4fa215ac30705690d0e4008807108a209c1de8343058146be20a874f235e4c12b2cc40d0865595e16f96298ca258a2b2ac2e1008e594e3258260ac971cd48d1563ba19e0932b14c04104c1581e0ad92fca7d3200c86990ed069e438244ed3e9113958061a890e0abe71cec3c255f187de17140b2820a9f6b3ed4a5b537b8b8e05949bd55e5881210c2886c3f70b8e200c869910c92cb106c4b255db807e0622a5ec41329794436a2c910d0f2157563398764ab9f0a3c84652b1809e4ac2ac2c80510720d4a9a8c1a70bb60e2c9a88224aaa70c7c20e843caa9720e4408551baa36323c1d08cbeaa370e5c1cd8c96a22f445c1ab54d1802e007c04954898e7618caa42c3972079506e013801901ad3ec6b258fb0a4d711542278544a4b3011c022836aa2ff045c72e50f78dae5342772caff24b20362744c36f00960db257fc01d002603624afc5dd0836089249dc41b290924de01e926a849b106ca0d40a3849a44a4051468da73601041b5437582ee4b8c9c740a3999a0934a6780a312be3a2487b837517d24c2c1c9824d05d60d04088841319d25224429885510ae433c48190d30ffe24dc0cc95df15fe1a3468e81e10b0e342a49bc3f5126e24ec5868b130b861e443c7948d272a1abc35687290e9a22d21bac24d06ea533c77250f7875a028a744c95f01460e4c1ba8e89183a32fcaa995091f6b43eca444e898146257c1d6824d299e0dd477283f51d122fdc5eb95851f6743ec46e4e899f66104c74495df1a2d3ece1fa8af515422c4ca8d88dc9dcb43dc5d0495f8756028e4af80a29d13203c867880310a652dc5508b71073a52224b1d1e322fd257ea67824c81470dd40518ee51d122f2c4b1895f17422fdc5eb8ab307ea23741ce88551f2a3ee440190d30dde1bec38095851f6a3ecc7d8930b0d5e1ab432e8bef2a96170c46094af0f1d43de2098c2921ee2afc62383eb2b8710c486895de9d130dd477280a32b823e54744824d05d657047dc86ef0df61c047da8fb31f621ab432e954b117e233c36055c1ab8232fc1cf8af49dcb09341fc91089d1330740888abf1dca5802051ce89014633a2744ce8908020934884c41d063e10ea744c3752212028c6148cbf17ae33dc5b884131d114426ae1824d063e4422ae1c24d06ea101c20e80a3185232fc5eb8cf716e23a262ee80c1296e200440390cf0fda506c11280e1032a069c67981f503e205ec03c8111023e13e4adb847b00d2025a3c6c2871d110aee15d878c8c8f192c3238370ab7f11ecadbc5e72b9d56ce0cf819917e556b635c80e1061d4e5e9cb830eaa2b0114a8a553fa1ba1e72a94c2b127210c3612282430619540e29181bca9df13548da53bba6a20e1a9cdc36b2b5e097a3cfc74f0f3d0e0e20a85dd291a))) (q (ReplayFast.packedGroup 6 0x14f4a0584012aae0854a188e72add31004aab90ef2dd15c4e307821c8bef5c4c2fb576d95e60ecc42d88890bfe17542e98a8f2d463422bb5c68b0d1e1dcc379952d048e0f543e352bd8a464af2bb3ca232ece2a1abb4c4fb17b633fcbb3c41b27f514f6ba5853d2c17036ca788f971f3639742528a76aa2f545c2ba47c59f2a582c72e4465a28611943e2865306e15d967488285204d5d8e53d8a612cca27e2bb0c4fb2a0f33e42c28af8aa07179c03695072b9615ac2b8810d2a055d7e78b8e5d22823e5aba7d74f08cd2bce5798af10afe33b2579c5850aee2bcabaec40f2bfd5c5e448878eae1f036c76c56f9821a4492afec5c10b7a2df2102c2051dd552c62ea91bd881e0fac8b745b7809e52c2293c32908db0bfcb2642058a4e46f418d91252bfa11b4380847d00de13a427384510a0a1eb42f984cf040a08c6380964c840b0c6c1ff87b90a0a0eb43b7877504625a0cb8b9175040a10a412a96f884630ffc100810321de596c1b98231031605241e985b6acb7090412a82c7228e1494b1851bd88a201bcafe85270f720ca4082846d021a0bfc17d8303237a1c0423d85050f5a133cb978e4b2c9a4aac6d68393075a5d6ca9083e32e7e2a3cbab965b0836214c2168a6cabfb11b4293870108f613a427385050be65c3c1ff831b2e720804afe84ceae1f1ee42368527065204342f986fb05660bfc17d8303003216fc380847b08fa13a427384510a0a1eb4267804908c2013402785cf1b5a5cbc319970f2eaa392cafe87372e7e0f8c3c0839328c62a3cbab965b08362004429820b085a27dc0ae8a6eaeaf27bc2c28a24951f2a3c2bf8a02a8c7284c2c289eca4871754a31446d8a4e1c0403784510a0a5d5cbae84cf0f721c04236831b05fe4aac19a446d880211b4921575d8a0a1c04228806f2eae1ee43ba84cf24860414181831b05f64aacb80975b9b5e36341478d2ca487100496b91492486189408195572a8e0dcababc4cf2e9f10040c080490429239e806902905023a4a293d74f09d2139c28285f30d2a1c2c3558db111ce11ec28280170d2a133c32785cf2bfa0f2c1ff85270b7157f600b85cf2bfa013c02697572eb31dd41b95757802e013402785cf06d657f61ec833b2bf95d561d681f6aea71004877836f06da0904aab574fae9e141434a88e791ce1c2a057c40103fe01bc228821504360d6c2d183e1220602bcaab5751a2ea5be2ba7c1810802141434a870b099e18ac10a574d87d64fda91cd2390ad525060608940ae232984b888a6aae97036c7cf8ed51f363974258811914ed5d2623480190c655d1e92c80dca5030ce494057459f3e3e041438f94a8171894a0555778bae089cabb880ea57b0ce495e46278c3a189a888c0dd030e4442525ca41297a292aba0d1432e815c161b197048e731ce48d14fb19f623dc2ba1d2ab2e83151c1b48544ae7f543c08c8e6aae7b4fb435b573ba81a133c23e85392c621ce41b756c79ede5b1c7cf5739802a004c087571389f65c4a2fbc5f719ba315caff57378bda5354213922b22c15cd60d881f0ae6707dc0fa816b038d5cc61e683c30d1942168428ea5051240d2a08d411229154d60229534a1434284856849f1d795cbe7ef8e6705123e226d6cdad1b1e0a24695531187fe4c42908d21109d95cb600c80dca9c33f7c3308fc88c57193ca7045278d6e18ac293572b807e54d404c5727807e0dca76bcf811ede0a0472e48d9872610c235fcfa11f3e3bcc7d18f990cba1a5c02d849b0d7e236491b4e479c8e5c94b938ed6ae53069c9e7572782263992b92c115022e38f2b91c0692e43010404b480d901a0892723cef71d9604647234ef99df23f4476c8fbf1fbe04542518a76a2ff3bcc8bf8f9aa79f175c9e78224ae3f0304590571d881a5532b8dc0412b45535e1af94d6ae33305452f93d716bd5c5e92183ff06511f3e78e8fe10f9e3efa802c1ef06c607d2800d2ab2d86133a19ad0052e2e4004141828f06695c5e8028291050e0cd2800ce7505124002802d0052e2e09fc1458334ae2f40dc1408ea6a00b406480282851cf15c560bd816b2375407680e971505060a3c74257159cee0a24801501da03a3b0c1409044a9630ffc024804d29615c4e5368a47081657fa573cfa71e5e2b9c7ca54f19f3653c472e502bae26408c81582911cf95c4eb898e95050e3a2ab89c289050a414a014c633061a00a28d4d1a905c60b8402295bcae2310249f5570f89ce1c7ab86c1b50ad95c2e262864f0d6d5c2613f8f6eae0f52f452f5705a2860d942a557039f123ebc1438fdeae0310040ff9521a20654841f056ff911217fab7ec3eb08615bee035806303e557fe1f595ff2b755be6996963091cf239c26756f78bae1034b7ac5ff101a089ab79c39b17495bc6a0b8226addf105c9fd56ed89f631aa994c41126515bae28680d102755ba610e802f0b3e053a9e8c5d7081a4f42b73c5af09ed3ca67ab8e9303963ca2b72c58514f11f5e3eb83b2adc70ca438555618ad255849f154df803a537ab70d5f10ea652f2b6fc0fd27b9064600f801303215b4e20b81fb2da5522639a9488adbb103c2068bf6adb703f447656d985ca012c99c56d7853e0bd2aa5d12b03ed0d4e196815b06a65b5414081dc86a70cb41f7815b2bbe552c1a956d588360664b6a567d87260272466c3f71006434ca2c88cd016a) (q (ReplayFast.packedGroup 6 0x1be41ff86292c2201b481546b3a8b6450c2a54029840a10dc39f930b005244f48d24029840a10dc2368ae70c52042c985930f0de645343a290df0b7e0c6c3558db10d66270c155873f07fe03843d68e4b29e2557c129802923da5d9c2a58a2702e6179cb4f81bd27dd00a61ff84cd0052139c27483cd07a65cea987c31b22012b9e102843715ce1bcc37d914d289e40aa573c205086e2b9c38080e1229a513cb2f4ae788da18a421b83ff0e1658443b6977100d601bcac78ae693ff16244ff52818b5616d4276446d886e5dfc21b9281261e1c04236530f840a10dc940810b0e7e50349278627261e09ec3289180a81b1cfc345868f261f54cc1e683c32a594a063dc8329040a18a4985973925021bccbb74a27951e4c544f7857f144d4a0638586950d1e11a4b05519987f246628cec5e7281918a621b82050bde0434084873f233a4a04314940d0dfe5d8a940c3ff25020db41b88247030e551a940c3ff0212040c1208253237643bcac9519d840a043421b919d0e0a1bfc8a6944f2e89467610287b9021204348ce832926165d2c34591392c16450c76b519d886e1ee40868695099a0ca48ce524793f615fc541519dadf240aa802c4fb16e9392e12082452abd221606b8253261e496221bc7b9086d00a6266940100de11f48ba932d005110de1028779086e141438297052d8d10de44287ad233a08143bc86fb086e0c6c21493992d060ffc3b783ad0e7e3f5c77584cf280217dc22e8dad00de5d4221bc32905fe0eb498580e12e5e24ac7259705086d392e98580db02160eb480290011c965cfc48d519d8ef20814442930b0e1646741ff92472e0a460418293992abe525c08292b701ad491e1ff87790ede1cfc77584cf2802117c037847d234a45d4aaf824106b2468c9b9519d8ef21c2c10288850c4e502ca82976f212a401677584cf2802117c23d9235286a3f6628f9280910b0eb40868779110a1c14a804885821a4e64102930b0f721de43b7873f0212040c2f7940d110a1bec19490051faf14a41a09705203a39947eace6b248e5dda732cfd51fae39947e98fdb1fb218fc259949f0e264672923d50f1cd613ecabb500587fe133c2fb845f21de4694b2d955f06e605cc8cd4885a7320e4c3858885200a4256b829180a00b1c2c26785f708be43bc8d193731b6f09048c04885a48e4004b63473980fe0782342c33b0e7117de23e86848a4f12ac84a4205910a0814293831b0e025c42102c527110a0c6c38287010f7208143d683ad0eea4e642fb84292e7203842df976708ce36dc8028dad01094016b72950e8bef149c442831b0eea0eb438287010f7208149cc892b2732040c08485ef281a40142df82012dca090412982c706b20d8c8dd972f2ef65d842fa85f70456518c9f8814f0a462bcc1fb916b10aa216c401888911762a02b72d7871cd65d842579503adca27e2802c3ff2c4243bc80283732aae51eebc3891f2ec2543a802c20128f608acb7448858a4e540c8029771075a0ffc0fa81f7110a05dc0bd91a52abe0da43c0925d20555dc61d683ff0de607d40fb806b02ee4404b085005aa060eb42938103200a0434b8850058bde0eb437f87730de65034802945aaa075dc4a8187c4aee3540c10286ff11e71db43b986f311e55d8e89c964cae234e64b2655038f72081407087ad07261dbc3ba87792ec65c4427c84e10b7e540ab88c70b0d5645142df97672e225d847ed8fd91fae39947e997711f795d8e3bc9762af170e4c923870aadd3090416996e8a5970ffc1ac8363295608542d192caaf13555c21a5767aece3f42802c24104a6496c80257879cce3f7c1478f74a2030ffc08282ab22020b8402380d6af0b0fa4106508fa11e426c24990a6a71b0914170508f893e12ac847453d8b7a3392293c7b90a7a4e3438083ad0a4d4e3629e83ad1f2e4e32bbec3eb11b94e3629e977d0de60eb40fb817b271a4732bbec2050a7a0eb4232870b0ee65df49c7960a923f245c2c1891e92573f4c7c382891cc923ce7cd8e5d1f463e9c7d28f9d1f2a3e8425786650c7e1c4c0ed869711e624b457d892b10ee0e6c2bb88810ea95c46b8885890b0627f2923c6ab1f3639747cf8f9d09625dccb88924729e15da68928f951cba0a147c05767aed25d9abc1caef0b1229aabc0c58519f15dfe3828f978dfe1f1229ec2050a7a1ee47cb85270f893e5e23287010ee63e5abbed13d23655de64fb858514dd3e5e7ca8e5d1f3a3e947cb81db0a5a2c0abb6d139205514f62df87b9040a1eb43bc853d09f21c14270950387263e7487395032ed95d8e0869501a732439a4ffc57d13fd439e72e8f9f05123e0229ec7790eea1dbc1c987b9040a03843d6853d21ce0ca4085810506060bec17f97792a025d8c2ce85a323c65034b805779ae5e36b4bbc977ba59e36dca6b5779aa1e10de21b8e6b2eef12bc53b4db79b6a36bc6968d9d2cea36da21bc4fb2aee2dd421b8c2caec70e4c0ff84012a02167c2ce85a30ade535c1f0832b203a543c73584af2aee5d8c547557780fa2be2873c0e10e161aac3138f9d2ede042cabb84012a025dd489a91e321cd55de2df80db29e2518cbab971107ee55dc2c4840d13ed5dd62cf859d0c1e15bc24457739cba3e8c7d38fa51f3e3e5cbb8c66528815dbeb9c938d2d8d14f63bc87b9040a17bc08681030212503419493990e16) (ReplayFast.packedGroup 6 0x13c488f847b08fe400480e892b15e60ecc42990cf15fa5d5c3018e6b161707448be4afd9cd6045c77748b989e2447c8734453a4ba15aa18ad2d7224a3b5a029c0530dde0c5437286ed0dd200a445c84530e7e2bf48a6945b2b2249248f5974095fb1cfc37786e515134694b82943488a7014c37786d30dd24e34014831500a622e437783ff0dca440436286cb0dda1ba42f787750ede2a248f584ef2c6254bc22994450c652a26228802900a60eb43b78775062a22e437783ff0dca440437485ef2c625114a56833b2c661494a62822e91731bbc1ff86e522021bb437485ef04023bac267847f2802139486488b928b60954a56878906760dbc29c862a91731bbc1ff86e5220243243b7862b08ba46a4a56462b8b6e0ffc96b8ae705c2498498844799d3e12447504185a0fa124c83f405380520c542f7862b030a1c04382831b09e244943d687b90df611e445c84651512511427984d727f2087c19a824105a6094cb51888524b607cc0b58369005e014c62b8afd16160a4414284af2081315e62b8e43050e3a0c71f8e8124ae3922721cebf1c8a3a1c7638e4f022a0bc49f84c579d463a9c74f8e4d24ae390a585cafd05220a147819041022e29da57ecafd051240e481d967520652bf681b90831e1a422c178811727e12a268428a891d860a1c7424a8985220a14822447989e244942f784f30b5e22e49fc87750ede0eb4b18952f288a11e44428271048251ea442c5bf15e622142c1857d0b122c2a442c3eb18ae45a42ea95032ec2459a23cd01d05a63be20c2c029062a18ac2f793f907fe392cb2d847911721cfc8a686f928b64404359825302fe061486b925f079e558417294df110911e67258315005217bcb2d91330c564fe41ff84652d061be488094452d8e13dc2d784d72dca40ac91d87810e6e0abc32d96e907fe44045448f0520aa2bf474a8e991d2e3a6c747949f00b615548f8847895fb076c145829120e64194807855504a60da457e925b03e5415682990551d16415c825904d2df3527c8f88474add341bc749829120a15b96b19856b0ec20abab63c315005217bcb2d8e4b2266597ab51d63309060abaa22c73d28895a0e89984f12cbf4494815565ba7f20ffc37f868b0d1e1db43b986f309e644042d79533aa5e0aba725c029062a18ac3ba8e4b11725c1437c8ae7286b06149884e4b875a1de43b7877507260c5489980290c561ee42f787ad1c9613e437c96312a6613dc2d7856b286a09d4038822eac6316dc233553380520c54899862b224a0ffc72586f9220213e41d687790eea0e4c3dc85ef27f21eb4a1a963309060abca22c2550cb10abe31982af2c6150d62df93ef15e60ecc42d88890bfe17542e98c85081645a2725c7790ede1dd418a80290c561ee4bc5462b8bde4fe41ff85052c6a1a5477584f3099e11ec23f85af09aa135c72592d70c561beca1a87750b6e43bc1b98757045d18ae385960b0c55392e39f95332b2518ae35a83ff0c564b5c8a48e4b009a5112b05c6b507fe1dd43b7952f26e6090412382451c960dccb23818528355746a0d8e4aa96b17548b3528580e240aa18ad4b5062a17bc014873f2ba21ba4376960b229a564492491eb250956462f79590ac17574437786cb0da61ba418a94b504ee5c1473955d1862a1cfca5a85ef005222e438286ff2ba24534ac884f70b5e1684942d7412509574639f85ef0ede5c14a5c84f70b5e564c2b5953324be01c473954b9ae0a447c73948b98bde4fe439f84f309e216bc2d084d72b2615140c381731172497c31294b8a96b0c542f780290a0a1cfc34a84cd08f611fca99959309e61bbc28285ef0e7e1a54266847b08fe54ccac984f30da6133c22e94b5269a3b5aac9c5af0b421522a99c17f02e6070c92f4315805217bc18a86e50df213cc26a84f10df61bcc35b911f0ca239ca18ac0290bde54cc18a5591a45608baabbc3f3041545a6547976122d234242c18d1aaa675734a31d129065150d696b94350e6e1cf43198019229150d62f792849f2f5bfc485434ba2a617fa18ac34b062a3e5a544d6a30b0615f4544540daefa2bca1a5c315005250d4a06974b0bde0d2ca31550189ae13baa4bd765209d503618a80290bde1004a0694638d1e1dcc374952d27f20cecbb55435862a1a54a06c70b249e4e369a6902aa50b435c8f6c3cd07860db28a5c17703ed0c562f780292b9a44a41949129062a1ba4779d34d21cd0c5618a80290bde573489487ad01b61de41d6870b09f214147798e5d1daa3e74089938c862b17bc100802908021ee43ba914b0dde1c1419493f909e613c4a4184230b4216d426b911f00e60c54881955707aa0dccac8821ca2970eb43b787790eea1ee420083930bde00a43d69129250a1ae4376934d23da17bc86b83cd24be133426795d108fe4aac8a58372a50b100438587630a0a13dcba7911f2ee64fba8f6d3ef250a3a448f6938ca50b17d4bb09783150e0ecc2079284a71b5e0c9f8840b27194fbe749906f051240a29c6c5bf2f060fac8b3930f8baa2a1a8f6c07d01022be2012c025002e03628d4c33b23454696b828ae6a20309049c64ae787fe46a2513c6ef0dd211b2314d2d7239911b6184902a805300a437784378dd20c2487342059ce6535c6f68d330512373a014c20508da00a438286f9086e4c2c880443788da00a438284370dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x423c8508a279d5e128c7614455ae82115488349c187ea1e3a495c3f3041909e61d68278910b4cbc0144279910a289c13c488584f21bbc4e0427980520eb4442870106420c9457380f901ea07dc0bd816b04f207dc0b5817b12552bf6a009411099d2b9e014888506421c0428684f1224a0eb4b264a8f87d64722525cbc1260a2f624ffd4390bf927069be8028910b00a4525850d151e1bcc4428084937b27fc4e085771379221607a80f901fa0ffc88083ad027607dc4429732951f00a452583ad0a1a04e407f80f901ea04ec0fb80cf02d609e48154a8982f6094c1b5448788a254849968487232d292e1d680290a1a292c3798627027203fc07c976c94e30eb4ad34a4b875a00a4286870b0ee604ec09c81f7015244f490d49ff8afa160c4ef492b866a4fd40fb833502f6502248fc53f041923ce0b592bc91733a441409026910b4674a9a480d8baa175c2e98bf48f8b16fc2fe46758ca64522315c0eb2ddd18a62ea85d714550e06206946a86d34e2ca2c83d521950d6e206918482e703acabc405388a2529c242919e805305cc1ad831b0dde00a438284f1224a1c04029964c86b7014c1ad86e90da61b2c1b481f52a7a40aa1b4c05302e60d6c37483ff0dca4404376802922fe3e741b4862b2492390c4ff873f2c66516c935825529590da6369965e86b705cc014808500a61f12042c3ff0dfe1bcc26e92952202114433a868f0eda1dcca994053875a1eb4029817306d20c8c18d80290dde1c14928854306b613c489292950e021bec1ff87750ede10a4a978085070220347eb8e4287030c8c377870509e2114418d91250e0211f423d84cf101a2a3c1c0845d2ba20aba1c0c6292eae503442990cf1496180c5858380901b13c418d91251c8e0b4c57e950e810b369c042901c86b70ffc0ff821b29560b241ad842907c1150e2d585b509e50da61d6802906d21bb48bf854323d61b2c36984dd0c561dbc13b93ef253a27fa1b4c1730a8600a427886f90c560da41d6877515ce2a241b191432ebe3e722a1c3ad0f7200a42a186ed22fe1b4c372877902e620343ba912527de2a24721480d8a861bb4029817307fe1b9488086d30ef211443d6847f099e1dd43b785b7224a10a48c08d9304aa0d64a56932d0a4a466a2a1c3ad0a861de4228836902e60ffc01487ad0f721dd488f830f101a1be4573910115120954b51888527dd20368bf8f9d212a390a2a1c77908a205cc014850508fa133c94a960b0e150da6014930b06d218ac1d685430ede1dd4014836909ba13c4b0b86f929563e741b18e4c89bb1bfc26e462b8a0a133426ec6e909e10da60b9930b00a600a43d687b90ef20eb43ba876f223e0da426e85438dda45fc0c344dda616588423381ff061e10a4965977320390da6228930b0a0a11fc1b484cf0dca18aa1b4c4512c424c2c1ff850508fe494410d94ab0196555c312910122921bcc26743158bce15b20b9c173117207dc0bb831501b6437c28286ff0dda1c140b5817b03ea014c01485f32d8a3e7448f85cf06d213742f381b727f23c2226ec1f5250a5cca1b4c45100e639240178d9327220f7426e431586d21bbc4068173117207dc0bb974b02e622e41b486ef0da6203486f84cd062a133a1b4c02909e220340b988b903ee07d42a1922b0f020da48e6454383ea13c4039845103ee05dc0b5817b21be133c96b914901b6150c31295372741203601486e909e219d40b988b903ea01cc228870103ee05ac0bd90df22fe1a5424494a709ae00bc48f8f9c8f8f169cb734763901a17fa35fc6830c6518a6537857714e1174660a95fb184d0c4612387c682e722e401481730dd21bb437783110ba24c2cba545d18d7e3baa188d17f0c52061e7218f9c82e722e401485d126160c440b985050e0a036c7ce96c513fe146c49596172e8247320b9c8b90ba20c4439f802909e2494494a8c570ec615240b981870a8a1144985974101b611a4a9b8e470c4a4e449de89fe8ec700a427888b906221afe23f900123990c462e8873f117200a437f870109e2494494a97432a6e47b418897688ba31ee445c802911e613e428287050df21bfc7ce8e430ba2036cb6245d19f3a16fc2008763125613dc2e885e70bfe2bcc45288a71206434cadd87270f021d149b786be9257447cb2648f3917200a44958e4511e6315c72180db1c8d392646b964c91e7391445c870111e5391645c86950c5318a42674c579cce3ebc1488fde925722e4014929509e211442008e490f5a391462b868312565c0a724c76d0ee654bcbb54e45a4a2100410d94ab008a13c4b1a8695099e11ec8a485430c421d943c04c57a4a2086c278876315fe29eea5384888f8f0f5419d87c691731de47228c570ef21dbc3ba88b90a0a1c1437c9705297239347ce48b998ae14a41d687790ede1dd4014834109e222e488f86fb0f9e39947248e4a93ff27fc4fc857f14f5392eb828fd49c934c2c1d6847b01b6391c9234c578ef21dbc3ba8c570e0a1bb437c8e4b1f3a447c7248e4d9f423e9c7cf8e5d1f4a3e8c7cc8f6f0c6e1c4c33286970892480411c93489c9739cc7ce8e49a5565dca62bc77918ae391636986ef1de5315e02987b9075a1de43b78775072600a4278911f18ae1f3c495c92b2ec2390ea818e3f8b12160c58147cf868240747e88fdf1cce3f847f18363255612c438987ce98af) (ReplayFast.packedGroup 6 0x4bc6f54f0d9b5e3c26120864b10413c16019917a8d7f1e2c3c484510d7d3c0e2aa8472910b16fc4424ef980964b4a779c4910c8520863c5878908a2208276bc04705a63b1e09191b29d5f0a1c6ee4ea39bfa126c6fd4ea18ec215aa74fce9f0922126c7074e9f9c3e129c7054e9b8f161e24120844f0cae18ca74cc63f0a5a115a74bc63b0c72385a74ac0672e413a3e3dc83ab2aa53a1e1fe82148cd7155433587549d070d8c8e54e819cd60a3c1448f6c9ccb10341f2832d085a5b4c4294e4fa902458caf24e4d87f60c8c2204e4b881a175c8b34e4790aa216c6d3c80321a62224646c8bb21c126f62f2841f22c119ce2a5851b0a9a15142ce93328a9b019401f854c8acf19cc723801304f61db46d68e470ace010c3b8804f2bd60a1413f8e7a8acf391c00c801b0d1e19cc2458dad0ee21da43b68e4b1c9a00fc0208e4f24c61d6c2b394ad055e09c431989bd024a1bdc04d82b32e72526c19449bd86e2152c6d3906d20c6122c25090b51e5a407c4de834d0a663232727cda7214a424c25090a89c971db43818e4b223e3992725ce471c9601047274e65a0e2419c24790629c9f1c0c6d6876d206209fc8094e4b8e061db47274e478eda392c7238e4d0e06393e7279063095241c2727c7030eda3a72726ce4d1d663b142508ec09c9b393425784a92131393684e84a52161392e3b68e471c963f942478fc49b4f369c84e848d2161369e23784951b4d392e723876d1c96424c85484a11b4e1c0c8334e4ba5361434723876d1fca3f142508fdc9c93143409b4e478d1e122c2344e4583a2155c2c6466f8cde464a6d6c76d0ee23ee26d3d099091e4292662cf711f060a0472f4bc387d65662580d55121752bf62bb947895e3103c2ec8a7ba74a5df24ded0a92456447c7b58379208d26de2ea8f9726dd26ce0978096935705442a5498987fa580a4adc5af0b4215120c8c1912739253e88c858c869717541a549378332104c9e748918b8e17e444890e092430ebc3dc95b0923f0054009808f2a9523d6b1b8753044922de1969664910f58ec1d948858baa0fac20785ff114a229c458890321a621749b7878f08621d1439383930f010c461f28a0884f34d9c3988886815f0fbc10540ab80da453a042ca7b09e1014e20c9242805b09dc13a861d25b900a604287ad005209e401684010a1a02ac21c870106421bbcaca80af019a031c091930b24a213c421a845106c605bc02985ef045e01cc57e9789203a38fc4db40538802494421a816f06c613c42288543261656541c981ff0852440c905978900a60a7423f8310815f1004099821b01fa183c21480ae8623203480e83d717820ecc1f5885310aa433c4818e3f062207ec112881f198a2c041c18ae086232f8c5e1930517bd02ae0148085005a1eb43dc877906221b4c9a6888501a202ac9be80fd08520d847394311805a1de43ba80290a1a0214385888501a203340639431281604e407c83108f9f104ca7446d9825224da359c3fd2c8918b60b693428bef16fca92452587de4f92274c1052a510f6e19e852485671b6415943c987b636c435583c905c9121e20a947288db17749e6445580b648fa21bc06b11e90d860ff83632c5a535a188c62d0802555c8778372810b02140148325062210dc014850d005a0214192831101fe1de4aca90e6862302142368028810b00a404283210e021bec37787b9005a09e428687ad0eea1dbc1b080fd01f203d4aca8dad2e5e03841c98455099a59c426794ed0bee139c274880d03824aacbad831117820ecc42990cf044e121c3598be70aee2f92359c45f1fb200ba243c95b0afe2482188caf30e8214e4188837323460f1ca918633135626cc4c495fb129d1156b9783930682115429497051cca17d42438bc10766214c867822717b6162455644879cd612bc66e43618052143404286ef0642565401687b904f21dbc3ba87010f5a494494a854302661acc21487cf016a0e4c2df836108aa59c45798bc10462121a1b0c54922220d8445b46b38a1a17bca3384f3079a0f0c26b951501b9121e5bf857716f9115671f950687af0f5c66f858515d90f5e2c4858315e10b6e20a8c5484630fa448f4085805a00a4286813901fe4e643bc80f5027602148c0418b840659ca042c04701b900b61188029064a1434435802904620c9401686e90d961b4cbb6402d805208c419296eb046200a42868279064a1ee409d80c9019e1eb41ff82db0de60214347876d0ee61a2c34a910101fa03fc07c945b05963e74a91802d0d660dbc1e683d707b244dc87784872b1e26f2016c2cb0192033c28683ff085244d4bba8455031600b4a029673055d0b6e11880290a1a0c9409d870b05b64732236c32526f908c611886ef0dd200a4286846d02712c2e2ea91550bf908c658587012c9a00a4585823106424e6262bc5e7242108c60148b0b06421434278912504612f06207840b08123182585c0290a1a04e407a80f902762f042288c5708020334ba990ef0ee61c2c58592e298af00a4286813901ea04ec6d386f318ad369e3858773227a03725e0c0290a1a04ec27880f501f22f04379860f2816315ca5595570c5b188c31686b698af037402391cc97833bac014850d027613c407a80f901fa09e4385868f0ee644f412f8371226a563c89e80dd26165d4c4de8f9c9617502caab974695cf)) (q (ReplayFast.packedGroup 6 0x3844325878b07ba1e241e582410ce218cc00d825f13be1bac17249df912a384432592a91bcd22560118661112a356c33588731186379c46f92871c25237e3c5865105aa1ada44acde70d0e000423787cb1a6e0a246ea830925011f2e0208063024a1f0626280968cd7016c91b4623861213ba2b9c6712501132e8c7928088eb0b4c09481d488b70f2c2d1836303d6375c0c6812904350d960008da2827b00dc22c405f8dc64a02002c69529d900066d4862308de008c3c48001099600147088d3b00aa017c32a92db2cba35cc3a1914103ae14bc1b281f30f9637fc718828524ba376a02fc623000a38440008d3b1b52008c717852d23f621844339183225e48047228e311b0649746ed82851bfe1dbc71940058cc200046d48023000a34dc1448dd51bce1bc437e8e151c26527c45f91832402017470c925d1b01001600286610c4636a4237800109961e2402f813d03db195496d83652cba1d0a09ec6231b52000423784cb0cc2001402f863b004604f432886fd0fbe35bca208df2827b36a43308023027a37cc2968d5c827b36a43308001027a38dc23a8d3c827b00046d486f11a8a1984011813d2df238e209ec6612881017e69a805f2882381202fc02325b6597402f8d6a800b19843118da908de0004265802305220a1c69b8d2f000a4b6cb2e8d2500bf14bc67c40059a6e0e4c6a0852d1bb2349c92e87808003188c01180410002195496d844304be36bc02f863b000a35ac1438d671ad21bf48c682d31aea35dc6a4949f006e4b3202fc0230c4636a400084431b5e19846fc8e0b050e37546f3918d1c2a527c45f918300ba360492e8f031c31001601186231b5200042218daf0cc2217c4309183000a017c3b38e0880bf3c0c70340058046188c6d4804100024b041a08daf10be21848c188670fea076490f8005246d00063118daf1b5216c42d185450082008c3308e970002385c02f805d1b0a04f4951812f1be504f60008da9004619842d885a30a8a3a5c70b805f00ba010470282871bc237cc37e812f231a38dc94f8d551c71017e011886d10e64484461845b1af2017c70282871bc237cc37e918d1c6e527c71c405f8fbe0d8c6eb865103da4bca000ce0f0002017c09e876f1bee008c3308da900ba21b489085b10b4615140978dd711bd04f66d480230cc2017443988c30b6211bc2d581950ada1e243c387650cf204f41438e031bca527c37e8e00827b374c6ea852d1bb1017e70785b10b46151402f8d91050e366202fc0411b52008c09e85731afa017c6bf812f1bae35843e0885e8ae7010403281e92546141c04c413d9b024a8c0978de68003383c6d485b10b46151433580010a5a14c46c08d6d027a07a477c40019c1e19ac2d5846f1b5216c42b585a30a8a010431180230f02361c2aa8d010002360428892a28003155401189df112a224c89091830ae600048fc49df8b5611bc2d8856b13be2fb26c3cd87254604bc6fa4bed8082008c6808e1f0b19277e0328d7f0e0a1dea335c5ab08de36a42d8856b0cc2168c2a28041004609040ca855700ba21c4440866b0a5a4a944ef8e1b19a2066400f963917d919ae70c8dd50e260e143354e0f9b5219842d885a30a8a008c03392451c1e017443888811c3614b42988e191ada1c4c335837d2b4a37e430e87de9c37155c2d5846f0b6215ac0208023254a387c6804e0f8b5611bc6d485b10b46151474b92450ad6019c020802307ba0f4c7078e1b1b0e36042aa852d1a02387470fc1c90a22024a70ec555227e1f2a70dc0672546049c097830b29b1383e92286230f01355674b804100460f2c1ec949f240a1a5c46084f51aaa07941b7825b056e1ac26aacd551c1b0bfca6c4e0b9e1a384a6ecc1d32549375e020836303d653440c74d7b80461a226b7cd411a4a4a443214d5d8c761a24460912108ad353e460949e827b04f46ea4d2d9bb60a146ff48df9c76386c7798d7a8fbf012c963468d8dfa36ca23ad1fb10c2460c23a46238e061bfc6fb41ed87ba0f2c311402380461f7c6d08d2d093a36a2011c7df0082008cb2992b103da3a7c7104623825604bc17241ed8fbe008c95880412ca607b42488dae83db3a7c708413d850e37e2011c13d00c616ac01187df0f1616d43c4824103da1a34710864b0c4618ca346c13d0fbe019c6eb82870d1907b609e806703da126c34682871bb11a363ef848b0b4616c474f8ea3259e110ca0e41ed83da36bc09e80630fbe16d42d5942483db04f403185ab0fbe16d40f68daf0c4719c427b41ed827a008c3c58789048218cc3258dec827b01043ef848b07ba0f2c04b813d089e188c12f8d3924da04bc1728e9f0dea38a4710848f1c2104f62458041012e0f742da813d1c1e49b409380b2827b010424580990392025c3ef83dd07960f4c1ec85b1048200bc09e8e0d1c1e49b409388df06825cac0a781e90d1a0c2c17281ed281e37ac70e8dd71a9e35747058d6f04760164223852f11d538762478de69c1f122c02080990fbe168c2d88d3925624d549674e0d8fbe122c09791431a7334e47068e1f091a389a706c4a1091e387269cce0b1c1a125470748df87ba0f2c12d82610ca20b923efcd39286e3672062cf091bd9002e46f88e311661f7c00580c49f07232c38992229e1b1bf46f34d399e1a128c25384ab09163e0c69c4d458e0a35127c1d7231c4e) (q (ReplayFast.packedGroup 6 0x6e25684951f95000e24688632589000600d8da300024ac40018657009e58f2001c0010006195c3ef85a30b62152496a400380024b5c0008e9b25620d0401185290006130425f84b5006e34d46ff8dfd1c0a37ec31c805500be381c34082891ba500de0008003097e130474d80370d0236bc14882871a5d00de0008003097e043a00dc0011d36006c33f84f90409006e00d80c5006e1a1c000810fa29a4ac201cc3f70fde506200dc0c50036000432b85a30b62110c01c40c5a5ae000202fc71323f2468439940378036000400184c31b5d00c639f836e8037006c000805f25ad006e00d8031006e03146f440378c46006e018801b0002195c12094331c46380478486bf1d5e38b2018c1ed08de13e43c58001089e1e2432b84cb0036000474d8037021e37bc6f694310ce235346f880312c264b246b481d71bd5043e23784f90ae634ea01bc687000200dc958401b822e07b4699800125561aac1ee83cb03da0b9427c801b08ae000474d92b1009e113c2da85ab07b216c412084ef0dbe018c09080a9021e024c8a3971524b6053a00dc01b08af00041efc4b9228507b627c80011d3607b4784857283db000427c91430b6a16ac0f683df285e13321efc1ed00024ac427c92d72286013c1e583d900be133498e929f2bf1081633c928083db000496b92b10cae113c3c585b507be16ac2d182410e3e017c8a64117800213e496b805f2286045c74d8657048207b47848671003507b603c84cd0d7e34b208bc0030d0e01e427c80011d3611f4266405f8002195c02785a30b62507a01cc7df0a9100de1ee83df07a60814b0a401b89f24a02001d1430003184488f80010c223c240018ded05123642001c0030c223c2400081ed0046006c70880330c821164432887b09fe1844784800103da045c08c8d5f1dae354200dc00100360a246ea401b83da000c00080231e0a44844608289250e197401c8dde800718447848001003638b400182891bb9000e00d8611006e38d403a88fb000500de001801b03da184401b8ddd224a1ae427c845a806f006c3088f091c5a0a24000401b91be000e3088f09000209046f68def0512194435f8dce800307b427c8023048200043258f0925021e2c3c4801a800300046d08003006e017c6d984510f161e24120865111be18cc33d8df080bf017c70988df1bcd017e011865d03da18ec34488c1224249fc6d9943111be353201bc0031c5a237c6f640038006017c6d78d9d03da01a427c8037224a115c47d845b85fe150a22bc03703da1aac27c870b0da6449201bc45100461e2c3c48241006e37c433d86330caa373c3318df31bd60d9644a8e98806f36d431b80371b2100e63778de2806f198c14382410f121e2c228867b0c6619540f68023006e4a448bd4037804600e401b92910046115c29483650a5a354c6bc87c10252375a1b2cdfd08b635c202fc00308a207b4011878b0f12090469d8d3f1a6e19ec31986551a820d946908475250e230489086431a4a017c6978d3305a6472c1b182871a6911d669d86630cbe34bc6a1807522750d9631b927f2242230434486631a5e017e03a88fb1a65000e0f68023000634ec69b865d1a66017c690889524fd017e0f686b909f23b5c2a140039b3a008c0f687cb0caa219c02f865d06ca008c0f680030dca16c42d185450c6e01041ec84f52242482493f885f056e354c6bc825b08ea04a422d933501b51b963728e98800707b432e8637004638ac0018457112b44841b24003888e197431b86970046527c4609121295e000c8bd48678d721aac27c870a8f97017c020825f056e197431b8023241213d41b2c8c1250d017e0208697004638443208ded06ca097c95482b700be35421b2c6551c5e07b4708864100821ae435584f90046168c2d88e290a8a14b474c886510ce1c1c46488e524120adc12d83410e661e1c2968d110e2638c43b787b91bfe33941d38af1129d07b60f68da300020d9471080010e0637a21b2cf091b5e07b60f683651b451a3603292b486cb00046d084df1b6907b66d186870d1a07b41b296148f8337e46fe8e0510be4b6c6b543659b4607b43468d45052236620f6c6110d1a19741b286970c6e008c3e088c1117e44844678d9503da277c44a8d371a8204f43218d210f9634924efd20d224922560f6912106ca18dc01182891baa378409e86431a96359c3e5c2d31d0507b63c481ec8f830d9431b8d7a8d1b00043468de90e0a3892372d1211a9d1a361b08d948c471a1cb0a4611800236821b2c68d1b290d8625d812f2e45017e88e813c80030d94011878b0f1209044ef80010c96006e338805f0c6500064ef800100360d84a1888df1aa21b943088d4686c3277c1b086ef1bda277c1b086ef0036000423785b50b5613bc308c3091a9a373c023800108de0a24699806302421f021b0c01b13be000423785b50b561c4431186110dca0d8476b8d4b05121f2c690436187ba0f4c6ab8d4705120a1c1698d231ab2472c094836101b51b9623785b50b565082308c46f0b6a16ac6a8804705a63b1c277401b93be006c000846f004616d42d586e50c4618447168ddb0c82218c09e46118036008c30846e58036277c01186e51c661846330863b2229016e02d81150c21017e34a89b88037000423788951c22006c02f8e128037006c4efc46f00024a0200dc6ab112a) (ReplayFast.packedGroup 6 0x6e42b74e358afe51e2719c5c1290138c64de804521f10b1606082c527b138be1f5935b086538b62ea87d38b7a1f4c9b34e2b88f60c52714c2ab019604149c84e27875a07c2078c0f10d8121961f488651abd389640190d327d1388e2a494070a89388686786028f4717a43d14e1f881e38761f285c72cd91b6e40190d32c6e43cc3c746d5881e490a16cc6db0daa18ca166c2cd05b20f821bcc37d06f240ba1bdcf5f06f63d2270dc08f011600ba70cd1eb23bd385e330863b09221a2227ec49709fa462491b4045815201140024e15a1ae384e1e1821a927324e49e24e118d4219ec3194537a2ee14dc3a14e0f8b7a17f2475d63711d651622aec5150ba6157233ec5ed09aa1b5427943018cfa0c0413b4005800a436248fc005123d382e00297489c130014bc442af800a0aba703c00521dd381600297149c070014aa54e01800a54826ffc0052e0137f600295349bf70014b954df9800a555a6fbc005291137d600293409be7001492d4df1800a5a7a6f7c0052c7137b600290f69bd70014af64271800a09c26f4c0052959379e0028ecc9bcb0014acf4de3800a551a6f0c0052469377e00291ba820300140804ddd800a4a5a6edc0052885375e00294949bab00149014dc9800a4dca363c0050d8d371e00293e29b8700148954dc1800a44b2370c0050dc13666002933a886f001421b4d6b800a466a319c0050c6500be002802e9a9b17a4a284d33892e4934335400b80161cca093c1272b45302602184b908d127fe038822b2269123e4ff8e63091e39824ffc4a9093a3eea4b4c5bf0baa27fa410c12304351bce1d38d6c84f3170c13c445b8086119a1a6c34d08b636cc1468d9887b3442ca46436d872a57921a6cdaf1b821c046d786f31b82116c1b687730b4616c41ec86490a8a37ac6f9834d1a66379c29684a919390f661ec82432c250f6600287890f161a2c319436d80020f2c1ec836c8de736bc22d8dc100020f2c1ec86f306db1dcc1b646f39b82116c6d78c0924f600141e5878912d200043c583dd0b461bcc37f868f0d160b84410854d0c66353421a80272e5930266e0876d181135961ce95c29a7300fc0328145038647740c7496986821dcc4b4803f0b4616c43b68c0903ca05140c7927b0a890d360008de51b860d346f94c098b6216ac2b792630b6a1ba437f84ec92d300046b58dc71b920d3c6b24821981225a44108d389ad7461c1a683511ad535360008dc31a9a0afc6f74ca396f6328c8878d049b532c7c5db8d95a21e2f726c6d0fb2ef9116e6ca8dc10e0a36a422d80011b220a0c6c64dd3824a0ba26d4cda91b5d373eb49885488b7370422d86ef1b29116e6ca928108b644926dac5c7046136ce0008d8c9b531de46e04da38002373c6e182811a65368609595c89b3b0f0c21a438f871e15a42784d87881a0fa42e08d85aaa208326c1c3a31a4d360610e85470a9201249a74d7fa2d64344a754d7d87aa0f1c1b54d7b800a03348ae41cb9e62397c0e58f1895e72bcc6bd41bf802e06fa6bdccef19e615ec57a4d7987420eca322c59d21d100ee11c864500764dd26bbc1e90f0535d620789d4908f1a74360884711a135ce27c96fe9ae30fac102d481116221741024d6f8b7e52c26b6c5c12902458c6af4d69a516229a6b3c3e5074610c26b0c5eb089d357e1f484569abb3c2cb5390749ab7107c7264d5981a20b7a6abc5111a8d355628684f09aa7106ca354d519dc60a0414790488ec71d8c7bf4d4f85220a3473d4d41a1c6350413f8e7e9a971ee434a87829a9303fc1874d478d2a1c3a6a2cec10502410a697c3dd1a5d22e645c8f729a87170c28a815f04f13506811828320a534fe3dc80369a7b1f2c2924d3b9d6634ec75d444f81f6113a69dc4911d9134de05a81349a6b102c2194d2f80020b82696c091027110ee1fe843a8bf717042fd4d27870243449fb4d258b7e24da691c5c107d2392a690c5bf07d6392a680c4210f622142662d4e302ba4bda5f6d1630861277e21383128bf717ec88d85249373105cb5744798e7e52ea0c2c479030a3a9a4a7c327263500c61e6803091c3109c9ed447988f2127c255907891bf124c73448db87d64d7a3f7c3f10fde4d9a44ad0eb26cd219e2f5970c90cb43ec1054863883e4e223f3c6950e211f2e88d86008f83106458547639cde0a047c9471f8e4e2482372c8f726cd1b7eafb8cc48d7f229c33fd0d326cd19e61cd95e48ce317549b7464b812e0cd2321c7430f0919061d491988c470c9c99140f191b61f9c07846178bca18262e586088c23167421a4573a11e127425984a92121150e247849b1d61132e7df8fc90926399a246c5d708261d8a228d2910045113e21190d6800b0014228844f091a132c2a18fbb1f82126c7df4543800a12342658543091e12447ef4543800a114424684cb1f96129c7e444cb88a2132c7e386ff1f9d132e265848f1fca132c24786ff1fa1132e2278fc50dfe3ef2246c00508a2113c2468fbb092a3efa246c4a1091a3f2225fc4a1091e3ad225ac23d047e207a251c3f91d1d00164dc8505000911d60a8963688b30fe42204457881e10c2102c3a7086107b6ace9418827b1a5404b4117807a5432087d27f09464a42062c8c109ea238435886170e65017e0339218806f0ff441d40238c8204f200dc01b1fbe3f4424b8fc88037006c7e9849b1f8d)))) (q (q (ReplayFast.packedGroup 6 0x1f7e3358e6d097a12e41ef8fea8cd719ac2968fea8cd719ac02783df1fc60a247c8911f1f9a1984245865710da1f7c96b80711f6e14a46ec8f3e90db3e9c027804d1b720a441478fb7214a3df2335c28f1ef90f7e02783df1f6e18f47be828f050639b402f8f908c7b195c3ef43df809e0134148828d050e39b47be8f91222a195c967817f04c10d8633083df1f99013e2968feb06c239b40278fcd08ab447c1448f9087bf198c32e8f911fea01d447d404f86c239b42968feb009e0a447db404f8a5a3fac3308f1f1fc60d8473684b31f4e36e41478f7d009e4b447fc8531254e0a2479f8f9100e242921b0cfe306c23df41ef8fcd0a5a3fac33084550c7a0a347db91f30a5a3fac33080431f4e017479f915b254613040928fdb0cd63bfa1efc3611efa14b47f58fa7008612e41ef886d051a3eda436c069012e049404c82831f224634ad488d7252a411222ac0431f4e14b47f5848b093612b47e68fdb07bf01a44d943619fc63e9c2968feb07be126c2568fcd06c23f6a1efcfe308aa0f7c7e644559f4e50ac7f88657008609841a0825f056e14b47f586371e3e198422a8fdb10da3edc2218ff90a620316062928890db198431b8689118222fc27a9183241219ac7fa8eff06120a1c7c844558a5a3fac33086571f4e4aa476f80431e3e130409781271d2a025c77f8f9100ca08ec22a8f3e8a5b14b47d3452f9192238a296c7011ff912ee1488e6c86c73edc1468f7d28563fc4245918d1fea043c955949f056e230427a90f2821f3f8c343848b1f86043c7e684c50cc204bc1b18f91231a3fd425d8fb7051a3df4a158ff1293e230445f91212306217c02e8f1f0d1a3cfa25dd18d1fea198425d803f1e3e217c4309183240a383477f44bba53e4a8c0e481eb1e7e4a942978f1e86c7198414182871efa3edc020942b08864a8c7f88ff91e7e14b402e92a510da073c8908f1f00460d8c76f82d32541043e24584bb1fb6043c7c8866305060a1c7be8fb72856110c7f883651ff1043e034863b231a44947fa82eb0cba043c3448edf118222fc4519121119e217c3608f1f0d2e07ac7f88fb728620a347be512b8d1e57ca88ec77f0ace1e12709c22f045a16747095119802e004c0e1511580824902888c2030dc20f22800d0010a49442e20785d52ced441e1f4916ea20706548665101a7963aba87cc73f2b623aba87bc3e910a6215486788030c06073c10550d987ca436282ac5a920a9143e3db850e8abb15dc2ae42cd80020b326c1c3e51b05218e1fc8862a1e718dc90448b7873222da877c0671e0d1a3601f868c9c6f17ac71b466b892e19aa6eec3cf1bb934be1e58d2e841f0fcc10750ed87ee4fa2137c23b04dd43ae2089170a1c71044abd4ef584023bd286dc4112ae143661ca93e6a1970fbc8764ee5a9be3b92138c5e704e143268a296309c13100470442af9bd20aba44ec3e5113942a60009626a14b0004961509d8002535a84cc3ad2639425620992649bc7091c6f14ddd87ba37726edc7ad1bb5424628d8e2aa11f10344ea508b90a6359a842c4210f620c4a841ca71255611e25f6cbed0bf941fe1e19466a0fb1c446a0876f23bd41d61c990da9ab3100c6ac507384863e4c1208f7f05e23ea47808125050239ba832c48909e1418e19696b49da7069c2bb915e9c7b1034b4394bc94fb1d1453e413d87d210342eb8d2308660454aa640d58482044400c802701aa3b441218ed300420a041418e3d027a3b6a82cc24304825444768505787d22c0282ac5af09ca15aa7f4c40f2969386623d8e1892f7103c205897a9f1f45e40da93dd09c215c27bdc24304823e3c7bd82831fd141160f4856ea07715dc9e750398486090473587790dbd40de0ad83a525f940ce397872b0c3540be1fb9586a01f0e8421850019006229c71a4fe18f5a1e9a154c57d28f109b6133826d05513ed619281368f6710247da45e38bc61eca7ebc74523bd3f561ca8edd87d653343c74ebb8aee45ba759cebb1dba3acc76a43b99e060ee49a94fd3865a4d4a7e3c5d722d93efe2df95ba9f7b575c2184fa587d214fcb274f67849a56b49ca4f478baa1e7278acf151ece0d447a34fa38d564faa7d0c0c104113e7e2c28e0e86f716fcaff43799f3e0de41bd8f5286f30e141bc90229f3f41641bc8f5e9f3316fc4e04f978bae05ca6aec6b91ab93c6635c870c9b6f1de41218db68c2f11a42a344cb8f6e185a247c48f09953a0612182411cd73a047358f8b05023dda786c24304823dfc7c982831fda1c0c7d44f0b9006434c18396009a8f53044af450f8a1e351a3d7c7af13bd2b9e3a78ae69e130cb49bd4f05881e3c0e76393669df301fca524353874a0d4a779c81f28293b5e1f7966c9d9b15ac2b68745032a4d62763c90110ba359a2f4c5e92d013aae7558f949d835c741d94ebb9f423ace15f8f6e928325044b74eab84860904b848f8095cf0cb4b3f4a7d872a4d423f8c11d0fe217fa2b9c0a314f9150e23484bf8ae62b9c25f85431d55035e00e801301ad3abe23c914314e13a0e00e80131d053a9e2e188489d471034aa781729d3f15f427d86009d37066c2bf93ce9d3303f492f4e97884603ec1164e8fab6e13c40ca86b921993a0e2f28df301ee08ba73fc7f1023939a62bf85fc9c630ff42e592ed1c6210d2722c5ef1c77435cb118dd69c73174c7074e378a46) (q (ReplayFast.packedGroup 6 0x17a085c31b0da6042c382877b0e7e4b84735410b89e6135408590390489042e6fb81271cd5019e06a802b00ea0c6c369875b0ede042c12280670e0d042e2f3807506360c8406a876b0eb6017404f85050dfa0acc0858633024e19642318e6b012e01a41749332824f043cb82825a82170904010801905f1035636980750056017418d8321013e042c3ad812722561e1439f92e10426141437e82b3232e03546fb42138e0e502c13841278216017428d87050ece13c492890d50a8a11ec24292ab009a192a085c05d0a36179c2b591df229a1e0c3c084850e0a1cd439d92e104e2035600c864a80bb146c2f380d4805701d418d831f064244a436982ff02160bec181805d0056049c6d98d91050636ba093c695069900ae3128019048e090428d802b0d2a025c09383e108d21b7c3bb854b0a8a084c9058404824f362c6c782811a5500ae120802b2852362a015c0190056091c12083e1024e091412f847b05f1097e28d85e70ad64ccc3078767037a4d54ac08404848b502c38341278032090428282f880bb01d418182fb0216041418d831f0642027c28d812708f6017439a873f1bee097c3c582b3048a1bdc37d8405051e026c04b8dc3002e010c2a3833f0b4a0f8202ec12700ea0c0c17d810b020a0c6c18f805d0f16187c15986f70df61e146df830d0a963024955828f9efe3fb41478e6e861b370c1ac410fa556012c2a5405d80ea44a419081050216049c273847b05fe0c6c04f85e7021e47bc3ad8633061a195c2a5804b00ba4bca186c2ff0642146c186830305f60c7c6e1834d0d1e0c3c2a286590b4a1bec8958359a4160ec2187c53908c6504a186c68f0a96118c17c410f8ad2043c2a592ab061a1e04380877e861b0ba4180ce6b0e021d8a093c10b020a01d417f83212252027c2f396a52666043c0938df70c66152c347845d08c6195c17cc0971cd5049e3698e710565043e6e1913480eb1b4c2f3810f01fe01d2087c51b061e035688f805b2665027e28d85e709063a8203ac10b020a027c06a8dc30da6179c087812705f201d40fb808f1b8601d40f881f70ad2010c33987671f510be63b587710ede152c38792ad21cd043e0858105013e03546e1851b0bce47bc2b591df276a016c017810f03d20b5687387791f51043e0fb97230086152c8c087731f5103562f38127013e146c06a850509c2026cb528ea121ce1bd434782b30c650356369810f0bce049c16a80d5083a1ee487f883a85ab042c894851b0bce450c17c91ef05aa15b217cd1e3226a152c39f92c085ab120c04f875b0ad2097c2a5804b1bc23f64b299339249d097e39d873f055e4b82122c51b0bce07fc2e6805f1b8246d4916854709aa15ac750889e81ab1b4c08791290bce049c04d80d523c647bc8c087710dbd03562f380d5024f146c88f8ea12a09035604f8de1020a026c28d85e701aa00148c086df024e1dc42b54127a3021b7c3bb84b70a9503567ec83b10dbd027e89486d30a36179c120802b0042091400c82430c4a18bc186830f07860f441e980ff013e043c04b80d5037a47bc2b684e7240e1734a0d82df29e2244c35b8eb2821f146c2f3847b23be1a5426693330c1e1c3c346876721a9035631280190042025c23493ad283653c448d409f8c4a006412282410a36179c28284e109b6049c23485b90b9a506c24782df122e250406a40759b865cd401740678a3649449f6827080bf17346e090d480bb3f646f0405ba23e114a027c70f0d421c42023c05701421f92011c52d1fd6013c7e18023094e3f8a019c61122c1008e0118ff1008e00cc7364047808e3e442968feb1b7236ec148828f1f4e3edc02f8f7c806700cc2968feb009e043c7d340478a5a3fac14482831cda3df4a158fa680473e9c019804f0a5a3fac0118f910512011a011c033009e14b47f580231efa0a3c023c10f1cd9008e019805b009e3f0c2968feb0c7636e401188fb1fea1974852804708a23b7a02dc52d1fd63edc1b184ba804714b47f5804f1f8636e46dd801300da019c03a8eff1cda3f341488fb700b60b4c76f8301013e008a02dc66704b6097c1ac861d05f209da019c04f1f8614b47f5863b1b7236ec02d8e6d05220a241478fa71f6e3e447be805d00663f6c02f8ff10d12230489080231dbe011c169812d15fe429202fc65105aa509c12e801306be1f72019c05f1f9a14b47f5804f1f8600cc70b88c1224245ea02fc52d08aa3faa02ec52d06c23faa02dcfe306ba3e442968feb00b63df41468fb700be3c7c7d3918d1fea0d947e68661009e3f0c42f8861230601749028f3f1ba63bfa02dc3651f9a0d747c88fa71d2a01040278fc30db222b40978edf1dfe016c7ed436586ba447c7c84149807e153401781490add0d762968feb009e3f0c331835d1efa0a1c7db8fa7088650ac7fc8ff106ca3f8a1aec52d05063faa04fd1f51fe9013e3358e6d009e49ec7f5404f8cd639b41ef84c10fbe013c7d3809f120a3e4204fc09f21f9013e04f8f7d0cd639b41ef8fa7009e01340318283024a3e4404981eb06c5027e027809f25b63fe204fc3df09161f7c7e686611fc6027c79f805d10e6230c944409f8cae19ac73683df09161f7c7e68661009e01346dc8dbb028a01940f29147013e18f47c8809304be09841b381111ad60d741f089ff29b23bfc175886e8c7b013c143863d1f6d) (ReplayFast.packedGroup 6 0x7ec20d884d114a0efa132c585132a10542f58589137617542df8447089a11242258dc91352107c8b08195077e229442682651b3e366c0ed84b91a510efe2ea85bf089a112c2ff84f9077e212448384398f361e743a286b911850efe2248ad684cb111c2268449089620fc42683bf1b3e36f46cb8d9b070e12e421c826505a937262c28589137617542df844d0892112c85c88531b67213456bc47b1b3d02c62ea85bf089a112c05881fb083621244838ad6816302c420a894d015a2632058c0b11b664c2c28d85d51296254c2f3847b129a0e646e3c32d1d9902c62ea80b110a6240c56bcdbf0f3502c69858ad7015a25f46b389a0815b17ac985851b0b9a07fc05890d5086a151c10b873b07860f2c22f853722c202b41ac40b18bd6146c0b881831b8602c41ac802f090221b26e1c5eb0a3617340ff822f21ae38541ac83d324652b5e4a58d6712a1279e4f38ad713b13706201932695af16fc2ea844d08962b5a6dfc7450fc936ee2048bec9aa310843da8990981358841b349e79812276c9b58d512762279a6a8cd51276253d44ae4db98f720c8c9474db7836a05dc7134db38bd618926d7c44d089607ec2eb887e9b4b148c0dc816f24dd1b263648d4c9aa3175c6a84d998636493a6c8c3af1a95363e7098d8b81ee03cc0174d5183f635426bdc41f086d3546225844d0b7e21fa695c423020208b2604c9d90ba6113422585bf15af369443f4a9b93b64c144c949ff8be218961fe841f0c4927669b589d293a31ee443149b3883e0acc93b49a590c60b5a4c8c32722450e36133838c92f717844b9c7b725fd25be2598e6e92b758dc2e3928292832724a4e89308c0f172c303491f92aa526c498491b91da13acb9b410b82161ce248bc81712271564a46490f884e10da482c1951d3123ee0b484e68dd3113422585d926124c12271c6ab0e0d118623d83152b1e56dc29085230dd2138c228846106cd238e3de8e4c8c1717942e5860a919f135c26284cd00860d6240bc1fb089a112c2cd88170449230e23d92152c1d22f64af8225081a26d2456c55915e1228e04881ee913f103430c8615120e203c42a948d044a484c9fb487383f6113422585dd1d1e3a9c070880f049921be23d8e8e90db17ac99941e380fa0e940f147ab8bda1eaa165c2cb2139218639389c090bf103c14f83e71de520ee8468ec9050a4122249c83b213e124c855483b8956127c84944d5813e17340ff847b09a91f9604f85e70b9a07fc28d856b23be1356242834d236a135426b80028b2b112c2268848841314fc10442798b0a4d9c13c88ff0b2a22247cf47df80de22f23eec1690c211f2e13f90268f5317542eb8bf087770eec15e8d848ee70fac206839d21d6530a375d48b0b0a1f2a370c3e71fd115ce2b98ca0825304a415880b28db31b647528281202d1b6613f82851ced1b1e801828b206919ce0178189031e032cb01466b8806086a333c3cd2209198627c8fe88caf195c3308a9b02ca2bea330c15b02be2dda32bcb5515ae057464e464b8e264a4a090c1211e0d017e32686a305f5000e001805e8293000c0a4463d8006391231dc0032221011600180448c67000c74146318006386a317c0031c210b6600182d88c4b000c71d461f800638c2308c0031af5001600180048b5b000c48f45a580063822157c003055d15a60018e048aab000c701454d800637f229cc0031bf514b60018df889eb000c6fb44e7800637d2260c0031be512ee0018df0891f000c6f74455800637b2229c0031bd509c6001827088a3000c6f444438006379a21bc0031bc90f7e0018ef487a3000c6f043678006377a080c00302010d960018dda86c7000c6eb4361800637521afc0031b910d7600186c686b3000c6e3430f8006370a186c0031b810c0e00186e08603000c6cc42ff800610da17dc0030c6500be001802e85f3109413b428f8d564e8a001c0031d560a3c0018db685d3085410b83c3056716748b0428f80063ea212fc55520cd075e0e781d71cad091e367870e848b23344534243a2da434485c424187ca38f211bc3d10b5a1ea2109cfed05063e4a033c27f2091009e846903d0506406a001c003064225cc0138003048609047c98f7f20e60a0c7fb86eb1fd9009e0138003064a0c8412182410dde1bec3808237025241647bd8eef12e6019c17882131ed908de3808e8084270afc4b741279aa23b8c80382892041009e00181250486090418040218d724d1200cc5d71d45000e00c87b900050066013800384823dfc1218f93003200843b18f0d05063f747f6929b24a63f3c0018fc4804f4dac4e889a50e0a1c0412182412a1e246c3d685bf0e0208dc27d821313b2103cbbe975d1c5e214c31f8903024e19c43568019046e0904013899101b2243caec8f77057e3b6a109c91b09f60fac3d685bf0e0208dc15b831b12f638bc21995ff10a62764093c9030c7e17543ce86710cca1a5c9048713118a13d445988c1089611343448dab1099042e3ff8857076503560ca956280eb03047704067848609047bc8f8d1dfa0a0c1788fe70dd63fba02ec5bf1c5d00ae04f851b0bce1b4c03a83210056017434a87030d1e1bdc27984f124a20acc0338df712b64b94ac94067848218c400c82431c164a6c36f87770a89017628d85e700ce477c03a832101aa47bc174802b00ba027c085405f9bee))) (q (ReplayFast.packedGroup 6 0xfac00c413d827a361a226c951063e11324add10d114d255e21087b1271125465828a8312a21ee40e08f4112ab066466549538496313a4a8cab1175e01f43dc8e6f2d662f224a6c0eb082e01f4a37494ba0264a8474e402da07a00b480d49438f6226924a0d39904ea01c493a493d84960e5c80d4935920656d2499c7b1264124c6b1090e9271e05dc2cf80cb09820acc1e6814f09cd24b6b4b916c92530eb4acb48e3883e238a493c50912474744367875928ae0d7c157868f0e0d0e0e20d81fb219e240c1c18844923f1d14477c7270f01237620e87b9224522f612d92e1021d1ba600385dd08360f94219885312061e743cd866506f60174395872f245119e63de8036889b1ee47d4444b907e20a420482672b89003e30896c8800f001c00789da84cb1024817400fa9ea099400789d90b8207e4226844b117a25742e993ab04ca003c374895107d219e44a648bd84ca001c9d88966902f11ec7e746e9800e54ac4ed4265801e27642e08daf04ca1ba22f4c1950bd109964ec85d704c91ba600783f70dd2269c40b84131325205e00789d90b82175c225844d03f2166c405820b102e06540e78931075e07c2374c00f03f2112c22689d90b82175c2cd885d2cb109960a888ee800f001c13281c913b2003c226844b27c2241c3ca86e9123e2a6c4e646e9801e112c22689d90b821ba40038265075e248c405820b02a24f844078d468dd30fdc00742659262099420a899284cb113422589d9001e4f8448385d50f361d142e081f9109623fc9b889d9001e1704226844b03f2175443f85891246202c98980070f721dfc3bd83ab0d2a25f2003c9d90baa003c2e0844d08964f8445385ff09f207e443f8907000e09944948e350b1226b44d0898b082a10e2132c9d9001e113422593e110aa2372003c1c90dd2249c49689d9089a112c00793e1120e19c42e081f90baa21fc1f488bd000e1fec132492d889a112c4ec800f27c2103c42a83e908620e6c4a6492793b2175400785c1089a112c9f088a70bfe13e40fc887f101e241c4a89395117a09344af948d0d7226b40708195122b1d1430a46e9924e2764007844d08964f8442a86e911bb0fa446e46e993b2175400785c1089a112c9f088a70bfe13e40fc89071316245420a86e909f626b421c89a0924f27642ea800f0b82113422593e1114e17fc27c89231016241c2f78e9901fa519c203879d0d7213cc26b84c1011a51a405a80cf2f0a24ac4b54923801e27642e081f9089a112c2ea859a923b0eb487c491b8ec21d6c17d47998a361e62229c45108a523be00781f9089a112c4ad48e187d2563246cc523005d0d8e2ec953e801f4dac00789d2842308440c18dc3008a0d8c037886c91873b1cb4845ad883e0ebc2d684368ea30cd481583252555003e00789428c3313e430ad3d3294d1656242831485af08641e193da81631f9426a93c90629003e4f380b1001e0b5c2ca86150b0a15fc4f1908513b9185649e8933210a15dc49a459585ae16fc30c86150b2a24f4494893307d615dc49a875f113e248c2eb80230ea21fec003489f8ebe3f822cac5850afe278c4d489dd0ebe16547f089568b2b16fc226844b03f6175c206884d102e214c223c1d32e990b5e98585bf088e0b5c2c4857f113e230c4b381fb0bae1654407916d133d230e84287b112ba36f42eb8595132e203c8b642d7927a42143d889351b7a0b5c2e985951246249c40794bc913f27fc4614447888e227c477893d11b224d42be88e1125923be22385890afe230c46c89bf11c31eb41b2845d1f8923662f880ad0ebe146c48d856a9187271405689ea913f4c2c2df844d0896227c4b3893d136a26140fd85d7081a2134845489fa616227c2df844d089623640fd85d7109a1654429880f118624d4a5e892691b3248c2bf895c918715fc4d6898307465d3244fc75f0fc912e61f59658801f279c05889db097227242bb89cd0972227c2bb85bf0c321854470875f00461d44477921d001e175c4aa400f87d607244aa8007801e001c226844b03f61034426881710a606ac1be8430913f227c4ed9085134d227e44f8d0113d615dc4f144b9a93a269c10c83e302f216fc226844b097207ec2eb840d102e21340ca885311b207c225cc529123a04449d99131088e276c4aa88ed23661eb40248fc48163279c22380b1139a15fc2bb88c313922504985913102f2269c25c8981081e366c6b1826306f60d446c4491d9392255448e8917a0fe0862461c57f126122f6226844b03f64c2420d8916913f26b42bb89a8897317542df844d08962134224c8532ef902c605885d50b7e11342258449043256041e183e30e4e4f6c3c788f7109a07ec4aa44498162279c4e485830972526c0da93db080e36dc224847b0b7e25f44d0898d10e71cc47ea44498baa1134224844b0ae21d143cd89071b3e3a9a1bfc0a903de0dfc01e802e8973160c0e485d50b7e12e40bb8873075207c40ca891f0836205a439d0e90b3a167c4aa85d50f2a16fc226844b03f6106c4248907101e1e6c3a2856f032a22f225cc5d50b7e12e4226844b12fa254c9b381fb26c112e62ea85bf0972229447b85ff26ce13e44a5847b10e512e62268449089636ca1dfc17711e64e3c30881b7010e07ba132c44d089607ec424889e816317542df89e7089a112c49885890b0a02c44dd826512ae) (q (ReplayFast.packedGroup 6 0xb441f042d985b253520cec031033a339a220c59d29f1067654183af12a625f42208d1318ee2dfc5f38f970ea60672220c7b915060fec1918441079a344c63b8b7f17ce3e5c407905b27160c1c653497d8f720ebc1fe885126420f3419183752d9e3dfc61b824b194d254e3dc83af1506356c35980db0f723b8461b80c116fd011e0bb81f080632c14018810d008e178c68a912912a5234e36088d310e9254e1f58ccb1aca2f9a472c63f0e671ccc47287de924f1edc7d448eb829e00ba464c40f081a2fd22f0c40d12f9143e4648874808f00c4541810d0a1e17840ce880310aa45ac63b4007800e011a136c00704d922ce00388ea8077001c01d4879800e52ba137c00704dd21de00395d88023001c00847d1800e1f423dfc0070f7d0036003800c90eb001c43a4869800e21e2402c00710d1186e003861a8fbf001c43b47d7800e22ca3e6c0070f991f0e00387c28ee7001c8e945e1821a00c42878a830f6e178463b8c3717ce0a7c075877319951786284860b16fd143e28787b7124e25ec68a8d0d1b1a593a287c7b723ae2dfa110c40d08162eba018cb050442339c0868b7f00620c7c3de8a830e6e036c2f085090da6143c387870d01361a3c72086b70fbe42da39bc31f083a1ef415585090da61c3c345951280632a0c2e38c770e6e2f9c075952b1a2a093440788032626522cb1b819d194e34340a883fb089a0eac01847378f7a2a0c20f87371c9a1f5a39bc7bd0bca107c4318e4d25fe036c0c687371d9d1f5e0608c368e6f056c0ae8cac8a3f1cdc39e84508713104c0cc815d11e90bb635c9448854b4a5428f83d0822f045c06c91b324a908869a3810c832f171c989410d9a262c14152819704422a0c1c482ed09f213ec40285bf0bde04343699251252a13c467d84f308fe135c3eb8d152eba35bc39385851a1a0c342a447d78f2a1f5a402c71729ea201244ed16b2efa3212402ca83056e13ec27c8c771a2a33ec205916b0baa017442986ab12061e7434a86b92dc51c5ea7a80070b7e31dc68a89cb081645ac2ea975d00ba214c31f89030f3a1e6c35e86bb24121c4c86342ed8e2e0bb23ebc6d328ea345238bc5bf0dc253d468a42ed85da0fac2df930d1fd251dc62242eda9ea0fac54185bf1fd23214205916b2bfe459c429885b0e4e165c44486010b0a162468d8d090d2a4c2c65a840b19b20cb442282ed0e8a145e1d8878085db0e8c44e90d903a20bb43eb44e3881632121c4c19719cd050e00387130e5a21dc43c88810f9a1d5428b814286af162439c434789ae58fa152cb05032e2a0c11082a529ea2dfc15b8ce71a2a16fcb4483f70baa103cbae8d6f2efa2c0402e858510a6076431f89032a7e48247c18670854b53d45bf91290b7e30dc1528c85218233d2152d4b71006229c42a8807104e515435695650c7e200406083f703f21754bbe8f9f0582319a0cbd52b032d09461969328832f065c68f82510442065c64182a516222a0c6dc8c4307ea310c14f83fd083227443dc8cb32d9e1acc1c98cd700fa092c1968267052620646e58844854b2a0c5888b8b014632cc2e39313100a20e440388271036200441f815b07ee1ee41528c430646027466b839300fa099c196932905320d5c3a286872d410a961fb80c1053e26120cbc19704a344a4110419da96e30da0cbd52b04422c141a383fb1506274420f87b9064636e421e8393032e17540ce84f916fe31dc20c82510d2a1c4438786ab0d724acca0c42519506026c03e8e9c833b16fc2ea85ff114e200c5bf8525194d065e00385bf13d232145c68cb519b207e41fb852502b601f42088267065a2004403880525fa59ec422883f103620e40ce819704a20a94153838905320d5c3e8865f20650d1e54189d10b7e107c3dc871707fa4a3cb67898b0baa36f47bf899509f213ec61b895308320a7c1a38f9f0c7a34321a3c3f5114a229c271884521a61a544e08347193d26567ee87031319264e20c96d0931b01f4a6d8212931732146228cb519b201f412582671cb253647b64717950627444c585d516fe07e41fb8c37296e5594a2a80c127ae2004403863f0d5a16144138c770583001c4818419053e21143ce879b058208fc38b86bd068e534a4c5cc85171a311465a83f7296e030414f8807104e261612582c089c72294453890321a61e743c886b909c511363dc844c8c971ee4947444d86461162110ca83089a192c5888cf317e6028c2068cb3130a08846418d6710a620fc9188745212a335a110cb11014632cc1d183eb17e61034075842d10a6433ca988220930b33cc1f58d1f1aca335a4aec39d29c9192e226895d299e192a4bec4091791192e3258b04916b001c2df840d1aea38bcaff88530c7e1ab44818671272a1c4c33288b48c9711344ae8be712fa2034325831b1a2a0adc5418d2109f2260c7cf898501c245fca7e977d10a6433c48190ef1ecd261620685bf049a4c5440790cf102a434c429890b1f7e5a446b393950e2618fc297d2090a5e1cca325cd150b7e10341f582eb1aca260c3e28c371aea38bcaff88530d5a433c481895f0ce24e5433286c1244a192a4c1c8b113032174bbe497d889a339a4b5c00707ea106c2df85ff118e2294453890321a652344e087910e26199431f86ad116925764ae8be692cf13e4491495d9506339c1f5801918ed248e3d6892292a3) (ReplayFast.packedGroup 6 0x38dc2f58403046a15c49e98ded079e120446a821d016614b26f8c04b134a09e42df8def0e8a063e0c791de9bdf490c36a841514bd37ae6f593ac934f100c0bb88f3134d37b62cf92be9bd74d3cac0427994062a3452e815f14062a3413c8a5c938b27145014de9881e359a148c2911075379e73f86009bcb52848644de18ece1dbc1b74ddf9ae6242a6edc40f05b7106416d4d7daabe0f54bac8d7c9b5f06044d44c91819636ba56ecc9115d60e5456e49a9837606e44d44dd986ce148c6ebd22d0629375627d8cfe97e72fcc56e4dd384ae0b8a6e5c4830ec215c26e4c5210add32461ce83a3192136f60af82789a77160c3004493892634ea6d9c00105cd36be06983589b5716c42b54d9f89f63372580c5a10165262e4c58b008e4b14843924d9b881e5bf26cbc47b1dd536363e383149b13242c4da4d8788f618c47754d63920626d225cc90110ba12e26a3c3e522cd0db61f2836c9a53146c26a831493b706dc4ed49eb8b0638b24d3c21d11ab032c46a492d8bce0c549e4856a8097012c4d389eb19d634a498580190bae1f943a28cab125a333a00cc3eb003200ac5684d298096269c4f585d7161234a445290cf22da333a695c35f055e1a3ca224d299f3e3442684d16d198127ae02589eb0163146c05849eb8096269c4f58d091a52175c1f58d6513063e7c66444478bae17fc45288b1219e21743018447195934a62df84030a9e35fc4f38ac909f213ec1558af90636270c23d86952c8e1312684c18f196b179c20d85d713d2526442988a51ace3e7c652418f8806167c291866b086a034c0c749e99afe27a456c49eb809627ac2df8cb5102a242c6df948c996b09340708cb509f213ec4378cdc996b175c2ff8799114927ae4d3804b0a7a27ac45290cf120609344af948d272a03843a286b9196a13e427d84f108f6337266cc53d13d60b7c4534cb5832a269c2b88cad08f60f5a656cfe5193f3f4454dc7051f39269e4d38a9b0b7e27242018219195634443988fd5199d2a6e67589a78096269c20189c9043216fc6bf81c90a9e279c27c84fb13d2326c626847b0da6183c775958f03ca10d24f4c41b06f61ba439889c693cf175c8ab85ff2dee229445388b101ce434c42e89ad9206523486786031f7e5a44ba687130c7e24ec00649a78096100c10c853d083627242eb89a7135a3e5c4af85fd2486318c0ca88a50e8a0c6c4818571223e3d9a4d6c9c9080608646728c950bce160c9b38cdd11ee11eca4c85af08d9269e40782dfa1a6040667293671929012e08089e700962fac16f851b2616103c2ea8aad177216fc1f58d670746214c5f689030b1219c47eb8bda85bf27a420785d5155a2f941f5858517da0e745e2410193ce2f44025c9ad1536012c0809621195504064d38caa809726fc2018c090202034c10a804b05bd30265e08bf31e0634425f9cad1161e5adc5754a9b935a26fc2018a9b01a6588410a804b17e644a45804bf388060adc16f898a97930ec47dc4a9b935a040454d8101137e269c580cad9194a17547cf88b110ba45ac6264ab187d63fa254dc9bf056e262e1f2840f0baa16fc54d89c7199231d458183951faa230ca9f872f0e56262a54dc3e5081e175454d887315c52a6e1d1858517d926b64df8a9b15ee33c466089bb135a326254dca9b1562588464a42df85560c6c16f4ab1953632544d3c5eb1b4a26942478ab1134d2b5e031822e95630f3cb118d6a820317ac21190d722c206e40804a9b8b7e26fc4f589ff914e434c9b38ce493d717542fe8ce50b0a2bba4f4c5bd17c9279e2018219139226842df89e717b22fc45df87311faa2f324f3c9c91772100c10c8bd10b7e5d743988be493c7099ca4249dd890a15c24edc1b1005d27660d8816903e12726b1089c893a735ac1f049cda38206dcac749c982ee23cc9c780cb005e06dc71349c5951a29a44dd8a5c937f100c2e6866b042210d24ddc3991fa5169606585a4936b141421c49ad9b4a58842478367037626a61ac8d6b068d269e1a38358934b369460449a1932a267a054c99527ba06d42b88e3723b601bc2cf802f015219aa4cfd3db079a4f740da810309ce23ec9cf44618a0a11823ecc5d70fb23e5a4cbcf9701d63bc24acc5bd1a192356069802e8ff306ac008c7f9002122762e08b7e8e131eb4a2b91d10d9e1d641af87088a1f18fc287403388460aac2018995006634ac08084c12c82435a019c1af02d200ca43bc41f10a31ee4428419dabba2422018d36b1a2606741f5803105d621dc44e880d119201741bd843310a63454481863f0ce21e7438986650d2e1b0446888d5100a220411e895907061d5244ed4cf006121de89480308e2f1eb4ad8422184321b3c3d683c32b0500c6689819d0062088454194f50e2e138c4cb805d06f618fc44e8853120616fc1f58d150baa3fa43cd879d186e329c6658c77139613ec35d8395065a33ec43b885f0d2a36aa4cbc4e306f61c9c44e8853120616fc1f58d150baa3fa43cd84fb0e8a0eb49958cfa8e2f0adc38b44e3881e138a4cac4032d95088654183eb044210cc42990cf17ce3e5c63b498b8d7a1aec287c50f24112616065859f09ce13040a7497d84ce410a0cec031033a339c18f932292a70fec418c3af2211190618b86408f1b20c443447538f9a21a21b4c80306d10b463a993d885230a443c642c7858e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297452789ed14d111862df89f91b3e33ac2ea846093f316fc4fc85d526de242c486888910ba279c2ff49f9995631ec66789ed84ce43620d4c1a914da27ae2df8bc106ae27ac4f683e913f23b5c4fd49f993e629442c4839d1c9d27b650489ed14160e8c1f285891c9d27ae4fc8a0f1c3e29521abca03142a3b5c52e41a98b7e06a46cf89eb0baa337416d85ff114a229c454890310061ffc3cd87452d5a06541ab963715de056c64a435796a62d7c54c839906ad27ae6718af719322dcc2c48d3c91bf11ec282869510ce117c26241a9978216fc0d485d505c613ec3b3c9830bfd0b8e2df8b7515f23b5c64d41a9978233fc6ea8add2dfa216c44486010b122c2206bc04b0352035c9d889e9093e237c6cf82e30ece339246fd3b111be184cbbe48df91be34424f4c5e708f6141434a8eeb098a023c438831b0dde02b246fcca31baa1d9e2c18c9e88c317fc16d915285c7337c5b4910f1925095e6788c99221e2dca0d4c0d713d206d4230834d2762012c2f985cf093e06a438286f90dda36bc6e584610402179cb528571062a0abc3b387c71bb2095c17192d90cb1127e24f828111be294c4f58a6e91bf17542df89a923790a0646f8a8c8353012c2f985cf01ae27a40da8461069a372c98682010b7e06a42ea8a131b3e318c2ff8419114a22ac46389030fda1ae43cd958f0e8a476c30a852101c2376415782571ee604748928a9b050240fa54dc281208212cc66e4a138c264c344f3888493d306d46e5876d0d1e476c29082ae93cf45acb7647fb8726366a309c5d50b7e216c44485ff09f62dd41fb8e4719f106a602585f30b9e035c0da8461069a372c10093b10bce328c6ea8d110b061804458885d03525a942b895b72b1e0d7c157876d0206376437790a104ae599c17141a9836a3d94986821f276206a43b794bf224a33048578385207d06a60e4854f210206a4857876d13ce42b20d4c37d0c261fec0d449e7a10212148d88287207d035e2f3804b01ae11ec28286951dd613140218867139b2734438d2d722921ad443849cd8dde024cac7806b09e121c692782e329462732433c50508f6179c2308359020654022c6c4fb0b06162458789e7155d06f65ee85851555035e0258a130b1a16fc9d8886707ae035c4f4874509761db465181bd0baa377c9b740d78096284c2c693b10bce0f5c4f48ca301ae372c2b7852106be0abc34781bd09f222120decd9910e1035e50989e90cae06342f380d7153615ac0a681bc9537158c54d49e98b06162458789e9155d2a6e6518cb517b521c61eb818d1c7e328c32b83eb0baa3c6cb768ea317b516369d882b7261a1634433ca9b031a3c747e884fb0cad16361eb898b17e6162465141db8a3638ac23d848b013e14a42a78867037206ec7f291291f9e44e47c9919510e244bc2c68bc903b2076c79095db1cdd237e50a910f14b912ae2eb85ff091a22947108a5e893f283c53c910f14a9124624f84ab0922237a255cfcb0956398a24fcfbb1f82127c7304daf89c24f726b9c20323710136021804d03dd044e1ca8f0881af035c03580650225284e0c68a1294f7095c32c4a139c86272478e49cda4e213ba4e4d43b142627f40ad8a5882273ba472881131d9d27161d0839b14a126fe38286ff205526864fd90b914c5260664882148b4b100c21a418f8bae5bd2025d3b1009502b6282847b1399012e0258a870b4a02b402585bf031e26844c094931bd6173428d89bf016228842c489ee937f0fac20785d529021b545f688a70e8a0e4c86995bb0e4e15149348780930316fc4c089a9137d25de20788a512ee22c24dfc3eb081e1754a408bed138a29ea4d0c9bf009616fc2d2818f015a26841f5840f0baa390ca408bed116221744e48a7b94ca38b452849c9a1720e544f945a58096169454349c5927622924d4ca810b0629da4d3ca210b0628922d2c0ad25d6012c2df818f1392390ca4088b110ba103c1f589a8831f012c53640ad880602b410c804b0b7e063c53a8a8d0b4a29743988fd514d116964e480ac831f012c0c785a50b7e19cc4d289c51303289450e8873143519ce2ea8a1f1b5e106c6b188f68b4b02b42d289a50ce5169605685bf0096287c2d287450ce753ecb5d89a68b4b175498a948d01c2242c6b9886e831f2684056c04b031e4bac2d28a75140629741f583a3015a18a4515840d2b16066453445a5831e4baca4985cd0096100c2d291ab086a19cc24085d525d6146c2f380b1143e287450d840f072a371a2d2c0ad031f012c2d29779046a063cbab89810e8a2716ad5840f0baa0fac4af958b101e0e4c8698fbf0e4e4caa4c0c981291908d650185851519063e11a818f00961694bbc89a5881e17543a28a7a93032604486423580961694bbc89a5046a103c2ea83eb0e8a1e6c486885d135310c41d3839b13e916de486885d120e434c20783eb1f7e10c439383932b61169602585bf0b6e18a42fe88a5114e22c486790d310ba16945158a03126e29a22d2cdf31bde1d142d2819512be27bc50f90b9143916962b88ded0902169433545b7809616fc6f88df514ea280c4e28a692c6608d485c8409073a1d8442d8edd27d6222439386ab0c0213e469595bf0b6e26a26facdf1009616fc2ea8def0bfa1d1445388b121a6217411a8df3aefa36be537936714a508d611a8c91080636bcb5d821c846b) (ReplayFast.packedGroup 6 0x76cb19809f089209f47f28d2b075a1a3c22e809b1fda25bc66e43578096118418d80d72c66270c1ae85b70a0a0d5a12ac3f704a90d5e02581db01ae11241d6835688c3118402581db01ae11941d6844888cb5de47f244618096076c06b8449075a3f941eb86950a0a11ec26292d71efe2634577435787ae3f92025c49f009509564838da71215012e23080d7009605fc494963304f9012e06b8461009609541d6835708c9118606b8461013e184a2c6cf9f2236522a230c04b01ae163434a85e70052141423d8461098a010c4e6458d8626035a294c4c5008613320edc529018a076c2c680d68b6f1c3c386868b06bd1636b1989c306ba0c6c01582af1fca112434583ad0e1e14147214529818a127e06b804b138658cc1ae831b055617cc2f3802b00520abc2e795d30ec2120c6d5921509ee35cc1e84449869e58cc2948448869f1cf43478784818b031406b9633075a0d3c24f86952b621e0c39e85298ec20aba24fc3ad2c663abc232849f0ec234aa24fc3ad2c6611263bf87830e7a1a2c157434f81ae0314025834f06af1a5423084490d2a11844f4434f81ae03141d68eaf08ca0956b1983ff0bce34ac6e586cb09063a840da81b723821f1c37c87052c2108d612a86910e81031606b8341056e127c11a85290e7e3fec1a784bb1fe648ec31f8f9306ae122c34a8fed0cc603121abc34f247658cc04d858d04f90d3e39f9633069d08d624f8fe506ae012c0ed85bf2eae390c20682350d2a1dec3c183eb0e4e0e4c76e8fbd141508d63a2875f0469127e06b849f0ec216dc309d633005209f4695845d013516de24f876f0ec2035cb19804b00520abc69594d12322565a24fc0d7093e146c8ef8312893f0d5c06b804b06261a542f3847b0a0a485470c84c509da5ce4377887086af035c0ed854f06ae1d143af849f1fca08d439f8ffb2b963e4c2db848b0d2a3fb43319289117e460c33788168b6f1d84ae5809b2c660abc2c6c2550ec508d672182350b6e19c224fc0d7005217ac24f81bb15ad0d5e0ed80d706ae16344ef8fe517821a543bd873f046a17542db89b48b1b0d5c06b869508c1127e1ff80931e0e5b0c01f8d7c88c311ec01483738a0a492c433435781ae58cc0ed83131fca390c39f834f8ef61a3c13e4313813600a2188c47b2b1d082638088ef06f5076e0ed802b041109f604f82ae8413076c06b9633013e34ac15795cb04aa1174538809b00521d8a0edc1db062209f406b83ff063608244ad813d0b822fac5f285d5081e520488685ff0b06241c27c843917b50b8e20784091799076e188827d027a0fa406b820903b634d45d9840f05c5076e06b827d0622012c42d888910aa082409e81db17c90826b1983e907fe1d7c3d683130f461b241e683cf080e1b0c17d82550e7a5574a8e8373016a0e4c0a8820886234c3444f8bc105c7035c13e804b07d245941f485c105c6508c0edc5c107fe200c8699785217602d40a8831109f2076c34a847b1dd6131496b804322921cf4ade955c862318042988fbe85c734442ea85ff18ea13e417181da84fb012c13e93b1116221744c1947116cd09f6025831104fa035c5908b7d0bae3e7c54e89e9075a3ee41cd8b60862309f4025831085c70b8c21c431196c2102444f927317062d1c2ea89b505c743148b5427d80962dd45be84fb1a75095e2e085bd16d9076e6ea861313cd035e12b802b0a36035c9d8804b0032076c1884257809609f406b93b104ae0a0423082e308f6141434a84cd069e2694339434f9aee15c2171c0d704ae26a47f242578096035c9d882e304ae339466c8fe50b060d3c66e42e381ae0d5c171834f88f6141434a84cd098a023c96b91491efe1874ad2821285c7035c025827d05c657f4309834f0ff617544f385ff114a229c48190d30ce21d143bf87272b750d5e06b835708f6141434a84cd098a010c96b8f7f253e084a1abc04b04fa035c0c68f212bfa4ec42a786570b1a3f92171d3b105c60d3e18d8fa884fb012cafe930d01ae4ec424f834f04ae3394631867f036a372c1ab84191b3e33744638583248642c43a28571090a1384787827d05e2411a33fcce5031a2bbc790815d02be2d4a24fc0d7009611840da835700964ec424f4461831a2724790434fa61a035c025834f08c206d41ab81b51b961754afe930d0c261fec4f385ff114a240c338874523b61e0c290868f055d118615b898a869f4ec46558d11181206d433f88a7069e0d5e23d85051c5656fc7758523011e0d9a1a7cca31baa34ea06bc04b01ae118400cd3b1003229b49e185bf0a36179c675834f114a52645e8434f8bfe367c9e58bd0803316fc9d8801908920d5c5438a1114ae288c3cc880110a623dc85d8d5f069e56ea1abc5bf00564ec4171835707d204f45ed84fb1fd1112601585e708f6141434a80ad2d4a131422e845086af4ec401582e316421e6422442e3938a04f45f540198b7e00ac9d880190c520b8c20789eb0a0a4f2c21c8a052cd6286a171ca2b081a0d5a00cc02b276200642ea840f0ece13e427d82e3279610e4590966b17711d9e2ea85bf0ecd00662df8cab138a00645e08ed68033006455a49c5969e2544594446181ae237c28d802b2762012c188c1a923b61d14230831114a629d45218a5f0baa0b6c196839726610c465e089c513da17549b7890d10ba10c46af831093db)) (q (ReplayFast.packedGroup 6 0x136e23d86951dd6111c26d8373098a14a4450898b0c9e59ba26ec41b09b9050e20b81fb2bbe06641968399101e2044866881f1082050a276c15b11e9137623d85e7219e240c113822501c20654ab991eb0d72571c2ba44db8bd611ec34a84ef119e56fa223c51b0bce11ec282869523be5a94262845d1236114485b40198032153c9d884dd09da16fc2b684db0b7e111a26dc5bf09b62eca2b6cad1154a103c2ea91572dee17fc45288a71162433c869885d044a015c4d6453d8b822d1a276cc6309bb16fc27684dd0a7a136e2ea84da8a7b13b426e93b10032111c5f544f7864a034472444eda762006427685c10a7a2f4467580b116d513b600c93b1278613dc3ec8a6d09da17fc45290cf12be065420c88c7031e03841a587450d72143430a44f780322f42276c01927624f0c2ff88a5219e13746848bd889bb4ec400c8aef0b7e34845588ab489b717fc458885d29650e3e577916d197102562839572803706e40dd861080330e3c26d80190b7e0e3c00d809522d6216c444930f0bfd00661c7801913bd0e3e00d838f0b7e5b6c5648c7b18b21754a2f90b8871f006cb6d838f0b7e0fac2868fe909ba0b6c56e83b11f5913761f585bf0a1a3fa45c186eb09ba333c688851b135225f226ec6eb22d6216c688888911be18042c48cfe8303109c07e8180871f5b6c2df801b07d63fa4584401b8036318a0c0c6cf0a1a0e3c3d5401b80360254536401b8b7e03f4b6d8aef0a1a137416d94671d320c4c77b84070376060400d88c705e23e1a26ec5bf09ba33ac2ea8419118e17fc35c88a724a2200c86990ed16d513765b586eb19c9136e04a8a4689ab0ffc1b444ab8a221f9a1ebc35922c10d5e1f388f883030604660433f89a213ca199c3031f690c4e2e685eb1b86033470a42db8bd6369416d80cd018e362c1ac822e860b1cc41cc832d02be166216dc5eb1b4a02846c783591b1609e20c0ccf1137632620a1c2ef070d02862008181042902569d88095009633ac16d85d5184616fc65c834b118e17fc4528903136a2bbc2ea85bf0bfe22ac3f688a721a61d24332874527aa153c4d18c6316d6337435d83f51f321e443f2807f0c7e33943f8811f10d2028407480bf0f9a0ccc0a14095a7622f0402583050b7e0fac7f48094860b2f043b38c3b199e2c2463d85bf07d642e414f916710a6216c2cb884511120cb43008cab0b0a4bac688428f830e47b213cd0d7079e2c0470a422b851e54fa0c3d6330e7a0bea04acc3b17062a1c85f8cea8037449489c86cb09e1006600c847b01290066189801900360256775850506e6581495c95b680370d3400c85e70096006c9d881871df65b04b9c95b3012a10a42b686130b3e16bc2d9851b0e4622bc20283e1056a0c144df84ec83530fc48e741878036061c26d820127620d34115969d035108ae4e180190036061c37f81090bce0ec43fd944f227218741ab41878036270c00c822b0612061c436861307ad08ae00c85e709da13542d790b70c1e270c02596a5242a26a475082fb0eda16c49f6870a830f006c02582b5138600643628309037208ac084810304024ec41a685e72d4a0cfc1f0840500060f5c1c98186803700644e185e7009627149d8801b09f21bb427b87c709ae15b40ca896323c60364b6285bf095628ac5588a1e8037006426e93b1138a270c2f384f123d61ae42b6819512c645fc2df8279131a006c3a28a2123c229fa4e2c0191386497c0dd84dd2b961fea1b9c69506e63baa309c76f0ae113563b7921487af012c2d84187830e184c1eb8fd0803311ec89289c300321bfc4e2801908f64ec44e183930ede263427c83d71f39006623d91251386012c9d883b10b62135400c45b18b62271604d902a931b1f9400c47c187d62fb21ebc5bf07ae2f041f5843110b622242ff85d50d8d16c63bc809b25e2525c3098e430b6109e6721898d0f8209e200cc1a90031000e04f80029387012c19446738ede15ba309c4fb1b3e5bb464d8cf92d6e330a025c04b0c2619cc98349a98bce23be89288ef0629184e02593250ce6012c19195cb013a195c30949a5914e0da686983688ff71fec873498d93e229246de8a3e902f205c7b9498b808645224c1c09b21cd0da699b836892df1c844e948efa24a48e245fc78b29dd227e3c4835f1a5d21c62f3923b224a545a433c9db1c5520ee6a78ec8902f409c141906a8ff75b0c8c047a3a0564494266474187aa053c6b546f996122fac49b8cce8db346ac46a46c79a2232ac6de8b088cf74034814828320dd19d628d870f0cea19ec7504691acaa0b9233ac711009e12ec27a877a80cf019c3c24287a0a241bc143902880cf131403384cc8b6316c436c86c686bb16cc1ae42919f620a4414395e885233ddc13f8f8a80cf010c33a4027804e019c143828d200d0a2641d82911d520a2481e406780ce408233fce6f1dc204647ee46738f72012a0e2c1c51ca2397c0ec8e66889316cc224466f901e433c40190d3114a323217ec20305f9185e39d86168cc71dc438846578bce1a54282847b0e1e1c44b5286cb06bd190e38c86428c27026c16a45b18db23a1224fd1b700d62772232cf7f08c3572c13f8f92889316c439183e0816700bc46a80b2868f0ab41a3435d8a421c8caa182fa86af56e43c041db8e4615ac2b78485226d035e25984a71d59012e02580d706ae) (q (ReplayFast.packedGroup 6 0x6f402580c5157a27ec2f380032a562c2420c87b901ca2a741fe81db155a573443181092b96587c0fe41db883217543ec94eb09f620546c48af881cb17549e293d5100213e427d890308722be2062c5e7037a000ca9580c501ca2a1c0ed862b17d618944e886c681cb03142f381bd0006039412785890b0a09f4160862501d233e2160cbe5088e2f6a13ec4190baa1f64a7580b109f2205467c890b0871093e3dc8fe483fb5b3c3b140e58f7203942c4858514ee111c54040e58c020fd448c84190baa153c02985fd161625a43a288a5114e1aec35e87e5219e434c5408f991b7a1ca443c8a5711d20eac3aa86b32bbe288a062c0032a5606f43dc80c501c9047e06d807481cb012c06d8a8718762e0c0ed80c11dcd031600181bd0f72012c06d8419018a09f412782c101ca16245ba80e98a0a136a072c24f127e0fd414f84190baa153c02985fd161625a445288a711561aec35e86af1206434c3f689b51f322dd4802871300fe047430d87df023e03a40728881017e1f440fe875485832c843ec80eb09f23c04b02867e849f0fd42ea81f9278a5594a2a80c10b1a093a13ec5d5000606f43dc8a110b1a2a042238a770b123f92062c5d50f72012c3008b350b1a30d42238c2d09f61624448834b0bf61c9c3a280c51815093e40088070c7e1ab441382c0837b000ca959465037a2b2463d8bab0b7e11b20dec00328ca54ac0de8b0903b616fc37c41db8b12161467f84471a2106f6286800328ca179c19385bf0f7206f45568599049e200c86981db153a02c498d8b0326ce2b620edd4192c6e4384355853109561c343888b0315f21ae42b3910323dd06f600183270a1a1ee4a3281db08e616245ed81bd04f911ce3dc832720e1076e3dc85bf0a1a0c9c2cc880321a6093c2c4858508e614a41fe899101624c6c1e78cf903b609f2239c7b90a1a0c9ca0c84730d5658cc1d5870d069e1142294cb7d27962dd2239d4190a4a1aac2558c9a849f1064b778b0b01c21ae41278d5c88db1ee41938c59126e06642c490cd18d61ae46ab427d88f61a54255804f2e15076e0688d5905ca58a409d41bd8bce1ee432b81bd0cea1a3c13e96330eb61cd40ed872488c711ec00c43138a0e56fa06ac6b529cd03161d5877e8033240c86785e708da257ca4685af01a9000e06285752762000c00c83130b7e118c6b785890b0a2f6c0588cf888c733fc5f583eb0b124722189c019000615d49d880c50b7e2c245568af907d602c471f91c88033000c2ba93b11782031400c84f90b7e0c4c23185d50872242c486881511122174a408f9f1ace11cc28d947f01622ee2239c59717c9118e5f583eb0897175c4ae8cce86274ec4001847b003213e42ba8ac916122ab44a886951dd621bc49689fb0a52022407a88d880070314225856d069a000c2df81cf0625000e0ff85cd1a52258c45f81bb09ae000a189c019018a4ec42b68313089615d45e09481116221746b389e713420b6c85c8c8a862726b407e82db06261b1a225c0c5003213e42ba85bf09b62be427d89fb01fa0b6c571831315b221cc58141cf8b125e02062c57507d616fc00c80c527622f040e783a7089507360e68d68889710c4429885b12062224225846319fe2fac2c485d717d9118e2ea94811f3e162467c879917b5112e27c854f091611ec2238695098a14a48a4863508e617d42c284391a21073e2ba80c5074e006427c84db0aea4ec45e080c507d616fc218885b1112073c5ba8b830b1252020e7c57507d64ec45e0843110aa200c429801909f2136c06285bf0416118c07080fd135a35b42c481cf18d6112c66144638aea0fac2df93b1178210c442a8803041605440628fa51dae006427c84db08c617546b68589138a33e2231c01909f2344467f8cab0a3622842c496330e7e26a42a5924924a211448a184850d1e118c04c901c818b15d41f585bf003213e45648a9d08164ec458480c5155a47242cc949110061e3c105853116061e644298432818b16fc54e80c527622c242ea85751592102c1f5801909f203f457189c307362716218953f10aa1ae492888a093872c242ea8a9d160626fe3e6916a818b2b242ba80c513f6430455e437388f60dca4d6cdd5150d02ce6b580b2931b080cb4c444b8736112a470c41311c1003e00b800e91f705d447d497d8b8243da1dcc3a307711f9e2d787e68db3100c36c42358d6a08d24b1c1ff2d39011e1d4804692af15dc71c491d8f5a247246fc57b1a851eae20a87aa85c7103417148cf809600c2364c7ad0d9122be1fc89568243018c090465387ee3c2a136c23d04d914de329853691430fdc71248798c7e21e2436c3951cc921a61f48fbc8ff71034ac547f183ca34e23f3c5a11b011f361fb8e468f57067c57342c587e60b12391c40b0812316237fc6cb0ec2120c62b46eb8816103c2068bb28d8b0f9c8e44601809628da2d9c5bf0f81165eba681d30c0508ae11593ea8aeb16fc2ba859715de2f4466e85890b6324dc65c4599920e203ca46939512be09343a286b9032a038430a4597803215d46cf84f918c62bbc5368cdd0b1232e40c0841119d616fc07e85d50bfa2c2c45386b91006434c928859716d60b6c18981008b2f522c8768ce48aeb122c00c84f90a9e11ec57786951dd6111c262898b0c6a11cc2c28ce488e73f24a708fdf23e611ca2b6c01909f2) (ReplayFast.packedGroup 6 0x16c62bf85d307ca16fc5f645978b622f422c4cccb17ce329c1f881990732175c3fd8ce70adb1ec47a0451799ce325446f8ce4895753d40a1430d8b7e20220e6cce7039a2f9a115d52b028508168698860828716fc0018143040a345440483eb116221744b08cce840b050c1028003061a165c985822b1a190c36207830d101222c442e856c861b000c20785d50856329c1f583a31bd22fb442988550b12240c8698cfb0ce23efc34a87450e4e145a0a1c14319d612ac65589d1061912ae0018d1511be344410280030f720c3420f8db9132221ca186c0031a2a15fc37c4143840a050c001830d101208244528903260a2f144e88cb8861b00c44a78ce68287000c0a18809114a240c9828c8b101222944819305041232e45e283fd1b721ee4b6796ab1831050e0188ce7194e0c9c1f8830d0f7231dc9478ccb02862f9a102c5bf0956000c1f586f316fe08145c146f387d6208440488b110ba2584667857f0de520864e58d150baa103c70f858d19960e7485c8edd2a7e00e4429863f0d2e240c33887490e9a1cca31ac40f0baa45ba255c5bf0956202445289030c6a20844e8888199d6213e9828cb890871064029884f0e8e1d2c3634821895620244538803114a240c4108b83260a2d82410d31319564c1464542b1856200ba255c63500063454673800316fe1754255931313a2329a255c7b91006202c45389010bfa162467d8031064e4cdc2554635904216fc4048843114a229c867890310064c4c31a888117d622469828bc49103202445290cf1aa6025467584a318f518d631a8d531955210e5c1820916412086001880d1a2a2dfc673800317ce15143dc83271042329c1fc83ab08b2332c1e6955b1f8d208620d815b12aa23d2307d34b0786474428686cf0bda13c485b860f06c21a3c410870e80e703f42868e9924a213c4a6f94ab00e614b20a9c84302a521e612582671ed921ce1fe841f0b9a2624a7c8ee5045921be1258ed087771cc429a40a18806034419280a1042a4be40b7859d1b160eea431c1c11e691e7e40a890b0f3d031619180c4904f1cfc3c248098ba639a217fc40301a20bfa3f9c50d12451f8e20389788fbf52f460a42ffa3ee23b488c82ff04291f463bc901c8f8745ac630476387ce0f94609475587aa0f1c1b746c78fe61f7a2fac7271f7d08162bf82048b2f15fc2078d70826b17340688403064a04d2102c40f040907860cf81e08b0b1ee47704545800600c226dc7c30fc50eee117943d02610c3619088dc826b524c10e817101120c346b59362811303e40448134871f03e42fa420988363a6a04ac4171d35000e2cb8095161219d404a8aef125e000c1758209009627ec55e8767116a13e427d8aad09b62be2104c0950cea2bbc2df8ae307d6175400183210eaa2c0c6b08aad12ee267470785ff2d2238fc27c86ab15f21a5438586b9073654fa0e7c40f02160fac4ce838307765062085c85313a9025600193af012a0e3c1f5844b000608243aa85bf290649cc0ca81cf22de1754667839d0215112e2078409199d08261c783eb05c6112c1048545045716146b742098cea0e3c1f586c700064bac359822b0862214c1d889031f7219c43a282088eab00ac001444b85c6112c5f546cb8bae2572115c5d50b7e0fac35984312a7e1f04429885b0d72162448188890ce217fc3a284f9045615d436546b387461aca365c5bf11861f142ff86ab0b1213e4385869517b515166648d6517c9042e543810b19fd12de204840d17890e3e1c786750d9629b400184b724e6367a25bc67500061b2c1c78cb9275e33ac20a85d50b7e012c6118a6d0d8e17fc1a588a711521d1486987ff13821c9c25b8ce50b0a1514070807d1bcd1516211959b032a078225bc5eb0a36173497590d50ad615140c184b70a2d0e3e33a86c7071e2f42365c67500061b2c33a86c7071f175c65c838f1022433c42088a51f3e33949758c951b7e4252365cd6117a116c62df85b08d8f1b1c04a86cb009619fc001875522522c823aac5d7081a25745b046cb812a1b1c00181cd225217040258a23173642fc2048bc48d8f19d404a804b000629b46118b6b0b824f14401912917a2175c9ea93af09f2074e2cc8cea839b0fa42e085d7081a074c2fe8bed039a4f3a115c40f0baa322c64d839d04551ace1ce8c8a84571a54115467f87ce0fa459a41e180fa0e7c0f046758f72000c18f8fa88caf28449898a568c6b2c849898bb8804320042ea80208bf7027c27a45f5811204e22cbd3af000515d648190cf12be3d9c0ca95448a531b4c19080ff0a510766a9f86ab1e31074e1f481d912fa4fdc40081d31c4115b61d396fc83b342ec1f4897d03b24fda04ac003064203fc369850d027204dc04a93c1007a026204ac0ff012914a6286939688e703fc369939688db30cc07f86d301290c760cc841309d90b0618e841d01fe1b4c28693df04fb04dc09c803d01b907f620882672dad076e193864a837b1434228870c818b26441e7931b018906b61fb88f528b2054405a836f035a0b92072c1f910124f12062c3fd01a23564b6c8e868163195cb198de50b6e1b2c6954075873e0e32001c5bf018a000c03a952b18f501d60628ac9000601d42f380b11756189463a89d11b7a3132058c0b118ea161449b8c5880eb000c3dc81bd009603145fe8a4701b601d45a340c58b7e)))) (q (q (ReplayFast.packedGroup 6 0x1ce435c87450c2a310a087c24b244d004e1c98321064e0c9402f80130e061c046548ce92dba0fac217885910364bc434383930d2a1a2c0a38277021e35141258c03183a099c14c84af208d043e7b98e7b095e407a009c321021e4494193832504ee09d430e8013046e1444382814708d2124a11bc4cd0a86051a093c0d7046d043e193832500be049c12d92e1072632a40878ce908961fbc6874127864a0c9c190805f024e1c141c98127076207243e88ce91952140c0a382f91ee612bc29d450385c6122c2a0889710f6140c5d08c1d188e1fbc39c8c3f088e310a281c1110496140c7b945418fde163a036d125227201b4278453b895a39e227ac0170026071a26dc2b52c85017eb6d832700bd126e3d6867d06c2474217cc24b1871035e17c80d706190be625084ad095e3ac2141cebf2142126c75a4237944e3af20ecc24b1741017e11b870100be1a3c0ec91d0846f143402f86cf0f5a1c1a0ebcba104962ef20a3cbe103f6075a02fc32500be189c37383210df608dc0a381c9076108de17c87a4828f06b437d86fd0dce189c6a681470dee4e1c73541d7986232846638c710a3a338202fc3250c4e1b9c19086f70df64e1c02f8d4d2b8209dc0e095311e963d141418f6280bf1bec37e86e70c4e017c6a681f7028f0244043812520c9017e37d86e7046e1bdc313878703ae05e420287830f0a1c640a3854109ea14ec02f86a50b721e841f041d78f0a193432141d19e52075c78981d11ca50626156802e81df004c0c4405980b2136c07746b391e61acc04383028d67032447989db2b961acc18148c38122500a2a6d3dd11e6362a0a7c4c10b3e16748b0822f079a03dc6c5854d029d171604684c081870fcc14f916b10a60e0c2e283f310a621548678803049a257cbc2820b00ae030c05d87f8916b0c843698d488bb340c491d907682a717643d5874f033e054a459d48d1212210484a48ab9326241a454c4f9026521ce643826719b50e460d38391297921b682992f120110bfe17f916a90c310bc47c840f190d058e09f8163000d1fe60ab87f890bf34dc1064821833221b2379c723011a1bca404c09103e91ef695889aa8f635b7c621479f81f200ba39cd6b5076a1be202dd11f0f8e179c02d8d8c8e6f141c6964723a8ce3a641e781af0366130418193628df3103cb5c46f39d3203f40d781b302630c0c0984619836a07d22bac9350ae914fe1f4853e825b1ae430c4123824604b492846db810e00ba365ceaf075a024486f46b381f201da1c7c507071d05ae0b5817b005d19e60ca95ee855b0ab49b14657847a08fc422444d9526069c54b44458f72356a1ebc6d1288e1d74a8942c183823d8215fc5eb07ad07662228360835b2c1c0ec82c10e6e2b244718aad2a560afc4fd8b0929d62b8c40790d31006177420b832307f61ef4284931912f62a7458185c72be22b6422683ab01620f341e78031034e06b2305ca970e9e2a7a160c1d9160e182c18f86790582036c55e89fb153a030476a42c18c1619e4160460b857e2af456489fb2632036c54e952b01825464584880f29d62ab44e8897b031a2b64b308b02857f1ef498f41d9960e0afc0ec831b124d17c61cd83a115a5178e3cf94bc83b32c1c0ec82be8bc31a3c35a87108b67102cac341d995de0fac564850903b227ec3db892312f62c245818d7f2efa170c55688552eba182c4018a9d041657842988ae304ce411a0ecc50915de0c9499f8a9d0f6e248c4bd8b091606443c56c83ff01622c142ec81d907260da42d8c907260a2b8a2cbd4bd15bd16261fb86da83b30fac20781d9007115fe22885b6857f2c1c15f85e326ae2bbc55e89fb1612103c9a38a9d0b8e42fa15fcb07057e2bbc55e8ac913f64d1caac8a9c857f2c1c5778abd159245ac42a880321a61edc4bd91d516062a74a2c96372832438415f85331efe15b69558fc48abf52f486788532b0d0d5e867885307360d5a29fd5f1074214fa050c2db014114762058395065a373c1ab4517872a0cb442f4513a1ba4dba285c39511c112ae28580fd026d0c3684b90ad09523afa17fc38310a50b668948aac845704fc45941e18e9e2bc20efc3f1103e318c14f8c22839b073411585f3000604342df8809115222c43ff885d03be15fc85c81e114d9077ea598cb8839b077c0a180030456073416c84010f0e109c2f882ff23ee588c47694df2232381c6ff852d056a037c6f094d485b30b642e9857f0b2e12dc186839d0b650c365e285bf1d350b666658ce717ce17841f586ca839b07342df822b1012229445890cf10ba12ac2bf85970df2180c85c8bc4839b08ac0a1800316fe5b6c0e641df8006162432b80310afe174c0a186f30ada077c6458c950b7e0fac2d841df806215fc2e986b3033e0e640ef836d10b6222418641df806215fc2e985bf0a2e29b41f888090b9a229445388a9111a434c3ff878f0e72077c3938cdd02a2152c2a4845d0a2614742af874505b11ace65c85bf07e21acc5f694770e451bce32b81431286000c2c480310afe050c0e086f90f623daa32bc589000617cc08685bf1012229c40186570b7e202445487ff0afe1bcc0f08c8a8de716fc40488a90ffe15fc80081e116c116c63598dba8b1315b4b6d81428adb000c0e081430b1215fc37986f90ada165c25b86b30b611be60cf819b17891bce6458d251771) (q (ReplayFast.packedGroup 6 0x200c25a88430282082a199c4fb27a900860a18ac280170084626800b2db60cca29ec40501bd003e07e85ef28ce3a641e181af03661844007827909cd0cce29e80210016193419942f98a220be2199c42b01fa5b7c74c850d035e06cc2e283330c22473c5ae8b590a762d42326c00b0a7a17041f4840b0a1a171405a8d848b8b519c1e78e9928d24d8c2e2453d8a7a5b6c005453d804213460a18ad88043008400584d10a9a053c36596db0a7a2d2c5a08b49169e1d3c98289090faa2414a30453d8d96193463d86cb075a198429e83ff064a0da229ec6cb0cc2200c85d8151029e14f41f4820d016a0eb4a33850d2e6251a2330c907114e4c1457e8c5a8c9b31746428c7d0baa182e3e682648a9b073456444d182d6000a17cc0912b4101ce1ff82f88043002cb6d802080b30f9ca93402180b2002c039802085ef0ffca338723079a2a22039c3ff28ce1c8c1e6817b04a60eb41b5402180420734584402180b2002c010807305b6370406896210b7e05bc6c78d8b2bc60fac330813280e7000c0e68a9f0c162bc2010c059001603f41f485c108160c942868137016a578410680212c310166005805900e6053e874938f019a031c0a74073801601cc02c416b8a9a05ec2a681b5011a07ba039c5bf28ce0f0c1e683eb081645ac429890300e62e0c8b58855075a4e2a039c0fd0bde3a640d98f471fd21ae427c84f309ae05ac260808d2ea90166005805905ee1ae416d807285ef0734205916b10a6240c7a38b0880b3002c02c81cd1539016608883eb01fa143402c81cd157901662f785c103f2102c10f829f22d6415c42988551052200cbc280350176193402c86b909e6000c0e68b0509a22c246b78af10ba61544426405985ea0bdc11d80588c9b07e40a088448b1f050413745438baa1f322a0c74f260a223ca30453b87361be2297d33529ee378a0b3c5c1081e42fa086c40f0b7e35bc2bb81668017002c0868c4d148e53d428ccc7b075a103c05ec5d50b7e57fc02e977d0ece1c9c31f885309f6240c3ce86710d2e1d1433287130d824cac46889711009002e00588cf017a53d42e982b7081616fc1f5916f0aee059c6554503934a255a17cc3ad0e7e42643c2877f0676575205ec0bd021a002c17c8a87021a102c2df83eb075a233c2e9916f2bfe2bc42be87270e8a1d3c9958a6082cf0fac2e984332bfe01740b38852817b04340058931119e02f417cc365125205ec487416792060be205ec3ff075a174c15b840b039216fc1f5916b2bfe01748b788530aee240c17c8b8322d6215440185bf0816174c1f5916f0aee57fc02e863f10b6214c0fc905727165e1419580bd016e211415386b1118a232c41987f5109614640b342f98c7e2bc43ce87470a5d002e17c8a5705f204340058db7080200c410c94f50b7e0fac20585d3086645bc429857712060cd6546930514c9002e08683ad00160d943d6834e801716fc1f5840b0866214c42a885b1206200c44483351222281c51e95ff00ba415cbc28e330baa1e74338863f006a14c435e86bb0e26002a19ac40b07d610cc42d888910aa200c42989030b7e57fc02e863f0d5a2a1c48c8a110baa1e7433886bd0e2622ec39942f985f253d421591cf1a6a214c481840b021a32ac64585d50f3a1d9c98286b909f213ec0188c9b036a0c4217cd4f5021a0be41f5840b066a36dc2008031043216fc2e9916f09fb15dc688433587d634d442a880318764f645c142f985f200c419a8401043216fc26d81e1183615dc6b744db8baa102c1f3916b22de214c2bb849392064c14664433587d634d442988551206200c9828b61296e306217cc5d5081617ac0da8db707d634d442988551206200c338874523de16fc8b384fb136a33e4802948718590aee2e09106821b04340e68ae2821b53d4086429587360a262ea840907d616fc9f595e51dba54fc31f88530d2e240c33887130e9a234a086c1cd07360fac2f995e510a6240c58493050006043206fc2010f0e109c06f87a711da136c8fb4125865a0fb442a8125106e0d52135c7ad0da21c3a11bc511099d072e2e3810b00724e4c11841478a221332097c3fd2d9d04964298855108a434c15d410f811a07ac475405f90da402434392a125de40aa02ac1a727761f3a016c26b05ea197414a401380260c84193832500be01540168c111852311c1f883a110c2214c28680fd180620fc20583a1183a5784133832d0df2438c1c3903d18861d140ca86ef0c2900b66548325064e0c84674805f07420fb4430885518f2102c429883f1052092c0098055199a345c133832d0df2264c0fe8387005a344c6e886b9032a1c14438405599d2015462383eb07260ec460e86f90f6101561c98ca919d20fac4308855104a092c63c9527016a102c1c983b10fde333468b8d0f13264ecc0fc8b8080270c9402a92f10e02004c193951b19520be480d4055864e546c02a83252542004c65482f91ee10156193951b00260c841928ca905f20154382828925de406a02ac013064a32a417c805504b64bcc0fb81ad23c6072a02ac321066a449480c8e751ee6405402a84fc80270c9c192805f0726004c03c810f0d0e32a467496dd07d610bc42c881b05f20a6a087c013025e04941908327064a017c1c98ca919d25b741f5842f10a6240c95083b1012207a40a3810f174230746239395291a) (ReplayFast.packedGroup 6 0x43840a8872706e203d467292d704aa13bc29885330f360b14112458d882e29b40b987d9102a36246cf45438bae000c0e4804b0cfe3a8c5088a810c0224640618a868a3318ac36286008a070ffc1f588a7116241d41b4414f8bae16341fb85bf0bfa1e940a788a689df0fdc33744d1853e4e12263c82d03f900d686990e1283218fc01a841703f60a7c05d881f0d5a0bcc38a858e88d3160c5f18543163d115e5ce858317310d0eb1987ad0ebe1b246a686c3030e0bec347877a858b0df483d40f581ea3aba132c8f711fe433c85e82250cf258da07ac51b0bce11ec2838091098e117c43384d701ea13ba0bfc0bd1899053e401814e817b153400580bd02fe4c94311825304ca175c1628343210629245ff8c8112ea25acab284fb0e4e2484636434397fa094c13282c50bae188c3dc83f9075a0d0c20d86a504aa1e6c2c187451a961dfca7f8a448687094c13282c50bae188c52793d52aca13ec393892118e50b161298b4684cb188c5c884d114322c5c9ea956509f61c9c4908ba884a70fe41d6817710a20d0c743417f915e02f662c800b0a9a02f41628c630dd6115c28c8503075a0c940bf83ff06d22154132417fa8fa0eb45a4875102fe29c423c848b1252094c23445198cb61464520465b919e57ec28c8a4e8a07175c1f5850328fa196c3d88b408d53024434a87a28cb7140ca3e83eb0b7e0eb432d8b4f12ee1d442c194808cb7175c3054457858a002c2a680bd18c61bac1f583ff0b7e25245d985d50dce2eb40bf873f2132564c49483d506762e94b7993eb1dba115ca9f86ab0d2e18fc42986b90d52240c17d86710cb61d2439946e78baa0fac373947d162e1f34b7984568dcf0eb439c42c58016153405e87a7058a1c64a3e891d0f5a1b9c3be8c5b169231f41cd88e08efb1df43ea8c5c8efb10342eb85bf0efa15dcb9447198b7e233c48e850318b6069c4b3848c8a071f5446742c587fe0eb4162947d168624743d686e7064a31942818c66858b1e9c4678719123a1eb41628c648f4f2e9c1f5891d0f5a1b9c5d68baf12ae22c442e8ba52de657923c2c3eb0b7e45ba162cba70fc615dc1624719834e315205ec54d21061e142a6800b0e32318c05e87a70fa2320463e95fb18b51f461f585bf0fea1f4460047f58bae15341d681c90faa321436a858318de024434a914b16960954a46874500521e0a3eac3eb0b7e1f462bb91c88f4f16fc1d683bf0f4e2ffc6408b49039e316a3d3c3eb0bae1e9c6028bfb165625dc4ce87cd06b63efc49d880111751e9e2a7840d07d6175c0e487a70daa160c3a887b18f9a10ca3a8c75116891e9e2eb8b4f0c16318205ec54d00161c643c28c6318f60eb420680bd148d1b5620683eb0bae16fc3e293d1279e25a436a8b0b114e25dc02b86af21a600343948fbe8ea3024434a8237028e44943a847a58bae16fc4b485fd114a229c1c18803057a51623d0c5bf0bae106c0fd85770a2a25a492193fb10fe1abc35687470e96038c3c647858016153438c83ad174e2e445d986eb0f0a1e848418bac8f4317541f5800b0b7e15343d08ebb175d1e862ea83bf162e1f344ea4785974e1ce605e8a188e33420c5d5871907d6175c3d686e70e7231f462d81a707361fea39cc40d0b7e1ce42bb93cf034e316239cc73918b91df63058b4a8e730eb41cd8fb88e331c648418c648e331eb43738c6712ae229486794bd18a9058e2e0840d0bae229445390cf1006180c113816321751c0e34a81468dcf0eb436494531a9a1b0c0c3416382c65e12352c3f50bae07ec2df85fd27ae229c40190d3271608343c8832b057a2904209881e8bb308ac11344d18baa54ac5d9422b80ae08ac10540dd8bae433c49d8603044e08c443281a101b9114e42984f909b90b16abe915e829f0fcc49580bb041600d43fc40dd806a001a010c5bf151d002e005814f0042114c06e82c488a700840a7800b08a6312c992800b029e00842298c4b2936313c51f8bf909a22cfc9ec880112063124982952b18a513460a7800b0042114c43b8c4a88a7274463142c5a8ca312a010d4f5029e0b144e88020858b053c0058143158d053e0a7946508a5053e26882c5029e002c9928c9489a313440a7800b14a61ee452889412c5d13461628453083e053c42887b901b62d5c77080c11815114e0a7800b19290b160a7800b058a10ee0e6952b15a90bde20f843a858b053c26841e584ce17620a7d4f50d4a0b1406ec3ad029e03f42f794670a1a3a6417b83cd0786171492c80dd25c6135c0f284f300520d3c28f952c858b27440058ceb00161a9437385ef075a0b1402583ff0062114c3818a6f14be1d3c98289071212434c3ea90e128c21c9c0ca956f045e378c2b4836e8e071c0c229c3ff075a05fcaa0873f2132565cab78eaf079a0cec28284528e07014c37ec57719c90b160058a6d184610642ea829f27b24f5437e82c5100213e434a86ab12060ca49d18f468dfb17546cf93d48dcf2744373452f8e4e14ba373cb6b075a05dc9c786e71bc600f40fb46f7914a240c42746e788020eb449883748d4b002c4e88687839a2bba33ec77d257647b2330d30515bd014e20c85c11616014c35d86bd0e8e17549eb864d8baa17042fe88a721a62c2c0fc83f712d21e3c25a850e8c23106414f83f30b8207e4a3c8b0b00a625a445288a711621aec3a786af108a))) (q (ReplayFast.packedGroup 6 0x74c89480b104f60fe45918a050aee160c5928147163d0fe613d81d322522f9405885770b060fe49bf84810c162f3c234977d17c5182e058832126fe0244305880d17ea2f5446482550f3a1ae40148d568c17051c058451188f65682240c3210da21eb49d78d5717bd0fe62bb80b1134e2a0c1d684a30c42287c314860b143909ee13d8b7d04f6074c2c18a1116ea02c434a85110122133c2668321075a4b5c88f8d4087532dbc0a38b6884f7074ca67827a828f1a54048847b028d09ee2eb85bf04f60ea4206810b219e180c113865b07e60d0405881c913c208ac401885513a90ea62518ce484cb0244995826526e109ee05885d70aee160c12a84ef0f9a0ea484784a319ba128c67380910d2a051c19084a3090233ac4af8f67032a09ea1d4c5d70f9a128c8478a6c85630fe41d482b08a571bf467341d38b7e18740e9866f094614ac5478b308a57175c2fe88a721a6200c45281fb027a0fdca268c2504161e3c3c880b70e5a14ac42686990d6220cc462466f8c3a175c2df81d30bfa22c442e93d7211e128c5b544e9a97a00c20e9c61d022202c40e9866f166e15dc2c18b39166623cc23d84e91dd519be088813d0cde4ebc018857727023092337c13d0bae04442518c25185615dc2c18255083600c44da8c2083a7533c30e81d309460444175866f006215dc4a28b8916da0a245b1466f8b7e2dac5c18663a11e214c2eb86e109f213ec26e8b7483a7187425185bf278a200440185d727aa533c45384f9027a044433181d30061198e86794bd15fa32ea30ec1110cc6128c30e4663894616fc89494cf16424f14401885517a20b8e17189d48c3b44a430e80b1075a2e7458a8457172e15dc1fb80310c422e8c2ea840f0f611886b19875f0c42454230ed1290c3a128c330cb1d1ade533c594461d89461874060970e8c431a4c22a461da2522e5c05883ad1ade2e8c5ca839b0f5a3ee2274c63101b613a22d4d0e113822c522cbd71f173513d62eb840d0f81113e0d387fa88471c9cb8b427ba23e165c13d407189ea4e6c1e6833900e10a2e145883b1d510a2e14595cf20350a2e1458d4f204101c627a81c727365bec03891fc85631ed4aa941b3a71e009457f81c682533a5c0d981af089e16a407d8423011a130409482b089a707047a040b18682013ca6781cd016203d455642899aea0a2449d8852814f07ec2fe88a5219e229c20d8b0b248609344af84b50d2e19943a3855b10ea21fc05384d28c0333049d78cbc8be7199486990e10e26434c1fb941921c212d4422863f0d2e1b1a0a7cb2914564f145d140f5839a000c0a780f48bb32e24afd8b628b43000c07a45978d0215c215ac2b51c01163e2e08a9c8a871dbc33144998932429a298c0412e4d146655c9305158111363308af68617010496f42b185620c2a21fc3f30b82082a12fd07104be41da058c3412252013e0e6804f015a05fc00588af129e1ee41d583f90a9e027421f832301620f3439f8e892a5a19f41abc6210c3a1d92058c0b112ae2294867890306ae2a9c9828ab486c315dc58140b181622aba1abd4bd1f2e27d211ac40b22d622b4ac4404f815a073428c814f001605fc05681cd06ae1464298854f0f5a07044a880210afa11347a081a70ab245f45708023064a1a542888235009e0d82226c0ad001605fc0e683570a3214c43d685bf0a9e07049858f41034e113449282c5157114c629880210aee02c2298c5d30f5a16fc1f580210aee15f45728afb297a069c34a880f0ff6434c1c995692b7514660e6845380162ab21abc17f039a002c55480ad0a9e17cc28c857d15e62bb422986950e7e2aa43d68adf06ae209c3bd81a710220e4c3a288410719146620b85bf279e069c56f445395be57ec57b43578b2e2aa2044c50701110d0e1ab94bc812b16fc04a414f95c657ec58440b195ca57ec58740ad816202b44a78030815b02c40018623000605fc1a180b10016012c84195e70a3216fc02583a9082e175cb1987b9069e114c29885430c02246454085e708a213bc0568227044a29dc0768583029d150e2eb8173101e200c9ec84ef186914c650887d90bce1144056900488a7175c5438b8308a6344228cc04b04a5114e2778172868702c40bf800b0006188c1a14369811a1b6a1a1d0850096288c5f58b9b0baa1064129908316422f949eb82550b0626d45ed4189808a07d2058c00b02fe02c4673803117ce272c07a81c9075a062444e8b7f058a30dc1ff832506d221548b542c587d2175c205916b021621543e690cf10061764301418981ea102ca3e946d21d230dc1f589590b3a1684665829f22d6214c7259171070613e40708d311a29048e3d686cf02463ea207ac1cd160902c60bf800b058a000c1a188f30b1e114c28c80f50a1a14c419280b10052023404386b3031114c61f585bf0bae472417f85431f66166485d90d32b7614c461a865b839e33222a1c9bf1a210bfe59a8b8316c20a7c17f45198bae114c1f58ea30006150c8808a8688a7175c2058003077e4bac2df83eb0a323a8c5408a870b063fa4219845314ed163e001834317d617542df82c50816163c590865b01ea26fc5f2465b8096288c85f8b9a8b1f0d0c5f585d5058a102c9758be522d635bc2c188531ac62f6a162c00306860eb45e885bf278633ac20b858d077e2dac65c83f70a1a166440190d30416) (q (ReplayFast.packedGroup 6 0x2c41d68025015a048c2be8577030e51b48a58091185d061e1a08025015a15dc058854f017a420c11e89511471048e0e380710682009405e80ad0162061c9c7812321d1045e058825300e316fc1a08025017a105c05883ad015a074c115826505a215f42bb807121062db45bb95ff0e4e1c5a038c341004a02b42bb857d017a02c41d685d307ee420c20b81c9022e4384393807105c71c5c66f42d184ca0a561a08025017a105c05685d3279e17f40d388b110ba45ac65c427b924229e2132c0b12bce08aa053c9690d5e029a12aca8d046a29ba115c341004a02b405e81d3045609542bb80b1039209ec1fb908304ca01c68b590fb00e1095620b85d3279e17f40d388b110ba45ac660861116bd08ae0e98341004a02b405e80b104aa15dc84186230bb208ac54695fb14c909560e98341004a02f420b80ad016218ac9e781a70c46282c3088a6883a70d0401280bd082e02c41d680ad0ba6153c0e481c7123a1eb4a9581d30afa15dc11e8c2f166e0facad881170be9074e20b81fb0ba64fec9e7829501c2069c60d85150bda1434367833f10fd061e20b8186838f0d0401280ad0a9e02c40e381d307d6420c12a91c8838f0d0401280bd082e02b42a780b12106188c12a81c70c5628c213dc341004a02b405890830bb1099613d8cba84ab153c1328254852b105c2e985fd279e22c40d3885d22d65c62115c2d12991061e31593cf034e28c20abc88119cd045e47b88ff219e42f408b40718b7e10342eb810b00e2388208bc22500e3433c0fd82270cae08aa012c0b1210644a40588157080205dc1d68025077e0c8403881f0804b44a40128311052a045c018818712ae2f1ca6781e117e1061ea6788b110ba0b8a08bc311052a44a401280b102ae16fc0bb8401030e288c08b86e117d5045e27d811717b50a561889129004a055c5ce8b95052a00c44ab88a512064c14a678ba2852b02c45ca894702ee0bac0c3829517450c4601291290162055c1298bd083e7339c0f9810584f63302012c0b102ae00949dc90e8804b055c05895750162055c1ba8377020a00c4012912906220d3a1bbc1570162094c0828031004a0ac41bac7ad0c8a4ea21a7c6c5062715dc6644311a97a433c42982e2856309ec65d898714be33041fa87a084f7104cafd81a7207633c20f9d5fb0dee255c65d410582ae009408280b102ee423c42990cf0c06065471341058162153c0ab81770802094caba81f304f6041420d84130c0109ee537858314d6045e34a86d30bce141423d81172e25041605881572aea094c479827b01c204140c78d871b3d09ee36983ad0802016c333837483e702c40bb818704a60eb420085d70bfa22948678ceb08362c2c921895f049a1ae43a2819501c215c46f681f3043a50fc30a40478bae367c4d1896a804b0d040238031004a533c20685bf038e043460f41c7abf6069c12a93ce804b011ca678024808f16fc058815702ee0eb412981871846011c0e38c1b183e12e42c195bb182e1b4c23d892d0e4e141418885652655071e058815702ee094c0c38c2305d630ec4b68294808f175c2fe88b110ba13d41cd977d183d00960ab8031225202c40128c2b2bf63052012c1771d0e2bfc01281c7008d09962bb95fb183509566208577188908f66128577184d074e2e88c2a82c728545c6831316f503762e0813d081a037411e838282af44a405885bf03a6055c0b18b9d162a285c9bf8b97299e2e8c2ea840f04aa1e749b7866504ca15dc305845684cb175458a82550f3a0fdc2fe8969114e1a5c86985a90e5219320b1c15703a616fc05885d704f6058c5038b37167a4dfc59883eb04ca52042ff89570b0613e459c8b3301221442132c977165d058e0ab8c35069e0d0405881c905d616fc0e9815704f60ac40b1840d0bae095427787cd0aee160c301974d07260ddca46874506fa099460b437788da31121a7c1d302ae09ec15885d7147228f412a84ef0f9a5234301974d06fa28c2158c5d701620ac49bf83211856309420d825509de52347b3895f0e8a06541d68c15297a309c2b893d304ca56a49bb42b1894628ca13dc15703a616fc05882b104f62cdc598840d0f5a4ebca238b39165e1d14769427b868202c4158842505d607241bb816304f60c841d687ad288e45641a7875d1bba0f5a1bbc5d7184a13bc9d787df184d0af61fb880321a6547c105427b947215dc2c183ad1506188451a4163881a0fdc2eb81fb0bfa4f449e788a7100612d40b1822a82af074c89480b104f6055c15e8a0526fe198215ec15704f6533c15e91291ade2faa15ec2bd01624dfc0ab912917a10af61f9815704f6074c2df91290946287ca6786351455055e13d85bf0162055c1fa82bd26fe47245b542bd84f616fc0e9815707ea128c8e48a0c82af09ec2df85d70bfa229c8698803114a433c0fd834101620fcc495957702a227043c88727057a47240ab937f06420eb43aa83d706ee33ac20d92431616257c09f85f286ef0fcc2eb85fd114e200c869879112560af445281fb08264f3c422837720a10f5e21287ad07ad055e2df827b07e6175c2fe88a71006434c3c891c912560af44e087272aee054445281fb03a60d0405883ad09460dc453781570a6611541fc8a7488ab1eb42b64187875a58cc3af91510dba1b5c22a81870c8e1e021fcc41b24862c2c3d285f284f7) (ReplayFast.packedGroup 6 0x16407d93b315fe08641e2862d07960f0c0bc85cd293a17bc89483df21ae0054024803d0aaa152c3bb87350e761dd43b5832908a2097c270870e80a303ec02c802501b608f40948c3b045613ec6058c2d0bde0b44611841f1af6588c00a817d011e117c0e9805085a3081460c422b81f60094517822b004a03ec5178a33040a28c2094c0fb01b604a417482d101824f640b388010b0a240c44042d185d204a40fc80fb004a0ce452b9323063e0b4219cc2e901f6009452b8a6d0623081453142e98252170407d80db05620304171858519d50b8e22590be856303ec5434129847a03ec06d8059056228448028d7b02fa023c22f8051025207da158cb83004a2d5c5b5820516c108f62e9823d0562170461d85ff114a240c9828c18856308f459a429587ca3fa211ec0fb0ba60a540fc93d505624c8c18f800b047a0b46531819d148d0ac62e9829527aa170407d8a6d0dc22a1a14ac05905620ebc3dc964507c60a542d68b74856316fc5c186e116d50a562df85d30afa447421185f884570ebc3dc9323063e28b41158a30847b0ebc99187b9063e293c534822b9282278a07dd6db01f5074e187855502534fcc2a540fb81f604a407d912903a6002c5e081f907e216fc62c8c19053e042c4229057069257fa0e9c0fb00b2245c5b040fb80b25b7c0e99129122e2dfc68a8c37001603ec3118ce683a744a400581d3260a0cb420a874f1212210474c8195072e0e2a0e9c1d328ca33aa0e9c059122e44a4005820503970e54196840907d62e0c0fc81cb187504a6a328cb881f717040fc84150baa0e5411585170462094c05a8c770bfe03ec09488a8838f0e540e54059a9ea016443b81c700b2074c132803083a7074c8948d1118ea002c11e82d1184908f62df84db19c9074e0e381d3225208f4018805904cb4f740da899f002e05d41bf82e8847b002c2bb8e2c83a7074c02c887719d5074e0e380250ec6074c01893db1136101c11e800a83a744a42bb85d30b7a2f04012876322dd071e0078059a9ea0162072c255006101660e382650b820394a4d912900b2074c2ea8295184a31949ec93d50832200427c84fb120610e466f429582ce30d20e9c2b119e10166132912900160394a4d81f9038e01645248a39151a29bc28b8a6481cb09940e38059052a44a400581d301ca3444018841f0bde45840ca82e318360cb498291af060e241a171d3d909262002072c00b07de17046788c65184a106414f80e5065a32ea0e9d129001609940fc81c700b229240e98a82852b016414a8030856331048608c8083a7074c51c429584ca071c01282950562059c60682d1840a306a158c5c1188242fc2048cd4852b071c02c8025151a29641028a6484cb2df40e3c1c72252443c0054253881e22c442e89d4838f094c0e3949b16d5071e894800b00b209940e38e2c84cb2e3412ac6bf12ad094e894800b046a0f9411ec895086508d6205840f169d061e1f2916e80e32dcc9828b5e80b35b6c038912900b25194b6f818684574f6c1e681b527ba17044328151273e08ac0f7418783f2002c0c38d1b19a230f463e851719d9061e0fc8235030e33c211acd111992081698290c506d901c6894800b00b22e245b180712dbe2e12038d305121a21741b6820480b344a400580592be20fbc400880312062154453807112ae002c11a84e3201d08d69ed8407036a4f74005836d08621f0c1c985d526de1d1471b81f5045702346c54059a8ca44a42de96df00b22dfa0c3d12918ca32ec0c39608840b51945b641f3872a1be2038d46500e25b7c673407199d63a640ca85411971016603885d30aee03f4a338e99080e06545c181f3104622942fc84f90b8a02d42a08b2f16822d7c125805883e7240c4468f470aba1ae42378d5483a72a3453288ab0669071e2bb8030833b264cb044187984a264c65d412389f6288a08bc3390c6102f60ce930480e344a40054053834e1502012c5bf00e20d0401280ad0016014c2bb8be5022e2474058405380a60d0401280bd00e202b42e9800b0245045e0298071068202c41d68025015a002c05e8187210615dc08b41878ba6048e2fe88b110ba45ac5e841178afa2f4c5f88bdd08162bc4aff8695123d014e0588623115e02c48418341004a02b408b85770afa014c038800b016228945ee8253124253fc59141178162094c1a08025015a174c2fe88a710062294481805300e2002c05e814f260a184458d405380e20d0401280ad001602f40588053172e045c8418b9c822f255ca4788b080a7014c31180b080a701c41a08025015a174c00580bd0162014c5cb840b022e2e8c1f5916f0aee24745ce411786820094038800b00a62e5c08680ac80a701c41a080250016285c02988af1745014e038834101620094056800b017a420c1298b9d162a15dc0294071816201c4aba8341016201c401283ad015a071c2be8577022e51b48a5809119f1045e0e381870246045c058802521060d040568577017a02c41d685d303a60f9c8b58ea310a6433ca5e8a6483a715dc2be8a6f2992203c10282e2838f045c14a41878246045c1a080b100e20eb401280ad0ba6153c05e81870afa420c0e3914b03e6024411a8cfe838f15dc2e982552992433c429916b0561061e08b8341016201c401280bd015a174c2a785fd116221748b5946d03e5048e08b80710682))))) (q (q (q (ReplayFast.packedGroup 6 0x8841f3823d138e344466483952bca21540fd89930dd108f62a781470bae0f9c115823d0b064d9c4ce8cc2847b072436a422b99fe039e9b3858301ce23fa110c025194a08ac012854f03921b542c18147193507ce2df8bb903e656043938fd5178907ce5dc8be50e6212dc1bd41a982f24eb490b8049018e37ac4ed88a281cf22243e2405d800e017411080e700ba00940d489591a1a329c3988fd5199506a60fd802503521f540f9820b98ea147466441f38f5a511c53e8cc883531f5465240e780b200940738be6831f240c448405d804a01740c781fb1a2a329c4e58ccb0a2e1ba20c7c05d00b2203401285bf07ce06a4afd818f1916263c37441a9999e058c655405d80b2009402e418f87ce061e8b591c901f6214a073cbb904aa2f9202ec3e717722f9c5f581f317890036206805d0d5e07ec1f3908f10a6195c1bd85d7219e089c073860312063a8c3388f4705121c4c00641298e625d72085c6d3054902162078bec806b0e5c1aa40118f5a3dfa003c011010a170401a8129000e03840088085006a01645e8810b0bae200486787e3044d042e2e0810b025304a4611410b82162002094d3c514d9042e867824d19d500d601281a90252001c0708011010a03fc08585d70b821eb49a58407044e203c4098803105608341058cb9184600d46314129800e004407f823d021700440c340c399e2443c64c408f8bae17040c785ff082e229c401817f2be23192042cb6b0023030c008808f0bae001c070840d044e433c429835b027a021401283a1145d030e04785d7000e03842068227219e042a047c0591736016400880850b820094061880310aa023a061d3c51445023e6bc8bb8810b004400380850bae0384206822707d21034aa74085810a01645cd408580b2004400380ff02fa07e45d5840b01862f12008c00701c2016459085d7081a089c8678853211e2cd2004d36716c5001e0038c2300b20024003801101b600945e885d714da03049ea8ecb1b3e5c9464a808f04b621ba02bc907101e229c02b85fc80232dac003c0590012009409485c1000e04f42cb9785100621540088b9306da2e52008c13d00b2165c06d8ee1004a1eb409e85c11272059c1d08bbe800f002451b800904a610342eb81290b82009452b80850bfe13e4003905702ca03c45404007804a295c543840d0bae0fa42e081f92392415c2198011000d094e02c8009144504a602c8253164204a459a85d707ce3a8ca678b468253002402c825316422cd45c185bf0251094e0048a108253175c1f3840d22de423c42990cf0c06240c33886630ab200c2042c8a5114e22c4867880310ba180c85d835b032a05441c981f080130024094808481bb0cb41e094bc810b03740428187047b33ac61181fb0a1a009464a8c630396339c2cc89931971072eafd8cb8830f01645e840a78afa029a06ec00901ba04a628680f18d9e494494a87ad09361a3c9f6870681bb021406e80910a1a009434a82372b42098c23e847f227239aa06ec085001204a433f81870b8203748e481c9004a08f40e58011185a15f461b879901e1072e0e58cce847b17044bf82c5181503760bf8bfd18f6037462c41878cfe0bfc5a34129810a01640128bab16422ee45cd81f90a3a2f12042c3210e6e0c8428688b50da609f4278801d09ae1a0c042400790a621540b08155219e200c30182272f0a12d400340098012339400480250252061c4058901020104a609485770b0600241d44129801204a42eb8257004a17f44538803047a002409485d704ae17f44538803004a061c5b5412980b20094094423d96da08f46124187847a097a07dd0cf1206015e489895e8013061c02b800901da03ec61a81c78b8205941d0886481f7443c62087ad2762474461e8a7d183503b60128c0a8013015c004910f199210340fd80c2802303741f485c1081a175c0fd916b1f66214c82b820d219e240c32b816102aa02ec30182270f3615640768011245d03760fd851707d20db406e885281870fa40e3400980ae009465281c9004a03ec2c185770542094c004897f018500262e085d70bfe05fc19084f907d2170408881c919360024048880110bd0a860128ca704574ec4655400987d2433c06e800881f710342eb82ba80af57f402b8b3701f6160c2bb8b33028e2ce207dc02501f62cb202bc05716f9058e1ca844e80af08ac02b8b6103f6147202bc22b00ae433c07840578456015c078c8531af1015e5a38603032a175c206822704560f9cafe811103920ac42fe89570b06015ca67816280af240c02b81fb0f3a1e6c33280f1108a0b441c1833123fd03c615082a301e1002620685d70c06002411342d183f60e0c422832f0355071e19681c68013015c27f887d0fc21fdc00442b1916221746bc425fabe2301a11ec43f19ca059464a422b804a2d5a0c3c05902fa061c0e9d10f17c9061e02c8b2082fb00945dc4129963a2ed48878bd281f710342eb818680b353d400ac0fb002a05f4094801501f6016401885eb036a0b5c8f7889b2122074c11584fb1b3e40140b38c2c845716fc3a28ddb0695074e02c801501f600c42f581b523de226c0058745025217546ed8a630f36243442e836d14d904a600a80fb025205f6a4d8030825330ec02c801501f600c42df82d705622e0c1718cea80a305e42e691d90a8e1cec907401580a2) (q (ReplayFast.packedGroup 6 0x2c848e484330afa160c4298b7f0f322df20c4c50d064a11ca0bec08b0f3d05ce2918866829f230c1c78302817b1d3c05e41438b8e0af202ac41300a904d63d6860e825b141c09a412388221342000c001058d03163dc80c4820b170c1dd410180b2163a076c5bf035903260bf8c50804f0adc013404f8682013a056c3410159029e0e4814281170324156405983920732029c3f10609011e1008dd8801b1c7c8704007801a014c01380591736175c003949d166a062451b8047075e1a544908d4b0e4e1d1487088f711fe433c481888902e652342ff8bfd187613e418f826a80a7009c02c8b9b0bae001c006949d166a06240238053185a17fc1d787b9114e555488e4053946e13ec61640478b822cd2013c047004e001c1d780530b82188c4908d4b0e4e1d14ab289c111ee433c481948d150e42142748a6280a7001c1d7800d008e009ca4e89211a961c9c3a2952b0b7e270447b890304a5011e0298027008e06242eb8007001a52741d7808b27b25594400872712061ee43bf8745291a54ac105408b831229dc029c0070312009c02385c1001a0ebc01287b9223a1c9c4e088ff11120aa401890850bae23dc19988bd0f32297449e8a68808f011c003800d004a1ee4a4e8b55117a5aaa023c5bf0312009c2eb8007001a52741d787b9223a1c9c4e088ff111217fc27d8a10804f001c006804700a6009445e83af0f721a546a5824b004e0a2c340808b22720c7c809405380b205f2023c0472a56001a023c0072646009400688bd000e527402c85bf0f720ebc0c48047063e014c58f8a2117c62ea4060824b262e0a7c107901a80a7001c0c485bf0f720ebc88e872700a623fc4e04053800e0034a4e80590b7e42f44448053024617fa023cb19177e2edc0238a1a80a716442ea814e808f13ec2ea93d4801b001c012800d008e30341d787b91f720e5c60d4047801a011c0c480ed000e04041fe85bd004a0ebc3dc8d0110625b3c0298fb91efe029c2bb84610061029e2eb85fd0c562294602893b17f5014e00383af145a28f45188053072e099c05380308203001c08281010b0615dc0189085025a443c11b8b32825b443c59e4101820204162eb85bd000e00945178b2d09de3e5c0bf841d10620c7c1e381051c1e17fc4ab82bd09f2303ca95859918750416452896507ae304a053d5cb2079011e0068059004a2e4c00383af0f72011c1fe803717222e54b678267072e40f4a6c82770d160a2a023c059004a2e4c8878b14801b077c0038025001a0ff468080a7020a1ee441896cf1efe08e42df812d008e13e427d824b193a578434a8212825b092c6584105800e00341fe83af03be01640128bbb0f725b3c49e8bc6814f077c003800d07fa0ebc0c4802514b21ee4b67893d14c900360ef8189000e016401280a7001a175c08293d509f65594393892119f104162df81052a562e22082c3f5128a1ee41d7804709f62ddc08295b0801b16fc5dd8b2327b2559440187272a56229c49087a90bfe13ec00640a78b7e0ebc51287b9014e4214140812d13821c9c88e827a825b175c47b88ff219e240c444824d12be52349ca85ff01c206543a2812c814f29641f685bf0062029ca958280814f175c1d780a714f209ec082cd4b0e4e1d1408241df83be001c01283af1a9624843dc86950c86195411e8d01006e0d5cae58026847b077c00389210f7200941d786950c8619543938d4b0e8a16f40c4805907ea1e3c47b88ff120642f411e8031210a093c9ec8b2104a752345c1424f8b7a0fd449087270f1e23fc85e88f712060ebc6a5874514ae288ca4695f1142908f62bb908921660a3480f4237a6ce118c47b41df8312001c01283af03be15dc11b83fd00621ee401b8fb92d9e119211bc05903be160c2bb8007075e062401287b9006242146518da9046e1b94867890312be52340ca87450efe1e0c34787430e3648f211bc0251935082e5bd89ad27a9077e1278006835341ec84385331e5506263118006821f06240fb410587b21e3a080c5d70fa500366ca8b1e800f00340038c2281cf5c1c50f40858d2a08da008c10519e9001e006805917a2001c0088cb8808f175c3ec896a8023175c53685bf1346009464a801100624ec4675858d18c625ac023802b09f2137447b810080230cb420981fb297a57ec4078ceb299e077a003c025001a325402c8bd1000e0214673825519ca05e490b8cb9239657ec125801119d5021665c81a9192a3394080873111fa20e401ac3ed049600d2006c085041600340128a37181625b44a88bfd299e1ba461d4085847a001c0068025181616fc042810f186a1cc47ea8c18810b00940068c0b0416175c0038085185a039c61a423d804a0fac10585d7001a302c61b8163183108869d88030821f05e49d6810f242e117c06389da841701640068b9a83e71ae448a410f82f2146c10c921703e207bc1e280c7010e043a042c1790a36014490b405d8baa0212006c00700ba0034ac08727004a01640f9840d06f50036105802500b2001c02e81f30bae153c1f381c904422a04751800d18ea4ebc6884221804a072402e8059000e07cc1058221004a0164003805d04a607ca110c5d70a9e0f9c52b8ea3001a05fc9d78caa8417017400381a9000e009402c805d03e607ec110823d04a64ebc1054253881a1cc41bd423d80ba009402c800703e6) (ReplayFast.packedGroup 6 0xa4a4e80f4809f09dcafd89f48053008402c8029009e1a1c07682771afe071c4f940298806105c2eb8245016a00a47cb80eb04f2204cafd882b19723a8c4438997076e0a1417940298b7e00a408b83eb030d045eafd8a5e8053100c12280cb0a9e004453a828b14ba42640398029022e3aba145c011048229a213cc01112a233aa0bfc0b70c7e1e32010c02104d600c413c828b18ea09540bf428b84d600c4afd85bf062618aa13cc5bf002209e40bf8255190109e600884fd0c55008613c827d000e4c94010427d84d600c402c804f13fa09544f9402184d600c4afd8a6504d600c4afd85770042297a13cc26b006216fc0088a8d149e15dc20b93cf034e29a213bc05904bf004458441cd8836175c0fd85bd0aee145492193fb161621fc3a580e3108d039e4b18030812b25e41e682768023073412f94cf01ce0fac2df8095004a54ac058801104f909de8e883ad28ae1d64a8e82ae81cf07340bf8095004a54ac0588011119e247413c88a5219e039c7cb8bd0812b073404a825fa8ee002a04ac1d3299e073412f81cd02fe0a3413b88cf051602544f9425f80b2097a146c277039a10ea13bc0070572001c0e6817f051a09da145c1cd05150a362df83eb04f90a2e4a88bb884ef001c0e6952b14a616fc5da89670fb1073602c94f50399077e20481de839b074c14583e5039a4ec401885bf04fa001c13b85d307ca058c54b813d13e90a2e0e993b100621eb49a5952b0d0e001c4918fe50a0a15f4a2541cd83a653d40e6428984d600c2140d131000d073614581cd04ef001c0c441cd8516001c140827707ca175c14493b1039a00c2145c5bf04ee0f9413ec8cf0ba61eb49a58923080e09f2144c3e50746360c3fd85e900610a06135827707ca1eb401885d32696101c14080070ba601642df836122dd0a063d6934b080e248c2df827d89f2459a13bc1d304ed09ee00e800684ef09ac018827704f654ac343427b8b9a001c0bc8403043a1eb4491934b23a2515c282944b0eb2159c2be82af0e123cb439d82d3216a0d4480f4277aa5609dc13cc26b0062255c6724277aa5627fa135c0030096001a130c00715764f5c54c425f804a001c56c4257919e001a04ac0951435094e6ad800684a30e8c42e883d26f2359a00ec25302d223ec128801d11a9094e4ca8437079a100c10a8985086909462f7817502d223ec1b38278849f5944403423985de08e2122c5cd2d7d03760fd80dc847b0fbc1a08249256226ac1134239865a104c1c8423787ca403a11ac39704a108c6194870e84570f34b254227ab0a02ba0f9c0e103e5084e196829f04960e5c417420f84ce3ffa105c59d0435014602893b281ff0c8428688b501fe1b4c278873711ad074e061952b03a5030e04780f50185074e047805915de023c2d0808f00b2030c05885d715b20f940e6c16315c5071e1f891c901f6214c0a740c3811e0624a3281c72252023c02c845300062c14b6d80c2838f023c0c4c0591559055e3d685e106c903de5668ac715a2081456240c3961202b6577820515c5023e3118010810b07c40fa8087061d00460038189011e004404881c7039a175c07b85c1000e0c94042870325ae11ec122820e811f082c00881cd000e022c04880850e06117c22e847d08fe0abc187802f0e6a0f6c3a293c708ed00460e380f7000e074c04780110a9e02b43f980c2802303dc0e681c703a6023c2e080070fe60042047c1d3038e03dc0e681570a9e02b404784f905be1662047c5e70836175c2e085ff011e231c45280e10d725264286929482af1e540e981c7039a175c07b82131206055a109c5c1114a083e29585fc83a7074c105c1c7000e1fcc67541d381ee07340e38eaf0bae170428681d30f32200440c88a511ee17fc2fe8cdd18c632e464a84af095a099c1cb90cb052d074e2eb85c103a6082c2fe41d38836229445390cf1206089c9ca80e10d72494494a8588838f074c0e6823109f2001c19282130d52083c00387f3064a10342eb80f7038e08ac11a8d111956140c2c18e0e846b10342eb82071946341405685770f0908ae1158d10838f083c11880f707d217048e481c7046a02b42bb857d19f108d665285831935071e07b85c107d2472427c8007064a084c0e38cf92efa128442a8307119a4b5c825420f846213e4003832504261aa400387f3064a03dc75782351956083c42a836d199d08d6003832501ee083c42a977c8463348c07b4213881a03dc1f485d70b820e4cb7893bf0461073600383250399074e0c48006839b001c0c480070de62f4410980f7000e1bcc3f981cd0ba617543d480ad221e2efa0e6c0070de61fcc37580f707d20734048808525ae2334a1141cd83a605fc5dc80ad039a15f42bb8bdc842703dc00386f30fe6022c1098091010a1a54381845d08be11f423f82af005e0cf4892823504c239ca11ac3ff2131084e37583e92846083e003880321a6233485d90e12286532a105ccdd0afa339a0efc3ef114e59a445841cd88161e1207bc007064a03dc0d7c3012dd5062e1338054829f0f949b640f7800e1fcc0a74055865a0e5c02a40f3864a0d9447691f701ee03cc35a81af09820c0c6e9414f8c46001c19286f30a1a06240e680910e6e230c0a78695099a11f4275870b05ba0b3c1af8429031507363118b6b000e0c943798189170608d42df83eb16ea))) (q (ReplayFast.packedGroup 6 0x51e457581df15ed008600183f100222dcc2df8020809f013c2e0800d28f2229c40180af21a60c1c86590e10e4e0d2411e8f74809f00342e9800b000e0aac00180c3009e107418b83fb0b7e17f4452890312ca4c1499e8b1a809f030c00685d3000600442df85fd114a22c4481885d009e01c2061c00d0ba6001c001800b00222d9c2df85fd114a22c4481885d06da254c038407380c201cc2a240618016018446740ad93ee0db44fa40738022174c8008a0327ae2b02030c31707f6256ca3c40218006002c894801123922ca2004c00304d657f4018806100120f9401040098016000cafe826b0062174c2fe88a700c202b400388a512064c14869807307f60c5c8868008815b09ac0188059023101ce135803104aa3392030c25504f1017600685a08007004405380030016004407a82d8809f103c11b4033a252002a001c003009e00cc02e800d004e0432019c05d001a002c0038033040a2f1202ec00b000e00cc4a98bd0809f000c00580070066071a025cbd928e22f32001c0030b7e07ec00685d30016009c175804b083657ec027806122ae26dcb7b85ff00ba19943a380e3114a433c4af81a30ab6213434e86c111a20cdc3ed83eb10890186027800d0096015c86995fb000e002c17584f9039a1b4c66495bb0b9a05e4a4982a521e10176006841b0ba6002c17581870bfd013e003800b001a012cafd89531971012e006804b009e52f4867885328e1013e0088cce8097001c005801592a60912001c1d3002a000c00a800b00960054027404ba25227ba010c3a100b900560058007001a0aac0198953002a01cc025840f015a286c2df8a1d0e9e0d2c18d802109f243d40308a24815b003414580738016001c4a98015001a00cc155801114ba28ac53a85bf081a29a4a5e81a7102a4f3c246831b121615dc27c90f5066a0186085947e802b00540058007006600340308205143a002c006806107ca005420785bf05d607ec02b84b50dd1018600a800b000e00cc006804b822e287a00ac00d0ba6002c0038033002228ac1f88255151a527453a816314d1000e0018a82801b001c04788ce80170044053804b001a0044005806128ca233c13580151599002e025800b01861532005c073009600340058c63040a3162039c04b01d90186030804b001a00440398111119e00540568ad080e7074c03940618022029c006827b03a617bc025800b00220184565862504d603da030c00d03a6002c080806101c904062de804b001a09ec0088ad1001604a456340ad8022005455b8a9502ce2b1a039c04b04ae27c2025c011014e040408a811100e602b4025826b0062053c3dc811102fe047c55e417f8f720c8c571874f03c9053e08080ad15390456039800d28ca27ec080c07301874c94003407380961064061814f022a02b408085a100e62a720a7caef022b030c08880ad009610642ea800d0016009c00388cf0b7e04540a7975d1c5e2bc4429872b0e5e1d2c481817f0f3a1aec90488c5127e1f5a08ac0c3009600340058111000e233c0088881197224243a788410469030e08a8011018627ea08ac08f000e233c025800d00160c4408a418f90ba053a08ac08f14d902b608a8111001a02b4030803107fa107c005827b0c7a046612a8b02815b003413d81150096002c088826b015a00c208ac115001a074c1fe841f04f618f413e4115801a074c13d89f70512003413d81d30096002c10289f480c3526c33a404b8022029c006800b07e216fc0c78011018609ac12f8031004e174c129824508160a0469a804b10a6215442e8e2f06f645bc5c188030e561cbc4eb81f920ae51640b08155069202dc08c8115108a0a9c35888c50f7e1f5c419827308e2166c2a98060850300440618a8684a700343dc825284f300446884245802233aa0c7c18f0502097a0c7c00d00160044061826b00620954688404b8816351a006c1d3001a2eac006804b031101ce85f817e809709140068279050a063c00388cf0096009c008828d06460ebc3dc807316422f145dc9305120e0c1c82d428d964205fc5e84285801a288a0c7c007031e233a0bfc1f90832174c8b58af10576043442a87470e96154488593e10d7605fa0c7c285031e2292142c95717c90916006818904f210642ea800d000e100c14285cd02f20914146916b06f61d9c429872709f2240c2a495930f3a169c176428da93a2f42142c007119e001c5f28957116221748b5932512ae22944818011149509e600681c780222faa010c007119e004451585bf0aee490c3a78a1c801b00342a6800d0b42008400681c704ee3e5c40a890b0bae105c3ce86bb01d64c54332880f03f61d1c2df862b04121544424817f1539071e0068277051216fc10489fa801b001c46781c7050a001c4678021001a07ec20b8f97101e001c46780eb262a1d2c3a388151216175c3ce86bb0b7e18ac2a8884902fe25443a290cf114a3a7c13c417fa1a6200c1fb945921c2506425a817e84f32dd46c88b6a801b3e5c86788a51d3e3e5c40790d300222e0c13c800d19fd015e2eb8056850b0a1400388cf051757ec531428580222a1a010c0210a9a001c46781c781da57ec62c418787e2175c0fd88a5114e240c07d865721a61e743cd89690f1e1d2c3a386970e5e234a076c01118f500861448021000e004407a402980b227ea010c0210022) (q (ReplayFast.packedGroup 6 0xcb6e85e7009e025c04a808f10a6215427c8505219e434c1a6807700320934a4c84d90ac201742cf8cad0aea1c147f6877b2a361c9c29b800b094e3f12039c00300e5028e45f85fa812f000c4ea8c1106da307204ac5e710a62154867890321a601dc00c948d272a0934a4c856303e5023e9d885e707d61a2c347843310a62154867890321a601dc00c948d272a0934a4c85630e8a1ae4070805d0a4218546ee82fb0dea548a03bc003196e4d9c68e407398224d9c61f400b800630c4650800b198d01c609380d700e20c34252909a80e312c4293406f800630a41258c9680c3000c0eb4059800619b200ed3250003000401a8031003a0c6c25d89951c5201643b787712cf1016601a803113b627640fa83d1005e01a43698d8c803b00d40188001132a38a49da89db13ba00ba000c01d006a00c400080578bbe181a02ac00314b629345398a672d6e2a2a000c035006201543af842909761d6c3b08995080608640ff82af00ae5b043908059036e0d14038846700010166b60917500e5015e01a803100aa2654201834713b6016491d8057086a07bc2cf859510ce025a02bc05703d601da02cc003132a00d4018834713b601540f881f500ae01a42ca951b2b6e1f1c02c86ed20b501564ca80350062100c0ff80a900aa5b0424f80610cd608548ba85a31bda079c9d8842900dd015601a8031132a100c1a389db0ae24f4c6f68435090a0152039d1b71b6625ba000c68f0ede1dacb3780010cb101c6715847b1dd6462c224406f87c21c743bf87812ca6557a030c1b700de15c202ec00301d631e202ccd8d0de256da02bc40303fe05d40b480550b6a25ba02ac17502d202ca01ac003006a4e9c0518003006a4e9c5424035a68e000c01a800922522ef464795fb299e32da01ac009006a107442840358096002401a9129009f000c5f4403580060fc42ed81631999002e1f8842f11b6164c0924009a68e000c004800b01922934019c0030145002e004800b10ee000c68080330146000c5148a672bf62a42019c00314b6323c5de80eb0f9e204c415932502463042005c00b00660eb487485bb006a012c29783eb00520084b0d878e8097000c6744035875a24c49c7817711da47940fb403380060024654400b8006002400580330146000c5398a6703c22a42019c00900160eb40bb854f006606cc0f840338f5a0252005c00314b62ef464b83eb2a360052004c0090996002a012c3c329f1002e012800b0052081401040298006345a012d4f5001100860018ccc8017000c004887719d100269a3800317d2002c01280210012009e001824118bd00860058009004200963db91c30c12169c02840218bb60fc4751801180062a12005c3f10012002c008840d08662154869936718e9002e9a3800300122a2c5269367031e2402004d34700060fc41a0802107fa527499288511a020ebc20396cf0012002c5d88bef17422f2c0ec8731072e3714109400b83f6002c00180270e6231fc66980eb0049009e013800318be300c0d3832d0e9e0e5c01a88350715009e00180eb004a3332005c003149a2a2c398800a801b000c006402180062f5c0108a72804b105c0fd83f1034e0cb43a787cf0452203c4098811103e20ac42082ef21b500860018c6901d6062c65f40158816505ca6440118bb63a8a006c24b1839002e0018a3b14ce0fb4109400980062a445fb8c8710e6336c0758054800f0f0c8b04003801644a400380b1001a0094005864107fe0044004831b002a000c886890710aa5df45254003802a000c5904015800e0094058800b0c82000c18d85bf0012003415b83ff068257ec02b910d021a2d7a004c0070162002c012864107fe0044019831b221a203c42a804b000e02c4006808f004a002c3208011297a29a409e8cc0800f074c00880a7000e002456c40078016001c4a98015000e0084004800b192a04f49868bb88043002452b40158016001c4a98009000600445ae800d004e04345a9400983a6008400a80090016016413580310afa013c0148af90d2a017455e816728aa2bbc35586d30f72064a02ec05900160c6c02e8aef07f644342d8405d801604f4986818880530054014404f80b2000c54e402184ee0056003800b12a6013c00a805d001a002c0038021040a04f49868bc48043001c0058015261a0084006405d800e002c4a98009001a15f453b800700160c6c004804f002a17040fc800d0ba60bac34a8a6d081e442c442966b0f361ae427c86650aa21c2c355941903da23dc42680a5108d005602780070016017400a80070016004409e930d17d50176006804f000e002c4a98245001600449868a2b0a1629a2027c009000e002c4a9800d0afa00cc02783f1000616fc02e8b69200a0a5202ec695000e002c18d800d00064c34282924f0d561e4447b80fb1641013e00380030016283c02789531419013e34a800700160c6c207888509f2493c1d08fa28067000c0088b828043072c5e8400983a6002402780210baa00cc2e085fd114a229c48188030a4a01c4030805d00224c1428c93d913e901c62ea85c10bfa229c40185251162217445289030006004405683071ada098422688ce8067017400480210b7e17542fe88a51206013c0019305152e08240198b1a80430024027802100e6013c001801100b22a8a010c009009e00842a280112002) (ReplayFast.packedGroup 6 0x519406f40e5966a06240d780e50296065a0d7cb350272056c2c0807f046a17ac0c380df07324bf420f8d06829753d407b8187100220fc0e487ab01d208d20a4d3570bca25cc0d78145029600c43d791c3166a30b42c38149184906be2f28145166a056c1a081c9137a1eec0ca818d2386026c0e28393185a161c0bdca3900fe4bf20b6c731065a0e6488b414b8af616048e18c2e8293387c62040df82ee0d0459a84051c3e037c07b4145966a056c1a081c91e3a06340a285e512e5051659a8fe502731eb43dc80f71c3e05da087c5dd083658ac11240ffa9a2576a002c61f000a076c00840d387320cb43989112800b001430f80970c95033e14289bb0191025e18f811e80a700fc01e8e86800b1ee41fe800502220baca4d81ad0bd6189420f96230c3e572cb0f80e900fa3b1402282671cb5011613d858704a90016a328031006a5ac4a6f804502720ff42f78ee5000a0852022d465006200d420f83fd008a4464069820b22c10116a328031006a06b4894861f008a2504b5894df00a60aa4ab582a680a70ff40298145000a025c105405381fe3a1a022c41f25320ff420f810f019651940188035035a44a430f928d008a01ac93b80ff11aa1b642dd82a9054e033c1358411053a15ec02983ab03a504e6a328031006a107c1fe911924ea11048b0410f8436043c2ce9622821f085410d87570565001620f95cd000a458207fc1110196107c06982bf006200d493b89b30b3a588c0e180cf05924a3c17b8111006200d43bc827529a2439a067c41f07fa07fc06795cd22c2052c00283e10b4649da067c41f07fa16742d582fd24ed025e20f962511a902362fb975c80af008485c804a80a31434192805700a204e4087813a80af022c1b48203011a1c8c18080870122015c3118051064a143407f80a907fe14e4703836b2b5e0dbc3f9830d0a3e0abc345870b08520b3202bc0510116179c04b8809019e0da4479801300ad033e02881f5012f014404589db011a025c009817b03ed025e04589db011a033c9974085822a099c13c405180a20e4c04286f3075a0ebc0d780a9012e0c640f28279042606cc831810c81f312ec6e4835e814b0294076405180a206dc0f481b106060214997405180a202161d6801280a30214286813901f20144291863b027603440f783150292120c44f41498a4605b42e78dd6810b179c0458091010e0da490c88f30a464e7c18a856f00260cf424182e506be150a02bc08b011a276c0f8808b06d202344ed8301010a173c02b8523010e18ec0a48315097634bc2dc84e50e1a1db4385405781160da4291808d13b60c5426c8d7307960f7402b8d2e85cb04ac291808d010e4e7c3a083c500ae0b92001c00307d64d72186c33b075a4ffa183c39b00410c1628693648227097c08981e68087130c021846a85ff1a5c28740b1879e595c058400380065522179c003170d0bbe00188728027000c00941ad800606b2176c0030ae50ba60018d3285c7000ca9c42df800654c216ec0032a350b6600196dc85af000cb5e42d180065a52167c0032cc50b1e00195c0858b000c4cd42bd8006542215dc00329e50ae600189e4856f000c66b42b180062662156c00315650aae0018abe8553000c53342a780062932152c00318050a8e0018bb08543000c5674297800629ca14ac003139d0a36001858a8517000c280428980063462142c00318bd0a060018b6484fb000c647427b8006331a13cc003197d09de0018cda84e7000c681426b80062a2a130c0031a1d097e0018bee84af000c58642558006334a129c00319dd09160018c7e8473000c68e42358006310a114c003171508660018d128427000c67942098006347a0f9c003164d07b60018bca83cf000c5de41e580062f5a0f0c0031451077e0018af483b3000c67041d7800630420e9c00314b507360018ada8397000c65741c7800632ca0d9c003192d068e0018cb6833b000c588419380062ba20c7c0031625062e0018aa08313000c51d4187800630720bfc003174105e60018c3882ef000c6144167800630fa0b1c00316e1053e0018b8e827b000c5bc412780062e02092c00316b5048e0018a00823f000c63c411980062d3208bc003190504560018c68821b000c67b410b80062fda080c003152103ee0018c8681ef000c62340f58006342a079c00319f903b60018ca081cb000c61840dd87e63e82051c0a321a9035e2ee840d073a06646b2916d076a4eea061c40f1b6902ce3c4878b05f502c61e192ae815f000c5c78cdb196e044c68e40ad897a3eaa054c003012e029c5eb8c9716e20fbc6798c69082e02a43f98c29053e037465f40a98006025c5b88c9719e6029c5eb8c6919ee0fbc65f874f082e037411c85e2814f000c04b8cf32252000c0098c690de6000c65f8c9716e207e4614819d014e33da04bc00326ae02a404b87ad015a32cc5de87f3224e30446478343019102b604b80a900061eb49ab96bd0fe6449c61c8ccd0a3a31e2054d6db012d029e3d680f30a7902960018b79221e340a04bd35700060fac6668d130a76345a04ac0031951023e811911f2099015e095965680a30c94181813a804b000c00c8a84803b00d401893dd004a4f6a00cc00b006a00c402b804a8017002c01a80570061002e01a803104ca4ec401a80310016146c22380508017007401a803103fe)))) (q (q (ReplayFast.packedGroup 6 0x6cc0b196e104a503d600d803081db036c76a8049809205e2074c2eb04ea54ea06fc17f000a2cd206cc01b038d033e06f81d68197397407f8f16818322dc13c40bb8036084a051c32d05ba4dea04fd4f5021901de13c93050219019e0b6817502de05ec75b405784b6472c020813a80ab057c2bd81e2809300440608126803744a400d402f8366094c4dd8278803753d401f80e900ae001400d80550bd606b4024802f0b9a027c05d807709d608bc01f80e9005e015400d8057000a06b4a7a85cd013e02ec2018067130101de02b84030b3e019c4c08314805f012401f81ad29ea03a40338057000a006c08880550bd60804051809f0176100c07a821d08ce324406580cf01b235cc2dc802f0a421214228868f00ed03662d784e50629033e02b8067080608741e985b501b1012601f80e9019e0d3402440d980ce015c2f580f51922263422140cf80aa025402b85cd29ea033c2dd8261025200a2067c057000a012a02cc059022a106408640bb8096033c02cc40f081603ea024c06700ae016405d8049042d033e04a804b0746033c0af8260809308042f585b909ae0364024803f01d2006c088969b00ae019c6ce81ad29ea001402a90d7245a151c2b581c5013e1dc424840d980ce015c00d811101b20d6410e83c507864e7c22140bb80ce169402b4077813602ea02cc06700ae16bc29180ed00b2100c07a821d06ce4edc46a405989f2006c01f81ad00aa015c00294f501d2146c04f807f0096016408e80e10f8e158c07c405980b21fb442c87eb21a610cc207807681f300fc0d6801b00ae0014074811100ce1214270822d078608746d0832903a103b600d8057000a00fc07485230b5e019c94a960d06ce158c07680f588065a32076c1ad02220ca404d81d0819f012c02c842d10ae1ffc77c826080cf00fca7a806700ae001402a804b012a09840148f05035902ee1d882c70309027e07681d904e63c1407a406780ae17ac0c1817106ce17341088e1480af049c03383f103f20084196803f035a006c0cb880100ae42140148415108a0a7405d8261013e0e642fb815b044e09242f580cf005603cc08f807f053e581c0bc819507f60c8c07c82e0819f00fc07440bb807e019c887818b13760a02052c2a1019e0912033c0550129015e02a8095007e06b403381971006215402b4067807e44a402a8066811705740e5406782320a041d895cb2acd006e02a80110026019c286801a80cf019c00894650096015401f8095035a38740934067802251940258181059d006e07e8e99003604da02ad4f5009a022c02a804d0a52047a02ac04d05b6519402582cf068200fc052802900aa019c0d683eb22d6214c42a8903108a200c8698669024e08ecb1b9459283243840a081590c7e1c5405d8187103a1ab430d40bb8476121c35d87d704de231405d920880ab0a7c02a818680cf00fc0d6804d28ca012c16d80a500ce0fac8b5885521a617dcadd87910c7e049c38a916b10aa200c4298829047e0b3c1a0948b05ea1af435d8732814b07e4093406787d60b3c422885322d50156026946500960fac07e82cf0b66214c41f882905d6572c133839b0bd6519c74c83cd07860654b19850d070e0ef417a86b909e609c426b868f0e7a0d6429882591cd501360198010808f012c08f953b004100fe9ee8047036a07d40f8803f0206139c0b9856902120c3c13296df0321011e0da96df1136526c2f583ad008e47bc6f68f8f00aa526c44d96df07260eb40da85eb008e47bc6f68f8f04ca4ed4247804d27b6101c366857127ba1384ae5813d009606bc03380a5036206de13380c8827b0464140813d04ce06c67c48f8709423e120d7c53f00ce029411b824501022164133881b1f123e1c2568298814b0bb409e853f04e5019e140827d0a7e0952023c76f036a4f7402393010c1a167c2708314808f4f743b7806709c213ac13287710ede0eb4b6f889b2936011c118406791365b7ca4d81b1135d011e2f581b51b9603e402893dd27b6040c1e683c3079e06bc9ee810902060144187806703224f749ed83cd0bd606d46e580f90c3206c427084eb008e1a3c3b887770e4a0aba023c61927ba040c084830f00ce4f6c1e981b50bd61c1c33980a50b3e01c4026804683634f6c1e993dd0bd606d46e580f90ae20c54b5287710ed6167c1578047009a29ea033c69508f60dcc282806703d63baa0d7c1ef273e18c4b8d837f05cd04c62f0857e8117022c07e832528ce3a641e781b903760d64ae9813083130e840e6417b82ea125c761417582da05bc25684951d7105be25884af093105b614190a10966127485141338be2471c56a4069ac420ffc068821502de05f409983ff01164be410a852d00d249220a5c40d1785052615e8115082e07920a2c40f0a2504e631985e50b961f740ba8d8b1c2903962ed94c91372203c03c880308ea07da06fc0df01ca470c09c8b990f6e2cd40ad834103924d5c50b80db0b2e3b3c76c818d0b024e0c5cf4139a3861edc1a081c90272172497f938326ae169c018819b028a06fc71191c50c2d051679a8581185904e68e18b3502b60d040e4818d027230bc60d819907324d5c0bd413982b6470c0b68c170b0e3c72072c0df166a05fc0ad96371002433c07280f7276208d4a5e818681cb056cb1b8801219e577c0c340df966a05140a4813901ca) (q (ReplayFast.packedGroup 6 0x28672683fb079e1a4204fc0f904f1025e086874f04f1020604f809709c2137c05087790a1a18140408010817302e40c2816f1d1902e674880f320b9025e3bc8096813f027c0bd80a18ef23a7204fc77920cd025e74e818520d901d613380831ca901ce7a48f5b05e23bb2016c32700124da40084009a6d200240d6807306460c9c0bc8295053e01f4a958029083201d4002804f03f603aca75804d101e204c04a88252d261fb440d882b074a092c1f682c3065e0cc408d802d05360a4c8df8637017e02e413480d880eb05e4024812707e605940ad824b049e0372004c07306464da40198179012a0a7c12583ed00120124093952703f2208c9818020801302541918179063e0c9c1fe80092d9e00c401095cb10f101ce9b480968027059c0418cc480070c9c02583250006013c1938119004253d4014853b0179000e03980a1064e027c009804b060e0fd42e1829f082e0bac0fd821f11f2000c46d82950042214c35786ad0e4e1ca413390cf105220fc42296d706561434af080ef035a066406b838100ea19943b940ef875a4cd481e81270f5a03bc01440a18642047a039c32500e60c841524073864a0c9c0bb8187043e004c17582670736040c9d880f701420aacae583bf00e60eb481e410382ee0fac10f8124817b006c10c409f864e027c130801b276200a4027841b0f32214c44c804a813f004c04f930b04c1027e192832702320c84009813f013e02f484196db04aa0a2429d8238817b0c841928013064e04fc04f8325064e046416380bd0f5a040c01040bd864e0b1c1928119004202f40ca91f70207040c10c40bd864a0c9c08c832105760b1c2178853107e20a4a2e8103046a0ae408b8209033a08a41c681fd0f2e042204fc321064e004c192827904a6084c0429083058e077c0cf80bd013d04fe09f827904a6084c0f280852106069c16381c11e8202f43d6810c827f0b5c0a48119027e1cfc84182c705be07042168f3d1e823cc442986ef0df61c043b787050cae3cec79c8f371e6a008c799863f0d2e19740b98713100a23040c8413f84be09542af8288824b05240bb8187046a157c0bf40e3834e56242d940d98d761d4a02dc6df0cee473201dd36b004b0ebc01240398cf6205c0b9816f20c10096012801100a200940088529004a004404881e903d607241d694d9072601e49508013007200ec02d800d050a09f48068f231e863ffc09f826901b2153c0d587f711261fbc14640d9a01a0adc2ab927d23ce402a02dc3eb00b6075c15282671e4a3ffc1a8902d0eea40c202dc03b0726016c12580c904ce0a7c7a48dcd085e542c429876f2359016e7a18fff070a404201cc279022a01bc1074025875e044402580250072008201dc2bd23ee0b3a012c0110066009201cc42b00220e4c02d82d7007600cc1d980ff10a64ec48678031297a07cc01c81e680b707a48fb801108560e4c01980ff00b607e401c81a30df2036202dc011006604940a7820501e900ee008842b03d20e4c03c82d700660ecc07f885310b2433c481881b035204940a781f3040a0e0c4af85dd291a3b049ca8031070a06840d287450e921d3407080e30d721a7c9e9829300764edca53805b255a3e120d4c0110066025401cc393002201e419683b310b2206c42a90d31006214c20480390f6658dca2c90cb108a1a6c0b08155016e09b4149419189161a220c7c48b051503ce25480f28317129c0794081810203ca0c4c4a501e5061625780f28307160407941818af203ca0bdc49d01e505d624a80f282e712b4079417187ca09420b4c3a7136104e60b4813880170444005402588560092004c2eb0011006608880188087192402140ef8b8e073a00fc01f01dd05be25080f2805f00bc0ef41678b0e03ca0acc75b1b9101fe03f80f282870564275870e802f005c00f809880e301c426780f2810f021c435407387d62cd40bf8187081a171c1cd88e11dba10c411a872710a62154869814300e6228428d859d0f5a526407b4143900658dc0a883ad21060dc40b392ab028606a20b6c1c105be3d620b2c0330129020e04180f282c7077c0c780c303150576094818903bd041e1ab810680cf133403380f2818306cc10980c10219056626484bf01e505160c68f2082830ec472f41018202214a079d36b01e504261ce840f07d6042209ec39f191104a61d383a50365048e045818b039a059412b408b85e6022c092405d80ba533c0198123034600cc1f58d6504f9048e02e811107460f94693803100560ee4130405d82460e8c1f28111081a359c69388530062433c9d8812901f601741264129881a359c42990cf104253ac13b41238066032409183eb01d600cc2068111002a10b401888532762433c12681a2824700cc1ce827c80034cfc9d380008203240c08041099c3e21a47d2953f028a00e438986970e9a2392080d305007d02862ee824280d7100408080a105b60804084878723ee23b4213806b28ea4464a6f82b48213008408080a102320b1c084411987d60fd40bb410982020b6c10c804b02071be4014410180660a5c1548123073a0fac08181e11a4e4fdc0188853219e577c9d88100820700cc154810329ea0402081c29702460e741f586f901e901ae8fb806b11d903fe07f81b307d2049207fc3e507de058a01fc03f00610036006827c8093044402440f983ca) (ReplayFast.packedGroup 6 0x2c00081270a1a44a400181ad088a0b741d8815700b202540ad8e1d1e4e021400f9648801b4c94b6f80a88017000400280110016003400d80a6801b0014008912900160b7428680030762413c02f800f001a023cabf82e92ad900368948001024e171c037800d05763b5c0db400b800a03ba004d125015613c2002c00b00124c8c00281ad01f200cc0058009022201f4065400580160024991800b02220064002801d00a6005200ec00b001200d472e40158136024c03180652b7d001600587b9006e044400480050032572c0198505002a009c4c140198016002400282df03823cba005c04b02220074019804905ba0fac216885310aa200c8698165001607ec02e8657035a006409385c72c6e5164a5b816102aa02dca0c90e1219618fc3938349103e08f434d86530d6200ec4628e5900f61efa005c00b005205941f5804900660b74216885521a6200c088804d0062081457883630e961d1c15881ed0002049ca5b941905fe4382026c01b009d002ea7a8111276200c41f5804900660b742168853219e007400594bd009d002e08893b1006207b400585db298e03840784049859e10342058409050a51dc0f640358222012401a807d0359012603c80db035a365c03f4015802a1414156806100fe252a016c64f131500ae28d835f27da5cf405986a3240d009e37a80a0802b009c0158015264500ae28680150a120044013804d003203b4093801d00160064014804b011a5df43938855119a1ef40a54015802a0c6c2868509002200240058029023e35fc02540158a1a14240088009002a009e28685090022009c015802d00120ca2016c50d0a120044282809b005900ae282850d0136009c2848011035a013403f800b005603ec05780c90bba00241fd83a5050a0c7483181dd024e00c40a8815f2b9609143f38da301cd00ae2868509002203ac10f800b058a141404d81ad009a01fc27c802b03460e9408e87ed10b20124b7e832302190126008802d823606b2015c5090a1a00440d684f90bba2532013c50d0a1200440d6802702ca049c005802906a60082013cd3f0a1a142400881ad009a002c00e815d00560174018810d04f2418c0d9400ba99e002a00ac50d00220374024400b8a121434008803309f202fc215840d0016049c07f802d035a00449d88031004e03941c98014804f009c064400b817e10ac28680110066002c05180eb015d028e28680bf08560044019800b0a0a143400884f9035a01fc08e87e9219e028a05fd52b009502be150805d0229028e1118220813f037c0bf820713a2033a045c285019203ec22283530545021e0f694dd0545020616882d903c9016e16f84d2807f00fc0b7818b20d500fe82e817320c100b60938e1d02c900760088165003a00b4026803f00b644a4040827704aa3c140c9408186da029442996b7120608e498280f480b700fc016801d04a6043413c81df02a603d201fc04d005a007401f81a3036609f4080977c807f01340088019024e00fc12980a304f100fe02680110032049c016801d015e443c12a8205007d00b60268011005a09840b2910f024d00b601681b304a61cc41f8801d002200640ef815f021a07940ae82792bbe0cb4b47402d8022006401681e700ba0732016c01d005a2f941568f05021500b6008805d03590076a7a803d276200c4016801d006a004402d804d024e533c0a4808102260fdc2ed824101c60322040c27d04aa07b414296852be1016e026809e803b00b49d8803d00620044026805b003900b6210802d0f6a116491083fd1266048c0a2406b85be218a02dd4f5007a01349d88031002206b402e8be503ce170c398853502be05c4445405582ce060c144403d807a1fcc00187ad23a24d2c02a8305079a0f0c3b8876922e500f601e805b2762000c3d680f30a1a04d404394570911016e01e8d5102ba53d49d881c105be0ec4798403da76253d402d81ad05be070401e405ba7621eb4311912701510156001850d048d00f60c6808b1e21004e0098254803b06cc02a81de801f073412582aa800f39f47b78e7304fe3a2c0408e928003001401e800f000217942e5801d0272439421a80cd018e1304003400f807a001406e800f002100f601e84cb00d5015602a8252807b06b402d803d026604440928005017d00f6002805b022203640d6812907623e5403e8e5f0136075401e929f05a61a54148405b81b206b400281090006016c0954109a68e004202dc0d1239644a400285cb02420ec402d40bf82820e9c05f40d981b2042409e84f9234d04f609e85091f3504f6861800528c504ce8e1807e81b300140848011035a04a409984030cd6085402585cd02a244a400d803129ea0164b7e88570ffe05a40cf80d911be0952099c0050212518c002812b035904260d6800500060424095c1292d990486090812b0466499c3f88434824b0494032868d1e0e4392092c5e524ce458403183c32c3d01ae002806a81f303e4093411b80fe3972084c0030955041e95092e9020e4b9a001c1090f6e000a084d31f0005041603892fb0071040e7ac8f5502e63d5a05cc0b920be41a40c48e9281f3056c0b240f39aae1cdc27582f881df519400840db805a4c8a024c0110092036c07687051dc10376019801881b3013413e40d7829a50b202ac0550ffa041205fc133238e04f201ac0350061))) (q (ReplayFast.packedGroup 6 0x5c195964a800f0014008850d0f72000c006870f0d1e0974311801d035a355c04180130032000400493c1000e02648f18f2e802700140088623035a0014008850d0f72000c006870f003200740ca86770e1a1aac6ab8001002607b4151839f04ce007c0f383f1004203142db84bb0bee049c290815b01a6005c39a8ded25e9008600081e7000a004428687b900060034387868f04ba5aa404f401f800a004400183ab2045004e0028011000606540cc931b000a0044001801d04ee14343dc800d0e1e1a2c6ab870d04fa004c09380c5025e5aa40c3401387e20e9400280110d5636c428681970026200428d90cf049a179c18a80e102b247bc928802a803b007c006801d000a004431181ad004a066c00f8025004209da012c00103d900863dc80050022000c0068d570c4606b4041801d0306043c3dc80050022000cb3e401f8f7200140088003001a355c31181ad003a060c286870f0032000417181c1003e03ec3a7809d0ee23da200fc005002214343dc8003001a1c3c00c86770002188c0e082e31aae06b400e818304ce3d4200ec0050022188c0d6850d0f72000c3878d570032000408b82df038219dc15b807500e6099c1cf926300c63d3c7a58f4d24324bec98d877702ea3c540e3401b846a5aa40e3400d800200140088623001a070416f87b900063d82006c00d0d421ee400280110006006c47883ab08b21adc3138651051d006e0028011001a1b8c3508019269a1434001801b270e1adc32794a90071006e00684bb0dc61ee43bd80050022031409383f70bee003425d83fb0d6a000c3558db10dc61ee428687270f2623fc85e820d016a006c31780670162393200dc73520aa179c2e7968a801b1ae43dc80050022188c28680030e221a3c34581ad0036007400683fb0d220f541e786a706ba10f448d93fd05f50036978800c803b1ee400280110a1a000c388868f13220f3404e85430eee1c940de401b800a253c008400d824e0064006809f01ee061c1a981d6801b006c064827d098e003200dc0050022000cb544019800a14a40084017800a00440058623000209545f2825704720d4c0e5400d8002068c13e95df03cd002e0058001000a0044001800d058e005c08c850d0a52578400c81271f2a3e041778085018610bc05a82d510a604dc03c90cf01c209340434019800a0044294850d2bc2005c00682c70006006400e801f00361a5423d8613098a4aac6a0401b801a0b1c00280110a1a005c00c801d003e34a429495e10006006c3bc8613090a003c22d8104803700140088003003641446d68379008a064a00fc2c7000a0044286801d0a525784000800323c6007c8f4800e803f001400885290a1a578400080030d2a11ec2239671098a035c955802d20f9007600080050022000c16f81c11ea63d543bc87750ede05b40818f5d1ebe18e432f818f1106064200cc005002214a428695e1002e00340008003206202140d6801f009d005e006800500220b1c0018f950002003400b80050022143429495e108520b1c00183b1003a02d40b180210d2a1dc43bc80192c661a1402a806a804346046c982ca803b0ec400280110a1a14a4af08003079204dc09d80d5003a1de43ba876f23020104854817d0e160f6c228401d800a004400083b1003258cc02d4017801a06b4002801101a214342948003002e04b40448025003a0ec405280e90041009600280690021005e002801101a21434001813b0806001400880d1001a005c012961d02f9009600284f70021007e00f802080470b7c160401f82323594014401d8002079408685dd04f20664006800b036600bc06088b309da1d143f281268033000c2868130801b006400280110a1a000c29495e1003a22e47398695001a001a00ec005002214a428695e100a2007400280110006011a00ec003075a015a00ac00500220244012850d0006005200cc0050022014400c85290a1a578404880250006005401281068037413c828817320a500660028011028e143437f85e700a214a400c806d224a0c248f588ee80330014008850d0006003c012801525d24aac01f8286802b3dbc6a0927b002a00640b7905104fe40a200cc7cb209d0056825827f2049003e05c9143000e22e4006c18511cd002e0408001800a004400594650001002e00683ad00150006a7a8029000a00440068001024e53d4894805907260fdc007801508622154401963702a221a4393850d0032064c7d280fd0bde006c12a82b72b261f241b14019a60a02f200ac279021a4c1405d400f801a000409383f729ea44a402c8393121a2174218804a801b0054a7a8005002244a4005800f00b214340018001024e0fdc00c801d1a8240ac00d800d020e13544838855086201da00cc015000a004428691290032007689294d900cd006600280110016003c00a800329ea0b1c0b595f51a8201440834015800a0044894800b001e000c33b8695002a0b1c0b5800d003206047ce4019800a0044005800f225219dc00682c729ea000c00c876d0046025c36582452a76095200cc0050022000c7d44015803200547d74019800a00442868fac802b1a540ba818502de397c0058695002a02b423c92b724f241e200ac0050022000c021904a801f000c59d400d800a0044894800304260adca9d81168017002c0008005002244a400680050022) (q (ReplayFast.packedGroup 3 0xe28480018002001c00280110fe6002a000c0070016002400280110002000c01e87ad276224740114009800e0014008850d000600343d693b1001e05740d680090026098c12d92a106164bc40a14013800a0fac000801100063dbc0308d270035003e00687ad000a004428680190006015c07995e1002a003a006c00700150026003800500221434001817703665aa413192a125e201c2003d52b000a0044001931b0f7200140088003001a355c311850d0e1a00740d6808300261aac00c8001000e03142db84bb024e17dc1fb808b001207b40f3815b01a6005c1158e4c801340dc0d1827d0bba0e7c13383892daa) (ReplayFast.packedGroup 0 0x180050f6e0002002c60d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38900 : (runProg 6 (evenMask 217) (s38900,get4 s38900 0) p38900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h38 h56 h62 h64 h80 h84 h91 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7490,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4746,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5425,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6516,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u20 Z160 20),Z3691,(R Z7705 u108 108),(R u20 Z160 20)⟩,⟨(R u20 Z992 20),(R (R Z4869 u38 38) u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1800,Z5571,Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6808,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z3879,Z340,Z340⟩,⟨Z1181,Z5020,Z1181,Z1181⟩,⟨(R (R Z2055 u39 39) u56 56),Z5768,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2884 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z502,(R (R Z4435 u38 38) u102 102),Z502,Z502⟩,⟨Z1375,(R (R Z5160 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2251,Z6256,Z2251,Z2251⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3525,(R Z7556 u64 64),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z4774,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1583 93),Z5454,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6580,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R Z7769 u108 108),(R u1 Z195 1)⟩,⟨(R u29 Z1050 29),Z4916,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1829,Z5612,Z1829,Z1829⟩,⟨(R u113 Z2708 113),Z6830,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4054,Z380,Z380⟩,⟨(R u120 Z1237 120),(R (R Z5064 u38 38) u102 102),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u109 Z2121 109),Z5956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,Z4515,Z524,Z524⟩,⟨(R u20 Z1424 20),Z5217,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2315 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3256,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z7606,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4814 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1656 u80 80),Z5493,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2528 49),(R Z6719 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z261,Z3794,Z261,Z261⟩,⟨(R Z1116 u24 24),Z4965,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1857,(R Z5662 u91 91),Z1857,Z1857⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6862 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4154 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R Z5103 u91 91),Z1307,Z1307⟩,⟨Z2181,Z6020,Z2181,Z2181⟩,⟨Z2992,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z561 u91 91),Z4568,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5247 u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3318,(R (R Z7447 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z113,Z3632,(R Z7646 u24 24),Z113⟩,⟨(R Z933 u84 84),(R Z4839 u91 91),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1754,(R Z5531 u91 91),Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨Z1143,(R Z4992 u91 91),Z1143,Z1143⟩,⟨(R u103 Z2010 103),Z5712,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2833 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z476,Z4234,Z476,Z476⟩,⟨Z1345,(R (R (R Z5129 u38 38) u91 91) u102 102),Z1345,Z1345⟩,⟨Z2229,Z6172,Z2229,Z2229⟩,⟨(R u124 Z3033 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4669,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1499 93),Z5272,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6440,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3382,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R Z7501 u24 24),(R u1 Z12 1)⟩,⟨(R Z692 u16 16),Z4755,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),Z5433,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6532 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z174,Z3713,(R (R Z7717 u64 64) u108 108),Z174⟩,⟨(R u20 Z999 20),Z4883,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1815,(R Z5587 u91 91),Z1815,Z1815⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6817 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3883,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1193,(R (R Z5028 u38 38) u102 102),Z1193,Z1193⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5778,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2888 120),(R Z7112 u24 24),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z506,(R Z4470 u91 91),Z506,Z506⟩,⟨Z1382,Z5177,Z1382,Z1382⟩,⟨Z2260,(R (R Z6293 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R (R Z7571 u24 24) u108 108),(R u65 Z30 65)⟩,⟨Z750,Z4779,Z750,Z750⟩,⟨(R Z1604 u91 91),Z5459,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2513 113),(R Z6632 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R Z7781 u64 64) u108 108),(R u65 Z221 65)⟩,⟨Z1065,Z4926,Z1065,Z1065⟩,⟨Z1833,(R (R Z5620 u38 38) u102 102),Z1833,Z1833⟩,⟨Z2731,(R Z6838 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z391,Z4079,Z391,Z391⟩,⟨(R Z1248 u84 84),Z5072,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2136,(R (R Z5969 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u62 Z2952 62),(R (R Z7231 u24 24) u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z535,Z4527,Z535,Z535⟩,⟨Z1451,Z5225,Z1451,Z1451⟩,⟨(R u109 Z2319 109),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R Z7622 u64 64),(R u65 Z68 65)⟩,⟨Z883,Z4819,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5509 u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z6735,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z276,Z3813,Z276,Z276⟩,⟨Z1124,(R (R Z4970 u38 38) u102 102),Z1124,Z1124⟩,⟨Z1867,(R (R (R Z5673 u38 38) u91 91) u102 102),Z1867,Z1867⟩,⟨(R u120 Z2818 120),(R Z6873 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4197,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1317,Z5108,Z1317,Z1317⟩,⟨(R Z2185 u108 108),Z6036,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3012,(R Z7320 u24 24),Z3012,Z3012⟩⟩,⟨⟨Z565,(R (R Z4595 u38 38) u102 102),Z565,Z565⟩,⟨(R u93 Z1487 93),(R Z5252 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6392,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R (R Z7660 u24 24) u108 108),(R u65 Z118 65)⟩,⟨(R u20 Z942 20),(R Z4848 u91 91),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1761 u102 102),Z5537,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z306,Z3852,Z306,Z306⟩,⟨Z1147,(R Z4997 u91 91),Z1147,Z1147⟩,⟨(R u103 Z2021 103),(R (R Z5720 u38 38) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2871 120),(R (R Z7038 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z486,Z4318,Z486,Z486⟩,⟨Z1353,Z5138,Z1353,Z1353⟩,⟨Z2235,(R Z6188 u24 24),Z2235,Z2235⟩,⟨(R u124 Z3080 124),(R Z7381 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z599,Z4689,Z599,Z599⟩,⟨(R u29 Z1503 29),(R (R Z5280 u38 38) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),(R Z6460 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3392,(R (R Z7475 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z7510 u24 24),(R u1 Z18 1)⟩,⟨Z714,(R (R Z4759 u38 38) u102 102),Z714,Z714⟩,⟨(R u29 Z1564 29),Z5438,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6548,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z185,Z3722,Z7735,Z185⟩,⟨(R u20 Z1009 20),Z4897,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1821,(R Z5597 u91 91),Z1821,Z1821⟩,⟨(R u120 Z2666 120),(R Z6821 u24 24),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z353,Z3989,Z353,Z353⟩,⟨Z1198,Z5042,Z1198,Z1198⟩,⟨(R u120 Z2075 120),(R (R Z5801 u38 38) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2892 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z510,(R (R (R Z4478 u38 38) u91 91) u102 102),Z510,Z510⟩,⟨Z1386,Z5208,Z1386,Z1386⟩,⟨(R u45 Z2297 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7421 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R (R Z7577 u24 24) u64 64),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),(R Z4801 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5468,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6668,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R (R Z7802 u64 64) u108 108),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z4931,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5637,Z1837,Z1837⟩,⟨(R (R Z2757 u38 38) u56 56),Z6842,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4087 u38 38) u102 102),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1261 29),Z5091,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2152,(R Z5981 u24 24),Z2152,Z2152⟩,⟨(R u62 Z2965 62),(R (R Z7296 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z542,Z4536,Z542,Z542⟩,⟨(R (R Z1460 u84 84) u91 91),Z5230,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2323 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3297 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z87,Z3613,(R (R Z7636 u24 24) u108 108),Z87⟩,⟨(R u20 Z897 20),(R Z4826 u91 91),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z3820,Z287,Z287⟩,⟨Z1132,Z4978,Z1132,Z1132⟩,⟨Z1871,(R Z5687 u91 91),Z1871,Z1871⟩,⟨(R u120 Z2822 120),(R (R Z6932 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z459,Z4211,Z459,Z459⟩,⟨Z1327,(R Z5115 u91 91),Z1327,Z1327⟩,⟨Z2192,Z6080,Z2192,Z2192⟩,⟨(R Z3020 u60 60),(R Z7325 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z574,(R (R Z4602 u38 38) u102 102),Z574,Z574⟩,⟨(R u93 Z1491 93),(R (R Z5259 u38 38) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6405,Z2382,Z2382⟩,⟨Z3327,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u65 Z128 65)⟩,⟨Z954,Z4853,Z954,Z954⟩,⟨Z1785,Z5546,Z1785,Z1785⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3861,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1167,Z5005,Z1167,Z1167⟩,⟨(R u103 Z2026 103),Z5737,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2876 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z492,Z4381,Z492,Z492⟩,⟨Z1357,Z5143,Z1357,Z1357⟩,⟨(R Z2239 u108 108),(R Z6208 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3087 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4737,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5297,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2424 109),(R Z6480 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3399,(R (R Z7481 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,Z7516,(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4770,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z5445 u38 38) u91 91) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2502 49),Z6564,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3729,(R Z7747 u64 64),(R Z191 u84 84)⟩,⟨(R (R u20 Z1014 20) u24 24),Z4910,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1825,Z5607,Z1825,Z1825⟩,⟨(R u49 Z2687 49),(R Z6825 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z366,(R (R Z4013 u38 38) u102 102),Z366,Z366⟩,⟨Z1230,Z5060,Z1230,Z1230⟩,⟨(R u45 Z2096 45),Z5838,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2921 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,(R Z4493 u91 91),Z518,Z518⟩,⟨Z1416,Z5212,Z1416,Z1416⟩,⟨(R u45 Z2308 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7584,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4806,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1650,(R (R Z5476 u38 38) u102 102),Z1650,Z1650⟩,⟨(R u49 Z2524 49),Z6692,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z250,Z3771,Z250,Z250⟩,⟨Z1101,(R Z4954 u91 91),Z1101,Z1101⟩,⟨Z1848,(R (R (R Z5654 u38 38) u91 91) u102 102),Z1848,Z1848⟩,⟨Z2787,Z6850,Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),Z4102,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1286 93),Z5096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R Z6004 u108 108),Z2171,Z2171⟩,⟨Z2982,(R (R Z7302 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z551,(R (R Z4556 u38 38) u102 102),Z551,Z551⟩,⟨(R u29 Z1473 29),(R (R Z5238 u38 38) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R Z7641 u24 24),(R u1 Z100 1)⟩,⟨Z929,Z4831,Z929,Z929⟩,⟨(R Z1735 u38 38),(R (R (R Z5523 u38 38) u91 91) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2574,(R (R Z6779 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z296 u102 102),Z3824,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1139,(R (R Z4982 u38 38) u102 102),Z1139,Z1139⟩,⟨(R u103 Z2004 103),(R Z5697 u91 91),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2829 103),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z470,Z4229,Z470,Z470⟩,⟨Z1335,Z5121,Z1335,Z1335⟩,⟨Z2199,Z6128,Z2199,Z2199⟩,⟨(R u124 Z3026 124),(R Z7337 u24 24),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z581,(R (R Z4618 u38 38) u102 102),Z581,Z581⟩,⟨(R u93 Z1495 93),Z5267,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),(R Z6424 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,(R (R Z7465 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7688,Z141⟩,⟨(R Z985 u84 84),Z4861,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5554 u38 38) u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),Z6800,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3874,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1175,(R (R Z5012 u38 38) u102 102),Z1175,Z1175⟩,⟨Z2030,(R (R Z5754 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u120 Z2880 120),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z498,Z4404,Z498,Z498⟩,⟨Z1368,Z5152,Z1368,Z1368⟩,⟨Z2244,Z6224,Z2244,Z2244⟩,⟨(R u124 Z3096 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4741,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z5418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),Z6496,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3427,(R (R Z7486 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R Z7494 u108 108),(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4750,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5426,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6520,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u20 Z161 20),Z3694,Z7706,(R u20 Z161 20)⟩,⟨(R u20 Z993 20),(R (R Z4870 u38 38) u102 102),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u103 Z1808 103),Z5572,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),Z6810,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3880,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1182,(R (R Z5022 u38 38) u102 102),Z1182,Z1182⟩,⟨(R (R Z2056 u38 38) u56 56),Z5769,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u120 Z2885 120),Z7101,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z503,Z4447,Z503,Z503⟩,⟨Z1376,(R (R Z5164 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2253,Z6272,Z2253,Z2253⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7412 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3527,(R Z7567 u24 24),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R (R Z4775 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5455 u38 38) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z6584,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,Z7770,(R u1 Z200 1)⟩,⟨(R u29 Z1051 29),Z4920,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1830,Z5616,Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z6831,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z382,Z4055,Z382,Z382⟩,⟨(R u120 Z1242 120),Z5066,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2122 109),Z5960,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R Z7203 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z525,(R (R Z4517 u38 38) u102 102),Z525,Z525⟩,⟨Z1425,Z5221,Z1425,Z1425⟩,⟨(R u109 Z2316 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R Z7611 u64 64),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4815,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1657 u80 80),Z5494,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2530 49),Z6720,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z264,Z3799,Z264,Z264⟩,⟨(R Z1117 u24 24),Z4966,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,(R (R (R Z5663 u38 38) u91 91) u102 102),Z1860,Z1860⟩,⟨(R u120 Z2815 120),(R Z6863 u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z429,(R (R Z4155 u38 38) u102 102),Z429,Z429⟩,⟨Z1309,Z5104,Z1309,Z1309⟩,⟨Z2182,Z6024,Z2182,Z2182⟩,⟨(R Z2997 u126 126),(R Z7308 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z562 u91 91),Z4571,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1484 93),(R Z5248 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6356 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3319,(R (R Z7451 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R (R Z7651 u24 24) u64 64),(R u65 Z115 65)⟩,⟨Z934,(R (R (R Z4840 u38 38) u91 91) u102 102),Z934,Z934⟩,⟨Z1758,(R (R Z5533 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u49 Z2579 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,Z3845,Z302,Z302⟩,⟨Z1144,(R (R (R Z4993 u38 38) u91 91) u102 102),Z1144,Z1144⟩,⟨(R u103 Z2013 103),Z5716,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2867 120),Z6960,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z477,Z4235,Z477,Z477⟩,⟨Z1347,(R Z5131 u91 91),Z1347,Z1347⟩,⟨Z2230,(R (R Z6173 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3037,Z7347,Z3037,Z3037⟩⟩,⟨⟨(R Z591 u16 16),Z4671,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1500,Z5276,Z1500,Z1500⟩,⟨(R u109 Z2411 109),(R Z6448 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3384,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,(R Z7503 u24 24),(R u1 Z14 1)⟩,⟨(R Z694 u16 16),(R Z4756 u91 91),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5434 u38 38) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),Z6536,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z176,Z3715,Z7719,Z176⟩,⟨(R u20 Z1003 20),Z4884,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1818,(R (R (R Z5589 u38 38) u91 91) u102 102),Z1818,Z1818⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6818 u24 24),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1195,Z5036,Z1195,Z1195⟩,⟨(R u103 Z2065 103),Z5782,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 Z2889 120),(R (R Z7117 u24 24) u64 64),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z507,(R Z4471 u91 91),Z507,Z507⟩,⟨Z1383,Z5178,Z1383,Z1383⟩,⟨(R Z2265 u60 60),(R (R Z6294 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7572 u24 24),(R u65 Z31 65)⟩,⟨Z767,Z4783,Z767,Z767⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z6644 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R Z7786 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4927,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z5624 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2734,Z6839,Z2734,Z2734⟩⟩,⟨⟨Z392,Z4081,Z392,Z392⟩,⟨Z1254,Z5088,Z1254,Z1254⟩,⟨Z2146,(R (R Z5970 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u62 Z2953 62),(R Z7241 u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z536,Z4530,Z536,Z536⟩,⟨(R u124 Z1452 124),(R (R Z5226 u38 38) u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2320 109),(R (R Z6325 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R (R Z7435 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R Z7633 u24 24),(R u65 Z69 65)⟩,⟨(R u20 Z894 20),Z4820,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5510,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6736 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z281,Z3814,Z281,Z281⟩,⟨Z1127,Z4972,Z1127,Z1127⟩,⟨(R Z1868 u108 108),(R (R (R Z5674 u38 38) u91 91) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6886 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4203,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5109,Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z6052,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3016,Z7321,Z3016,Z3016⟩⟩,⟨⟨Z567,(R (R Z4597 u38 38) u102 102),Z567,Z567⟩,⟨(R u93 Z1488 93),(R Z5253 u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z6397 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3324,(R (R Z7455 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R Z7661 u24 24),(R u65 Z125 65)⟩,⟨(R u20 Z943 20),Z4849,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1762,(R (R Z5542 u38 38) u102 102),Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨Z1148,(R Z5001 u91 91),Z1148,Z1148⟩,⟨(R u103 Z2022 103),(R (R Z5724 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2873 120),(R (R Z7053 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z488,Z4327,Z488,Z488⟩,⟨Z1354,(R (R Z5139 u38 38) u102 102),Z1354,Z1354⟩,⟨(R Z2236 u108 108),Z6192,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z7382 u64 64) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z605,Z4691,Z605,Z605⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5284 u38 38) u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2421 109),(R (R Z6468 u24 24) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,(R (R Z7477 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R (R Z7511 u24 24) u64 64),(R u65 Z19 65)⟩,⟨Z716,Z4761,Z716,Z716⟩,⟨(R u29 Z1565 29),Z5442,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z6552,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3725,(R Z7740 u64 64),(R Z188 u84 84)⟩,⟨(R (R u20 Z1010 20) u24 24),Z4904,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1822,Z5598,Z1822,Z1822⟩,⟨(R u124 Z2668 124),(R (R Z6822 u24 24) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z354,Z3990,Z354,Z354⟩,⟨Z1199,Z5050,Z1199,Z1199⟩,⟨Z2083,(R (R Z5802 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R Z7176 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z511,(R (R (R Z4479 u38 38) u91 91) u102 102),Z511,Z511⟩,⟨Z1413,Z5209,Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,Z7578,(R u1 Z39 1)⟩,⟨(R Z774 u80 80),Z4802,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5472,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6672 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3765,(R (R Z7822 u64 64) u108 108),Z244⟩,⟨(R u93 Z1083 93),Z4932,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z5638,Z1838,Z1838⟩,⟨(R u120 Z2764 120),(R Z6847 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4095,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1266 29),Z5092,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2156,(R Z5984 u24 24),Z2156,Z2156⟩,⟨(R Z2970 u60 60),(R (R Z7299 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z543,Z4550,Z543,Z543⟩,⟨(R u29 Z1468 29),Z5234,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3298 120),(R (R Z7439 u16 16) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7637 u24 24),Z88⟩,⟨Z926,Z4827,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5520,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6752 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z290,Z3821,Z290,Z290⟩,⟨Z1133,(R Z4979 u91 91),Z1133,Z1133⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5688 u91 91),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z6933 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z463,Z4215,Z463,Z463⟩,⟨Z1328,Z5116,Z1328,Z1328⟩,⟨Z2193,Z6092,Z2193,Z2193⟩,⟨(R Z3022 u60 60),(R Z7332 u24 24),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z575,(R (R Z4603 u38 38) u102 102),Z575,Z575⟩,⟨(R u93 Z1492 93),Z5261,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6408,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3331,(R (R Z7462 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z7676 u24 24),(R u65 Z129 65)⟩,⟨Z955,Z4854,Z955,Z955⟩,⟨(R Z1786 u39 39),Z5550,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6794 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z3866,Z328,Z328⟩,⟨(R Z1169 u24 24),Z5006,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2027 103),Z5738,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2877 120),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z495,(R (R Z4386 u38 38) u102 102),Z495,Z495⟩,⟨Z1358,Z5147,Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z6212,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3089 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4738,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1508 29),Z5298,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R Z6484 u24 24),Z2435,Z2435⟩,⟨Z3403,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R Z7521 u64 64),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),Z4771,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5447 u91 91),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),(R Z6568 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3733,(R Z7748 u108 108),(R Z192 u84 84)⟩,⟨(R (R u20 Z1015 20) u24 24),Z4911,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1826,(R (R Z5608 u38 38) u102 102),Z1826,Z1826⟩,⟨(R u49 Z2688 49),(R Z6827 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4014 u38 38) u102 102),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u120 Z1231 120),(R Z5061 u91 91),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2110 109),Z5842,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,(R Z4494 u91 91),Z519,Z519⟩,⟨(R u20 Z1418 20),(R (R Z5213 u38 38) u102 102),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6309 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,Z7585,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4808,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1653 u80 80),(R (R Z5480 u38 38) u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2525 49),(R Z6708 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z255,Z3773,Z255,Z255⟩,⟨Z1102,Z4955,Z1102,Z1102⟩,⟨Z1851,(R Z5656 u91 91),Z1851,Z1851⟩,⟨Z2802,(R Z6855 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R Z405 u80 80),Z4103,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1287 93),Z5097,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2172,Z6008,Z2172,Z2172⟩,⟨(R u124 Z2986 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z556,Z4563,Z556,Z556⟩,⟨(R u29 Z1474 29),Z5240,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R (R Z6344 u16 16) u80 80),Z2329,Z2329⟩,⟨(R u124 Z3309 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R (R Z7642 u24 24) u64 64),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z4833,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,(R Z5525 u91 91),Z1736,Z1736⟩,⟨Z2575,(R (R Z6780 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z297 u102 102),Z3825,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1140,Z4986,Z1140,Z1140⟩,⟨(R u103 Z2007 103),(R Z5701 u91 91),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2830 103),(R (R Z6940 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z471,Z4230,Z471,Z471⟩,⟨Z1336,Z5122,Z1336,Z1336⟩,⟨Z2205,Z6132,Z2205,Z2205⟩,⟨(R u124 Z3028 124),(R Z7339 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z585,(R (R Z4619 u38 38) u102 102),Z585,Z585⟩,⟨(R u93 Z1496 93),(R (R Z5268 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6428,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3340,(R (R Z7466 u16 16) u80 80),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3668,(R Z7690 u108 108),(R u20 Z147 20)⟩,⟨(R (R Z986 u84 84) u91 91),Z4862,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u103 Z1796 103),(R (R Z5558 u38 38) u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1177,Z5014,Z1177,Z1177⟩,⟨Z2048,(R (R Z5755 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u120 Z2881 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z499,Z4418,Z499,Z499⟩,⟨Z1369,Z5156,Z1369,Z1369⟩,⟨Z2246,(R Z6232 u64 64),Z2246,Z2246⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7407 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4742 u38 38) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5419 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2457 u16 16),Z6500,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3430,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3454,Z7495,(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4751,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u126 126),Z5430,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2482 u108 108),Z6524,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z163,Z3708,(R Z7712 u108 108),Z163⟩,⟨(R u20 Z997 20),(R (R Z4871 u38 38) u102 102),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1809 103),Z5576,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2626,(R Z6811 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z342 103),Z3881,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1186,(R (R Z5023 u38 38) u102 102),Z1186,Z1186⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5773,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2886 120),(R Z7107 u24 24),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z504,Z4467,Z504,Z504⟩,⟨Z1380,Z5172,Z1380,Z1380⟩,⟨Z2255,Z6284,Z2255,Z2255⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7413 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,(R Z7568 u24 24),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4777,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z5457,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),(R Z6600 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R Z7775 u64 64),(R u1 Z201 1)⟩,⟨(R u29 Z1056 29),Z4923,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1831,(R (R Z5618 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R Z6832 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,(R Z4073 u91 91),Z385,Z385⟩,⟨(R u120 Z1243 120),Z5067,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u109 Z2128 109),Z5964,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z7215 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z529,(R (R Z4518 u38 38) u102 102),Z529,Z529⟩,⟨(R u20 Z1427 20),(R Z5223 u91 91),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2317 109),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7612 u108 108),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4816,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1658 u80 80),Z5498,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2532 49),Z6725,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3810,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1119 u24 24),(R Z4967 u91 91),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1865 u108 108),(R Z5666 u91 91),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z6868 u64 64) u108 108),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,Z5105,Z1310,Z1310⟩,⟨(R Z2183 u108 108),(R Z6028 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,Z7309,Z2999,Z2999⟩⟩,⟨⟨(R Z563 u91 91),Z4587,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1485 93),(R (R (R Z5249 u38 38) u91 91) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6357,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R Z7654 u24 24),(R u65 Z116 65)⟩,⟨Z936,(R Z4842 u91 91),Z936,Z936⟩,⟨(R Z1759 u102 102),Z5535,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2586 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z303,Z3847,Z303,Z303⟩,⟨Z1145,(R Z4995 u91 91),Z1145,Z1145⟩,⟨(R u103 Z2015 103),(R (R Z5718 u38 38) u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2868 120),(R Z6974 u24 24),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z478,Z4236,Z478,Z478⟩,⟨Z1348,(R Z5133 u91 91),Z1348,Z1348⟩,⟨Z2231,Z6180,Z2231,Z2231⟩,⟨(R Z3051 u91 91),(R Z7370 u108 108),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z593,Z4673,Z593,Z593⟩,⟨(R u29 Z1501 29),(R (R Z5278 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R Z6452 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,(R (R Z7505 u24 24) u108 108),(R u1 Z15 1)⟩,⟨(R Z695 u16 16),Z4757,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z5436,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6540,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z178,Z3716,(R Z7722 u64 64),Z178⟩,⟨(R u20 Z1004 20),Z4888,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1819,(R Z5591 u91 91),Z1819,Z1819⟩,⟨(R u120 Z2660 120),(R Z6819 u24 24),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1196,Z5037,Z1196,Z1196⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z5796 u38 38) u102 102),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 Z2890 120),Z7122,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z508,(R Z4475 u91 91),Z508,Z508⟩,⟨Z1384,Z5182,Z1384,Z1384⟩,⟨(R Z2266 u60 60),(R (R Z6296 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7418 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R Z7575 u24 24),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z4799,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5464 u38 38) u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2516 113),Z6656,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R Z7797 u108 108),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),(R (R Z4928 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z5632,Z1835,Z1835⟩,⟨(R u62 Z2743 62),Z6840,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z395,Z4083,Z395,Z395⟩,⟨(R u29 Z1255 29),Z5089,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,(R (R Z5972 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u62 Z2963 62),(R (R Z7277 u64 64) u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z537,Z4531,Z537,Z537⟩,⟨(R u124 Z1455 124),Z5228,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2321 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7436 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R Z7634 u24 24),(R u65 Z70 65)⟩,⟨(R u20 Z895 20),Z4821,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5512 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6737,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z284,Z3817,Z284,Z284⟩,⟨Z1128,Z4973,Z1128,Z1128⟩,⟨(R Z1869 u108 108),(R (R (R Z5675 u38 38) u91 91) u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2820 120),(R Z6889 u24 24),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4207 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5110,Z1322,Z1322⟩,⟨(R Z2188 u108 108),(R Z6056 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3017,Z7323,Z3017,Z3017⟩⟩,⟨⟨Z568,(R (R Z4599 u38 38) u102 102),Z568,Z568⟩,⟨(R u93 Z1489 93),(R Z5257 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),(R Z6401 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,(R (R Z7459 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R (R Z7666 u24 24) u64 64),(R u65 Z126 65)⟩,⟨(R u20 Z944 20),(R (R Z4850 u38 38) u102 102),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R Z1763 u102 102),Z5544,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2590 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z317,Z3855,Z317,Z317⟩,⟨Z1160,Z5002,Z1160,Z1160⟩,⟨(R u103 Z2024 103),Z5732,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2874 120),(R Z7056 u24 24),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z489,(R (R Z4333 u38 38) u102 102),Z489,Z489⟩,⟨Z1355,Z5141,Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z6196,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4733,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),Z5292,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6472 u24 24),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3395,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7513,(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4767,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5443 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z6556,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z189,Z3726,(R Z7741 u108 108),Z189⟩,⟨(R (R u20 Z1011 20) u24 24),Z4907,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1823,(R (R Z5599 u38 38) u102 102),Z1823,Z1823⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6823 u24 24),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z357,Z4007,Z357,Z357⟩,⟨Z1200,Z5058,Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R (R Z5806 u38 38) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2902 49),(R Z7181 u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,(R Z4487 u91 91),Z512,Z512⟩,⟨Z1414,(R Z5210 u91 91),Z1414,Z1414⟩,⟨(R u45 Z2302 45),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3211,(R (R (R Z7423 u16 16) u24 24) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R Z7581 u108 108),(R u1 Z40 1)⟩,⟨Z776,Z4803,Z776,Z776⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5474 u38 38) u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z6676,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3767,(R (R Z7831 u64 64) u108 108),Z247⟩,⟨Z1091,Z4936,Z1091,Z1091⟩,⟨Z1845,Z5642,Z1845,Z1845⟩,⟨(R u120 Z2773 120),Z6848,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z402,Z4099,Z402,Z402⟩,⟨(R u29 Z1267 29),(R (R Z5093 u38 38) u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,Z5988,Z2159,Z2159⟩,⟨(R u124 Z2975 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z545,Z4551,Z545,Z545⟩,⟨(R u29 Z1469 29),Z5236,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u120 Z3299 120),(R (R Z7440 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R Z7638 u24 24),(R u1 Z92 1)⟩,⟨Z927,Z4828,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5521 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6766,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z3822,Z294,Z294⟩,⟨Z1134,Z4980,Z1134,Z1134⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5692 u91 91),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2827 103),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z465,(R (R Z4219 u38 38) u102 102),Z465,Z465⟩,⟨Z1329,Z5117,Z1329,Z1329⟩,⟨Z2197,Z6108,Z2197,Z2197⟩,⟨(R Z3023 u60 60),(R Z7335 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z579,(R (R Z4604 u38 38) u102 102),Z579,Z579⟩,⟨(R u93 Z1493 93),Z5262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6412,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,(R (R Z7463 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R (R Z7684 u24 24) u64 64),(R u65 Z130 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z4858,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1788 u39 39),(R (R Z5552 u38 38) u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z6795,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3868,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1170 u24 24),Z5007,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2028 103),Z5742,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2878 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z496,Z4393,Z496,Z496⟩,⟨Z1359,(R (R Z5148 u38 38) u102 102),Z1359,Z1359⟩,⟨Z2241,Z6216,Z2241,Z2241⟩,⟨(R u124 Z3091 124),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4739 u91 91),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5302,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2440,(R Z6488 u24 24),Z2440,Z2440⟩,⟨Z3417,(R (R Z7484 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R Z7546 u108 108),(R u65 Z24 65)⟩,⟨Z722,(R Z4772 u91 91),Z722,Z722⟩,⟨(R u93 Z1581 93),(R Z5449 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6572,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3735,(R (R Z7753 u64 64) u108 108),(R Z193 u84 84)⟩,⟨Z1042,(R (R Z4912 u38 38) u102 102),Z1042,Z1042⟩,⟨Z1827,Z5610,Z1827,Z1827⟩,⟨(R u49 Z2693 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4015 u38 38) u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1235,Z5062,Z1235,Z1235⟩,⟨(R u109 Z2115 109),Z5846,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z520,(R Z4496 u91 91),Z520,Z520⟩,⟨Z1419,Z5215,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R Z7587 u64 64),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4812,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1654,Z5488,Z1654,Z1654⟩,⟨(R u49 Z2526 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z258,Z3774,Z258,Z258⟩,⟨Z1105,(R (R Z4957 u38 38) u102 102),Z1105,Z1105⟩,⟨Z1854,(R Z5657 u91 91),Z1854,Z1854⟩,⟨Z2805,(R Z6856 u108 108),Z2805,Z2805⟩⟩,⟨⟨Z406,Z4119,Z406,Z406⟩,⟨(R u93 Z1299 93),Z5101,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,Z6012,Z2179,Z2179⟩,⟨(R u124 Z2987 124),(R (R Z7304 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4564,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1477 29),Z5242,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u120 Z3310 120),(R (R Z7445 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R Z7644 u24 24),(R u1 Z103 1)⟩,⟨(R Z931 u84 84),Z4837,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1752,(R Z5526 u91 91),Z1752,Z1752⟩,⟨(R u49 Z2576 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3830,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1141,Z4990,Z1141,Z1141⟩,⟨(R u103 Z2008 103),(R (R Z5708 u38 38) u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2831,(R (R Z6941 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z472,Z4231,Z472,Z472⟩,⟨Z1341,Z5126,Z1341,Z1341⟩,⟨Z2211,Z6136,Z2211,Z2211⟩,⟨(R u124 Z3030 124),(R Z7340 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4651,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1497 93),Z5270,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),Z6432,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3689,Z7691,(R u20 Z158 20)⟩,⟨(R Z988 u91 91),Z4863,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u103 Z1797 103),Z5566,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2614 113),(R Z6806 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3876,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1179,Z5015,Z1179,Z1179⟩,⟨(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R Z5756 u38 38) u102 102),(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z2051 u38 38) u39 39) u56 56)⟩,⟨(R u120 Z2882 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z500,Z4431,Z500,Z500⟩,⟨Z1370,(R (R Z5158 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2247,Z6244,Z2247,Z2247⟩,⟨(R u124 Z3100 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4744,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5422 u38 38) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6508 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3433,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3455,(R Z7500 u64 64),(R u1 Z11 1)⟩,⟨Z671,Z4753,Z671,Z671⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),Z6528,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z172,Z3710,(R Z7715 u108 108),Z172⟩,⟨(R u20 Z998 20),(R (R Z4875 u38 38) u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1810 103),Z5580,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨Z343,Z3882,Z343,Z343⟩,⟨Z1190,(R (R Z5024 u38 38) u102 102),Z1190,Z1190⟩,⟨(R u103 Z2063 103),Z5774,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2887 120),(R Z7110 u24 24),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z505,(R Z4469 u91 91),Z505,Z505⟩,⟨Z1381,Z5173,Z1381,Z1381⟩,⟨Z2257,Z6288,Z2257,Z2257⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R Z7570 u24 24),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4778,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z5458,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),(R Z6604 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3759,(R Z7776 u108 108),(R u1 Z207 1)⟩,⟨(R u29 Z1057 29),(R Z4925 u91 91),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1832,(R (R Z5619 u38 38) u102 102),Z1832,Z1832⟩,⟨(R u113 Z2720 113),Z6833,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z386,(R Z4075 u91 91),Z386,Z386⟩,⟨(R u120 Z1247 120),Z5068,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2133,Z5968,Z2133,Z2133⟩,⟨Z2946,(R Z7227 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z531,(R (R Z4519 u38 38) u102 102),Z531,Z531⟩,⟨(R u20 Z1430 20),Z5224,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2318 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R (R Z7617 u64 64) u108 108),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4817 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z275,Z3811,Z275,Z275⟩,⟨Z1122,Z4968,Z1122,Z1122⟩,⟨(R Z1866 u108 108),(R Z5667 u91 91),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2817 120),Z6870,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4193,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R (R Z5106 u38 38) u102 102),Z1316,Z1316⟩,⟨(R Z2184 u108 108),Z6032,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3011,(R Z7313 u108 108),Z3011,Z3011⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4593 u38 38) u102 102),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1486 93),(R Z5251 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6360,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3321,(R (R Z7453 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R (R Z7659 u24 24) u64 64),(R u65 Z117 65)⟩,⟨(R u20 Z941 20),(R Z4844 u91 91),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1760 u102 102),Z5536,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2587 49),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z305,Z3848,Z305,Z305⟩,⟨Z1146,(R Z4996 u91 91),Z1146,Z1146⟩,⟨(R u103 Z2016 103),(R (R Z5719 u38 38) u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2870 120),(R (R Z7021 u64 64) u108 108),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z483,Z4251,Z483,Z483⟩,⟨Z1350,(R Z5137 u91 91),Z1350,Z1350⟩,⟨Z2232,Z6184,Z2232,Z2232⟩,⟨(R u124 Z3079 124),(R Z7380 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z594,Z4675,Z594,Z594⟩,⟨(R u29 Z1502 29),(R (R Z5279 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6456 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3390,(R (R Z7474 u16 16) u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3462,(R Z7506 u24 24),(R u1 Z16 1)⟩,⟨Z696,Z4758,Z696,Z696⟩,⟨(R u29 Z1557 29),Z5437,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6544 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3719,(R Z7734 u108 108),Z182⟩,⟨(R u20 Z1005 20),Z4893,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1820,(R Z5593 u91 91),Z1820,Z1820⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6820 u24 24),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z347,(R (R Z3939 u38 38) u102 102),Z347,Z347⟩,⟨Z1197,Z5041,Z1197,Z1197⟩,⟨(R u120 Z2073 120),(R (R Z5797 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2891 120),(R (R Z7157 u64 64) u108 108),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z509,(R (R (R Z4477 u38 38) u91 91) u102 102),Z509,Z509⟩,⟨Z1385,Z5186,Z1385,Z1385⟩,⟨(R Z2268 u60 60),(R (R Z6298 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7419 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R Z7576 u24 24),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),Z4800,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5466,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z6664,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R Z7801 u108 108),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4930,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,Z5633,Z1836,Z1836⟩,⟨(R u62 Z2752 62),(R Z6841 u108 108),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z398,(R (R Z4085 u38 38) u102 102),Z398,Z398⟩,⟨(R u29 Z1260 29),(R Z5090 u91 91),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2151,Z5980,Z2151,Z2151⟩,⟨(R u62 Z2964 62),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z539,Z4534,Z539,Z539⟩,⟨(R u124 Z1458 124),Z5229,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2322 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3296 124),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R Z7635 u24 24),(R u65 Z71 65)⟩,⟨(R u20 Z896 20),Z4825,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5515,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z6742,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3818,Z285,Z285⟩,⟨Z1131,Z4974,Z1131,Z1131⟩,⟨(R Z1870 u108 108),(R (R (R Z5679 u38 38) u91 91) u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R Z6902 u16 16) u80 80),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z455,Z4210,Z455,Z455⟩,⟨Z1323,Z5114,Z1323,Z1323⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨Z3018,Z7324,Z3018,Z3018⟩⟩,⟨⟨Z569,(R (R Z4601 u38 38) u102 102),Z569,Z569⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6404 u24 24),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3326,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R (R Z7667 u24 24) u108 108),(R u65 Z127 65)⟩,⟨Z953,Z4852,Z953,Z953⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3857,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1161,(R (R Z5003 u38 38) u102 102),Z1161,Z1161⟩,⟨(R u103 Z2025 103),Z5733,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2875 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z491,(R (R Z4334 u38 38) u102 102),Z491,Z491⟩,⟨Z1356,Z5142,Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z6200,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3085 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4734,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),Z5293,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6476 u24 24),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3397,(R (R Z7479 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R Z7515 u108 108),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4769,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5444 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2499 49),Z6560,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3727,Z7742,(R Z190 u84 84)⟩,⟨(R u20 Z1013 20),(R Z4909 u91 91),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1824,Z5603,Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R Z6824 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z4010,Z360,Z360⟩,⟨Z1229,Z5059,Z1229,Z1229⟩,⟨(R u45 Z2090 45),(R (R Z5810 u38 38) u102 102),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u49 Z2908 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z515,(R Z4491 u91 91),Z515,Z515⟩,⟨(R u20 Z1415 20),Z5211,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2305 45),(R (R Z6305 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3228,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,Z7582,(R u1 Z42 1)⟩,⟨Z830,(R (R Z4804 u38 38) u102 102),Z830,Z830⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5475 u38 38) u102 102),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6680,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3769,Z249,Z249⟩,⟨Z1095,Z4952,Z1095,Z1095⟩,⟨Z1847,Z5646,Z1847,Z1847⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6849 u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4101,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1278,Z5095,Z1278,Z1278⟩,⟨Z2170,Z5992,Z2170,Z2170⟩,⟨(R u124 Z2976 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z547,(R (R Z4554 u38 38) u102 102),Z547,Z547⟩,⟨(R u29 Z1470 29),Z5237,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7442 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R Z7639 u24 24),(R u1 Z99 1)⟩,⟨Z928,(R (R Z4829 u38 38) u102 102),Z928,Z928⟩,⟨(R Z1733 u38 38),(R Z5522 u91 91),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2558 113),(R Z6767 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3823,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1135,Z4981,Z1135,Z1135⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5693 u91 91),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2828,(R (R Z6938 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z466,Z4227,Z466,Z466⟩,⟨Z1330,(R (R Z5118 u38 38) u102 102),Z1330,Z1330⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨(R Z3024 u60 60),(R (R Z7336 u24 24) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z580,(R (R Z4617 u38 38) u102 102),Z580,Z580⟩,⟨(R u93 Z1494 93),Z5263,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6416,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,(R (R Z7464 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3663,(R (R Z7687 u24 24) u64 64),Z139⟩,⟨(R (R Z984 u84 84) u91 91),(R (R Z4859 u38 38) u102 102),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1789,(R (R Z5553 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z6799 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨(R Z1172 u24 24),Z5011,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2029 103),Z5746,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2879 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z497,Z4402,Z497,Z497⟩,⟨Z1363,Z5150,Z1363,Z1363⟩,⟨Z2243,Z6220,Z2243,Z2243⟩,⟨(R u124 Z3093 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4740,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5306,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2446,(R (R Z6492 u24 24) u64 64),Z2446,Z2446⟩,⟨Z3422,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R (R Z7551 u64 64) u108 108),(R u65 Z25 65)⟩,⟨Z724,Z4773,Z724,Z724⟩,⟨(R u93 Z1582 93),(R Z5453 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R Z6576 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3739,(R Z7758 u64 64),Z194⟩,⟨(R u29 Z1044 29),Z4915,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5611,Z1828,Z1828⟩,⟨(R u49 Z2694 49),Z6829,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4022,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u120 Z1236 120),Z5063,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2116 109),Z5856,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z522,(R Z4511 u91 91),Z522,Z522⟩,⟨(R u20 Z1421 20),Z5216,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2314 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3237 u61 61),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z7605 u108 108),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4813,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),Z5489,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),Z6718,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z259,Z3793,Z259,Z259⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨Z1856,(R Z5658 u91 91),Z1856,Z1856⟩,⟨(R (R Z2808 u39 39) u56 56),Z6857,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4153 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1304 u91 91),Z5102,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2180,Z6016,Z2180,Z2180⟩,⟨(R u124 Z2988 124),(R (R Z7305 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z560,Z4567,Z560,Z560⟩,⟨(R u29 Z1478 29),Z5246,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3317,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R Z7645 u24 24) u108 108),(R u1 Z104 1)⟩,⟨(R Z932 u84 84),(R Z4838 u91 91),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1753,(R Z5527 u91 91),Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3842,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1142,(R Z4991 u91 91),Z1142,Z1142⟩,⟨(R u103 Z2009 103),Z5710,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2832 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z475,Z4233,Z475,Z475⟩,⟨Z1344,(R Z5127 u91 91),Z1344,Z1344⟩,⟨Z2212,Z6148,Z2212,Z2212⟩,⟨(R u124 Z3031 124),(R Z7341 u24 24),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4652,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1498 93),Z5271,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6436,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3375,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3690,Z7699,Z159⟩,⟨(R u20 Z991 20),Z4867,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1798 103),Z5567,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2615 113),Z6807,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3878,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1180,Z5016,Z1180,Z1180⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z5760 u38 38) u102 102),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u120 Z2883 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z501,(R (R Z4433 u38 38) u102 102),Z501,Z501⟩,⟨Z1374,(R (R Z5159 u38 38) u102 102),Z1374,Z1374⟩,⟨Z2249,(R Z6248 u24 24),Z2249,Z2249⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4745,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5424,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6512,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3434,(R Z7489 u24 24),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38900 ok38900)
