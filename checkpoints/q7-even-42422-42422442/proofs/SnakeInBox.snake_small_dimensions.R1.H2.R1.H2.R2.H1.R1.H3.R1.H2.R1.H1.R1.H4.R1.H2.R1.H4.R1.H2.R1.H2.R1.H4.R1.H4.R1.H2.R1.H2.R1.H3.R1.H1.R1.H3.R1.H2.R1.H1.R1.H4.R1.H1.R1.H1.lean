import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s34562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 828743704826249230) (lf 57349)) (node (lf 131403384938639) (lf 85767141785628) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 9371954890327439704108) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 1135039055815114830) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9195012228) (lf 1080953531236483100) (lf 127554355527716) (lf 9195012228)) (node (lf 135802505339063) (lf 9298077833243826683932) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769431) (lf 9150666020136072118318) (lf 66526963769431) (lf 66526963769431)) (node (lf 9224480056519836713138) (lf 1130485979371716622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 13087653934) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575609) (lf 100060793061416) (lf 12953575609) (lf 12953575609)) (node (lf 53332690018385) (lf 7896107283534492270646) (lf 53332690018385) (lf 53332690018385)) (node (lf 136905775554745) (lf 1130517868967493702) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125906229436549) (lf 13690830883) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035271) (lf 8855220876281263800364) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 112163608428616) (lf 7986798663) (lf 7986798663)) (node (lf 3440925) (lf 91268592222216) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3244399) (lf 1044936278150021134) (lf 1597587)) (node (lf 368681) (lf 8855211860285916020764) (lf 368681) (lf 368681)) (node (lf 6510223433) (lf 7896026214343152943150) (lf 6510223433) (lf 6510223433)) (node (lf 61030076637231) (lf 139654889193596) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3020136461) (lf 107215269134376) (lf 14497022040) (lf 3020136461)) (node (lf 136902151184565) (lf 8855401011470265925660) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454570696) (lf 9150449850652492824628) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1135043461982863588) (lf 1130533258775068692) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1543675913) (lf 12080144436) (lf 1543675913) (lf 1543675913)) (node (lf 125907840344261) (lf 918844280247222312) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 123157516910646) (lf 942187) (lf 942187)) (node (lf 1040507) (lf 1130537661385048152) (lf 1040507) (lf 1040507))) (node (node (lf 1035927981531652258) (lf 136347495546947) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7969930299079227113608) (lf 819749695416352812) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820840) (lf 9298167929425630068808) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391797) (lf 7674737322161552801800) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 7305793440084505690132) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 6715425576528734748700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 8265042160611307880494) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 9372063014101892137072) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 918828892453707908) (lf 139648916504616) (lf 127556503011396) (lf 918828892453707908)) (node (lf 1466539) (lf 918828887084204072) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 1080962874132250676) (lf 1728715) (lf 1728715)) (node (lf 113038991888536552793096246) (lf 1130533259848810532) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14832345237) (lf 1116999922186387510) (lf 14832345237) (lf 14832345237)) (node (lf 127008023044231) (lf 639016) (lf 127008023044231) (lf 127008023044231)) (node (lf 1597603) (lf 109964048269376) (lf 1597603) (lf 1597603)) (node (lf 14093884496544902398014) (lf 16846323828) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745468587) (lf 17046986878) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 8265042159511796252716) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621465800) (lf 138552156323916) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178821) (lf 828740406157099020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 85764591607836) (lf 1098979474215436310) (lf 11208302727)) (node (lf 134702591025301) (lf 9297978754052024352796) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 1135002771931119662) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074449) (lf 16845438984) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 1080971124496269356) (lf 130855843250256) (lf 1543675923)) (node (lf 8523358271) (lf 1135002771930857512) (lf 8523358271) (lf 8523358271)) (node (lf 16980353181) (lf 9298167918430513791028) (lf 16980353181) (lf 16980353181)) (node (lf 135805189939383) (lf 138004280049768) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 319523) (lf 1144021520621748288) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 1144031961552699432) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 131954281152576) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 7231790284410349322248) (lf 3449251) (lf 3449251))) (node (node (lf 130303739076749) (lf 1135039058432458864) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1135001672419491884) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 9372081008709192351820) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359055) (lf 891813890684928012) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 828744804337893390) (lf 1138821)) (node (lf 1071952929991475342) (lf 1080949679992406044) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 9298276000423524368428) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 123159664394326) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13422895238) (lf 1116999920441557020) (lf 8560262118987189125158) (lf 13422895238)) (node (lf 100617327796375) (lf 1008892084881047580) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 9372062977818008420398) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867109) (lf 1130522263255973902) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 98966516703364) (lf 1135002774548742190) (lf 98966516703364) (lf 98966516703364)) (node (lf 614467) (lf 1080963973643681832) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 112162400469046) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905641238745) (lf 1130538759688732742) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1026919682161262724) (lf 1080976068271767619) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 7084360466799689891884) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1080973869248528456) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 972878683709308936) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 9076689875064563744782) (lf 4630585349)) (node (lf 532521) (lf 6641611578635998052380) (lf 532521) (lf 532521)) (node (lf 132505178579145) (lf 7379562416274619760686) (lf 132505178579145) (lf 132505178579145)) (node (lf 110621361578709332567834670) (lf 9371954913417183887446) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95118293049483) (lf 112163272884264) (lf 16376070260) (lf 95118293049483)) (node (lf 136352328261814) (lf 9150593952646429409308) (lf 136352328261814) (lf 136352328261814)) (node (lf 761931) (lf 8265042163909842763828) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 1130494776001740822) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 153933104447496) (lf 1135014320561684532) (lf 153933104447496) (lf 153933104447496)) (node (lf 918844288368394372) (lf 1080973869248479272) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990885) (lf 8265105215404137693238) (lf 1990885) (lf 1990885)) (node (lf 2056427) (lf 1130533264412213352) (lf 2056427) (lf 2056427))) (node (node (lf 2751782949) (lf 14362001475) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443753096) (lf 8855256905078282829868) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205353373736) (lf 9372081006510169096264) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473719) (lf 108860778528776) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 108861583835156) (lf 13221798021)) (node (lf 11363464594523139899412) (lf 98966515908636) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426915254343) (lf 112161863598126) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 1130481580922486792) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 864785697394393132) (lf 9076734941847163109446) (lf 5301985295)) (node (lf 4362575925) (lf 1008900880973791272) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 117659824472116) (lf 1810525) (lf 1810525)) (node (lf 140204444672231) (lf 1130512369261789222) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1564823) (lf 1144021519950659638) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 136347495546920) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 7896125303430559924288) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443678942) (lf 828739306377019400) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15772016811) (lf 1117010366271782998) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 112161729380396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 9150548943038434689100) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 5534689831825006821388) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 878297595318222876) (lf 7969930271034297679894) (lf 13355835527)) (node (lf 1098979476296319124) (lf 8855301932278463594524) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 131953073193006) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587536) (lf 1130494775330652172) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161207443) (lf 1135014320024813612) (lf 129756868477016) (lf 14161207443)) (node (lf 12953575607) (lf 918833285130780712) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 9298276004821570879540) (lf 6510338127) (lf 6510338127)) (node (lf 9150697582724241866934) (lf 138005219573878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368227) (lf 13423108168) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 1144037459110920232) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 8855401031261475225664) (lf 16443547845) (lf 16443547845)) (node (lf 3522827) (lf 9002677715489687502856) (lf 3522827) (lf 3522827))) (node (node (lf 1062944631225090188) (lf 1135043458626453624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 131952938975276) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016382146554406048989228) (lf 16643981390) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424599) (lf 1107986672799105036) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 6125057700878335901710) (lf 1138823)) (node (lf 4362461229) (lf 6420241642551826022428) (lf 4362461229) (lf 4362461229)) (node (lf 5436465225) (lf 98967723868206) (lf 5436465225) (lf 5436465225)) (node (lf 9298226494919463764140) (lf 131956428636256) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624254603) (lf 94568939094056) (lf 972886383511928902) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 1144000075715428380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 7896026217641687826484) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316468) (lf 1130538755930636302) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12282159251) (lf 878307492533633076) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 105558351282216) (lf 1663171) (lf 1663171)) (node (lf 15101321425) (lf 9150503894947532996662) (lf 15101321425) (lf 15101321425)) (node (lf 1121531563521933528) (lf 1130531063778312272) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88859811084653856798556166) (lf 1144026468625399884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906181) (lf 7896017206044386557996) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 131954818023496) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 1107986672530669576) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 9076770939857856561166) (lf 2483200005)) (node (lf 1466419) (lf 783712102304301084) (lf 1466419) (lf 1466419)) (node (lf 131956429430988) (lf 8265006131814288850990) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203907735783) (lf 9298276023513268551766) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112710479093893) (lf 117660831105064) (lf 108864805060676) (lf 112710479093893)) (node (lf 499739) (lf 9372026939125384740892) (lf 499739) (lf 499739)) (node (lf 104576584825608356753915930) (lf 7896125296833490157620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440377431) (lf 1130522263792844822) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 237595) (lf 918841538581725238) (lf 237595) (lf 237595)) (node (lf 1630279) (lf 112155421147176) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 9150593966940080570422) (lf 1990887) (lf 1990887)) (node (lf 114852565098911132447113276) (lf 16846225512) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7046766631) (lf 16107044931) (lf 7046766631) (lf 7046766631)) (node (lf 7181295691) (lf 7527136367765052981292) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803301) (lf 1080976068271784012) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440955) (lf 114358336749576) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 9002983966861419020308) (lf 4764803079)) (node (lf 101716973740197) (lf 9297969746852769595420) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 9150503890549486485550) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211049) (lf 138001058430984) (lf 7584211049) (lf 7584211049))) (node (node (lf 1006739465) (lf 918828892922937388) (lf 118760544075846) (lf 1006739465)) (node (lf 4094074909) (lf 1144008871808172072) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 138550545711156) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440055) (lf 1130533259983028262) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12819030159) (lf 12886237248) (lf 12819030159) (lf 12819030159)) (node (lf 48933166964805) (lf 16107044904) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 9371864829330008408128) (lf 7315693637) (lf 7315693637)) (node (lf 9408965512754617893054) (lf 6051171642093026263048) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3020201997) (lf 1144031964036055126) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323595) (lf 9150503889449974857772) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 9150593979034708475980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 9002677717688710758412) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7305658333200028598407) (lf 878307490923020316) (lf 127553416003606) (lf 7305658333200028598407)) (node (lf 65424633159703) (lf 7896107269240841109532) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 8265105211006091182126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1990771) (lf 1130522263121756172) (lf 1990771) (lf 1990771))) (node (node (lf 1946329107) (lf 810743593928343587) (lf 135255768875116) (lf 1946329107)) (node (lf 12819292335) (lf 1008905279020367912) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 864791189248278582) (lf 8523604047) (lf 8523604047)) (node (lf 66528440393833) (lf 1130531062973005892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29140078370853) (lf 1080973869248479267) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852041) (lf 1144052852273938472) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 9298167925027583557696) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 82472499068936) (lf 3522833) (lf 3522833))) (node (node (lf 7449468967) (lf 1144052856904466556) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 8265105209906579554348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 1080981565829988430) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490139) (lf 7969930265536739541004) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 882806691564388366) (lf 1204363)) (node (lf 385065) (lf 7527046286976412385308) (lf 385065) (lf 385065)) (node (lf 5436448841) (lf 7084369475098456277038) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 136355548954736) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1155085) (lf 107214463729704) (lf 1107999869891428432) (lf 1155085)) (node (lf 9076653868811560468630) (lf 136349911810076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 7527136372163099492404) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104933028069) (lf 138001058529300) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 98961281417251) (lf 14429642887) (lf 14429642887)) (node (lf 11953832472922519257092) (lf 1080969471201902632) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714764496) (lf 963870381587415094) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1121531562716496056) (lf 16846028880) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 127005875364007) (lf 117653516173347) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013001) (lf 9297969755648862617644) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 8265105225299742343240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 7969876220142187741192) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 936849887495585812) (lf 10000343173)) (node (lf 16308936883) (lf 8855220867485170778140) (lf 16308936883) (lf 16308936883)) (node (lf 7718232147) (lf 9371810776238875213870) (lf 7718232147) (lf 7718232147)) (node (lf 140203773452463) (lf 9298276029010826690656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918820095354028164) (lf 131954482479144) (lf 114362363281476) (lf 918820095354028164)) (node (lf 94905178124558540946620442) (lf 783720896249823272) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 9371864822732938641460) (lf 2056413) (lf 2056413)) (node (lf 66528440148023) (lf 1130537656955863062) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10478164980977407000588) (lf 963870386754863158) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217785703672605851654) (lf 1080976068271767592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 9372026953419035902006) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 1130537662861443182) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57727112224777) (lf 16644595832) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 8855301941074556616748) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 117661435084876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408193) (lf 129751499767816) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 9076545764274534137878) (lf 4764917767)) (node (lf 134702322573477) (lf 100066027552796) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215052822) (lf 963865983540903982) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194641) (lf 1130533257969762312) (lf 7584194641) (lf 7584194641))) (node (node (lf 106505) (lf 11543273516) (lf 9076770976141740277840) (lf 106505)) (node (lf 8389107741) (lf 11677319208) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 9150548929844295155764) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 16845684774) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1843393) (lf 1080969474624847936) (lf 1843393) (lf 1843393)) (node (lf 57729796874311) (lf 1008923970718318632) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 1135012667535769664) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 7969633025762309292040) (lf 3293443) (lf 3293443))) (node (node (lf 90673421238057828838834188) (lf 1144037461594194016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 963864884029276204) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478765) (lf 9298239989218691383372) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391821) (lf 82472767504396) (lf 3391821) (lf 3391821)))) (node (node (node (lf 335881) (lf 10940022812) (lf 12349374500) (lf 335881)) (node (lf 11437512784544503480342) (lf 7896125283639350624284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061472918) (lf 9371909855430677545006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662515) (lf 1130537656284774412) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556941829) (lf 900827139535339566) (lf 3556941829) (lf 3556941829)) (node (lf 17114325167) (lf 1144013269854748712) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 9150449851752004452406) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988264583256) (lf 1130538759554515012) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88255274414894044026257412) (lf 1135017070347386952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119310502125765) (lf 783720898397323308) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 9298276011418640646208) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 828753600028393480) (lf 3424537) (lf 3424537))) (node (node (lf 96218744414351) (lf 819740897712603164) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 9371909854331165917228) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823949) (lf 1080987063388209230) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408225) (lf 118756651761676) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 7674512145478718750734) (lf 286725)) (node (lf 131404458745999) (lf 10469310492) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 9150666019036560490540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1144046255204073550) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 109960357789828) (lf 1080949679992627228) (lf 1044936279760633894) (lf 109960357789828)) (node (lf 101717107859607) (lf 9371864809538799108124) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 9298239972726016966702) (lf 6510288983) (lf 6510288983)) (node (lf 2007157) (lf 1130494775464869902) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 963877534318641198) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953567416) (lf 12214255656) (lf 12953567416) (lf 12953567416)) (node (lf 12986944728738600517712) (lf 9298059833138968330294) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775456473) (lf 1130522267014070342) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 810742502000967812) (lf 13691543628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912455614601) (lf 9150368781461153497132) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 8265060189303468556360) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 882806691161735176) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 1107986672933322766) (lf 7158066364012550996100)) (node (lf 532525) (lf 9150359765465805717532) (lf 532525) (lf 532525)) (node (lf 7583965257) (lf 8264961095818015064110) (lf 7583965257) (lf 7583965257)) (node (lf 69826438291535) (lf 8855446079352376918102) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5167620109) (lf 109962102112296) (lf 15570763880) (lf 5167620109)) (node (lf 105565532897460) (lf 9150548916650155622428) (lf 105565532897460) (lf 105565532897460)) (node (lf 136354476007624) (lf 9298023803242437673012) (lf 136354476007624) (lf 136354476007624)) (node (lf 9298276040563618513076) (lf 1130534358286712852) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5972877333) (lf 13087703092) (lf 5972877333) (lf 5972877333)) (node (lf 112713432342661) (lf 13422362664) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 131953610063926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072827) (lf 1130538760896692312) (lf 2072827) (lf 2072827))) (node (node (lf 1035923583015338118) (lf 136352529055822) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560226109437932765320) (lf 100067101294636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 9371954905720602493000) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424565) (lf 7969885227341442498568) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 7674728321559367811092) (lf 13221601413)) (node (lf 1482805) (lf 7379508363183486566428) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 8855337970971087274030) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788341934) (lf 9372081032898448162936) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1171471) (lf 139651063988264) (lf 7969930297422576746566) (lf 1171471)) (node (lf 2056371) (lf 94563234840616) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 1116991671688085556) (lf 2056403) (lf 2056403)) (node (lf 140204444672243) (lf 16845668388) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14832345229) (lf 1135007172595253302) (lf 14832345229) (lf 14832345229)) (node (lf 1035945575462789314) (lf 117653516173352) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 9150485886046581620800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544365527102) (lf 16846340214) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11611234443) (lf 17046683715) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 8855337969871575646252) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621449416) (lf 139651667968076) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195205) (lf 7674485122781442850828) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 107212853018652) (lf 1107986673470193686) (lf 13355786375)) (node (lf 134702322458773) (lf 9371765730346996776988) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1144009971320078382) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057856721) (lf 1130481581190922252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 1116987276527599660) (lf 134154378182736) (lf 10134659219)) (node (lf 4228309039) (lf 1144009971319816232) (lf 4228309039) (lf 4228309039)) (node (lf 1135030266232406172) (lf 9371954894725486215220) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 9372063017957968363734) (lf 138004548485228) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 352291) (lf 918844280247222339) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 1080987063388209192) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 136352327729216) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 7305577260705321746440) (lf 3482023) (lf 3482023))) (node (node (lf 95119165653132) (lf 1135039060579942512) (lf 95119165653132) (lf 95119165653132)) (node (lf 130306960629957) (lf 1144008871808450604) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429645) (lf 14362001486) (lf 68726792429645) (lf 68726792429645)) (node (lf 3457359) (lf 936849886958714892) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 7305586271203111387150) (lf 1204357)) (node (lf 1071961176664260750) (lf 1116978477548240924) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434573) (lf 9372062976718496792620) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 131955757547606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13422895236) (lf 1134996726765027356) (lf 118758396592166) (lf 13422895236)) (node (lf 135801968418967) (lf 1080949679992717340) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769417) (lf 9372080992216517935150) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727597867061) (lf 1130531059349127182) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 1116992771199516712) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 7896125297933001785398) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905641238713) (lf 13288562758) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526040113556504708) (lf 1080976073842098252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013061) (lf 7527082324569524437036) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 1144024264971239496) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 1044936277747367944) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 7969930266636251168782) (lf 1409392645)) (node (lf 7583834153) (lf 6715398554930970476572) (lf 7583834153) (lf 7583834153)) (node (lf 132506252353741) (lf 7527136368864564609070) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 9150666042126304673878) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112710479093899) (lf 548904) (lf 16510287990) (lf 112710479093899)) (node (lf 136352328261812) (lf 9298167905236374257692) (lf 136352328261812) (lf 136352328261812)) (node (lf 1007709) (lf 9298059832039456702516) (lf 1007709) (lf 1007709)) (node (lf 1135043461982748852) (lf 138001058545686) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 153937533648916) (lf 1144013272338382900) (lf 153937533648916) (lf 153937533648916)) (node (lf 8412634141899923931268) (lf 1117002666804314152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 8855401025763917086774) (lf 1876163) (lf 1876163)) (node (lf 2072701) (lf 1130534363923857512) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 14362894422) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9150404810258172526636) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 13690847308) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 7969930263337716285448) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 8560226080294565445652) (lf 7231862348606289805445)) (node (lf 11363716799950764785700) (lf 7896017197248293535772) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106488855) (lf 7896125293534955274286) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946257) (lf 1130484879457419272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 878307491996762156) (lf 114362497499206) (lf 11745222795)) (node (lf 4362575917) (lf 1080958476085461032) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 123157382692916) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672215) (lf 1130517866820010022) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1826967) (lf 900825489529700416) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 139646433083432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 8855355995265201438784) (lf 7047258181) (lf 7047258181)) (node (lf 1148555360443678910) (lf 7674476113383164837896) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8633859947400709554314) (lf 1117010368419266646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 7896125292435443646508) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 9298122895628379537484) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 828743704692031500) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 9076734915458884042774) (lf 11208417415)) (node (lf 1098977826827436180) (lf 9298023790048298139676) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 136351119769646) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990160) (lf 138001058463756) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161436819) (lf 1144008871808172067) (lf 130856380121176) (lf 14161436819)) (node (lf 12953575599) (lf 98961281417256) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 9372062981116543303732) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957162926262) (lf 2056376) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1400995) (lf 13422362691) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 1117024657037197352) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 9150548936441364922432) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 81372987424776) (lf 3375377) (lf 3375377))) (node (node (lf 129753983254668) (lf 1144050655733727352) (lf 129753983254668) (lf 129753983254668)) (node (lf 8707854109071898132676) (lf 136350985551916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 16912449614) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490135) (lf 12349177868) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 90169483231246) (lf 1204359)) (node (lf 385069) (lf 6715389547731715719196) (lf 385069) (lf 385069)) (node (lf 62128917192783) (lf 7896017207143898185774) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 136354475212896) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11476787339) (lf 107213926793256) (lf 1107994372333289542) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 117658213859356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 8264961099116549947444) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104933028083) (lf 16845488142) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642899) (lf 900818886352863267) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 12885426216) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 9298077847537477845046) (lf 15101305049) (lf 15101305049)) (node (lf 1121531563521933496) (lf 1130534362313244752) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811120682653817520134) (lf 639011) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 8264952087519248678956) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 136352864600136) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 12349145096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3277175) (lf 118756785979406) (lf 4630683653)) (node (lf 3691421747) (lf 95667980976156) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430984) (lf 8855301942174068244526) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192058031) (lf 9372062999808240975958) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 123156241842216) (lf 7969930296323065118788) (lf 112711552835717)) (node (lf 516147) (lf 9298275991627431346204) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 8855355988668131672116) (lf 1827037) (lf 1827037)) (node (lf 66528440377399) (lf 1130531059885998102) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 221195) (lf 107214598160438) (lf 221195) (lf 221195)) (node (lf 47834058006599) (lf 13690830888) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 9298167919530025418806) (lf 1892547) (lf 1892547)) (node (lf 139105000128748) (lf 1130534364192292972) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 57727112241161) (lf 16107724912) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214667) (lf 864785691690139692) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388489) (lf 1117004865827618892) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 8560262102494514708488) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 118757188632596) (lf 2617368583)) (node (lf 101716973740181) (lf 9371756723147742019612) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 9298077843139431333934) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584211025) (lf 1130511267736879112) (lf 7584211025) (lf 7584211025))) (node (node (lf 122893) (lf 918841537910636588) (lf 127556637229126) (lf 122893)) (node (lf 8389107765) (lf 819750793317302312) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 139650057355316) (lf 6241755165) (lf 6241755165)) (node (lf 136905775308983) (lf 1130534359494672422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122058542596238) (lf 12885450816) (lf 122058542596238) (lf 122058542596238)) (node (lf 57729259987013) (lf 16643981352) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 12885540928) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 6124958618387998687240) (lf 3187075) (lf 3187075))) (node (node (lf 7315234853) (lf 1144031966183538774) (lf 7315234853) (lf 7315234853)) (node (lf 114912724082829) (lf 9298077842039919706156) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 9298167931624653324364) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 81373255860236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 900827138327379996) (lf 828753601907441700) (lf 1122313)) (node (lf 11437512784544503578662) (lf 9150485866255372320796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8191327264458147414166) (lf 8855401021365870575662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913395) (lf 1130531059214909452) (lf 7986913395) (lf 7986913395))) (node (node (lf 3556941843) (lf 878300895061114926) (lf 3556941843) (lf 3556941843)) (node (lf 1564855) (lf 1080962874132037672) (lf 1564855) (lf 1564855)) (node (lf 15101321431) (lf 105565330604086) (lf 15101321431) (lf 15101321431)) (node (lf 66528440393817) (lf 1130533261996294212) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88255274414894044227608610) (lf 1080973869248479299) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874249) (lf 6715398563727063498796) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 9150666030031676768320) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 828752500516749320) (lf 3277077) (lf 3277077))) (node (node (lf 7449468943) (lf 774704900767809564) (lf 7449468943) (lf 7449468943)) (node (lf 8707854107422429315212) (lf 8855401020266358947884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 1117010363385823310) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539291) (lf 8707800028486463782924) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335435) (lf 3309933) (lf 891813890819145742) (lf 1335435)) (node (lf 7583686697) (lf 774704903049543708) (lf 7583686697) (lf 7583686697)) (node (lf 62128917192781) (lf 7527091332868290822190) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856700463) (lf 138554572243056) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1946263563) (lf 100066497314856) (lf 13960151120) (lf 1946263563)) (node (lf 106115288719541) (lf 138548935098396) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687688) (lf 864790089736650804) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104933028021) (lf 1130511268542185492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905047) (lf 107214463942708) (lf 14429905047) (lf 14429905047)) (node (lf 97926681079912863791333380) (lf 1116998268757737512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 1008906378532208694) (lf 843877) (lf 843877)) (node (lf 1121530463204868280) (lf 1130531064315183192) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 127005338427527) (lf 117658683621454) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035209) (lf 9371756731943835041836) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 8855401035659521736776) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 8560172030501967134728) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 1044936278552674324) (lf 11074084997)) (node (lf 12282388627) (lf 9150368772665060474908) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 900815588220796974) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788374758) (lf 9372063005305799114848) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 918828891447050372) (lf 136350381572136) (lf 8560262135479863541828) (lf 918828891447050372)) (node (lf 1564851) (lf 810742494416699432) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 12080234548) (lf 1827027) (lf 1827027)) (node (lf 69826975260759) (lf 16845553686) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10478164998020038606868) (lf 963877534855512118) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 98531217821732469624815622) (lf 1117004865827602472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 9298276005921082507318) (lf 1925283) (lf 1925283)) (node (lf 2089087) (lf 1130538762373087342) (lf 2089087) (lf 2089087))) (node (node (lf 7046766601) (lf 16912769148) (lf 7046766601) (lf 7046766601)) (node (lf 15772246155) (lf 9298023798844391161900) (lf 15772246155) (lf 15772246155)) (node (lf 1117024664621465828) (lf 123158993305676) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506497) (lf 130851011411976) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 891813891356016662) (lf 4765048839)) (node (lf 134702322573461) (lf 7896026204447548293148) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 1008901980485697582) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584161873) (lf 1130534357481406472) (lf 7584161873) (lf 7584161873))) (node (node (lf 663565) (lf 13087637548) (lf 118761215164496) (lf 663565)) (node (lf 1564735) (lf 963865983540641832) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 9298122882434240004148) (lf 15101304989) (lf 15101304989)) (node (lf 140204310323415) (lf 138001864130628) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15033958556) (lf 1080971125838446656) (lf 15033958556) (lf 15033958556)) (node (lf 44535120453641) (lf 1080981565829988392) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1144019866924728384) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 8559928836122088685576) (lf 3318163) (lf 3318163))) (node (node (lf 95119232770189) (lf 1144037463741677664) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1008900880974069804) (lf 114912724033677) (lf 114912724033677)) (node (lf 59930564993069) (lf 9372026965513663807564) (lf 59930564993069) (lf 59930564993069)) (node (lf 3457357) (lf 828752500785184780) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598025) (lf 10469531676) (lf 114360215797796) (lf 598025)) (node (lf 101717107957927) (lf 8265060165114212745244) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 9150593962542034059310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 1130538755796418572) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931262867980292) (lf 918829992434565166) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2089151) (lf 864791188308672552) (lf 2089151) (lf 2089151)) (node (lf 1827031) (lf 9298023804341949300790) (lf 1827031) (lf 1827031)) (node (lf 1693419988264484952) (lf 13153894427) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 99517413499013) (lf 1144024269602144328) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 95669054717996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 9372062987713613070400) (lf 7986864231) (lf 7986864231)) (node (lf 3522841) (lf 7674593206973476683784) (lf 3522841) (lf 3522841))) (node (node (lf 131403384971431) (lf 864776894657396764) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 8855446056262632734764) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 1117015860944044110) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440993) (lf 127552744914956) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 9002677718788222386190) (lf 77978150488493595035746308)) (node (lf 855780147877691534) (lf 963856087935942684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929432590) (lf 9298239971626505338924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 1135043453861691470) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 109960357789828) (lf 1080971123422527516) (lf 12349390886) (lf 109960357789828)) (node (lf 135802102669479) (lf 10469621788) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 9372026949020989390894) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867123) (lf 138001058480142) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 98966516703378) (lf 1080959579020197934) (lf 98966516703378) (lf 98966516703378)) (node (lf 565315) (lf 963870381587218472) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 9371846809433940754486) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775456441) (lf 1130533262130511942) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026919682631049378) (lf 13690830915) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906183) (lf 9297942734051098345516) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 8855355999663247949896) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 891813890416492552) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3309935) (lf 12349194254) (lf 1089541)) (node (lf 7583834157) (lf 9297933718055750565916) (lf 7583834157) (lf 7583834157)) (node (lf 7584096337) (lf 9297978763947629002798) (lf 7584096337) (lf 7584096337)) (node (lf 69826438291503) (lf 9150593984532266614870) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5167751181) (lf 109964249595944) (lf 15839199340) (lf 5167751181)) (node (lf 1116998273120780468) (lf 9298122869240100470812) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778333) (lf 900818886755680308) (lf 778333) (lf 778333)) (node (lf 1135043461982863540) (lf 1130537656821645332) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5972877321) (lf 963869287243235380) (lf 5972877321) (lf 5972877321)) (node (lf 125907571875973) (lf 963880277192015912) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 136351656640566) (lf 1892581) (lf 1892581)) (node (lf 2089211) (lf 14496522328) (lf 2089211) (lf 2089211))) (node (node (lf 1035927981061849222) (lf 138551552344142) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262138234951729288) (lf 7896026213243641315372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 9298239987019668127816) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 8560181037701221892104) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 8560172037099036901396) (lf 11074183301)) (node (lf 64324987412517) (lf 7527082315773431414812) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771729391762) (lf 9371846805035894243374) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1144045712696983726) (lf 2056219) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3154239499) (lf 810742501865848876) (lf 8560226107782356140102) (lf 3154239499)) (node (lf 2056363) (lf 11543085096) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1135006070466002996) (lf 2056395) (lf 2056395)) (node (lf 136905775538391) (lf 138001058676774) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 120956816359564) (lf 1135014320695902262) (lf 120956816359564) (lf 120956816359564)) (node (lf 963880284776317062) (lf 123151745400872) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 918839882334961728) (lf 1876069) (lf 1876069)) (node (lf 115457101795695841518534718) (lf 5239505895649074839560) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15772000427) (lf 17047249022) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 9371846803936382615596) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 8265105227498765598796) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 7969633027961332547596) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 878296495806578716) (lf 12349259798) (lf 10134610055)) (node (lf 828761849185206420) (lf 7527136358968959959068) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415303) (lf 117659421818926) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 1130484879725854732) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 1116999921515298860) (lf 135253889826896) (lf 12013707411)) (node (lf 8523341879) (lf 864790088797028392) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 9298239976024551850036) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968363702) (lf 138004682702958) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 1117015860944044072) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 138551351017536) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 7674512142180183867400) (lf 3514795) (lf 3514795))) (node (node (lf 129753983303844) (lf 1144046259834699888) (lf 129753983303844) (lf 129753983303844)) (node (lf 121509793800333) (lf 117659287601196) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930162339885) (lf 15033172046) (lf 59930162339885) (lf 59930162339885)) (node (lf 3162451) (lf 972878683977744396) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 7969669057857863204878) (lf 1335429)) (node (lf 1071961176664227982) (lf 1134992876326158364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 9372080991117006307372) (lf 5436465229) (lf 5436465229)) (node (lf 8855504637150434525356) (lf 136353804124246) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 80396297311661228071944203) (lf 1135014318951071772) (lf 891820490707484740) (lf 80396297311661228071944203)) (node (lf 135801968320663) (lf 1116978477548552220) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 7527091336166825705524) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300533) (lf 1130533258372415502) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838659603) (lf 1144009973803499566) (lf 5838659603) (lf 5838659603)) (node (lf 1614019) (lf 1144014369366392872) (lf 1614019) (lf 1614019)) (node (lf 1585320401323098192) (lf 8265060179407863906358) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905641107641) (lf 16845946950) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1368103) (lf 1117004870861127756) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 810742496161595436) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 117661166649416) (lf 16577847527) (lf 16577847527)) (node (lf 3227941) (lf 1062950676256882696) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 114358739402766) (lf 2483134469)) (node (lf 925737) (lf 7084333436405832597532) (lf 925737) (lf 925737)) (node (lf 132506252353737) (lf 864786791201767470) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735787) (lf 9298239994716249522262) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835723) (lf 1597480) (lf 7674737355146901635140) (lf 112711552835723)) (node (lf 516157) (lf 9150666010240467468316) (lf 516157) (lf 516157)) (node (lf 778315) (lf 918833285265195060) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 1130511268676403222) (lf 2023543) (lf 2023543))) (node (node (lf 153937533648904) (lf 1144021519816441908) (lf 153937533648904) (lf 153937533648904)) (node (lf 1026930679425286276) (lf 1135017065582231592) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 9150548930943806783542) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675216444) (lf 1130537662458789992) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112241189) (lf 15033172035) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 9297978762848117375020) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 963882476215320652) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 8560226073697495678984) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3539325) (lf 9002947938064399990804) (lf 1105927)) (node (lf 11363716799950764785684) (lf 8855247889082935050268) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426915254295) (lf 8265060175009817395246) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584211053) (lf 1130485978969063432) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745222791) (lf 900827139401121836) (lf 8560262136579375169606) (lf 11745222791)) (node (lf 4362575901) (lf 1116987273641295912) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 131953475846196) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672183) (lf 1130522264866586662) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1564815) (lf 918841539252813888) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 14362001448) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 9150503900445091135552) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443547838) (lf 7969624018563054534664) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1417261) (lf 1135024764781297750) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 8265060173910305767468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 9371909871923351961676) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 7674512144379207122956) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 878300893853155356) (lf 114359276273686) (lf 13355901063)) (node (lf 1098979476296204436) (lf 7527172387765978988572) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804116164759) (lf 138550143057966) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507124957392) (lf 1130511268005314572) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 945853788350218387) (lf 1144008874291871788) (lf 135254426697816) (lf 945853788350218387)) (node (lf 1581247) (lf 12080021544) (lf 1581247) (lf 1581247)) (node (lf 6376054863) (lf 9372080995515052818484) (lf 6376054863) (lf 6376054863)) (node (lf 9372058511608756486326) (lf 1130512371275055172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 13423370312) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1144046255204073512) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 9298122889031309770816) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 828744803935240200) (lf 3408145) (lf 3408145))) (node (node (lf 1433647) (lf 1144050657881211000) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 138550008840236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 17046683726) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359067) (lf 7969876222341210996748) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 828753600431046670) (lf 1335431)) (node (lf 7583686701) (lf 7084324429206577840156) (lf 7583686701) (lf 7583686701)) (node (lf 6510223439) (lf 9150395804158429397038) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 138553498501216) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 107214061027368) (lf 13289062470) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 123155772080156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930391) (lf 9297978767246163886132) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641320629) (lf 1130485979774369812) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782145171) (lf 900818886352986164) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 963875879145439272) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 9371864823832450269238) (lf 15101305041) (lf 15101305041)) (node (lf 1121531563521802424) (lf 1130537660848177232) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88859811120685952352403462) (lf 639043) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 8855247897879028072492) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 138551887888456) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 7305793433487435923464) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 82473304375316) (lf 4630814725)) (node (lf 12282405043) (lf 7895990175650529263644) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 9150449847353957941294) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735727) (lf 9372081014206750490710) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552966797) (lf 123158389325864) (lf 8560226106682844512324) (lf 112711552966797)) (node (lf 516139) (lf 9372062967922403770396) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 9150503893848021368884) (lf 1810643) (lf 1810643)) (node (lf 69827109511255) (lf 1130533258909286422) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 963882476215304232) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892515) (lf 9371954895824997842998) (lf 1892515) (lf 1892515)) (node (lf 139105000128732) (lf 1130537662727225452) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2751766537) (lf 16644333688) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 105564659515436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899593) (lf 1135019264605536332) (lf 136904835899593) (lf 136904835899593)) (node (lf 3350935) (lf 118756383326216) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 134150351650836) (lf 4764852231)) (node (lf 134702591025331) (lf 7527091322972686172188) (lf 134702591025331) (lf 134702591025331)) (node (lf 103366625961301253300994070) (lf 9371864819434403758126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695761) (lf 1130522262853320712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 122889) (lf 107213927071788) (lf 8560262142076933308496) (lf 122889)) (node (lf 4094009373) (lf 864786790262095912) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 8265105214304626065460) (lf 8389369885) (lf 8389369885)) (node (lf 140204310421719) (lf 1130537658029604902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1581213) (lf 13087801408) (lf 1581213) (lf 1581213)) (node (lf 40136939708425) (lf 16912449576) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1080969471202017344) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 828740405888663560) (lf 3195139) (lf 3195139))) (node (node (lf 7315234829) (lf 1135030262339436640) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 9371864818334892130348) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930667) (lf 9371954907919625748556) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375433) (lf 828744804203675660) (lf 3375433) (lf 3375433)))) (node (node (node (lf 73735) (lf 918841536836894748) (lf 7969741127546529169444) (lf 73735)) (node (lf 11437512784544503578646) (lf 918820091125661724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 9150548926545760272430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 1130533258238197772) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329093) (lf 864786796906020910) (lf 1946329093) (lf 1946329093)) (node (lf 17114325175) (lf 1116991671687872552) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 7896071254737473241142) (lf 17114603743) (lf 17114603743)) (node (lf 66528440295513) (lf 1130534361507938372) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88255274378863047984037892) (lf 1080973874818842696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 7084333445201925619756) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 9298239982621621616704) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 7969732104954111623176) (lf 3375385) (lf 3375385))) (node (node (lf 61026049777679) (lf 783712100156768284) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 9150548925446248644652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 1135024762163740750) (lf 130307900154029) (lf 130307900154029)) (node (lf 3318163) (lf 114358605185036) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3162479) (lf 936849887092932622) (lf 1597579)) (node (lf 532527) (lf 94568469331996) (lf 532527) (lf 532527)) (node (lf 6510223437) (lf 819750794927980590) (lf 6510223437) (lf 6510223437)) (node (lf 69826438324303) (lf 139654083887216) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5167489035) (lf 107214597963816) (lf 1044953873154637912) (lf 5167489035)) (node (lf 136901614297269) (lf 139648446742556) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354476007638) (lf 105565196386356) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641205941) (lf 1130522263658627092) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118209782145159) (lf 12080021539) (lf 118209782145159) (lf 118209782145159)) (node (lf 11953940559313576148996) (lf 1135012667535654952) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876647) (lf 1080963973643878454) (lf 876647) (lf 876647)) (node (lf 2056315) (lf 1130533263338471512) (lf 2056315) (lf 2056315))) (node (node (lf 127005875298439) (lf 117660831105102) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906121) (lf 7084369473998944649260) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 9150548940839411433544) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457325) (lf 9002893888271801679880) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 1098979474081218580) (lf 13221568645)) (node (lf 16308953267) (lf 9297942725255005323292) (lf 16308953267) (lf 16308953267)) (node (lf 12470512451469747699730) (lf 109962840309806) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9372026984762366017710) (lf 9372081019704308629600) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 918828892453707914) (lf 138549404860456) (lf 8707836088069808390212) (lf 918828892453707914)) (node (lf 1564843) (lf 864785690750451752) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 963869282075787316) (lf 1827019) (lf 1827019)) (node (lf 69826975162455) (lf 1130494776941264932) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10478164998020038606860) (lf 1080971125167358006) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127008023060679) (lf 1135019264605519912) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 9372080996614564446262) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529118) (lf 16846274670) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1400875) (lf 16912449603) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 9371810775139363586092) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 131955086458956) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522881) (lf 135249057988616) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 131954482479139) (lf 936849887629803542) (lf 9597689991)) (node (lf 101716973625493) (lf 8264961085922410414108) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415315) (lf 1080959575597367342) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107241) (lf 1130537656016338952) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 663561) (lf 963864884028997667) (lf 127557308317776) (lf 663561)) (node (lf 4362592311) (lf 1008901980485435432) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 9371909858729212428340) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323383) (lf 138002669437008) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1335331) (lf 1116999922857476160) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 1117010363385823272) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 117660629778496) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 78074452492296) (lf 3350935) (lf 3350935))) (node (node (lf 130303739125925) (lf 1117024657037197347) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960662733) (lf 1080958476085739564) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930637) (lf 9298276018015710412876) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490125) (lf 90169349013516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4899282953) (lf 13087506460) (lf 8560262117887677497380) (lf 4899282953)) (node (lf 135802102669491) (lf 8855355975473992138780) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 9298167915131978907694) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 9395462156) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 107214061289518) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581121) (lf 900819985864507432) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 9371810780636921724982) (lf 2089183) (lf 2089183)) (node (lf 136905775554793) (lf 13154345028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229502117) (lf 112155421147203) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 7895990184446622285868) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 9372081002112122585152) (lf 7449927751) (lf 7449927751)) (node (lf 3375389) (lf 7969741112153366380552) (lf 3375389) (lf 3375389))) (node (node (lf 131403384971407) (lf 900805692213231644) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 9150593961442522431532) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 1135030259721961550) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473761) (lf 129751768203276) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 81373390077966) (lf 1106053)) (node (lf 1071961176664260774) (lf 1008892084880736284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 9372026947921477763116) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 1144050653250650190) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 109960357789828) (lf 1116982328255512604) (lf 114360350015526) (lf 109960357789828)) (node (lf 135802102669463) (lf 963856087936253980) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 9298276001523035996206) (lf 5973401673) (lf 5973401673)) (node (lf 68727329415221) (lf 1130512367651176462) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 98966046916740) (lf 1080971124630487086) (lf 98966046916740) (lf 98966046916740)) (node (lf 581699) (lf 1008906378532012072) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 918834384776822838) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775325369) (lf 1130534361642156102) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1026915284114751620) (lf 13691805772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 9371729710346070769708) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 13422411848) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 936849886690279432) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 7969885230639977381902) (lf 2483101701)) (node (lf 925741) (lf 9371720694350722990108) (lf 925741) (lf 925741)) (node (lf 123709085556937) (lf 9371765740242601426990) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438094895) (lf 9298167937122211463254) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 42334217805837) (lf 112155286634531) (lf 15973417070) (lf 42334217805837)) (node (lf 136351858475188) (lf 9371909845535072895004) (lf 136351858475188) (lf 136351858475188)) (node (lf 761939) (lf 109963242962996) (lf 761939) (lf 761939)) (node (lf 1117027414004498612) (lf 16845537300) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5972860937) (lf 1080971125033140276) (lf 5972860937) (lf 5972860937)) (node (lf 1026932878649893058) (lf 1008916274136809512) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925349) (lf 139650191573046) (lf 1925349) (lf 1925349)) (node (lf 2056435) (lf 16846094424) (lf 2056435) (lf 2056435))) (node (node (lf 8486322024707295297670) (lf 139651063988302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769480) (lf 8264961094718503436332) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487591464) (lf 9372026963314640552008) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 9002902895471056437256) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 7674737328758622568468) (lf 13221666949)) (node (lf 64324987297813) (lf 810733700068573212) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 918829986730311726) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 1130480481410842632) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 878300894926897196) (lf 9002947965552190685254) (lf 5301723147)) (node (lf 137451705614506) (lf 963864884028997672) (lf 137451705614506) (lf 137451705614506)) (node (lf 1126021967398977738) (lf 1144013269854961716) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905775538359) (lf 1130511269750145062) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237135) (lf 1144014371850010678) (lf 1237135) (lf 1237135)) (node (lf 1035937878814244998) (lf 131948912164904) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 112163071557696) (lf 7315726437) (lf 7315726437)) (node (lf 140204310388959) (lf 5460866824533992112136) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11745452171) (lf 1080981571400237142) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 918828887218683948) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 8855401037858544992332) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 78074720927756) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 783715955829489692) (lf 7674737329858134196246) (lf 11208351879)) (node (lf 1098979476296319140) (lf 105563585773596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 123156980039726) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 1130493675819008012) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 127557845188696) (lf 12013723795)) (node (lf 8523341871) (lf 900818886352863272) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 9372026952319524274228) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968232630) (lf 138005085356148) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1351843) (lf 109964249645128) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 1135030259721961512) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 139650862661696) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8559955857719852957704) (lf 3547567) (lf 3547567))) (node (node (lf 129753983303820) (lf 1135043456478969976) (lf 129753983303820) (lf 129753983303820)) (node (lf 130305886822541) (lf 123156845821996) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 16107044942) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359063) (lf 1044936278015803404) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 9076473702282449567758) (lf 1597573)) (node (lf 8781505959233624260750) (lf 1144000075715117084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 7527082325669036064814) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368015970476) (lf 139652339056726) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9597722763) (lf 1144021518205829148) (lf 13154844740) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 1134992876326469660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 100067638165556) (lf 8120967257) (lf 8120967257)) (node (lf 13724936103172250681444) (lf 1130537656418992142) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838921751) (lf 1144021519413788718) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 918839882200645672) (lf 1630403) (lf 1630403)) (node (lf 15101321433) (lf 8855355989767643299894) (lf 15101321433) (lf 15101321433)) (node (lf 136904835801273) (lf 1130522267685158992) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 30239724216359) (lf 1135019269370642508) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 98967589650476) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 123158724870216) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 1098979473275912200) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3342709) (lf 8781623034677966864398) (lf 4630618117)) (node (lf 925761) (lf 7527055294175667142684) (lf 925761) (lf 925761)) (node (lf 123159329734856) (lf 105564793733166) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192090799) (lf 9372026971011221946454) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95118293049477) (lf 117653515862051) (lf 8560181070686570725444) (lf 95118293049477)) (node (lf 499763) (lf 9298239962830412316700) (lf 499763) (lf 499763)) (node (lf 680011) (lf 112162266251316) (lf 680011) (lf 680011)) (node (lf 69827109511283) (lf 1130512368188047382) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 153937533632520) (lf 878307492667850806) (lf 153937533632520) (lf 153937533632520)) (node (lf 1026932878448541828) (lf 1144024264971190312) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925351) (lf 9298122883533751631926) (lf 1925351) (lf 1925351)) (node (lf 14020088513050138345532) (lf 1130538761970434152) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2751782921) (lf 15033983072) (lf 2751782921) (lf 2751782921)) (node (lf 5167996939) (lf 9371765739143089799212) (lf 5167996939) (lf 5167996939)) (node (lf 136904835915977) (lf 1008918473160114252) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 9002947931467330224136) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 114359142055956) (lf 2617319431)) (node (lf 11363716799950764670996) (lf 9150395794262824747036) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426781003847) (lf 8855355985369596788782) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856913489) (lf 1130494775062216712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95667109314694) (lf 918828887084204067) (lf 9076770970644182138950) (lf 95667109314694)) (node (lf 8389140541) (lf 1135001672419213352) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 136351522422836) (lf 6510321693) (lf 6510321693)) (node (lf 136905775440087) (lf 1130531060959739942) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1826959) (lf 107215269249088) (lf 1826959) (lf 1826959)) (node (lf 44535120453701) (lf 15033172008) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 9298077853035035983936) (lf 7852630117) (lf 7852630117)) (node (lf 1148555359906676926) (lf 76974940848136) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3020251173) (lf 1135024766928781398) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114897932) (lf 8855355984270085161004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 8855446073854818779212) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 7969660049559096819724) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 878301993364799516) (lf 118757322850326) (lf 13356032135)) (node (lf 1499191) (lf 109961632350236) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 139649654702126) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506990739664) (lf 1130517865075179532) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1220629) (lf 1144021519279570988) (lf 135255500439656) (lf 1220629)) (node (lf 17114341567) (lf 963869282075574312) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 7527136373262611120182) (lf 8523604055) (lf 8523604055)) (node (lf 2039929) (lf 1130522266879852612) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 963880282359513160) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 1144050653250650152) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 9371909865326282195008) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457297) (lf 7969669054559328321544) (lf 3457297) (lf 3457297))) (node (node (lf 3154436111) (lf 1144052854756982908) (lf 3154436111) (lf 3154436111)) (node (lf 8707800064226900869260) (lf 139649520484396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 1008923970718318670) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391835) (lf 107761535320076) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 8560036925811680657422) (lf 1597575)) (node (lf 4362461225) (lf 7379472334386467536924) (lf 4362461225) (lf 4362461225)) (node (lf 7583965263) (lf 9297969756748374245422) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 139653010145376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 909820592747806859) (lf 98966985670696) (lf 972891881070067792) (lf 909820592747806859)) (node (lf 9076653869361651826838) (lf 131951865233436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043081) (lf 9371765743541136310324) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664576181) (lf 1130494775867523092) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159239) (lf 918841538447507508) (lf 12282159239) (lf 12282159239)) (node (lf 11953940561512800755778) (lf 1008911876090232872) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15101272273) (lf 12214452278) (lf 15101272273) (lf 15101272273)) (node (lf 9187586568371679461560) (lf 1130538760359821392) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 100617059360903) (lf 1597518) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668971721) (lf 9150395803058917769260) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 139651399532616) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 7674728314962298044424) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 882806691967041556) (lf 9463472261)) (node (lf 12148170899) (lf 8264925057125391384604) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 9298023799943902789678) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 9298240000213807661152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 774704907278172292) (lf 131948911853603) (lf 9002947964452679057476) (lf 774704907278172292)) (node (lf 516123) (lf 9372080982320913285148) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 9298077846437966217268) (lf 1810635) (lf 1810635)) (node (lf 69827109511223) (lf 1130534358420930582) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478020865789331144716) (lf 13087719478) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 47834057990151) (lf 1008918473160097832) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 9298239977124063477814) (lf 1990891) (lf 1990891)) (node (lf 139105000063196) (lf 16846258284) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 7046766629) (lf 16643981379) (lf 7046766629) (lf 7046766629)) (node (lf 15772262603) (lf 8265006130714777223212) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 1144026463994495052) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 127552476479496) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 9076536757075279380502) (lf 2617434119)) (node (lf 99517816152213) (lf 819740899323330588) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 11677581358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194665) (lf 1130531058946473992) (lf 7584194665) (lf 7584194665))) (node (node (lf 663567) (lf 11544059948) (lf 8707836094666878156880) (lf 663567)) (node (lf 8389107757) (lf 900815587817930792) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 8855401024664405458996) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 1130538757541249062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843357) (lf 963877535526600768) (lf 1843357) (lf 1843357)) (node (lf 48933703852103) (lf 17046683688) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 1116998268757852224) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 7674485120582419595272) (lf 3219847) (lf 3219847))) (node (node (lf 59926403915789) (lf 1135030264486920288) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 11543363628) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478797) (lf 9150666036628746534988) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162443) (lf 7674521151578461880332) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73733) (lf 107212853329948) (lf 1044936279626416164) (lf 73733)) (node (lf 11437512780695877238806) (lf 112160655638556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 9298122879135705120814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662547) (lf 1130534357749841932) (lf 16443662547) (lf 16443662547))) (node (node (lf 3557007381) (lf 878307492130979886) (lf 3557007381) (lf 3557007381)) (node (lf 1564847) (lf 1135006070465789992) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 8855301946572114755638) (lf 1843423) (lf 1843423)) (node (lf 66528306077785) (lf 1130537660042870852) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88255274414891845003001860) (lf 1135017065582231619) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135164195684672269221896) (lf 7527055302971760164908) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 9372026958916594040896) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 90169080578056) (lf 3408153) (lf 3408153))) (node (node (lf 91277957943849737030778894) (lf 810733698323644444) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806791) (lf 9298122878036193493036) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091621) (lf 1144031961552699470) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375457) (lf 8707836057283482812428) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 972878684111962126) (lf 1335443)) (node (lf 925743) (lf 7895981168451274506268) (lf 925743) (lf 925743)) (node (lf 7583965261) (lf 100067235512366) (lf 7583965261) (lf 7583965261)) (node (lf 69826438324271) (lf 139654620758136) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1946263557) (lf 105564055535656) (lf 1108004267937939544) (lf 1946263557)) (node (lf 136902151184567) (lf 8265105201110486532124) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006221000) (lf 8855301945472603127860) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664461493) (lf 1130531059751780372) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870385950048390) (lf 12080930868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940561512599404548) (lf 1144019866924613672) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942183) (lf 1135007169977630774) (lf 942183) (lf 942183)) (node (lf 1024123) (lf 1130534362850115672) (lf 1024123) (lf 1024123))) (node (node (lf 819750800901554310) (lf 131954482479182) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262142083443769540) (lf 7527091331768779194412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 9150593976835685220424) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359023) (lf 107761266884616) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 12349243412) (lf 10000375941)) (node (lf 16308920467) (lf 9371729701549977747484) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 7896107279136445759534) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 9298276037806919712880) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7527046286980775231620) (lf 138551552344104) (lf 118760409858116) (lf 7527046286980775231620)) (node (lf 2056383) (lf 900814488306286632) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 1008905279020580916) (lf 2056415) (lf 2056415)) (node (lf 69826975031351) (lf 1130531060825522212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10537312397) (lf 1116992774085738550) (lf 10537312397) (lf 10537312397)) (node (lf 118210990497927) (lf 1144026463994478632) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 900825483825446976) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902529086) (lf 1130538762775740532) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3154485291) (lf 16913031292) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 7527172396562072010796) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 136353133035596) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 5460875833932270125068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 136350381572163) (lf 972878684648833046) (lf 10134560903)) (node (lf 134702591025317) (lf 9150404801462079504412) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1116988373153202222) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107217) (lf 1130538755527983112) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1225023080049508360) (lf 1080958479508570156) (lf 129756331606096) (lf 1225023080049508360)) (node (lf 4362592303) (lf 1116988373152940072) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 9150593965840568942644) (lf 14832738461) (lf 14832738461)) (node (lf 140204310192311) (lf 138003206307928) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 1135024762163740712) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 123158187999296) (lf 15638241477) (lf 15638241477)) (node (lf 3416479) (lf 828743704423596040) (lf 3416479) (lf 3416479))) (node (node (lf 130303739125901) (lf 1117024662070427760) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 1116987273641574444) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930605) (lf 9372062994310682837068) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539277) (lf 882806691430170636) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4899282953) (lf 963877533110681628) (lf 118758262374436) (lf 4899282953)) (node (lf 105015777091751) (lf 9150503880653881835548) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 9371954891426951331886) (lf 53332287348809) (lf 53332287348809)) (node (lf 16309182643) (lf 16845471756) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 11677491246) (lf 99516339626117) (lf 99516339626117)) (node (lf 175926223028284) (lf 918834384642424872) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 109963377180726) (lf 1843297) (lf 1843297)) (node (lf 136905775554777) (lf 16845930564) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 125905692565637) (lf 112163272900684) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 8264925065921484406828) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927719) (lf 918844280381472840) (lf 7449927719) (lf 7449927719)) (node (lf 3391773) (lf 8560036922513145774088) (lf 3391773) (lf 3391773))) (node (node (lf 131404458746023) (lf 918820090991149084) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 9298167914032467279916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 1144037459110920270) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490145) (lf 135249326424076) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p34562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453a92ec79b0a461ed440751f980da47e292dc30f00da11bc1a4518f89d6463a418c5550d2120864188820a4b307542a883c72481495e01e80828f5b21443d682b88b7316242dc52558cea1b8a929c57d07fa0ce2928c03901050d1e187858907120d1a927c169228549363698294a2ff05a48bf524b8da611da196c30d0659492601c8080a48f130425e8470a48b00dc0405243806e020a919c395246548f618680432479094e12982c6a48317142f451f98b120c3c1c291f8a47f0c1c1388297243e484e90987d0a47b0f9c19543e587ca0f5426345b98abe16e291dc469023d48e60f680cea46f04fc01f80b8a46b1b0c2a1483f80a2486a403c83f100e148a3e4c16903491d6e3ad87c8a467157c2df5231811e033a2dcc37b0b7148be14281a4a45b0c14014831ca457171c31f52298cba161431f5227888e4896137811ea4134824304522383920b1a910c029240d487e0b08583032548762c59186a4370c1c2c084490675486609f8007242f004c08152158f861f3a909c7f50f31483e3e8920f0b3d484625e83ea88c714dc322445f88c6117c263520f8fea2052906d1b11021482e0f88190a41314dc3505207860a155418e51b78dca18dc2a14479861e0df48db447788ee12ec23c516180de4582902c6750ad2150a901c569237120161868804a40300fc09f91d8a3ef09c48fb42978b02114419d4295852a0aec14b51ff8aba1c242df51fd8aba1c2c2df51f782c247da8fdc74d0c8947e62338348a3ef15e402b8192a3eb19d438086e886870c3c1a151f3873a02228c0c069068d450e03791428d571b348c046a581c60402309c6ab0a521a92307c6130a4e183a3cec8270f3947c63458d64a3df15dc2d251ed811e02da8f5c5690d450a06140827d058d47a6178828e8dd7105c212841f1b5d05d60af802d03ae05d2373c6e70a621baa0d3c595034d479e1759154a3cb033c0e1808f03d1478e18684d7065d47862ee90dea3bf09d442a87a7906e1e9a8eec1e503d6070c05c51db8dca1b8c1468472a3b3023c05c51d78f9e20a641f8828a3ab05ac0e18022a3a707b431f51d1802a150a8e7c58306730c1c19c51cd860e016c19d51cb8f1e20ae411882aa39308d416351c782d216442a151c58b2201840d151c38b4647060c891bf8c8620428dec1c1040946ee20a8d88a3730c341c991b7807a0cb28dac5430e4e19ec26348438b0a16ea3afc8430ebe211e3fc8506906b211c37c87618ec220d218dc305063546ce3c491b1907a1f328d7c15f02e946b602f80828cef1c9c33b51ab860a152c1b2831a8cef19dc26351a98a960da42d251a781c6040a8d2c3ad09960f22060c4fd05f61d3a05ec0bd001203028d1c72509f21b7c3a651a18b6e10a4337519f85de1c94361874ca33b1c8435a873ca3370b5c2f3872e879f1ffc40087ba87970f2c25483cea3331c94177874e8e6f137439b51978826465630b90e082131c8c39a87370cea158c2a14105820a002c084408b82ce00ec2b5825f03110226045800701111d5e02383288eab00143ab8754a32717341de434b80da0d2a8c8c7250d861d3425d8680a31f14243a1918d909e1fda8c5c7fb0ef320dc3bc434b861e11bc2c9834aa3130be43a8518782d20a0c0d251858ca215cc2d351838a9a05d28c0c2f50e9545fe2c581a4a2fb08f4163517b846a0a428bcc047020d20b641e88108ea31c943a84345861e0d121f1c56507c60cba40ec83d10391d6e3ad882ca2ef1e2c40951758fea1f223c5c83f0f150d16233837f068945ce1c091718b1245a28b7c0e5058d1e4e0228263020d1d763ae8792a2db028c0528a20a2d70c3c1a25169861e0d1a8b3c58f0b2e081a8b0c30f22c1215e2b3860c8fc7215c3f151658b8e18ea8b1c725034e16442ca8750a2c3165c1a3515f8b2a06928aec169034d456e09a815a8fc31f8442887f6a2b319f437451578a6e1a8a8aac1c10415454e187834aa2a344fc284514f861e165c1a5514d82d2165c0d3514b89ae109c1f6514990a21f823b9c8230ee52066418881897f72fec71b860117fd2fee2fe860717f5451e26c91458e461cda3e1c83f0f85450e2cb81a48fcf21443f351418efe1fe23b1c7630fc544fe87d87f88fd720043f547e98ec21fa23c8c7c90fea1e4289ec7a3106e1e023a5c7250e9544ee3e1883f102530a617082e7185144e634582d30e5944de2e3860aa26b1e8c41b8846a267070410345c38a4a1b922e0c5c10a4a170a898c5310a6e18ea897c5250a4e18ea896c765109544ae04c85d3223944a62c686e4a2170b548855127909e2102892c72109e2185c39e511585a24452891c2af04e9448614c82c1041d447e0b5816d058d44760e081e6a23708bc88cc2231785445e39186070e7143f638f90fca22b1c7c26a868b0e59444e88082fea2231ee43bfc8450efd1e8642287a0a21f0c4418984c6a21b0944883510b89aa177c3975109846a441e0e082c6a20b04c426a813aa20703bc0955101a1f61ee287fc23304e943f626a872c900b15a419647bd8f12190e41e87948c83190429786428ecf1d9c3de47538ea620142914857904e215a3cfc8510f3d43ee42288428ed71dac427c851109d43e62918811107a201287bc84f10a21eda3b2c7650f091db63bf88450ed943d620990f389d21422286c3b707d5142e28684a50a15) (ReplayFast.packedGroup 6 0x2448c9531b8b9e072a98cc5370a4e1a9a975c54d0ae61944975802ca62f038c12e810688c30124196445b88c2116c26352738ae6193c1fb9272a417145c24d48278abe0e344134805808e2012413c043104d15fe2bf920aa62b04fc8f653138ac24c4612e8188a61f01b48b8530d8ab20c6a981c58926054c2e1db85d0a61308d4149530780d245c2982c70f072e1702981c38123014c062cb81a2a5ff196c1ac85a2a5fb111c28b84a0a4e749cc19c52fb863644ec2d1402d805a07448d752f98ad6062297bc23505e20a4a97ac4b308e94bce2929168a5e300ec04352ef8a4a061a976c561030d4bae3c588130b454ba63e5875d02ed4b9e02d858324154b9601d9108a24f449c3a152e388960d5c19d52e1807607aa3c8c559235e1e4493752df8ada062296ec39901114b6e0309244a5b315b40c3434780c60d1a96bc03b030548e601d80808f9b00d43e68176a3b715e48ed43f58af206cc0c843ef87de12dc1fa52258c8648e490f8019244946162c1805b03e20fdc8c252398b06016c321923903214b563008668a5a708042c8915ca30708048c15259a4b24692968c2f3052546ae2bb881310221f0c8d891ab081a0ce2933c05924cd404e80980d720f54b3e1748302a59b141c3d787f8a59707242a152c9a276146a963c0ed00454b16409859ea41f483c19c52c38a5e1822960d13b0b3d4afe24792bea33716348cd52bf890638aa95ed12f10854aee2c2855b0cba16ea95cc55d0b0e1bf42dd52b789ee146295ac4f709ae1462959c2f5058d4ac689886eca55f136439c52ad8a8e195490752ab8aca1822954c5470caa167a953c58f22a5476e2a5865b0b46204432191daa54b04fc08251a5805e4692951c1ef03214a8601e855f06554a7e2c387050b7d4a7601e8063010541de11b80ec8b5341dc0d890728b4f485419d451b8b52146c2d3529b9022167a94cc06322714a4e27e8152a50f0ee404b512185e244823ccc0050f3149a63e18318a4b344ec8e1523fa386152c019921390261f0c93752058aee0ce28edc05303de15e40c851c38a96168a8dbd213243d46961e191aaa33b1c6c33a8718a30b46148e7519ba2621b8a8c2c7d30f3606428c1c5910345458e2cb8348a27316241a440e9a21e03a2885c58d236d21462ca91da908b00fc943483d8af2470a41bc579230920ce0b49162904f0c34949482386ba49a2407c64d24b1203618692049017016c91f4297860e0a5a404c15f2305200638f919a8fff13bc8ce47f58812469209dc13102751cc638f873082e7057c0b9417982be05e20bbc15f02ed04f6098813c826f04c409b4139826204e218bc305062d0c661828318863f0c1418f419582c2065219dc307067506460b081908e7f1c8439f47458e421d123a0c7210e811cf6390873c8fe71c7c88547bf8e3e44e2396c71f0e591cbe38f872e8e871c843a1431d86d20c72046c7bf01191e1e3df87868ef71efc3bd47718f7e1dc23d8c8010f611fc640087fe8fbb20043ee40058fea00123e8c7f50fa11f6e41387da8edf209c3b747a3906e1e8a3d7c8450f5d1d6642287588fb321143ec47b390a21eca3d2c8510f491fbe4118832887b20f421e43b5907a0ed2291c80f0a451fb640685228fcb202c29147d79012148a258c7f309611ece3f684b08f631fc425847af8fde12c221ec7e508790ed63eb83b485731ecc15c47698f620ae23acc7af057102363b4808c800b1d6400252978b1e0d0a929c05524a54a5602f9244a43f016c90f483f86be20fa8c0c30f230105d62a98174a39f016c8e751938622464a39bc7230e6d1d5e1868756868b01b41a243e3861a0f8a340c7270d01072e0b581ca8e931c943a4474d8e4a1d323a7c7250e9d068e0b481a2834305a40d043bd86220ef20c5c167031506260b38188830b059c0c2418782ce061a0cfc169033d0ca61868328865f0c3419745d18e52174239ac7230e691cce391873286930c3c1a4424182da0902222c3130889060e0b381828e731c8c39c50fd85b243f2195c30d06550c9e1868326851b01ac146525b8b26496a90ec06b2439468e17a91a281831c94060514d80de453288bc4dd222d4a4e1ed832aa523008c29981a2a51f191c31d527586d249d2946c6750dd9457e14391f4832715e40b0915f03254a2e3698716a513018c8b4431d80660c72943c13f250b040400c80b6a38706c48e1528380c648f62c79168a44f171c304482d807a0e7a3cac5770f2a20b48f751c58aca48f2884c05f01011e16178910883ff1e1415c88010f6506960308169238a16440fd81ff03491f3612181068f6b0184917479b8f6a1e6a3cac161060e1e543e68193244e0cea0d2c1a5238309ec1635185836205848c281f123814a0602e8082a4ff020493ec009019d470e0b081f10ca2470a8dfd1bf0b4549ee01e8393235949e608f800b0101462627c9188a4ef16342e38542a4eb00cc8d4913b0639457e8df85a4851b05a4146915ea4e748342d1527182d20a142ca81a0a45f05a4917431d860a152c18e5267860e499a074c677098e03a4222526f860a0c72936c70d093d49ae0b08192834f01ac0b4828d034d49a62a486f723dd49960b49264a4cf112c19d520b82c2482a8a1c169050a450a932c2832285498e0349152a4c3152c2b986510b4548be2ca922ea4bf077c163514f80de)) (q (ReplayFast.packedGroup 6 0x484aa31c37528c549ce1ac9272a87315e4a1c5407859e501aa04c2d528114bfe2bb92fea4b30d9492c51db86ca476a9ecc56927b14e6e173939aa8af1524a2b54558aae51529f8c40927e14f9e26e93e6a82b157ca0a536985a24da2975c1b725d54b8e02c92e28f2300d43c852a3806649ba21ec053254504ce185843c811b04cc04643b586120ed2a07c2d5281d4d5e1729356a8eb0b64a3a546180c65182986c03526194ce602d9338a82315aca08549386d64882a48c033240d4c860239320852f016414b548f87fa19342be81f30b8a18aaa32c25b28c9405e2b49016a5b3012496c548d89c21cd2950c3952541458e0379162a4ef0bbc8cc92770e99522e265841b0a11503e269940ea913133c168848f0a0e45049fe537d85b213543bf90fb02764df487e535789de4d5aa43c4f505ea1d32a42c4d7085614622edc5e10bb54f6619384df27b151be269946ea90713ac283548189ce133c283547f8c6a0302738ce71098d51f6241850aa8f7141ca3cd18d0e814cd627e9334a8ef1a6c3995377840e082c0479376a6c34d84133547589aa04f2a39c2bd0c02079a806c44920194e560239394a8e3181c39b546f814604f2a36c2f90c6a1d2aa35c44f0f5d48d63649234a8d30bec27e80c10e9a18c491a529385f64a4aa33c563283d484e2bb80290a9609e48f784890b4e49ba13cc029242509de13c82b304ed18a62e28628a8cb039499443f5809e0fd2a31c54b24421bdc96054618706490a3e6c78b0f99405e023832e9eb700d42ac926e9ea73d4c0dd81af202d3d4e7a981b11eb53d467a981a91ea13666248848f09123662a2fcadf043a2c6aa2ec4650dcd516e2e394598b1e18ea904c5632411515e2ba86f10b4951561238176a4e7016c9395453848e2bb28dfd1bf032151462a583691079513e2ac8035240e091c97451d38b06016c32191d30321513601a8559235d512e30080b8a3a3005c8e854498c1202cc3055447877e51162a5831aa2a34544397544180825102a21ce1f1bd2185c70c475b8eb620c2a20c56703c2061a919c587246550fe2c6863ea60b198c982543d8072040aa12c569284950ee01b80b8a873151c0d985a2a86f167c89d91a4a86b135416c872ea60301bc980543389aa1cbaa18d22f08e950be14c82a8a85b1e1c426872ea857156c2de54298d9611c2195c565007a0e3c19552298b8e48a2a13c6930e6950961c58326a2af455c305542380b620f2a10c0510675507e2e391c6a83b0c3418783a4a83715d437a85a4a83305ec0f1432b87b20caaa0bc52f0c2150561c8870f0b7d45d665780f714ed285e50b80a3177d206e40d9175063520963e88824a827074446980a310c9504612f8184a81f029c09e540d8bda17e42a1540b86260c3c23954098812132c053813d26964fc2a03c4cd280b444c397540389f61b4c08d8474a803138439a91450d264fba9ffc7290b9a131a9fec4cf26d14fee089811900454fe627587210262133c3d753f7894611da9fac1c704154fce186831107d54fc626593a4a7df17dc2f58542a1f31a5c34f85428bcb13ac9a8918d0a0d176e2f285db21f14fb627384eb1add4fae29885250d4d4fa61d483a10b12454a9f3c5fd07e54f9626793d4a6a30b949a853e3899e4f548a08506a7c3105427493df899e4f549eed1410a114f6e3b88802a7b315a4402832d27af02c40a244bd898212f423a53d585aa028409e53d3a16a3eb41aa90c4a7a30d9c1b28fb6a79f42e47cf8373218143e687c85a2a79b4c7426353cb89c245129e4c2f9278f1b2c106c4f90e99082610682bd04114f162fe83eaa78718d49e0c2f90e9d4efe2ca81a0a77b13343df53bb888203b29dcc4b508e94ede033819ea76b13e48cc53b38ace061a9bec0ef26f94ec6268872ea75f19f499b53ad906a43f29d5c56703094ea6366874ca6a313ac9a8480189a220029d3c6350d554e961d683cca7471a6c39a51e9832e47a29d0c5fb0bde150a9c3c4ef270d4e7e1708740a71313c49c4539da692115a41cc7f110714e6e30c8742a73308d41345397897a0fc29cac56506594e4e26c8734a26b0b4c89a872ca72313649ba538f8b2206829c6c63505f2081c033820aa717213c3a153898c2e1d0a9c3c6b50e814e160f193838ace06229c0c5d30e5d4dfe3df8a42a6fb1a0c134537b831e09ca9bcc3ad08054dde0338022a6eb17fc8a2537390961fc428152b18b1a4ac29b8c4810a154dbe27883ad26c94db62e981e6a6d7189c3a1536981ee04ea89ad13504994d9e87d87bea6cb1d0c3f18402a6c709ac9b0c2c103c94d7e2789352a6bb179c557535b8ec221529acc7b110b14d5e35f8740a6ab043c13a535385ca4d4635b8740848b08cc3d641d9848a07629a7d34b07914d3689785850b794d0e9a18128a6971f6c3c153498fd621623eec7dd10954d1e1de84c6a68b21243ed83cca6871dfc3bb534183c607143044183808a060a99fc561030900b62ac802ca67b158499dc03b030d4a661c49298a673160c0c8533781ca0902969c06725a54cd617d874ca66701a491e53318cc216f28c1c06723054cbe1218176a65b01040c3532ba42a473a230c56d08c14c4e02293128f9b15643e653298cf20902993c1a30f0a1f228c3c06b230d4c96022856b04c60622991c04306514c861bc832ca63f15b4024832ea63b) (q (ReplayFast.packedGroup 6 0x570e1778302a42f492401c9216ab831a7c3018732ab7f17fc3334139814604e2ac6c2d928dd50660dd81af2105441616c910484e756346af82ed04e54f0621f86c50d2a5452139c2732b1a357a993c4f927812c1e1cd808893b33edc0db8f7684e70554ada89d906064c9c14d82a1038209cc4ed819b0b165064583959980f239847db9107036e09447bb49db8382461ca7b87c92a06054c00b89db2b3212fcadec5c7298d56e669886b51a51566e09f81e2ab3356648e34b07960e2da2993c1c10e4a4b4c3c2932729ee01ac949538d86a63e824edc007002205f40f281e30c0a02e24ecd5b503820814066913304e60c0c150829b02aa5064acd89db271a27624edd133221a276c5b4559ba26656f4acd910d80f256e4730910cab3722d4459959aab7b1cec8978843160e557e03c8f8103623eda583cb07140e214c895c2d922552d8e11a828e93b71c940e088b5140e557c5b1817d0c0a07924ecc9db13b2566aa68c05f29a155de16c9576ab77048475355b99f0206a47bb554785b21354aa355b78cc20e82398c84d0e6156d65a7821918cd56ce06c8e7eab63077416355af81b203547e355ad81aa3a4aa25d44b03c555f603c957d1f011cfe427873eab57040c13255a78b2a019c0d155978b0e1b92222c445098d53a61739386a6870b649a1910496c70b6409a94e9225a2d8aacac257058d55d63d2877caa8705ec07f8264a4ff017493f4e37846a1b3414849d7815e565a4eac05f023d1e9e16c954284e756346b895950602569c0e0958d1ae2565414d82a11c7234cc5b389d713aa08b471b95892b3638f410391e71bfa0b9435b84f1031a493ca7c874110aa1e9c13b957504e6042c713823109f60b1c261847aab5300dc0f15419a8320202ad3cb67043231f2ad2c2eb06054d860be9360a4f3017c93c55a38016047aad0c199040d567e10582050b22567603087c8a8334914a0c559ba93218bc31994952b331c9ca855597827e02a4a878264ab2b56346b8959385da0c0aac8c0110171557e17c955eab1f0bdc88354998bf65262ac6c229169d562e05781e2ab130bdc31a92d32a05561e085815285271b4c08d8292ab0b0b0413255838922384aac0c4d1078a1cba94dc753253555fe0448f92a29b4efc8a6819f00d611daabecf77035a3edaabdc0791f25559611a953f0f0a1c9cab2557985ba0bfaabbd10521fa54160779504aaeb043c35f8276a397472c34841a789fa0bec0d35573846e038c1325551aaa234caab8c2c104d555be167872caadb1b7c3a8556b8d365232ab4c25f03c9526ea4d82c6aacf17fca3b5565846a1e1417887292941558e2c686ecaac303447c9555f8c7218dca85555d8c0207aaa34c0c10c5a51a2aadc41f1b8955668878108a5a70be431c82070b2a530a0d3c1a725a6530aaabc5fd0e6d555630081e4aaa70b34a37555196ce063c63e536b89e24daa583cb65160e4d7c5a2538d85ee070431a938d298648bc899485ba96a216aaa7d16108ed5536230954b896a13041f9554982da543aa36c1c105f218d4a3695030b2a44ca5b1cb6327622cdaaa3c72f225a51d2895d0fb0efe1354a3a912b0e5d55162599396aa8743ec3bf84d526fa51d439782c101324db2aa0c729038a0b1aa9fc17d0d3a099aa83c0b52a0d54f63569334aa7706f40f25539846e441aa9ac4d505b254d409d5517819a545a3eec8010fba52e29ebc0ff27ad54de94a8152aa6b44b487e553388524b52a98c17b23b154be8ee800723c954b633986f10eb554ae2fd94e6a937076ca4d552982fa0792a93c5fb02fa07a29e6c143016a4f32a92c06b0345548e3508268aa4303f407f8022a97313442f394b890670b0412b81e2834f069c419806725254b4e969883300d6054aa8fc10f0255547630294a4aa370b0496555198582099aa8bc0cb0045545611c86808eb71d6ca48551384ce09a40228186a32308e434a9190aa230fcc1c583f0a313134426a8a7a8d971b2c8c4550f846e008aa86c6370c720be4392950ba20e447c11c8542aa1316cc3374c31976e084c618542d85ae1354a1694a6aa0f137c0a255058d0609aaa5ec6dd2979540e10394f70415540602183a8a597447c96582c6a9ff08741118b7ea9fb010497654fb84462f9aa7cc067245d53de03387c8a9eb30c410c8b16a9e716dc33654f184720b1aa77c30d061e0e7aa76c5290a4a1ba2a4fd49f04d553ae163911f038a150aa74cb3728de281aa73c17d03d5539688791d4a9c702041d154e1874e0e7c01e9108a9bb4794a6e8069074d537e8849292a9bb01748f254db80860cbaa6cc019023d535e114821d15b919ee33d8542a9ab0f8421854d387520e7c0319152a9a3017494954cf838244340f154cd816a056aa65c0930395532699a943f0181531e0f294c584a20b1aa61c4fd0e915306348882b0fc952fe31c8542a97b1b5c2a154bb88624782a5cc0a5274b10349d2530b838a4c2aa5bc2dd222552d63b382fea96702d40f354b1816a4472a57c6cd266952b630a80c0a9570bcc16354a989820faa9d8c5dd2761529e26a93d4a94b0c842b754a38fe6135489693d4a943150c36381990521527e16081e8a93b095c0f446d180f204b2363c6c70da2150aa4dc13f04c94b4611a92d0a93305f4a4bc1c103c9525631786330a8546ae1a791aaa31f1c848c7521386a6) (ReplayFast.packedGroup 6 0x13342658d4eaa1f447ca8782c6add31fc428456e781aa035c7d556e5adca08641098abcadcb2dd41108ad4a67306c499c56e3891e358ab70c41d16414dee171937aadbf13342658dc0adbb051401184b501d95b6e13486752a4753fca9156d98fe2142ab6bc483091e383255cc223043a08a455c56d5891e1beab69c483091e35aab68d01f1f1203447f248398df220e428554d980225362b67c53d0a561a9ab44c2fb2bdd0a2e1458152a8670b643bf90fb28ea50cc04c9688ad9b134c9b4427b858e09ec10251378ab644dab65c56b0d455b2670a868b19955b1e2b586a885170a2c16355f185f61c94af856c585f652bc9e3811ead775a2cb5c428b85165aeab61c03723b15936004964cad8306240098529048119ee887867b098d5afe30196bd8d321ccaaf7c725223e57bab5dc0e72d7319f4120569589e20324b4a56b78ac61aa29add35b0df55ad62d783a49c2338441168b4ead67051499281e2abfb0b94afe56b181ee2a52b57c6e108ed5ab60828fd2ad5701140f156a981de05bc12456a7859e1cbab52c43f098d5a8e362843f08e15a863418710ad3f1b1436793a0a36b164c8da569d8d5a1be2b4dc491025d5a6630094b2ad2f01cc09656958c4e597ab49c53108c55a468979226ad1f1eb40b7953aad1b159c3044095812a0ef2b45c0190026033ab44c5d303d509161718244aa3f1224a8f44ab81ee0b440989685049212ac3b4513da27a4da2b43c2c702de08c4b42c2d101ee58a6b149368ac5f0b64b175683807e0402b40d12b0f7159fe33f8441048159f62ff96250e6559ee14f92ceac0b0b84b02444388861a02946c719251a1c6ab3cd67501b603747a75677a05a03547d856759fea03647d856739f6259c6827812120d959be00c800b017159b633c86a6acd708cc07b8248ac8f591c899566985925972afec4ef2bf9599e35a86f8a7630b4c9d85665a9ca4da2b31c1e7038a1912b30c2ed054e0c0ab2fc3ad081a100ab24c10f2c913f360828fccacbb0b8417f565b8f6e213c9c34799860e1e629f3c30d0622584c9f3565988623fd2b2bc6170e79595626993a4aca7174c0e987330d06093ab28d13d026d55b617a956cac9f16242a156398d0658e2b26c007019d56d617995b48ed31e8c3b4564b83fe04da3ccc05b0f324ce2942c03f25094c6e0fe931aac6b58d4b19564985ca1afc8ef9356ac8f1854356873ca2af158c8ab424d81ee0932144c289040959160e0911d2c870794b20c0412c7f15840c4563d8ba619bab1dc07901ee4d0ab1cc16f049558de2b081eaac6b1e1c4269114ac6713549b456318b1653dab17d58d225a4ec2b16c2e5271158ae30a9502a5bf012496f56298f021e8c12456278016004c040513589aa44d2398c4d505b21cc4a3a562583ce0794b11c04125f1588600d800d017156e6b1095b91a695886b108e3b0d7238a2b10c6b70d7e3892b0fc2e1271152fe31b94beab47585cad180baac3b18e4a61561ba34e5802b0cc269008a099aaf0c13f2bc1585e00880070175585637390aaaac33facab09024ac27007400780b684b309645f38221169d560eac18d8eac23129c22b560f838e02ac943560d81760512b03c38921294d4e17084f105fe43dc9a94bb7ac0e2edab05c5370a5e1ba28f4c11723d158262b1860aac0f088458b418181fe0604136560590b61d0ab01c16b02d2081ab00c26529fe061aaffc5670c1557f635f8744abf708d434e86952941488e3949222abf3045c0888022abef57d40358204a9e31c9ca7855f5841608142c887c8ab97572c918531b81264c6aaf9d245006e004405b55f1a23e53d627093cb29ea171c06055ef89ba1cdc2f894f4ab0f030cac355ed8d0a1d4a9ebc4df27ad57ae9249245028957a63bf93d4abcf19d42e186a0a6ab1ae49aa5349a692114aaf2c441098d578e3bc812a85270bcc14955e1a9fe4cb413255df90821cba9d4c2f5275153fe132856b04d10a461798290a95708d4a554c31a9fe30c2aeec2670ace544aaedc11b16c5576603c812eabaf017404055d5808647b2ae9c4fb02a5574627691490fce573e20184af08ad57362db871aab97001c8f65101a20243f2986c3c1261956d627d811b02a5566e2ca86e48e631e1c39855918ac615743325569821604aaaacc4fd221d54a62ff93caa9cb444417f549ba48a00dcac849db8296045c08894e484e716b4334425993b60964139949b0552056c179925ea6cb13c49b2549b8d3652340ad49d780ba01841024259aab207044ed82730e4655a40ad9107223e1e14270952904b60964a4d81450bfe17cca7a89d70a6618eca8149d78e461384a4d85f30382562ca9c951713ae43e40cd8204aad30bdcaac549baad2526caccc2c104b20792ab4c1eb04c60512a94c4e10e461ce4ab482c12a52566c136552984ae54a2ab4c2c703ba099aaacc9db29ad53d63919335018213f42c69558a9af535ca7a552983c205124edc2732b26276cada510d8e46531a4edc1c105d61c8cab485ff24be533c5a782eb053654a4886859113b544360e08205019a4914886552983820bac14d82a1040e479ca948067248a566292fc72309c252349e5826104aa497c0a255c984a256c2ae3c32f263e010c0f15569aad21ccaac5c17b2b15571629985390c7554a60e0858b2a52540aad4c17b2b5154a642192bb2a51)))) (q (q (ReplayFast.packedGroup 6 0x3b52bd1d4911d2e0974082813f01b239a2bd0c35329215e4e39387232f255e7e2c984650dc55e7637b91a8af371ca439190f11cf60784aff57999dee1bdc77757978a960db491656cb8e4e1c8c12f870d2d955e56393872304be5b1abc9c25f2d955e4639482c5057e1c942c79333040a1912bc7c7270e4a1b8c372844704de46dab27c6b51e8546de8db85209df31ca4393830f2c9d3bb639484c5097e12e477c8eed061e46d2622cc450c2e310abc6c7252b895e2e23286ecaf13151c32485a0af0f185c79e577f9e1a250677f83551cc124ee4a4893b0d6a2502bbeceab024a3b7abb7cecb00b63c02b11c58d0c895166394872702ce0c342b68542a3871ca43928ec51db615e493091c31dca191ca2c56079e66498477947bd8a96152477b443d8b0606a421e87bd2899523e0d8805b237d50ae0e991aea67b0a84ad252e3883617748a8528184ae4cda8e9c5790b4946fe2bc91be85130b0414451cd879e55e2883c2e1099a5dba853c619231d4296300866aa0f30b5c2ef9150905713649d1481b85de1d323e3c0290aa249ba3c8c25f2c451c0e88395410c7d1bf637e87031f5115fe2bf90cb21620d8c8684703a1620dac86846fd8dfa3ed41aa90be8dfb0d441af8f9e8aff15fc85f834f21b515fe19883572ef91476382851d0afe3e4c1ca80888aff147438280d91fd6209c06e909a8a3b1c1438190a10a3a3e4c06a9025024a051c83245218b06473228ec7050a3a3fac40d80db21351476382881b21365dfc37e908f006e147485290a9288241e401a92070f961d742aa87910afe14840bb457fa152510483c8035240e1f04321858702e24b6c84287c7214e46142bf909500ae4a6423790648f8f171c32e942b23a6581a3c8c7910a4306a496d90848a3b1c1440d909b2efe1bf4854908f0aaa1bbc32c83c1062e1f143e3881910564a042f485210d22090c28e963f20f1147637e87050e064284854908f0aaa5dfc40d909b07820c5c3e288190cb24a042f4851d0f8246c42c3879103524214146959d20ca1b4c9719786a50307340e9933d20f1206ebbf87050dfa42a484785552f02161c1cd85bd0cc6198485290a7101e4a047f5480f878e00bc40d880ea50300dca309281212a40949298825291d5dfe382908f0e0642842c3834d2efd5df685c8351219555ee3818705214255ec2af87052ef95e06bc0957aaf0700d40bc557baaf616d46a085b5164608acbc15787a5324252bc2c06124a15e0ebc085b50b62364242dc85b273d5ba627596e9273d5e0638187050abe16d4847858721425dfe1a8836b1f264a2484a44bb89761462bbdc421083a3612abdc7050b6a55ecbbd573f89d65cfaabdc0892af55dee0ac977aaefb3e4c1b5908eaef71c0c38285b50b624284ba98e10aef302247da577789ae484428c577589b60512bb9c4d50a0644fc87e564984665922bb8c4eb059e0b84a5a8508aedf0b3ca4194b5a96a200abb6c69b0e715dae247850aaed30bfcb6c87baaecf0bf4b765765879e5972bb1c2c905fd120627384810a0d5d86168813aaebf0b9ca3d4e37853a38da09cc4d30271484e0289212a3b706c48ed5189899a46229b5c2e726d551560189454a7fb0b449fe4443847e110a3cac05b0f2948960329224a6ef580c9bb5151899a4542baed5212a9209aabadc48d1a815d661728c18a9cb0b34a7253618aba4d82babc6d308e14e2e275938b0a0d5d162339744aeab0b8416f82dd184d5d4e2468b229f333e641b28fb2aea3123c2418bf4ae9f1334267888ca52305a494854e5a9ca04f2ba6c569065d5d2e8968800ae931dfca3a809903ce0b049be5747981a56345134f4b81aa034c06b8f4a9e8b037406d8f44ae8b01b41a44fc58022001c05b4f598b2e150a7a6cf4d1eb203647e254db87ce536aba1c28d08e15d062658b32a93f3e0c1a98f848653527c19456e7adce40aa7a6c0d301aa3d32b74d6e910b15cfea3c8508a7174e2c3fb573d84262ef2b9dc4eb273d5ce610e8223170d5cde0d481b51ef55c960b39724aa630794a9881e6ae6b138439c573387460c341908542ae630b848c7409381260b1ab97c2c1046a540ab96c07b02595bd61b690b2adc35bd4b70572b9ca206ec770572996de122c5975727859a04f2b92c16b03c95c8e2658d46ae43132c624571f899a26fab8ec5670c215b76a9095492db95b8621096e0a13b3e240dd909cae3715742b08266ae33157c1964d6b8d6e1afc6b55717a27e1cb2b8ac4cf099629daa4fc049293d5c4e35b8a5aae233d2406d8f86ae1f132c4c3570da1f21ce2a3dc4eb28f55c2e59f8b3b0bca2bfaa0cd4192e1606c47bc570ba8323e2a7bed54904d2099c0b395209eeb5c2c7be81a91ee95c2e0da81af20e95c2626f83eaae0f14b429d8610a677159c99d54178a4a505ab82c4cd099e132c5404d9d891e120c2468d9cae0713342678a9aae031dfca0756ffa18643541b08faaadfb159419354db8aca536a5dfc3c7177d5bee16782feadf3018c97852b38e4a08d495940ed828e03b2b7bd0a32dee06b40dc8f78adef3dcc0d99072adeb5bd4b7b81ad03723df2b7bcf75036641d2b7ad07d1f6606ac84456f3891e1234595549f8086011ca4f56f1a5d641eab77c5610aba47740f581e5007e55c26c9c48f091a364ab76c4ff02b55b96032806716c52ae655c96e4add7) (ReplayFast.packedGroup 6 0x111c76a85209c9b3c9cb658eb500b6307472692051dab3b543e74eb59daa1e5a726c05b1e4e5b2c3de8577183a065475a8e4d10263b563e189dc9d6b186c79e4e4d8e4a2c1c1cc8d8b1e7925c63928ef11d3e52443e08643236238342b885950b1a3b3c795805b0a42473c22389710dcd383639387250dc61b9422382850a423b3a6cdc7070632307444a825d0a4a0a9c14292dd1b36395cbdd8ece9b37398476c81b32f1d2c1e6cd85a292e309bc0ca86271053186c70e427980760974b13810680070c6419880030c8e3bac41482791e3638341d2427990523bac00186470b020c6460e96cb07323bfc13c8e571cba152c378859f102620443e191b12f420a5c725979f1c9909e60018eff06323cc42c08c1d0a9609e44b848299dd6000c79388291dfd25c63238c1d12e2167a414c85d0a96191c75a8b072d9616041838c1d105222547778e5d1c961bc496094909053152c60e85250ace461c3478e5d1e6a3b54916913b28711a3e2a586730de2167c40987c310525e5c93783170d1e5e9472c4eef80f22c8a75ac4bf0d5a130c198847b24153ac697283a49c1b00ec777854b0b0230740458f210de2167c40988110f8646c4bd082971d3a4c5c7584da79d1a3bcc02a854b241d2c1e01d83992359000e0018319183a1ca43928f311e7a3bfc2a58b071e6e195c320863b03da1644a478ed89b3739840d98ed892e325c440e4b078a96307439487230e4a51042b386091cfe0efc017831b0f82190c0698e932306190476c81ed2671000e42e86510006149442e8f2712e2160418c8c1d103a1ef42cf88131dd61f0c44a89dd9e823bfcbd08ea6912b0114988485d86323cc2001c85d000622544b8d6cb1dd522560b387270e52150c007818923a20c647988895183a19444ba83991cc1225618c881d112a194445c89df03660a7445bc7c91db1225618c80732e56194445c40038632159c0018f370c923cc2001c3190ad620742b385450b0230740018f290b3e20448d8829724a63ad40a38e8c80070c6442e856b103a15142c08307183a17140018ef11dee167c33988131022201c8d8816112e222dc14b8ec707323ab48c3972a80070c6442e856b103a30740018e19092e364240ecf310de23d02001c56b0a8a217418c8c1d1e6217142c083070e4a167c40891b1103a0a5c92980030ea619cc75c8e8f00ca225435d8da70c522db41cc81ed1cba068c0d98ed4912b366ca1083991cb9000e2c0859f10261f0c00189dd12e2511424c83bf086121762c086ad06320cc41838c1d097e130c78d8eef08e2152c42e85670ad63c7479086490b8a19cc378859f1026204440391b102c2277414b8ecd0e2e461c758485d8a96307439484c50e4e12fc25c87230e4a130c0b3854310ba3c74a2086091ce20efc0178651063627944e387c30d6a4b1242ec6490b8a21744f289c70d6a1aec94d4319af260e5c5838561183a2254bbe97b706323bbc7908e0d1d3a4c4c76f4e0d8b02014439294910f8246c414b833b1d625e345ab86b516a50c6644a8b07107e1f3c3e183192926049c76d93131d350c6658388952f260e5c356977d0ac25edc41f87cf0f86307477b80290f8e0c6470683bf2efd5df62b087290e4e059c2db85af0a86003cb1f84bf0662130c35684712efa11242288eb12f1a3ba41508edeaf1b06bc766921d1dbd5df64e3822d11612256bc98397160e1584394872702ce5ee42db85af0a864744007963f057e225438283032efa0a3477481af1d893ba645c822f1141225644a87c9053a3ba244ac2c5057e3b5c0d788b92f1a087c1038894af735e4c1cb84c30ac20cc439482c50e4e12fc15f872502ce3d0c2c388510a8616ec33082072f715eee0d7978eaf7322b410c89009c1b130c25f833108e23cd478e8e0d21e15ede39387230d413a8e79c93251d455ed675093251e69488677f92211e815e4e58397930ac24cc460e8729058a1c9c15f816700f222942a1858b040e5e2c76c57b3835e3b62bc9c56126623cf26c5cd8b0c36189c6d34d8b9b1618646c4578b83e22b5a583cb071cc1383637984491c195dfe39487230cc61822998c585266130769788c1d069a1184bbf52f38e1e128a1f5c4c509720fb4a2083eaa5e30d34044479982c21e6292ec6ef0de23b6cbc98ef6984f171432485e8983b30741a684611dfd30761878729058a131439384bf057e12e439282c302ce0c14bd7854b06da4bcc7ac91b50a8615c42c792f1009a01b403480630682393414c820f1c92393c72f8e5b04e207d40b08c21183a309c0ca861d0d764972978d7af06da0d349788e60a5e75ebc1b4836d069a15ac2b385250a960c1415f82c323024bcc026806d00de018c7268e4f1caa396472e8e490af25e4472d85c503ea5ecc72f96c7051e5e2abd9c1610ce609c429197b18f360652bd7cf312f5b059c2b08ef8af57458414c578b8e4e1c942c9978aaf53051c7474f598e521c9c1878f58af4f1334bb855ff8e521c8caff860903c20efc723802f28895e962eb8003100d5e8e39387250b2a1b8abcfc045262d4b261b692c91d9a5b2c76a96c71dae515c40987c32f455b1e39387250e0e5e7a964c30f06da1ca426284bf0972059cb638ed7236a159c2b58ed11daa195ca4986f725915b1e1b6854b00521c9c39185750dea506c93a88131d2e1f0c12e92072d8e)) (q (ReplayFast.packedGroup 6 0x511a329c003183a0b1415f81671de63bd42b38f591dda3b1c103925d03e220dc56b804f0706394a310c30f183a1ca426284bf0972059c310960724c2159c7ac91b523863cecbca94571e711886408864310261f0c1878c1d0e52131425f84b902ce188479994410ace39dc7ac91b5005e3b4c79d91f71d6e0d1478f831d240e3a8a310c8130f86152c60e85730ca21884594837f0706194c2b38b3b2bfe0efc014831a8ca73c7472c831d28c65ed2310c6510ae60c3c60e8729058a131439384bf0972059c3108593236a4e842b581e71e6a518472c94631e3a0dfc59146219022190c310830f058a1c9c25f82bf0986059c9808597249e01bc7ac93a102fe45848a981e726ee0dfc08a84748c430b1415f8207183a3b640f883f515ae0e0c730451f8e521c8cb8e42798a9652443ad87c30a3e4b120b0c0610101000e3de827900060fac394872702ce18840b085610b0a47442a1800f25da194c16281e701ae3a4c8c197b3248a3982329c7290e46197430441619dfe05841e083c30ca63ca4a208e728ca73bfc0b083c31b36188477f81610d5e15dc1e086530c8e09e460e863d164206c41fc8ee31da2369c3da808b21e21bc479a465380060fac59d8d891e510586310800307d60cc460e81611676388479486530cb2361445383a29c4305843108d898d5e194e39482c5057e1c9431d86410b2208120b0c6211dfe000c1f58c1d02c23934a208e730ca61abc7314b218aee307474689dd0b2206ec7248e850f6a022c8c38e911d1e3a0437892ad052d1abe13c91830d5e06ec4538e4e8d5f06c413c465386620fe43578d7f0f9e0e8c3e1944500663a9c73f813f242d0586001866f1dfe191c60e81611e6215dc2a5943682c3000c1f585670c4209e43298ed9035e3b6413c81b11cae1bbc13c8c1d03623b8404588951e5a207474f81611e5d277674581b11d05194e3939183283e25fc1fc8e928c433cf40018eff07d60fdc4ee862116422cec794864f1b62000c1f58eff066227741fb8621183a2c8459d8f290c9e36241d183c31cea4b6c3294b3b8e521c8cb46462180060fac77f89dd07ee1ca4393872302ce2cec2b386110c42265c9d046219dfe51042b38e9504f2307471083c3037606c47358e471cd22254045803b0b2a188473c81891cf6090ca964e219dfe0fdca20800307d63a542a58331183a35fc1d18e7106361f0c7104e9581b639ca738c567288200cc0178e65112a39aa710c3f70afa30743e78339009a48e259dc00307d63bfc33289dd87ee1ca439381670ac227742a1897f07820f0c71049dd8ac20fdc39487230b1627743048b210ca70b1415f82070ca52c861e0864b1b61194e768865303e231724eec58b0ac2307439482c50e4e0afc0b386470b5a27741e083c31b363b4410381f1187527766d88d7f12fe16b42a148a780ba48e2357c05507f2481213cceff00060fac1838c1d0e521c9c391872502ce09e401989dd0aa239c42b087bd07822c8459e88a9114e2cfc18d85430f8215c42d785850b0e16b459d8b390c96175479d86af0ea539c64ee827900060fac60e87231ce215dc5aa8b330bba48fa738cf1107822cca726c0030cdd277600189dd1e31392e78e94411ce1277600183eb183a392c7268b23115a3a544ee8f289d2b1ca4393872302ce51042b38e730a8616b43044e4d87862cca725c27900060fac2bb8c1d1666107c91f4e219b363cda706cf35288239e213cc2790f7b000c78c42799d4e1ef41e083c304f227746cdd4411cfd27762b08c1d0e521c9c0b388ad0a86162c2c28ed1230a3cca13cc3c3078209e473594411dc521769228e7484f3000c1988c1d04f22c8a3dec00307d62cca13cc279074518861e083c306333a84a208e64832b16dca774003983a000c0ca885d0aee0c6499289710dde188490991a924ea204472591b1007615dc6cd46218632000c9928e9b0c42048c75646218632000c9928e9b25ca049c729431990ba15dc0ca800308fa0c641988c1d0f7a1884bcc85a5102246c49338ead08fa30747588b228c43000c23e885d0aee065418c8331183a277459183a5007609e431088230dee204493a91b11b37499c8848e948c4315dc752831d0f8246c431049dd800611f40ca83190662307459183a525ca11f419884bf098611cc5a6844b1d55065618c81951e6125c62b597b6832b06540dd8e608c7b06ec72c4195832a022c775419580060c640ca8ee104f23a7c97281231d65188693391091d7106560ca86210c7a30742bb800324ce1f3c3e1827913b918f60d88ec48c43065497281b11d51160e2248ed6832b018491c40039dd63c9cb658f4100063d0c7938319183a1c1c31e897102c2366c74f41619de215545838ecf00b6160c0b083070e461c94a4887c10c8646c47068521239e16342238f2b0dce09bc0ca86270c42387caf68e2092e31c1c58389711db12c1e39387250b2a0a1437249718c8e0634b6587bd0aee1c1c60e87251b363b5429084470dce09bc75a921f036625c472697a10f86204c5838399093d393696e8e5292e34b74725463d9e4e1c1c18c8c1d0e521c9c3928d9b12e215dc77786e30dca111c234826f050a3a5c02d8e4d0a4218f43e981ed2f613a5e7638e971d5252442d3c0590b4d3bbe2ca8ed90b1a165479396cb183a0c643838d9b12e21c94726826f0dce) (q (ReplayFast.packedGroup 6 0xc5e1a7932b2619060e2a681b725fd012601a926e8003012418b8edd0632060c02483171e1e000496f824328b215b496c8c1d04be225478a931f2a0e0c74788854906fa3c4c32892d50e460e54150829d16a2386c54b8d611a46085c16c95792d0231a21bec58f0b221634780976f06fa3c5a1cace1916a619440d88f130b223b2a18ec049062e0004230831928b21c942c285ad0b5e510c78943198306012418b8f0f0002516496f8edd04be3c5437b86f31e2e161c788431780024b6498f83db07b20b140f341838002060c1c584608307012478c406f85b2444ca1a40498632166c18b800125b251642b6830d0e521c9c25f84c308f2118498f91b9063a471c2ca865b2a6611c40248b4716b601bc1ca4049897e00042b6831708f246e42619459063a165423892d908c20c642cd931f0e520c3439391c72a66196c024818307d6382a037c3f700dd0fae1ca83f71e063c24226851a872b3c1c79d84491e3d060e18c80010ada0c5c23c91b9263e516418e85950e520c3439391c7097e130c238865b25b211842cd95331be21c947018183072a066468e86bf01b65e6a1cac21918b90c76000931f08c20c642cd92d9063a196ca998b5100024b6423083190b364c7c18e95330cb615b418b847903623b2476983f71bcd0c76000931f0ada0c5c8dc84790632060ca2c92df25b212fc39284c30b1a11c418e8f1d1d9a3c8c300865b03622d6c5b686b50d7e3b7c5b5829d16110c7625f80010ada0c5c23c91b9098651642c68471263e0c642cd81830ae24b6460e87270e460c7404587190d410c761ca8f350c020c721cac5490dee196c18e859f0c0220447828ed121e246c402d921a86fb19cc90d91d70d210c7632d8b511c1606c42c18ec886330c5c0c1800106320e5479494411d290c66044831781ba060c72c944101b6391a0c1c0dd1cc2000496c85d3058a079c25f82bf114e54da037c00101120df402483fb00dd00a679e83f71e19000e24791068003000406e80288003000c00097ad1e190006000875a80df575c74340018052101c1f5816700de060c0008e591ca651042b38b3b0c42391c7ac86470ae60c74727400180c6000418c862110ba000418c83170c421ca4799858f0a3e152c014840707d61c941e191a50f86204c94781670e4e1ca4187858f0a8615ac79a8063183a167c2bc85471da118861878029080e0fac394872702ce51042b38b3b1eb2150c32385710b1e39dc769831d8362496218cc30f0e521c9c0b38ef31dea159c2c78542800300a40008ef32882036c73640018ae600a43278c1d0a960c5c28f859f10261f0c8d28621063a000470693250631188626284bf0972130c7254001983a15cc014864f0a960c5c28f859f10261f0c8d2806302ce481c000885d2882159c7ac94511cd1147e1878029080e0fac39381670dde25c431086f70dea3cd479f8b3b0a3e164c9d04621861e1ca426284bf0972059c78e8f210ace1bc48da8f22862f018c01d8316830701bc1878029080e0fac39482c50e4e0afc0b38f291de251042b38e731eb2150c1e18ecf0b1e3cac10381f1189101be0c1806e8a8f059c7ac856b249e165c8a985471dbe1bdc9458dbe8a8f12fc261926528610c5e1c3808680df18842e9830f0052101c1f58c1d0e521c9c0b38e571cb6394c2a386550b1e0f042a1856b1cba192c03792a910261f0c18b406f9cae15e42ba8e4f1cbe01bc917972b0cde2ce2325c6f10dee397c72a96c71ca1188601481831ca60f041828e570ae6192c30a85d3080e0fac60e82c5057e1ef43348c4f16721884103972b00d248bcbca8e5f0d1e3972310cb390c2a0b1415f820b2602313c0f989dc8307018c91c40298eb65ebc77f8f190052060a28dd1091d5d060e0018f0d0ca63982014c75b00523c6431085470a363cf439487250b1e191431d81ed0c8e060c0dd8c1d2592013c8df451b80523c6428d837f0d5e3b9228dc30f00523c6431087290e4e059c3c885710a8615ac32b851b0f86196476f451b8b3601ccb958c1d1026146c76f86f71dcd1e462cd80732e5618842a38c1d0f221f0c40986570b451e461878c1d0e521c9c0b386591e3e163c2a1856b24411966a498edb1dbe3b9c18e93251d3100a678c875b0ca63c643ad85730c4219242a38c1d0052394c0dd85a31022190c32c8ec703063b6a32cc1f107e9060e25f84c30b2e493c0379265050a45a48a9837f08e900a678c875b0ae6188432485470ba630744078eeb0052391c3c88e5d03061f0c40992610b3e196437786f1160e397a0c1c3050ae63074903868f0002397c41e91431c9d00a660e8547101e0c3c2b986490ba60b0c2618167005206ec93088130f8651141df818300821e4406a88371d1e01a404792012f524b1a41bcc1d005251141df9463292220dc74e851706fe10ba41bcc1d16460dfc9008e888307307416281e7282239e4a488e6504ba060a3dec1ed03e24c04727475b80063c32310c0031e1a5eb43108f29288239cc06c86531cad188618787290e4e059c310858f0a86159c79b46afa2c25e4231ed20722765e72310c1670c4219647ac856722c20e0c31e4659836206ec727865387065be2310c6530c4219647999441267639dc06c8e5a8cb3307493088130f8619643578029005e3964a308e748d5f152c60e926e8cb330749d9851f004a) (ReplayFast.packedGroup 6 0x99c14e870f1e6222b43e481ad1db122de0008ec30042003c1218247020e3a9a325c30d1dfe00047618035061e3c34299801702ca02ec79392070f8226bc8d8848f090626e44d585210c9622da4b8c31106263d0426348d3acbe45243be48b589be02d41f9483d85ea38da41bc41d0a11147e085812102a6144606180de8817463428140bb817620dc205450186220c349e240bb8a02102c28f8165001e0c44189801d132e1444331842b12ca131c39182c5000225e40f288cd0176179c0528e748a0305944b8448b89b21c8c41e440b88162774205841f89b24ada205c40b0b3e0594469848b09ea146426b85390a5618244df841f116a140443a48b5882e478220fc00f003a02e443b897f0bba028c20f8ff289171c94245459f89b6167a2b6c991100223ba205c8d30ada059445a85390a6618ec4ce898f134a27c42059194933b22d428085390a6618ec0ab8b39111d234e0b28b208adb059445a85390a560c4418684d70afe0fb430580b511a625d44f1856d1109234e0b288b50afe14ac29c860b061a135c18883ed016a14cc31d88d3133a27c42b6888e933b2ce42b6899d13492ce643b899d882e465245ac5390a6618ec29588b50c12109c4ba896712f6185c79e848a916b122c29c85330c7622d4213897512ce5e1c4bd48b5933a25fc4cf88b51349267629c85330c762674590c9e30a02055c442499daf0e27c44c888b58bba3cda28fc99d061a0c3c28f839f116a109c29c852b09161c8c16280010c1207940ac815710e222141128864933b0c34187851f073e26744eec72309152676186830f0a3e0e7c21383a5003a04d4a1d851b131e028c73f848a8a3f0c3c00b800f132e101c245851f1e1a3c9c79880831cc201e4909499782ca4adc4b8c4d909b6234e4bc851b10e522d6187830d085a0e7a454c8a91316179c47048a98bba177c46948a7836e06a4844483b85d646f232ac30d0caa0d441ae90c08cab0c3c18690b106d2434a2a9c553285510f60e9843c82cb059432a47c5adb2212a3acc4f9098d1956186830f0df9122e18883130915194e18c88648c970c3c18997568b7b10944f14583882621da2bfc4d727e5146e2c1807f010f021c18783110626146c42e850f0a260d3c78684c68a37146c043830f1e4e0d44786451b861e0c4418683130afe122e28a8511098d021e187830d0a3e101c2bf830d0a1e144c77f910e810b0db49c6407f8b060d3400b800f010e02142c1807f1f620c3c245834f1f51122e1868f9e80ff02142c1830f061a16f403f87f90916142c1b3835b2161122e1b5851a80ff160c186877f21f6122ca3a94350132174c1f7807f115116f62c1807f1169122e1868655107642e223fc64b220905961a68164810b02144d7431fae96503a042c8ad080e1d6423f87f90efe51d487d9435220a0c3487e94a70a9e00ac1df8583069a14cc295830f002e003c03e80851f3e3ea418f83530f8a3edc40c85bd2662191c9208fba88ff160c26a850b0a1211f4245847f09ca13ac4dc89ab0ca627123acc583069a10ba0b2c017001e020a0b1c16302ca1d622c1c5830a0226ba42ec5170a1e144c78c910e907b13dc8874501801e04d400e896d0ada02e42808987107a028c2168ff4907b58bc4d94837861e005c007830d085a02041d0475b846a0a6c9be4653861e0c4ca1445838a0225b426a875b0b06261c280896d061a1fe43bf90fb28ea50d404c85d307de10a44d994a30ca5160e2c188370ff220ee3bf90fb28ea0f1ca1a48378a0225b426a875b8a161424274875b091e268a3c8c48f13bd1d6e272875a8d1f12b4284464f81464d3a2c1c64f0f221a3c280851f12da0b6426a89af130e1d6c2c185088c9f193c4b684290d1e140428f84d5135e265c4d990f50ff21dfc26a8135061a4da40ad908f0542248a3c8c311061a139428084d509661e4428487f921f650d42e9877f28ea02641f987bd8146261a3c8c5010a3e26ba327c5010c9d1d6e187831309ce13a4275899d134e125ca14468f8a021a3c327465389aa1d6c32985088eb71fe446d89b32256087c480468f861a140428f89af12da1a3c23e83990a163e7c3fc877f01b251d2347c9b9061a42fc280851f091e26ba28fc64f0a2a147a327c30d217115b6213856c8a0325b4280864f135d14062808409132d140628084d50eb61fe4347475b880e1d6a3bdc1d511a51d6e87d9435061a1dfca3a80990ba60fbc37bc41512fd1a3e23e85070ca713a44cb45018a02193e0078135003a101c2b680b9061a261c051864f1fdd140628089ae8adb135c2b64501880e0c3428086530ff21dfc87d865528ea50d404c85d307de261a280c407061a0c3c1cf859b07420c4c27285010d1e502c238810b0d5a1a442db8073025a1dec41d86fb13711a4621289b28d1f13a4273899c8cb3123c4dc465585b21dfc87d958128e9194e26a86530a0d106e32a897f0836267a32ac4090826262a329c407061a0c3c1cf848f137216dc4d990f5132d193e1e183c12a8d192e89694348c431a0c07795348b3f1c9427a910e8b071fe43bf946e8adb0c4418693f307da151e2e980992a8d147e1868eff0a22443a28dc30f061a0dc41af90ac88f300dca80427f84fe47021fbc5c70b96082a1f5c5250a5e18321cac0f714050df62a685a2863b16fcadb884286330b5c2ef84cd0e5d))))) (q (q (q (ReplayFast.packedGroup 6 0x101c03f831d0c2a39cc378d7311389195626597308b7b16f41ef86610de211f432a897f11422102465c961116f055444748a180fe39cc1ef8661080e0c7430a8017001e22844bd808128392286275918f0a120ab43fb87f9109e43ec39e872d0d5a5a82420c95f02aa2232378c5bd080e1bc4306851b12511ef6172918e8de321f40aa89548b7b0f7c32f93cb10fa16f4491460d933a4ff22dec07f07be197c9e58e4f080e0c742de93fd0f0e200c75185088b7b4f2c23e840f134e223c49684e91cd116ee1ef831d0a7214cc322440f89d639a203fc07f077e0f7c323830f06220c342dd8b4709be16f4b8483ed2172432c86e89cf0aee103ca20907a8b7b16ec1ef88b500fe05542de459f861e0c342cf45bd87be197c9e5831d0c2a16f430688ef04462582306c4cd231e0b844658221114116f6474822312bd16ee1ef8e851159167e03d8f9f0b7a3ea2207c54b006a06dc97d407f87be0c4418684070a0201fcb8488b70a36397a03fc40707be14042e9860100fe397c0aa859f116e1334207872e8b3f0f7c03f8e5f02aa0c74420884f0b3e10544d3459f8c2a13ac3a182e11cb5103e16782d7119501fe1ef865d0c02101c28084ff00fe0f7c18e89f111d213ac09a8407061e0c342078979073e11f49f1440f881e3a021efc987135e571474883de8a8342a485186f121550f7e2dd859f0a82571439283df08fa13f44c389af0c1a398c62787bd0ca710c486f460d8a161fe487d8e4b0c1a1374329897f1119194e485851b0ca5261eae28ea507bd183628587f90efe183446d8eaf281e261a757c2251109183643888cb281e25322ddd5c50a8216ec72545bd86a63eda2ddc5390a5616f4306459f82aa150429c852b115a16ec8a3859f0c1916eeae289af0b060f7c0aa88ad05de57bc25184310b75271e27485049317221428d89e2915313a49f147bd9152278c47485e1131d167e1ef85170f7915064c585412b8a167c39289c68a8357144c5895b0a8214e4299852b29ea182431f95c509fa1c9418993cd22393aae431851b117d16ee299852b061e005c007830d0b75262e755898b045a218a755c3df10ba571429c85330c7e3aac00e800f0172056c0e082f90e4a14ac0078ead83c60c0ca6781889d5751c44bf4ea9a98e0c0a4c5c3df08fa14e429988851d5226bc267851b13c618fc4cf84e90a0a1fe43ec947103822214007801d0172262c051936d27493aa642e83de9d4b144c72549d392761adc35c89d29d3f00040f249cf861e0c3485c90cb06a643724d5d3d1279d16ee2dd94e2934b0b540ea813c87bf273c43e8e9f135602ec4d785390a66146c752863f2b8a26949f088e91c960f7c1ee911c9d4b3a7c26e8e4b2b893a8e05d89af1d4313ac4e24e9f817610c44d54e9d93e2146c44749cf8a7214cc4e7863a9d37257cb9889f09cef000416281e4939f02ec39289ab138f10c427e8e62935702ec4d785330a560c3c18695c50b0639dc2dd839e92b70c4418684df016a0fb249bc5e128111ef629c852b06220c34b0983ed07de16f626e860a8b070c7427f8021002e0bec725895b295e4f1cb6281550b061374218801d001e02e443e89b3084a26ac2de810f126d16f63de8fd68b070c7417d8e4b0992256ca5784fd23324f1c01080172d8a206c356815502a6030c2c1851b128a273c2de80c30c2a139c2418505021e1fdcae889a48b071854442887f10de160c2738483021e14143fb95d110ed256e4aa822f05f64f1ca57831d138e256c49e831d0906139c72584c90a82141c40187672af22c8416689e329ea221274cc2c92af13a5e2678e689d2b4f749b44e91863a1a42747c43121b5242e28d888490d321a428d890a9d1b1094bbd4e8b86c23e5a5a3c311061a198432e9708863b0c7417e947f168d3a2616f82fe9d0f5c043fc4e85a8e24f9a741c4090a1127a6444851b13d13a0643b851b1349245e17d93c6918f245c463940f10d9366e43493fd11e523de9b387f8863b0c74450947f043223da18ec4fd0a6614ac1878021002e003c186801d233251fc99a80cf03464a4c88496c52b86366c0b2831d074a229447c896701923d4a73dc7f70a1539de0b2896c9ce71334265898e9ce30324b2f4e6bad9e391a734c5051ccb45049fe4e6389be443a72fc41510ed397615083029cb710544a746f7883a1bda72cc17104665a1272ac29b2b85394e07b812a9c9f133c26588749c9b16dc1534e4b8e4a5562724c5fd2795391e2ff87328a0313742804e378b6e507245ac311061a180445a47698d5a4c22124c769049138862ff94969a3b0b8468e4e0d8e121c347c54da785364b3a6cdc021002e0a1c91d4d8989ba4e8a134c69b04d13616a4f836106da423268ec2c92cb65972627c72309c2443a60ed11102752d1e480821d12a92cee85c83c71fe92ce611a829b04d12c861679578851f08d414d82e9051d27762db866e933b450428548cd90e6259405388cc932f5d94a41497f8a3626fa45bc415134915562aa910e915b26fc28d887c8c970b84a3d45558c960c3477f855500020b0c45688b71246099c4cb899d069a25fa4cec447061a3bfc0008ec3061e3c34299831300921f048d885211db22c1c8c3847a932f26e439289c50a6614f44d586e32c9d25fe1878f0d061a005c0078083128122b60008ec3058614cc00b88b71246) (ReplayFast.packedGroup 6 0x1e463c8816513651e4600b879110e205940ac807f086243823c8c16502b226bc03f8431232e22344d1461182b226bc212974f1d3a167c434401782aa005a299c40712b5005e0ac89af02ca106c00b86ef017e1a44299872310de1844442879113ca22d4267975f0bca241c3c2893c90df05644d78ea1017e269c43b848f099e39a4baf85e5123623f43c289328c2305644d78ea102ca1a4430884cf111e5dac8c696568c2305644d78ea102ca1a4428487f7109e44944e2453382b226bc20d8ea102ca1a4400b86ef2e9e3a744378e81091e14143fb884f2cae369c45a441b80fe0302010c2e911c9005e0ac89af0a66005c0b2807f0d5a530c17686ef091e236c010861110de13ec391910f09ba240420d850b0fee213c45688cd1389008614d917a802f008400b800f003a4a4246dc159135e22d4212976b0fee1fe4427877f11b6366c46188cd111d236e479892d119b13ac9cd48c3891e183245ac159135e059444289e5124e229627594888a671ab43778165017e05644d7807f0a66005c17591e703820c7434887c9114a22143c881470c1a239449348b18e460b1a452c0bf0a6614ac00b800f0f92051c472818903ca078c8ec8607045a3aaa436c4250b3f0b9c853431d85d644ca0b2d593002e003c040853310da59ec446915d063a14ac15081890b3e0594387957c82cb059471b821911f1167e00b800f0102230c44e88992c9222c445a859f119a229245ac4971c6d223605f967b00fe14cc17581c12a0521b60ac89af063a02fc00b800f11b622d40aa89e910de3a7424784eb0a0e1fdc3fc884f21f63a0420a936b10d20204436888d117e183403c890b125121b605f851b0f7e218c436807912170a6c7288784916b02fc0ac89af1ce622d4ba7483789d620da477c40b26a121be4f4974f1d3a123c2f2886f0a36251246dc0bf001e05542ff95570e6639ac8ee825f2b2502fe0aa80bf10ca088443140bf82b226bc26780bf0ff21dfc9ea88da817f05644d780bf080e01fc284850b09ca11f48cc8ea291cb0a6c984459f8b3e2292466c70f02c9232eaf487f88b5316a40db81a92105231e2db87188e970bbc3a548ad93ca277c9a8893c911313349b98318817f02fc188830d11120fb426f84dd1159203e38795928def3fd47d880d1205902fe0aa800f0dee14ac0c3907b001e007405f94131fe915462a8880e8def056437b89ae916f0b9c31380c926c922860e98f3691130554b09487f8ebe1cba43ac35906e63e52438c6190c2e23f2308c9d3127627b435f89ca87bf5cdc83d407f80fe26bc0ab83de8b7b143c6274555810e26ba29cc55512e10f7e03f89af0a72135c1ef842b0afe180418683112c260fb229cc5bd0a721bc22ddc1b5035206dc7bf453990ea16f403f89af017614e4295800f003a144c28780b910e2184488780a3061a16ec73a83c11cd921d62de807f135e02ec007801d0a26143c05c8871111a14e4295861110ca179c0528e75221d21c688782c50ef700040f146f190ea146c4c74655a0e606bc7b945bd80fe122c4d745bb8176145c05d8e6f0a26062e287910e80ff062c03f85bb099621fc4a645bb80fe062c30a85bd10e213acb98918f0a12253437887f70caa56d48a480c32cbe253a0d2c021001e0074270956b2a52041cb06418b8b7621c4187818b21960c3485c8f1900fe0f7c323800f003a07b40aa80b91fea2224ad2877b21be19744e790dd119a152ca4783a3034a421a3bdcff5061a2cec3bd488985d614ac00781c11d59065623e8165032a25b243fc8710b7a01fc30a970f2e6121c603f86f68b7b0f7c18e807f132221c41ef831d0b7a01fc0c5800f003a21fc7fa80b9026a232a43fc3df063a16f44b0807f1322028c45b48718812269a420c0d327e116f61ef856d863a0c4e11488c283170f7c18e85bd031613a44d3418b87be0c7403f85bd13220c4c4b0818b0cbe2104203861510e21fe4401877f21f61d9c2b6887f05be0b74487894903823a7c3c2487f92c221fc9e596fb1d3521feaa9888e8adb26442b688ef13e2503c9e5888e90e3101c28446f185c20b9449746558e4218543fb87f9109e45243a1873d056e0b844a68957129e0eb4a3583fe8b7b13ac390831300fe0f7c32f8841080e1854b98918f0a12253415b82e50fee1fe4497884f22921cf44a783ad08060ffc3d780c3089e56d44ab4313831601fc1ef865f10821984203831d0c2a369c18984eb231e142415682e50ff224c43bf815528de21ba189cda70a66005c00782ed02aa0c0c74e8733118602043e4825f2af9062e03f83df0cbe0c742de865505fa0c4c0c589f10a36232a189c6550b7a01fc1ef865f1082101c27585090ff21dfc189898d02aa22244f4940f1cd62392189c65502aa185403f840707be197c420918f09d614243fb884f0e7a1ffc35687f90efe0b94173830f001e0c4c00e8d9b01724474463948910de21fc27d811b08f519562de807f07be101c18e86150de219520c5c9910a56003c00e93cb1cd602fc447818b11de029c7fe81d31fb9210673993cb1c9d19564c6895d0caa27b2378c5bd07be197c203807f063a1854247850b0ff21dfc87d86f110824f2c7358e4f118e4da4b98888e8de325344b08911099613aca4487bf10e24f2c4af45bd87be197c203807f063a18542de88412796393c378484187be)) (q (ReplayFast.packedGroup 6 0x15342cd8727032247bc1be881d0ca2195c79e94671e6d06461b080011d86036473f80270aee204c408878b23622024a1081cd03a6111c06e8f3729b2568c1f08f1880a7064477f404f800206dc761402d80023b0c016804f1e6206b41e1404f805a0c3475383c51e863bac0008ec3057e1c8c39282c30b1247f47a0826b048e013c77f8cd319a2247c77c855b1e6e014c79391f90e1e333c35b97ab191d014e33985570de620c4667882f0b621d7466685df2f05013e0078ea700023b0c7a08247058609ac39487270abe247c2a1402d9dd6013c793802d00a63cc42c4941480a700b40278f27078a3d0c77580011d86166c2a6857500a6069475381f50f16204c0eb8f1906e63984901881d0cb616820ebceeb009e3c9c01680011d8615340d28ea703ea1e2c409878d10320f147a186af1e7a0c6c1ed81d71cfd0c6e2ba80011d8615342cd87290e46509440e85a12f12191c9558f3683af0004761854d077e0f6479b81d7184d0696016804f1e4e4c8429281a51cfe46040698e92834b00b43ab805307b63c641b98e6100c6490a029c0011d861534016804f1e4e0f147a18eeb098a12e402981a51d760c6c0fa8ea7264215943ab83f12432490c09f8e61020a009c997431b8f121e2c321881323ee515c76c8f4102d215a47ac41f580023b0c01887270e4605dca2a82431e821c348f541a5809e3c9c01683c51e863bac0008ec32e8a119c292926d26423d04753945722ee5152029c1a51cc2014c75d95bb005a013c79393210a4a1d5c8c083db1d26034473f4053809e0d14793402d809e3c9c1e28f431dfe00b40298e6103ea0d24798831b068a3aea18dc57500023b0c2ac80350a2e048475384a30dde169440987c30f160c6ca268177014a073412188451cfd0d2698195ac83eb014c73080dd1e31014e01680531e62069603180011d864a0c9218f3d25d639fa016ceff078a3d0c0008ec3034a3cc41b68e6100c6490c73f92890b2e3b64016878901a6190c74991f7028e3aea0d2ceff009e3c9c77580531cc20d9c78c851725e5014e2c4804f1e4e000476182c300c649448ff8ea704d6514c7a0404f878a3d0c25f82bf0586130c23e804f1dfe014c75d8475089a458c76c829904e234041b4836b1e624a647304053809e0f147a18053261e3cc2029c0011d863bfc01a8eeb0e4e1c8c2ba86f506d218f493a91a91e823a9c409826101c61f3401f96b70349013e1e280530b2e162479881f5009e0dd47308191807a46b2027c3c500a6165c2c481f51db2013c0c88e6083eb3d0c79886f51db211f425f82bf0586130c75d8475053211341388d2d02460f04388405388fa0f147a180011d8612fc26184171e621534029941b1022190c0fa8ebb08ea47dc8b18ed883eb0f147a184171e620004761854d00a6506c409878b032239840138809009e3b640b48f590aca2282027c0011d863d0c798854d2836204c3c5802702ee090c40886430aea11f4775804f024e49ac753826f100a011c352871102aa0a920c8c06d24ad014e1e28f43082e3cc437a857508fa3bac25f84c306ea0dbc7308f1900c648f4195918106923cf479b8e9308ea5e2493288111db2190c0fa80530321105e39487270abe47448b443c58b260f149448e60878b496c75d8eeb2d8e049479343c3a2c23b621e0c8051d4d0c4e39387252b2d0c4600781690e521c9c1ae83511e623bfc2c5855f0a8505d60008ec306ae0d741a88f191e623bfc413832b1cfe05d479b430f8b1a1c9c39291290dda111c19d835d0a3a3cc2186c0011d8606d40d48e612f0a3b620d2ceff1e6e000476182c5098a12e473f81e907e6075c5df4195882a43ca0c5c7470dc502ee88e92d8810f0e54576407f969e120c5a64029805201fc7f883c11fd901fe1e283c7216500a686b8ff7078642f200ec2cd2af1005e35a939e801f01fc1878017135e02ec00784db010e217400e89670a1e00a4887401d802e26bc00780bb09b616f405d84990a5614f4350818b097e14e2007c017135e02ec42e8017135e06542458407001e0c44186801d1d02105c20686f1229615fc05b86011315065600b89af032a069443989670a3610344bc896527224f9a0d2c0170aa906560ca89750822267a0cac4170846259a00bc86f10fa0c4c32c841b002e069411789b2802f106c00b89bf2e3e06541148ee8832b0c4c32c8583138a106c0ca84072ee10c4e00b831312a9106e00b8954862721bc189822910c50c4e189856d0626106c29943138626441c43294830a1626fcb878407084a14044d9486590ee313c39187f7109e0b849c3935110ca088c10e8229110a22743c28892910b13ec4814877845222fa432c2e110061d9c17f822905922262189c01706262552299c22f13c90c4e2998313083627b2189c58306251846214849a8a6726e429982230c22441c474461190de21940d288e1084a39ec4278610834b555c0d24533845e08a443b88850a66200c3b382e12df622fa442c86f10c521de43788632a5222e2299d4830a1614cc7394871899e520c1e7816490df13fc00b915a90d311447a147918ba64f2a0cac1950cb11a4617096fa8c232384b0f88d482cb0b34b2e401780fe005c05fc4fd2331005e00b816502b21a444d74017938a005c05f879102aa21a4a3889e9111a1842434c165017e221428d947113c5) (q (ReplayFast.packedGroup 6 0x1b8a290c04329b60cbc2b487388a37172404883bc801f003c7be4501801e5d7224fc00f29d5122e007970c890b003caa44423801e5b7220dc00f2a1d105e007952087eb003cafc43c5801e5a7a1e1c00f2bf50f0600794be86fb003ca8b4361801e54321a4c00f2a150d1600792ca8657003ca8d431b801e51a2189c00f2ac90c4600794bc861f003c9bb430d801e48d2161c00f283d0afe00793a0852f003ca504271801e5252123c00f0d8d07d6007927683e3003c9fd41d7801e50020e8c00f27dd06e6007940c835b003c87c41ab801e442a0d2c00f23a9064e00791c68213003c0844191801e150a011c00f0045063626684eb28f6141c156971682eb1334275887e82e700fc98a40e381c605cc5c585dd172905ce2f385df1965038e65b8b990bc2339202dc58b2b390166274948880a700040db81b11d79014626a94e4809f06dc0d48ece8093000402780491d81013e0e981d11ce901260ea8e66805b362c6228c3a804f00047618eeb005a3c340138f3100920c3475380531dfe15640718f2706a24a8c3e091b100b23b6402d85212436111c028804f1e850166775802d1e1a009c798804901c63c9c1868ea700023b0c0298eff0ab20d4495187c1236205cc730921d00b21ed475d88691b1905ce0008ec3035620fc76c8f430a3a2c1a071c0271e623bac3878049005a000476181a91db2016424f40538092009c7988eeb00023b0c02994150b1606a476c4053801e00b478680271e620124775855f253e3d0c1868ea700023b0c3948727097e130c79384710892014c4b785430b163b640d58e61007a46b40918eba80a73c9c0138f310abe00b4786835f1cc200f41964049804e3cc40168f0d1dd612fc261804901c61c14387805108e23c9c0c8835f06a2014c73040e38092009c798802d1e1a3bac25f87250986038c0ba81731e4e0d7c1ab8e611e324a8491985c116de5ca42158471090a38a20b9c0271e623bac0168f0d009205d42af84bf0e4a130c94f8f4302e63aec23d845116c105d60008ec3058a1c9477f834f06a23c64793930503ca3cdc0e98ad081c701240138f31005a3c3477584bf0986038c2c38313009e0a1c0c9847281c701240138f31005a3c3425f84c301c611c423d818d02e749ec730835b1e32209cad940e39e8605cc024802d1e1a05d40c880e2832750540c641919d763d0c15f82c306223b6414c8271160905d60b98049004e3cc40168f0d1dd6487476c8b5d0d6e487c3cb878b093e3c9c1af81751cc106368f9894082e7009c798802d1e1a111c0278f430892038e24f8f26809f1c9c39285870dc501260138f31005a3c347758725009e111c02880491db25e8c597964f16550146382870f1e8611247934049801e009c79880511e7a16140278447005a3c340008ec30e521c9c39288a3165e150c2a2855f1dfe01243cb921f04de1afc3768f4280a318540c682c5057e081cbc5404f804e3cc40168f0d1dd62c940278f3d0afa01443e9879b00b24b9c76c4059897e130c90e847b08e61c1c58340518a420cec76c8059243a3aea027c00f164a009c798802d1e1a3bac0008ec30e521c9c25f84c30b0a228c8fe85431e8215142af8eff289e3a9c02487cf0a423b6490e978508f655ec58340498f860122013c02d1e1a12fc26180271e4e0d740288f4308e211240278b2480a33bac0008ec300a206b40dc8ed90f6a3982028c0511e7a00b478680271e4e3bac0718b071db200b478680511e7a009c793835d00023b0c2a6942281c70d742bb80011d86153437787010b4a3d0440988110f1646c4a2a926724a63a9c75d8e9301c60a1c0328795023e3b6422387b528423982028c02d1e1a009c793835d0aee3bac0008ec30e4e12fc39284c302e63b642c8805110a20a143da87010dda39847a0844703725084906882282e70d740008ec30a9a06b402d81731e86506c906921a82e7016c0008ec3035a0d742bb854d0b1a5e3c37791d30326204413791b1061d009e0168f0d0aee0004761854d0b363bac16287270e461c9402780510e0e2c1c76c80271cc206441a983591dfe3c64901832b1e823cdc0f2865703a60694894826f243e1e5c321878b102205cc2d0868b17d906960008ec31e6e074c16281e51db20afc79e82070cce07c45c041919dd601443838b071db2013c0008ec30a9a00b4786978f0b1a508c79e40279dd601443838b071db2013c0168f0d0aee0004761854d004e0d84bc785250b1a3cf49398f1903224bf4a10419180023b0c39487230f9e1f443c5881510120df40e686470c92182c79b4051809e00b4786857700023b0c7a180891cc2009c1b080511d760a5c3e787d10f162054404822706f901460168f0d011239841b080011d86009c7a1804f0aee15342cd830702be1c8c39281911db201448f786ef103a075c13781a5243e46dc79b87970f361ad4358878b0a4636a42ec880880a30d8402885771022190c8d883f52842481422380c9244a3a4a0ebc02d1e1a0d840008ec3004e15dc2a6872503ae091c35c81f5284246cc8d74247a36e1ad468241f5839a166c40e86ef06c2000476180270aee1534183815f0e461ae435994210f9e1f443c58807102a05dc2ec837d04863cdc323915683af1c8c3928da90d6e340a0d2c7270e46158c3504191805a3c347758283001e0d842bb80011d86) (ReplayFast.packedGroup 6 0x7c16340498146551a00fc72500920874484801b859e1344a024015901214ec29a8169002a0c7431087250c76055440840158036003644f8169001a005403c8081003e06a47c0401f82ce3dda00dc80905fa059c0278135003e388400d401f809e04d417e801f02b5013e0f6853b0a6a14b40b4816b0a7e05b40b3815d10f25c940f180b50c12191c17b8207040a0d1432e80271d86013c7988ed9069a15340a391bf00ae3aea35ec2f9058d1a8e26994e48cab19540d481b51ef11886175911e82bb1c8c88f815d05ee18842cb8959043a2412310c80902d6059c2ff81e927961ed22cbc22f043e23d2029c4d90a31012617082df1219006e006801b0092014c41180b8809305ac0b3804903c6014a024c16b02ce078c024415d8e462072041c77f0ff21692037c2f32bb5007e4dd806f10f21af44dd801f02ba21e200fc01f00df01bc43c89bb0106165c48b89c0803f21e400f86bd1375007e43c801f0d5a188499a89c08c43165c4dd401f8dc621e44dd86a3059a003400f81030c421a0c4378f4305b6447a310c62101051e361118bee8eef4ee428c46e38d46020c380800d003e1dda351c52d001a007c29f86e30d4604043e9885120a91b8e006801f0dc61dde08186208dc714b429f86a080df20c403746bd905e1f4ca9a462182da059c135429180f63daa0aec16d02ce099c310826480df01bc04185350a7e0574376829d052105760378083003e00540ae811f10f205a40b386bd128627344f788bd0d7e043c82b81a920b11af604189c10b2f0b84166816d02ce135443795050b050a463c6808282bb05a414e829080df21e4166815d10fa1b8c170859710be279c4e484ef0aea0594037886f0f6e153c4278743273e171435e86bb29810a4614882948b2f1b8c17087770b2e27323bbc6e305c20b340b6816709aa168443785830d061a2c077826b12491b8e29f85350dc627bc4e889eb02d6059c11188ed0eee1dfc87d9475286a02642e981e88eef0b340b4816d0eee1ee417f82db0532042c244812d00f2230243ec879059a05b40b3887d13de251c4f582dd003a21bc3dc86830d161dfc495910501de09aa43ec2e102ca1edc427887d270e24e49af899a90fb27249ab893e89eb13d49e14877859e52dc3964481a27e1202439c4cd2add21be88082fe90d7123c2f248699f6a41bc090905290cb1334283485d8e0e4cd2404c85d1011218e215866e90bb088c46b48318e4a0bec88f4809809225423e9c809123d1e2620a89c68e3b13c4b02460b89c20512029c7d312b2089c464404985da217488f80530e3a1e24296853f0e461a8c29d800d0036009c0aa80b70092174c3059707285a10a443588311e2a036c73c485da23e014c38e878902aa14b429f87230d46003400d80b7111602844288e788f13014c296853f223e1c8c38e86a30f123d0238ed11f0e3a2174448471da23e014c0418303053e217438e87230e4a059c44b88bd118222cc44d82d3099a08cc1728e451d86073c0e987ad2bbd014e72e8303223e014c88f885d82d2059c76c81a91d85014e14d88bb113614fc39285350dca230435b8f42809f05a40b38053009e3afa428c9bb105f20bc48f483fa0ea06c483e483191161a2c443482f8d1626d2411c6072e492076176911e902b18240f44811801a05ac0b3801b28965c92404c0f710f10a460b48015003e05b4148811e8fa7088c11788de81070564041463d885a53ca041c91f0c7a020c4a88157122e1f4a402c7b902c91f4e4dd88790aea270231ec1570c791f4635f90fe8c7b020c4dd8879123e007c006810112a215d44e084d526d21dfc3dc8015003e52bc99a96c50c7a2c8449c463d81ee14d400a903f0e0e454c31e479b8f361f44823836720811f461aa835b20851e6e7b18f61069e3d92041c79b003e00340838499002a247c4b4808300f6055c43c87b501ee1f447a3479b82ae1e6a3e8c0a10146235ca3889828f3721e400f800d02021e6c48f47cd884e14623cdc79b0f6a05ac0b387cd0142028c0f188d08f9b003400a80810f6a03dc7e78f47024a3f240a380d51f7d1e6e3da84d9001a0054a38879b09ee14640ac842701061f3407b8f4700f6446c4a547cd8142235a3dac00d003602dca3896208f371364a42842b0bfa4e5a3cbc84d0f2b1d9cbb1478d801a007c0b681672b551e2e03d969a8f13238c462868b11cd1d3e21583ee8e8f17ac3a3874f096645123a3c2bd228a12dc2e8457f8db615fa37ac6350ea116262c492628de73d2c7a28f5701b23f0a378c425082a2f72363c0a50146289a359d05d207204847c342c384160b0c10246b1802257d2357d12b0ff11a96927831c8cb3082cb01837c8023004400380b88ca3134c05194e48c93181ca59464391a651ba31ed03520a6112c82445df8d92587218ac3ad081a1dbc3ed876301be0f242008073062a0cc41d245d980f604ba2e4c4830a0d0426084874c8b8311040898474801f0064009800e8b7b1b6c36a81908b4b120ca4045a185c2165e9c390f702c9160e1668c1d02c915fe27c87488aeb0b842b6c2c909aa59922abc4f509b21d34084874e8aab1cd4259874d223e0c3214bc52f053a08d42988525052d150ea1396bf228a17cc0c841098b1a45142e381088a7b1b34a43453980d245aa299c5c70b1e0642295c4990b6e1c42291c6e92566)))) (q (q (ReplayFast.packedGroup 6 0x1484274841d12f912c625889c28b3b12c429088bb117912c629084eb0faa133c18583090e4204c496688bd0a421f54267830b06121c8409884eb259a12c43c39369100a167417288c1124224d408d86d3004116763ea8521099e04c42ce89b1103a26522cec8df06160c2429087d527f2214c27587430c2a1d0435684cf0e4204c4966848d0ff2142420387b11096191c46d868321fa53cc2ce48df86160c2429087d527f21fe444348db8a421f54267830b06121c8409884eb259a1234258878726d2201423e87150e220a842db8914900b254c29087d506160c249fc880491b317dc39944b18faa1484267813106160c2439084eb09610d2e8a9834b00d24a4a3a4c723274651dc34d84b5096617dc2f58555061a0aec34087490c62074246bc6cf0d8a064246ac29b2b49234e1f5922a91a310fca8a47478c5a1d1a464c0ef0c15231627d81f102a51e5e3cb96a69183120c4d440ab815602c401148bf8aba156cb9a48bd891e26da45dc4831386013c4d4457f8c6215fa45cc2dd002922ce2748994915b110408980fd20ed22ae4c289a912a613e40064883803a056a43dc4e908011f5643d81550fa9120626684810f7d0c16182830b06123bf477d92cc8fab254c11488aa8c9f13f40064521803a26b2023c4e10a42182c0239017065e1594b9a45b98e1a1cd22cec97312c6555c4bb418f831e09da00ec01d116512460778b3886ef0c1418480a309a60f2200ec377003a25aa1bbc37709222654327801d082226142ce842b060a0c1c456459d932a10441bb86ef136216743ea8305060e439c86885b9217d1f5628b8305060e432c85c85b921b913b6349827086ef193c4c287d5117a007427b89b7092a055c4b59557137a0ddc17d89a9132a10442764377803a25ac27b89a9138621ec09884d5110624d417989a913862654277841106ed1f5645e84f70c9e52144c244ed89da0dde18583070612121c1bb87d522921f9c200958708a9193e00e896b02ae21ec20c864e86ef0c14183807b06ed22de29383bc915b42e4865807b253a3ec2441c72106160c24277935926ad2076390830b061213c4456401d803a10b445f88b3080e109c4c4864f02ae220a00ec4f7103a014c00e89bc903b0074459847d0932124c4db88b705c220744d448b7937a270c17d8556916b0abc9aa481d86160c1c27786b526924e1a00ec81d116a124c24c871f11660c2c184813109aa22dc4e189b713521c94b1a82231242236445c801c916f22dc4d4481d917622d446085b7103a2614051963d2a8d230645e88b2852708d414948bf845e22ca45ec22f1361007610e801d11fe1e1449a48bb916a22cc27b92b5130a193c1119553081a1dfc3c385190f72213425c821d1342007488a893511b223fc3c2892091731edc3d984ed132922de26a82e102620b3c38f830b061213bc3d987b705fd22d60ab887a916705644a9464f860a0c24aa984d30c9d1f3626b87cc915b4d649c448a7827e5aac083483f914e20fa451c1db02d5228612c801f15aa2c444468b1e913f0df40a9489d846a4cb4135489b838208ec0f2911d0082008a254c88d095222da44cc88722825b3244bc1c12c491296268883688a7129c25286b508a5224e034913891235b24709488f87b25bf22acc0350ab1223617384150c4e463a445c6012239221e2658836801b0bbc26e800c910b0a840824881889a112482d487f884a4f7a43ed05b20c6112482f4177994e03dc5374057a39605da006c00d00ad0426006810882bb00340ae4533801a14ca2dec00d0b79150e00685428aaf00342ab4297801a0a5a280c00d0a01122e006848a90f30034b994423801a108a33dc00d0cf5105e006841687eb00341fa43c5801a0f121e1c00d07850f0600683c086fb00341be431b801a0c6a189c00d06250c460068310861b003418642bf801a0afa138c00d04e1091e006824683eb00340fa41f1801a07c20ebc00d03ad074600681d0837300340dc41ad801a06b20d5c00d03552036006880c832300340c84023801a008a437c621030d15667ad855925d1219e7a881af036a404242fd3cf135643741b68fb090a313cc24a9484906b13ac4174831899a0652417c42520f1208e17b88b08b8f493cba143d38cda171c33741a38d6a4e1c244935a82cf05ec242415182ce008c0e381a525de068a049c23b2775019603280cf02a2024a048c09107a6464a40ec4f729092046266868b106a1efa404c25f25f11f4e0058007023d1ed657c8a0f16d22d84041c08327f91bd673290f48dc707ac96f83ee87870a741e14621800256c200bc4eb002d02161b2808485130aec14446098cba44da2e0c0392211165e27d85c08a9b0be437a400f8016003a29fc5592f0505a615e81688a370f5c28d453b8bea4c2a29ac383250509ee178827a87870bc41e14329adfa0ca2296c2bb2e5d0cae00095c886270a74189416d8ab64d820b5c001298905a6162832a82bb13e42de874c821313e4177805782124662027c2ef278d007e2668b5480370704b4c4015a96a141a006c809002a00340ae815500362424408821f13c1006e0b5816703c60264b9285d32a8e219c408821f110100364049725002a2024006801f05b6013c2e985ff0c020874484801b11f5007e00f804f843a165c482401f8ba617fc300801f043a23ea00fc16b02da) (q (ReplayFast.packedGroup 6 0x44cc105976300ce032c66d84172b16106c24284c301da0df2338c4a91be9151e099815a876b54e43c2811e826704cc7088133076a389c2a38155153d151e26a825919aa4da43c187870fb6213488a8e250a8e0704b3d8def1a5208ccb42816f03ca078c2e9860101324e946e2454784b233545f8967b16b2396469443b582660ed46384491ad2a1f8c9b543b584322d62099c8bb02660ed40aa947f0922151c33887bd1bc644ac3fc88308f7b08b450246719be213a44594547a8fe151c274888317c91246a3f84fd0e4a133417694af1036467c06083c12f0212440e0933d058e08c499b82412c4e19c41168b4c8ce32a845ad8cd700f203dcb4281b71ecd1246a3f88f505da382c2a384e91cba12422a3c671150d1246266882f0a12287c7328b90876b04cc45d849102aa0ed447a85470f7a44ac3fc88e28f7b4cf40e084cd05da2a9c5438aa1149613ac30b90f505a64b8c8a887bd0fee29e42e98a5b109e447473b829f224a02b405982c70d5a0fd411d88ab0529151e4728be4892304cc45d815510220ed626682ed076a124420a8df71be6205c275848f108d1246248854722561fe4418850b091e37ca2a3c81727c22e44b1a8bf4892312440e095a502d607942a381e28923133440b84e927c220c45fc8bf52ea21fe42f297730efe2e9434184912209205e4298df6876b13345538aa309d6123c1da85e511aa296a408c811102e10546f1481789d64cf426685090ff21dfc40b93df27fa44ac5c84817899a13ac28487f921f64cf452582d30e5e174c40b933d2cf6591452d86670c2a1ef240bca1f04422812408c811082a37da408caa7267a23ca321c63329a504ce45d813302aa190a364d13f2ed5190e3218c65043e382a338cdf129462f62321c643266a1ab433886c9099a2044b1a8cc8902337cc66c84e9082a5b5c73446c99546292c344c48f102119c699a86ad09fa466431886150c8e190c17686490a461b240e68e550dd219c463288e70d1210544764689803a123c9d686890a161fdc3fc87fb22921dfc87d87612b1a50d4b6a88ed09d203242018405076215dc2f488170ea6086445748ed84322d0a473c21916b91b2627e91990c5a4c6c0e592931caa5362291d4f10a4519264738a348c87055406084fd103652bc8cf87250c86192447086c929460bb4a1f85cf17ca236eaa0828b2d160902364c21f14691926639821916b5190e27e881b0d92467c18d85b10c86101c20a841d1b5a06e4337464398ca0bb4a5780c11cba0c6c2d8861509fa206c8cf88e705b204c436486ad099a1c7c32482bf0cde236c27480c90c8623b417188ff27fa08cc3be968f2d0923fe10c8aee91db342c64884291cd2123468048db997a346446d8b4291cf086450241339176239c099815511da31e410f8e2e91db23d427584cd11da14243fc88ff091e1794480859f1b4e3082480caa10eb634aa47fce2b0b3e31d2099c155026523e65ae85e516091d7e6e485e51a1504ce7078133082a107447f88f8876b133455183b5091e1d7a47fca8718b25b5c00e82e705b207342758647099a5d7c283938b02ea1fe4312861f21f61cb42a786732482205c4cc875291f3214c54348bd891e4f8a429c4eb17b25b5c9f1413389d6133428487f90efe43ec09983b527fa304c4468cbc876b214c5514133899a13ac28487f921f61dfc45e8133146a31d488290fd091e1794077868316723082099c1cd099a13ac28487f921f61dfc3fb884f0c8e1c7c173888d231e1d0430f8a8702625634a3a910521fa50d404d80f10a9e19cc2f48817076a04cc3d948bd89d622f451a93df16f922f626684eb111a22f49ef8bd8917b133445e48e791c2239c0aa88f891fb109420e8dc691f70b4c97148f991da23d62128e0a91db13344768aa711e7337473288e291db13ac28487f90efe23a42cf88ec91d3335c9fe8aa091cf1ec4470815511ce13ac4748407083a108447988f518961f5461f48f585ce23d42db866f0cda174c30a9127286923d610c8b2491e729e43ea8a7091d313ac26685090ff21dfc47488ed946a4ff460948e9899a13ac28487f9111a1dfc54393fd1991239e63c821916c1239644184eb154e528c71748e3899a20c446fc50909d637da45ec88d150d22ee45d88df117a38b2470c2ed1cb9237e27e93c318ee08645af48db84664ff4aba937a917b08b45af48bb917622f40aa8aa4917b230471a84eb099e22f474a8cda918310546fa48bd899e4cf4718848f0bca235469748bb917638d2254c415095122ee63b8155154a133c4468df49167133455092bf108f44ac42348ab832e008a441c82f1c15214e3df8a4a903b08d49be4805a1423e4c96e909a8fab18048d044e5891e133427247b18c922df41108ada8c93084c10c8ac68b3b0afc44d45218c4e10249b744b18c060f02073c0e7096113963af87be8513039c41d8289096301ac08f44138b1a1c8c915943f0e0651dc11a960a879f1024313973086ef104c30b973086970f3c348430b882641e2184c1c10c910c1e743948a860b164c1a5401d8faa007409a8882803b167429087d5099e0c2c184801d137a1c7c09888b325990076258859d06ee12c42ce87d50a42133c098801d06160c1c18492cd060a3c9478583790946013c24d437785fa14843ea84e709ca142c3fc87d906ee22aa272c4e5001a) (ReplayFast.packedGroup 6 0x6640f1911d24720afc21896748c935b8c152864910ee24a211fc4a91aa5000e11f86a700051a363cb822f0d191d7e21f86808007249c47c80030ebd251e23e86ad0c951a9ea46931909c21c8c27d86a7128b00644a1c441268d1a9ea4684e109f64f2c30185f30d4e19dc1de851b0012041c305423f847e22dc49dc7bb0fe224c60ca8930916f0b8411482ff05920b3c57b423f83820bdc27d872309c2523449d88b1265208fc00c84410d4e22dc26349419aae4d44678493f9bd612a4636493d9aa612a461748f3815223ca49dc1c105e2220ca4693cb0c061a9a49cc5ff223924d62478e1e9267123c6f44931910e36aa497ccf10f0a30b21e7d6df114a123c2f28d131a3e0f3c612492daf4e24ae20a841d1b5519261528ca10c261922494cd792dbe179467d487784861cac30986491ac5205e10e8c6e8f2f08746084795843a31b45908c1e8d1b0b2417084eb2dbe1e544c08d091892370443b87972c0a1a343438816924f5b7c3ca8c49106f12a46d5479585c220dc3ca8802924b07040f149239a8a22346154907910e351a481c415083a351247ec4cb1b8523e66628c17079e32da452cc87095238123afcc150952330a38ed73b10b21fc441b819516611b2e31a86ca8d6f2c44b4a8ad48c9332748f890a88ad71adc8ef9350882723a42ed87e30826391c2ff872305da0c0c32481c11c424434163856b2cd9192620988fd0fc623a42ed9471121a1d7c6d386490e3a10746e68cb1114a372238ec90d0fc6104c2ed88fd0ebe19246d3947111da1c723afc41311fa13fc47485db0fc6240424e82ed0606391c2ff890d28e223b4491875f1206443412f8e0f038607ac47c943b0022067c7ba4903883a240c28284eb1c1d1d7e3af8dcc91fb176c3f182ed0606391c2ff9471121a51fc99a80c10b1a457c31691f525260c442b5952e91d3176c20987e3121a5afc18d8e472ace24242ff947111da0bb4181870b0cde101c324871d9c1e13ac38e821918c91c7627f807f1cd22bba140c28122b1104e2ed84ff0826240424e947109fe1c7474744138bb61f8c20984ff28e21c7448689072b4a4cf444284311c1e13ac47e87f90efe23a4827822d010d241e27f871d11da382c707859f18c9104ea5787e305de176c39186c309fa4cd4060919f120e104c2e788da92472a8c52d886b154d2486285848f1c65240e3fb87f9109e1dfcb66890319b9247e82981211f69081e13f888304e2081a3a5c013000e041a186c30d0c621d2a48dc121207d245603c8ac69223070445380e5116123fe1e8843091fb23fc284471d8e3a23f4711490f882e20cc0e188b0921b05543f14901adae382247ac2710cd51f8e2ed88f50fc64e44480490b881a3fd2073c0e7040924262ff88971c8d241eb5f830c918323045514905a22e38842fe911d0082196497c490399b24d4464848f591ea24066ae822304522b1a47fc4cb1b7123de247887091eb1f8c2ed952902b51e463c893f091e702bc01146c3ad7e030499a86c3078123b626784cb14f1239e30185f3032123966b78d6b19e9238e89882408fc71f8c58a822d1ad1237e40c8bf891bb2374563822716b52376116822117e51fb62a787ec894b56348a084a491ab1fc40ca48c197ea4f846f948178c4a187c3f6c8172481001600287ec916723dc0ca4821899a142489f880090332fd435b8ba48fcb2a8cb898aa68faf1f5c05280a3143d1f5e5e580a114f11c76212955a8bb704cc2ed81591ada08a45af461d81125bda2edc1330fae1c742ed88470fca088c1df88dd17f20b840ab8a1f02ca1edc3dc884f21f650d487e8bd90a9e13c49c48743273e187431192410ce6205a3f2c22309ea08bc5f947d78e3a176c42387e5026518ae31588210fad1f963f2881905c2055c46082230ca22f2a40cc22317f11f9627a88b302ae2304a51962f17951c7609988470bb620643f282cf11aa18541148b610e3a2d0a46ac22f04522d6c21590a491071c9c8be47ef816a541c163928103d11f9627a87e28d831b043f787e49033176c42381331032055c11484f5140a220c3288b3490331f8c42345e98bd2205e40c87d68bb7205c423401d803a176a3ebc01d0fad1fb600e87ec900f007440347e5803a1f923a9c01d0ea5001600e80048eab00743aa48c18446287a45dc1c307e922ce1118bf2908f211c6ae4893912619b2457c55b2b4a07048f3831d0bde162ca7b81910e4e09fa455c4992b99212607b8cc8908f0564099476d8eda037a408c42d13b9196617b86010382526488e94f11cee02cc13895390cb119c606d8fc68b270e7c2c994d28a8f145c7da41339c1219c42a381331022211c20a841d109236b400d822317b1212620a821d18b1211e11182cf102e08a44238bd91062200c3b3947f2cba2fe2423c4cd01da51fc42488030ece211c441c2e116c1214e11d837c9093065446f4847aec62bba40bc21d04522b6a408c1330fc708bc705413382663572347c5e7014a212442587db0fe21a3c1e6458185c643fa11bc6230e7a16041ff40ed83820bdca4c94f12b1609c4105865901fa54e411b84c301d9003e9eb8235053a4e648f4800f082e0df4b0747bd816a5572338c547026635b4338822f1c5919c66b686711c6a0874a3f8c768ce319c463b88c105ee0b841118bf70382006c6e584cb110e5cc440186150ece))) (q (ReplayFast.packedGroup 6 0x227cab596df278200a40a6894100d20174033847708e61ab436784c3129a0b0424f817d2f0255f4450871d102d25360018029029a13124a0c003115a03fc014814d0def0694262c1e3012f0004aca4029800603fc06884fb02a60af44568149012e108c19782db2ad65b7c9e08029077613ac49881f10fee1ab442784770e860d0419f80630c2a474437b82bf0ba10eee4838d66805313ec0a982db098200a4239833f00c61bda014d6df09f613fc26084bd08e61ab41e2833f085e07c44838d512eb600a20f8c4eb28f224c204bc097097a0eec46b4149857a05f40f140d189fe000c456811b023205240a3830f01a225542518949098a051425b81f102f625044a6817b038203b410781e8929b189c40b89431ab630e4064902c92830e641c5804a8c4f5b7c2758931079e1fdc4a6884f0e8625043138c3526a230624abd5e30ff52556068830f028e254e24b84ff085e1e5c4a5d02d125b034c7fa4717a7a6021474590ac841f4824154826c81a30c3c4968145000622b408c8149028e252438b811b041e03441fec817126a356c4a58c3881a35b7c27f84eb12620f3c3fb89032dc625344278ff92066436c3a1894107fa03442178951a1a20e0c7da492d8006131645681190292051c18780ff034a07c42628833058d0f3e49683ce8f2b0b844a6471780060c3c45681190292051c4a48717028a12dc0f8811b09f6083c3ca894f902e359a4a5c0c92065083e456830f096e07c40bd84b5023613ec0e080ed03d2171cb48820e8f2b5b7c49887f7109e13ac27f8795120625343a086ad129610bcbad90da929b0b9cbac494b828a12d44a584708f2b5b7c49888030ece1e524a5d3c1067a252c34e8191038a562a4a5c17b04d60b04ac541f1823207c40d280968e2f4f044568119061e046c07f8417034a025c26283bb04a60b1ca32871711ae5e0438d4717a48e1c5c4a391709293182c07f948d034a096c458430f81520c3a37bc4ff086a3a3437b49478b5e16d40c840038006359c1148b569287105420e8db6924f16dc333490789f6205c44fc2f7113d1d7e12095408d83436c83681251f6119de2708723116207a412085f3087e4d1a32ac22f1bb5000e0019507016a51c432a86770d82053404981c10ebe0396072877b058d1d7e0e089068d83184c05a84fb09fe054c15d82bd05b60bdc49f88d50d5a1d7c360847d09464e2c30a853b120e110423d837f067a0de44a183ee920f229ca8346c1ab6a165c36048d589d651ec3a0893311aa2162360c2a52a0e02d408380392ac119de32a80032a0e13fca3880b509be13ec33b8497004e249c483814d0126070416380e50d81241e24b847d09f613fc0a982db05ee24fca3d938b0d5a241c23d4927898211048bc954b07da180421949078e9649448b491710a4a4c84a39843310be00b233bc6550006541ca3880b509f6241c0a6809303821b04a8380b509f611040729403058e19dc00081e881271d2cb458092920f13ecada8153057a52cc33bc6050bea235c23a843f0d52249a32ac0032a0e02d408d8113028e041c01c890709fe13ec00194710236051ca838113020e45e40228655092e19dc494c7bd086519dea838107007202d43794655aa0e011401c80b5120e541c3a580b509be19dc356846f08da1b1436786fd11f20644302978103d20e942b781c10e024574614893f0caa5d4ca3d4677816a137c27f867708e2491cb51954b07da180430285f508665ad40c84677aa0e1d2c26f846b11f2249c33b91690a6214943544677816a137c19e892907e619dc4a1c605032124a605a892903d524fe266893e92530f44379492785461c52483c2a52ac123e69ff853a91e304640a381f110ef069494347978842105420e8d7e8d1b10bc35940038006132cb9196df195e0b84bb187b7109e36acb0f95291b79192608c8113034a1cf2187c0af03e1000e18780030dde0734223868d05ee0704324811b0232051cafa473d822607c408380a9028a12dc04b4649888e073400186ef061e1a3417b89310fee213c27d81530c92002c05786c18382229c88e81e3028a188425a85430da65ae22a1c47b0a8611d2346c9310ff243ec3fb884f09d624f449382e12e761a3447c87430af609bc167872f10e608742a785c50ce623c43604649829a13ac1be81c10c921ab436986cf2c561cf2324c44109f6165c23d8543892e458499991328a3711ec4a38472861f54a427f84310a861e5c2a184fb02a60af4187800b015e229c305430f8c925cd430185f309fe13ec2a181530576000c46b875f032254a415e95b5054610c427087230312078c09f851b098e1104187834108ee125c0448e8d0d651926001952909fe13ec2a1815305ee0af4218804709c21c8c34986992c4a5acc2f980af0a36235c0c884c708820c3c1a08477092e1c2404486491279150e001948d028e05342a18009000e02bc06789110c15150ea9484e10e464f2c2a185f30d9e21dc320968b061e01a403384770e12166243bc4fb0196250c1be47978226046418780af0de61a9e05780390c151926170885f0c920cf4746802d2e61192623b83a308fa00b49c5430f820e008c054860a812749f4083400380061a9c32484ff2b6a0bcc08d89070fee213c2758903127a0704066888310ee460c3cb813f015e024c18748778556591c14a47978382) (q (ReplayFast.packedGroup 6 0x22b401493d7029a4f0427d80b511e2038423b84730d9e130426180730056550424f89470d3a5472039d507016a137c27f807281c3125c001802901c21bfc38380fb8056099a070c4ff09f600a405a8003115a4f5c478950709be11ec068c4c100e724a4037c3ed272a0fc2015d507016a20ca014c92b09fe00ac03784fb01a2000c4568029015e227c0f081f1291a054c16d95b50152008c09f807301c2202407d833f00c61a3207dc4770d5a03ec499893509525c843ca40fb8a161fdc07d81790e7d038627d8153057656d4070407389fe00ac03784fb01a2000c4568029015e227c0f081f1291a1a5cada80a9004604fc04c812708ee1ab4acd807101fe01ccb71893501be1dacb9d4127867e018c21790031eae049c81541e180de00ac27f8003115a00a405480af004613ec068889f01860534034805d00ce11dc23984c3087e0784023948d0d3e083c3728587074a10bc3cb813f03e6228c35941f3813207ca107c2350dc2127a0f9c6e501fe0aa42c396f7074a5d4a0f0c4ff09f603440378003115a00a405480af004601a4239843f098611dc0a680c30056227c04c88d5079e10c421781e1115a02a4057802300d252ac37081c503be16cc322838d0ccd078646a8627126a03fa037c02b000622b401480af09f6034444f813f00de56d40a982bb07fa0384a2093ca83bb5d045a485e5160105e60f98179045207720bcd7231832179461a40ff8a161ff43b787f72292037c07f8179045208740eed74128be17945694179ae46248c03c86b681ff205c03c8b1e81f7205c6ad80c918710386154826480df01bc27f8029018611f409f8143013203444a980e1084a105420e93751b61038628587fd0ede59c406f406f89fe000c4568029015202bc011806700ba0534061802b094611f427d80d1113e04fc04c88d50a161fdc3fe87a50ede037c07080011146076ca20806f01f60b1c0bc95990c4e0e5c35688170a8235ea070c4ff08fa59c41cb957d11420874571910715c100ae00188ad005202bc27d80d1113e04fc0158497264609e2015c00301a200a40a1813f115a02a4057802300565b7c27d889f01c201a423b924b03b9038600180d10052050c09f88ad015202bc011802b2dbe13ec44f95b502a60aec070817d288203fc19f847703bb1ab43ca83ba81ff13ec44f95b5229a054c16d82bd2dbe4f040118797011201c41a091d101fe1e548c786ad0c2a12f42e840ff89fe13ec44f89071872086445040e189fe09ac132870b0e0211dc8a6833f00c655f421787972ea6436a015d3c10d365db430185f311ce078446b834104da16e423b402981a2000c45684fb005203fc01581450972182c076889f0f0a05ec10781ea805700a407f860b11aa051425c84b509fe034400188ad09f6111c194847d0946142c3fb87fb0f4a1d841fe814d2c9a00ac218837f07320e5c23d86ad01c205e40e281dd2c46199a0bcc4ff29560b1c3138817046233f461c937b1141038635684ff2c9a182cb6f81e30582069413580670d0655f437c88a10e3a2dba015c60b11aa051425c904f09fe235483680e11fea128c1218135039a00ac83d80fb034a0174b3a40fba95605ac2b9402b805605e485c853f0f1e1dcc07d43fdab6a2532194c4fb08e611d419886ad03e2030c0348941019e070ca5541f1ab6a0ca207fc4ff00520ff427d80d1000622b407f889f028207c40a68949098a0b0416281c5038606941de8067098e117414c894c82f30cbc0bc85250a4e191487045738c4e202a0bcc34d065e0e441bc83930a8a43748658fb102f215cc8d99420929305340a08949129e254e9ba8430929f0174b3c41f189f6034400188ad01fe227c01495b503e22536313894e9263109442fc415083a36c21fec4ff09f6034400188ad01fe00a41fe814d10be23541e78431085e24c44a68473098610fc26285b38582069402e83a50b5a16cc24f494d81fe01a419e81a529e2025c15f81e8926313fc218832f263e17ec0f548d5882a107448189431266441c6da43cfadbe13ec44f8f1921b65b8c49a82e1079e2354a5586ad034a01a423b488dadc624cc49a8377111a31a2497c32f263e157c2b294dc90bf13fc3918047291a252412d87930d2e1a7c130806900ba019c24f84770b0e0e94b7b96f3085e1e5c84b43fd89f6034400188ad01fe227c01495b503e20ca631383fc83e313ec0688153057a000c456948d0f26078a014c0d1000622b427d802903e2125c194885f065209e627f842f0f2e09e4827485f913e05ec3abc089009509e627f842f0f2e42e41218757005a191c84d86ef0e1e1c3486e827921c500b6320802d21c10ca69ec83288eaf1e5c27f842f21361c3c044885e83e300a40a284b9096a000c068956b09f6500c23984750d5a1d5c06183312dbe13fc4a081ed01da10c40f8894321b6413c091906c83e324c40f887f705c20b94427892f224a33da4a0d6df0f2a205c4a18d511ab606541d687e110f51e563ca81f09017250c84d475789f6051425a84750d5a5b7c456815305760b6c3ab81f107751d5e0bd95430e0209aa014c4ff0006034445684fb028203fc0148497004e1d5c4a0814d085e1e5c83690b9129a07140e181a5077a01a402e8067098e432c7d8908708ba0d54872807910152536129909a9283254c014c4ff09f6034400188ad01fe) (ReplayFast.packedGroup 6 0xcbe27483ad08121002194c6152cbd0c3e059802a84f316ac330950284c711840f541e18382208a0a1c5310a4a1b3c354871081c301048ec40d181661b8a001c0032dd900ae01580ad004503160e281e681271c940e086bc8053024c3af91fa800700a448b8002812b109421091ba812714c429b91fa80e303140638c2c8053000c17d80d10052050c27084f90e4a01c40e08309128a0382038c0712dc60254068407180060bec0688029028654a427084f90e4a01c4498894501260704070c0e1252656d439e830f0012182c022867681c3033407081e0828717cc98c973481c30bec48840938a161fec3bc80d10006024c949810b061e440c305409389fe000c0689529005201c421880932d16182c155814280e354a405a95070612445c04993eb26324a4cada863f0c920a94a6186a708d25b42014c00301a201c4a94802904ba5b8a038c8ad09f201c4057830f113d01c617d81c129e21c94ac784e10c1601c407084b1298500a60688029012b08bca9481f2805313fc00180d12a5200a4218809482870c3c09f88f329a21aca04ad529028a09e404a82a9212d0256a948145008e22b413c84ff09460254187813f11e6534415486b2812b142c3fd87790c16025407795692525025627082fb0c1601c4a6184f90e4a025422d84c7087e050c1d188bf24521614070849e8287182c17d94d1121d02562e6809480e31b5436d88e709160384aa04029915a0bec27084f9016a541c303911727ae23c4038869f2526071401485bd04c5034606896e30286000ca3f82db84520cba12ec22f03e70874634414381a2000c0f9814284af08bc10e8c808287000c8d184ff126610c420a825c81a3000c068822f02863864114947f28bd050e00191a301a2050c16d8003054a4cd411784ff0d5a095c495850b0ff61d8437c86fb0a920874194432f843a2b62194d47f2142069c2518465210a0d34a47909484af1b6c36a82fb0e4a02d4a83801b04ae024c0e19293118a11a401c96d085b7000c27f91a3054a07cc218892b213507ce99a86db0daa468c17d872503e6070412b427985f613e4ab686df2b6a046c132d18300e5050e068822f04ca000c0a084f90e4a030499a91a30c5a16f413c94e7263a050c263845d05270aa4850427980064cd4060862d0b7a05f43de426580060bec39280c1266a468c36a86db0e060b0412b885f04c9095e03787ee81a3000c068820f0c26468c15290a8841f358c8f88c9c828b109420e8d4a81a3095c481826501a203b461a82191635034612b890304ca142c3fd87610ef21ff43b7800305f6034404c80a9015e231406180df00f22c4a068c0d102830bec2f785fb02b903460a284b702824cd435686df0daa1be415486832a46034416085bd0c5a17420a2c14501de083a132c00309fe10c48d1825d8552426a12bc8ad00060bec27c872509fe137c05a950727ae03bc4789293113e00a40f9860101c20b1caa081a529a2019c13185bd02fa1b7c12b82a904ba5c6cb7b801e84c711ec23b93f70982544212ec4f90a16065420384211a7e0fc41f784c1064216f423d42578ff61de4107d5d9162507ce17d872501824cd48d186d50db650fc03781c50fdd07c612085310f910786479860a82f30d2ca414149853a0a4a093c4b525e903f619783a281c30b04a4e40d182fa5464a934073846a0a62037c6050bea0642015c877004500a6a8380fd27ae01ba001c4fb000622b401480b52a0e4f5c478807302a60af4943841700e200ac03181e304ba5582038c607222e1e4c0f4402b8052541c00180b500e613fc27d88ad27ae23c40a982bd250e105cada802b113e03442518089229a01c2068c0292a0e000c05a88ad27ae23c427d889f005601cc0a982bd01a20974b4c80e12ac2409407d839901ff034c7fc40fb81ae24b2068c4fb02a60af40f14073800600a49eb84ff115a0534039806f80d201bc0d294f080e7000c456802927ae053405a95070dee00a4a38806700ba13fc00188ad00524f5c0a6802b09f602d4478889f2a0e137c039826302fa095c12e86212a825b9406884a308c2552c23940d181f6474407f84770d5a44a42c395332832007c44680d081ff11f4a8884c108f61ab42c3941901a103ee21f88d108e61ab423e80d128320e4407d40d189fe007c450864b16ad01ce27f805d005213ec05a84df00e61c9c21f84c703d6180447f967880e713ec014800327ae02d445688f1005601cc0a680d081c324d449f888c81a302d4068847708e60384261820f0c0a0c84aa540d180ce541c05a84df01a2117447c80e10dc25b948e882610c0a0c84a5280fb872e0fba070d5e7055203ea068c47b0982544430286a1106650bc1334073aa0e02d426f84ff09460344239402b89f600a405a8003115a4f5c478950709be4f040158153057a0524943841700e60cfc1a0832d23a217d41db83f280e700a4a838003016a00ac27d88ad27ae23c40a982bd250e105c44f81492b6a137c0f1826304ba01cc24b847708e6453446b84c100e217d41f8838f07e501ce0448071277e06842c587128057000c01493c109fe22b40a6802b00df4f5ca8380b509be01a420b81a50772025c0f486010c0a17d40c8833d086601ba015c003115a00a49eb814d09f602d4478802b2a0e02d40be82570c42550446b847708f6125caa6402b8006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f4b82850b0fee4524aaf970b08da07745a5446d89d24de207ec6410cde19242fd858f01f9103e0aa82ed09f6468c3a686d50db619e4b3082bf0c5a47740be8670818b10bc99993f70b1a031432481410cdd05765598ce9081e390a048caf527fa282a016c003012248a42c2815d1b4e468c32281c5005905760488585245200a4001867902ba19140e281e503ce590417683019cee3aa20aec2ef2b8618b40ae84bd0ac215741539363027e5bba048d5b50052000c33c809108c65a4c23680890a6a12c4ac9949b054e0c0432f839903d64b9423b4301ab2619bc2fd85ff060213ec0a9832b0b82078c16086a104d511b601480030cf211b432f85cc88db000c17684fb02a6046400c802909fe12c4ac982a7012219e49c78e770cde531c21781c5034a19140bd858f03d6010c1d2847d2e2a189c293843e8123000c014867909fe13e417795c30e9a18c4316815d054e1b5415f95c102fa19bc0f5809102aa13e4271815308da158a33cc6410e4a0bbc181820d054e0714ade467185de057229ac5350b1e1922231d1290b1a118a31fc48f1b7d17be90a87c68ba30ba444145cdacee037406b8f5c81f703ec338894a8b8f04fc9b1420d8c8250fc106423d832e08f416345c390a60b1a1a0c1990681167600581f081c30704070420184020a5211ec23d033216722dac197107512e628587f90efe5c5425c85e514b2230c64744b99b86334cb668a9c84fb09f425c45638e4a1d622a1c4cb1b7d14ee50188c315d9149e5ab85e51605130e2478b52897b156cb1b44b7867a161c23b447189664842062d22b018911be27c956c887f2d245b784a915bd0fce94a92e122110f9698095a727ed0f7e29485c281ab407406a8f868713142c9ed80de86831b8414a4291887e1b920edcde12d9a33b2093c12714750316062863e828710fc3504127947a1efc5144065a1f61dfca3a937f14e500ae2cf8e1e8053000c02784b10052070499e82eb2b4a59ec27d84c300561c1c03291e71076174403ec1530c66461a032c1470a8500ae0e0967b267a0bac26184fb005601f40a380650a861f541e280e1a23a03840f2407d89f60bac41d85c702a501960a3868d08e500ae0e0933d05d6130c27d804f0dc6051c2a184730d9e540c897945b096e07940058188805300a4001880f0052125c2588003009e13fc015967b2b260a841f285310a4a01949c7866d07e610ba032c089020a557c032402b800600acac940659646021c148402b8052125c258800309fe0a842198095011204147d8904f00f605da014c0032b2600a4b5f8003054200ac03293750bfe391c25a84b32c4a1a4c3858471038a06442c7866680cb00a4015947109fe24c421880650e161cd425a84b3024e11c41c4930e80cb000c014802b05425afc391967b0e221a4c03e968b2c9a0bb499480652a8222c423b81910682069203ec029000600ac3888693009e1904a3884ff086224c4b3d914d05425afc00182ed0b2e4ca4aa088b10322166419e80890de65b9c0ed83df2ea500ae36286f68053000c014959280330064005968b118900a6015807d00061f542db82a12cf612c402784ff0286138c27d82ed08de39dc33380290c8a1734af2446f8bde17ec1e282bf097a1c443938679098e0b1c0e183bc805339dc33386450052149c25b407d80060a84015967b09fe11bc2d885ab0e0a13ec17684bd00fa11d2237c2a1009e050c1f2c649085e180433386450a4e07140f381e501660622016d64303cd00ae001959300060bb427f802d0862013c320853b08660a84b3d802b2d16593493f814707ca1c141c0847687cb13ec0a1872f07ca0e9419f81a5058e130cb5c84748057000c17684fb09fe00b42198431054259ec0a98113023200ac059846f0e0a16d42d79173097a11c2237c4ff005a10cc21880030542050c069838324725a8c03781ea805b000c176804f0c8211bc29d802d2cf60a8433b856302861cbc1f283a9073e49fc19f9245129519de20a84251bcd0f9627d8321064612f446b83e50b2e23c423a446f926200b4001967b05420bb4237856389f61c142da85af097a11c423a83898712051cb3b446f80060bb427d802d05421a9c93f8153023211bc94a92390e2207ac2b186768d4f24c41d492df0d4e24bcb3b402d8006013c016472f8e4e01bc73b46f78d9e1c0437b471d873e0e9c38dc03d2e991bde473873288df4424237882c80fb4c3c238402d812a13fc21980891f62436c016807d2ea51b8eada85d08d7b50d439782d314991ade0e0938522391aa691c81e28d4f010c19286768d4b1494961468da6661a9233bd34103d5192633683d30c89189eabe81db01a7034c7ae80d91f8d180e7da80d52065034e06a80d31e9d06be7da81af2115174617591e710761744898912f2446064a2e8c2eb038257d48f3801311c516ce7bd81b11f5915ce0f1853f112915064eb92448a7f079c2b381e28a6f421c0d78fb0823b065c08e924c8987130cb3f82c6897b10fcb3f84b9aa82064225bc8d72d725502258c1550005119616982d114d50936119824c88bb0dd41b48f9688b70cc419743f18d360fc41344401873e00f41d343fd89f24f0a1f9c6010a76199c2d5819087e358648d343cf896a52a21ddc69d0b621c6a1dcc48f1bbd0ede6f68de926a2345a1c7c5e513f10d2e54b939b1465) (ReplayFast.packedGroup 6 0x86456846f78146029450846198146029450d44f9817a132c27f8641086243847fa84f909d614243fc86f70efe1b9430b80a3147113e627c86188e374f845c146f78ff21dfc3fb884f09964dac2cf8a8b281e2f7230cc619190913e627c80a5180d1bce109821f180d1b96518940f16f118666318a3f126e2e1a27cc61b0c3208545f1402b805631aa1e3c4e907e5083620e80030212138402784ff00520834499848f09d22a649ef8bea841b0bbc00c810909c202f427c874d0daa46642c691a30e46083431685f502860744b5c88d9058e2034a65929308d23fe487483c7217d083627c82ef0e9a46642c691a3009e1c8c10684312456173c86d873321be0b1c234931904aa519459d871b0d651b8e16582cf17a51b7e2468d808b3b001c2ce452185ce14822b5c2e50ad514be2b3886e87e7132c741427f84fe0fca037c06f229911b6204846c849b0b44126430d8a5e0c3236dc02911d10c2e274830a8db31cac42346cf85d24722346c2e50d19062e2c6818a88cb0b2423246c5aace2422209c02908251a9e02e9244852f0bc414b42c5858a276a346c10f0fa119e62ff87388c930b7c16e8c1a8b8313342e04645899a189a2fac7470be9189e16780148beb162c0d684b50e6617dc0e885bd2a29170e16782cd1501170616785af891e00522ccc2df05c231522c5c1ad0e6915ce34d93c128ee1c4436781d08ac7132c6de45618bba5a9a2aec8211002179c2569344805700ac70c4551891e2a6229dcb85184a0b2cabc431f97be381418f8a8c8a6b123cbb444e39642348a001c0031571130e165965c893f57c4b7644638d3e1cca205c40b26d510fe247840f89d623ba1f9c3f31866089c5ba43f3843e084c5dc43e596ea029461543dda7821a740c8438dae7a30e2141c22317c509fe117821d04462e0211ec4170c1508060e0823c83bb5b04afa41a989f255b436f820080fb422c0d4907e80df4c04938828308ed00b619e85af0d9e1662014c003005200b4037807d071a180473b888b015a0bac0e08659019a0b1c44d966081fb39dca63407d800600b403783fd2b4a0bac0e0802909f6055403e80c3028e03842e985ff0bf603f413f82bf04e216b419e831d0cda0664a7c8407054e11dc195847d124a02641c4850b0ff2077418bc1bb036a42020eec7d90efe5c14b8584b1274a077213fc88329e20a9a07ec06f000600b4ad284fb00fa051c175830f09fe10bc3cb80fc80fb0bac8f3807d107506aea8380b50ae501be27f8003005200b418b838d05d65694187806f035609fc1ee831c84ff07040cc872f04fd0f7620384ff00de468c6d38155230644bc421955f0a762d4a0d5c4ff000600a40168317071a01bc175830f038259e433b80b31e32170a037c14709f651c4ad282eb03820a9c180832b29e217d430281e300de51240d5837d0b2e110423d833d09450e36ad282eb23ce20ec2c891872ba506ae0d5831d264e566a18bc003005a0bac1878317126213fc218814701f90c3e0e089d7061d0c5e27f84310b990c3e0e085410d51050e3168670805b00b40148003061e49fc17684fb28e256d40a996610232442494a85c107e656a491c80fb0c0a0f441ee82c1058a131c0a1826a834306849c7858b0ccd0c3e016802900060bb40aa8303071a180400c830f2c9a051c1f28429020619ac3379183081e14dc20a8933035e0e141c883ef062e228cb20440face610545a043e580060bb401684ff00520064187814707ca103c27f84a31b2606ba207c00305da00b427f802900320c3c0a3964d02aa5bcc08184a310d10c5e06e8f811f523ee47bb83171f3d0e361c68219045a31a21c6cb51043e2b62187c4fb02a6034c08c830e84fb246c832419f9b26436a062cddf1c86563455a40679f6a03647fc402d833e051c231800305da0c0c0aa802d0052103c033927f093e067c0018029005a05542318147081e019c6d393b7069a0bb49da827d080e0064b2691d9018a557c03c8663071a3ee47dd8f4f0aa23e7a062d70509f610fc247850b018a040c3fe8fd31fb21dbc28f427d8cda19ac2d682bf29e2077cb3c406785da0c0cb3080192c9a476403386672c7e4772033c5fb270609f40f182c1034a019c14c440f8006055404484ff0f2e10bc207443d99d6183455a419f88c6000c176830302aa13ec01693b5005256d40a981192cc2067c21e92452472022424f80fb07360e64261883f0432123c6448c8718a2129451d44c3ae0a10fc24780c51ff110f60018029005a10f224fc7231c8e56fcae0869704aa16b424f443d85da0c0cada966109f6054c08c819f0b9a034c451843d276a130a21ec0d32afa01e4433866322e6209c7d48f811eee3ee421e8f9e89875c54ada843f0986149a18ac3150f0512c6b828a0f16de2dc4062947484fb1b64370827c85230a4423b44638006055427f84311262103c93f949b01f5103e2e696752c9a47621c7d0e11fea5bc486e4189899e21aa07ed675240259ca062d70b01460e3c507402d8052000c016964d02aa476420780c50b0a4aecb3140c5800600a4016964d081e190427f8155028e476493f80c508c6369c07e865f03ce47740e281890a4a1912231c4ff000600a4016964d02aa47641768147018a103c320830324fe460cb4580c30c2a598423180fd080e197c0f391dd034a097c0348e4708ee)) (q (ReplayFast.packedGroup 6 0xa3a0ffc0a503fe3ff2311c3890052183c27f862302aa1b04052855d1aea178432946c189fe00a43078bb929762eea311c4ff005202f431180a52cb1188e01480bd09fe183c218840fa1be3fd48b680a30bba28921c4c41d0996000c207838902aa188c9e585d30f2a1b043fc850909d213ac36546c18fb202949f88d528c4705543cb862302aa13ac4108d648713103c0aa8d67081e0e240aa84cb1ac610fc67946239afa02942ae440f8052000c05e840f0c4613fc0ad8521a67a1482311c02917de00a45da856ba67a287444c8b8e881f00a41c484fb00060bdc207856b126a088428587f90efe503c507456b899613ac28487f90efe503c1108b53087e27e2207c72f0a161fe43fe877f0ede2fbc265840f014651bc09c82af0a3e2fac2b58ba28bdf563439843898c8e132c00181ed088e56d4061838902aa16b428487f70ff21ff48a487d90ede1e5c2f78d5b014a037c1d6846d10f64fc403d857d28422094314434189c2075ca46863306820664af5870d005a10bc36045ef899614243fe876f0ff21f643fb914902aa56d406184470f2e029406f807b1aa60eb4236887b0c461fd49f885ef28411b861108b12891756d406680cb023613ec17b88ad046a122c11e841700e6227c91180410dc206b4135479782aa1e560148bb48b5b13a42758d5a871313fc0ad967b1b4e0e2427484eb152216b4703438989fe056c6d38029017a0e24290c105014a08840438fd28713132c28487f90efe13fc0ad8da72cf656d40618029143a132c9b485211576123c051807907111dceb168bb287e713a41f991cd0ee51e4e27582e10b5d15a62b285690e65179e30b85e68f1f0bc48e447739a7a20845d744f98c6613e21f5c4e127960fac2c5476b9aaa356447d8c9a8ebf000410046cb8d96356a245c72305e208d416381c7244613840cc8197091606b411e84170bee227239fc29d25ed1cc69b4940f1731179e061846c8a434da4a078b96860f1dfc3fc976a85af30241838e3e85ab4da4a078b9a83ff17849ae41d982aa2a0a053c2d70bce1c7ca0780a70efa1e0c39887ad0f3a07620d3c497034d050e0148bc880df04c49ea82d503fd000e290806f0052000c5bb8a2f27c2311a001c73f000601bc0a181550213133c264970502122a0a3a6c4250f8a0c622f4d3691715050e0378143042600a410f8bce828700a403780030e7e050c027821317a9050e001806f0e7e050c0aa80290bd213a41098bd317a22f5450c80bf291218c42fa8b8a8bd300a43af4143800601bc01481550286123c1098bd08287000c037873f09f60bb4014875f019210540ca87f70ff21fec8a490fb0ec2084c274864717a22f544678a192332050cbb994350e9a18542a286850d5a101420196d50aee0ec42f4475f84262f1a39fc06f106d069e36981a68d1f303c9b48a2e862b36cc4358d06834f0a7c463406f883a01bc18a81a70d1e02942ae822719051576265855c8d1f069c18a802900de000c5c08b852c5e055450841a7862a01bc001868f034e084c0278029180e3034b178155144d1cbe2478bea8dcb123c511468f8052132c2cf8213180a12940aa8a20862b00a403784cb00060c54397804f0dca322c39f868f170d1cbe001806f00520c543978739091e321c3ee8c5e8e73132c28587f90efe43ec9ea880102aa28f2397cb79170a13a41f987f90efe0554ac68a108dcb01bc18a80030052055426584eb0a121fe43bf86e50e5e1f749ef8a3c8e5f28442528b84862b1ce403781a70006013c397847d0052055427f80bd0d8e3fd421785b70426132c5f1974709d2032418a473980de000c44384a9005205543b5472f8006069c027802909fe055405e87390d8e1cba39cc50b0fee213c01484ff26d602f430c872f9ff23fd424b842e881f288c2078a128653032419441a7834e14860aa8002834f00a40378003017a13ec3b985212332468c30a81a70e5e1ce43af472f8a16422c3fb878f229213a41d681ef08051486014806f0e5e148439cc0c90e711cbe014872f0a151e3e30c8ff88ee713ec00182ed005201bc23e850b0fee45243b991990e9a18542349293018611b43b5477388fa142c014806f0e5f1dac3fb884f26d61cba3b5c7f90efe084c5f0958d14351d7e39c852109d20fcc8cc87598fee18543ac45218e7213a41f985210ff21dfc24780c48eb34524236473f991620045c34739891e0c7a37bca8f1c0a230c66245ad9186331a13ec27d1f2508362c8952480df083403785ad04325d4a2b9c69b05421c52106c41d00060554106806f005213fc05e85730d8e10bc7fa457380de13fc2b98029017a142c3fb884f26d610bc30c8ff48ae7000c0aa806f09fe00a421785728b5b123461e4573817a1bdc7fa44ad899610743638a9d17de4f549ef8783095a1f6c1e685e11c3913e62d6866c80df10740018739092e1bbc10684cb02aa00a405e84f90b6e15cc082873f09d614243fb87f9109e45243bf87d900de1b9437b8b7b075a1fd47fc8ffb1fa6088411b927480df132c2db849705ce5cfc8c786ad0c2a231c388806f0d26199c01681d08e7f041405e86c71fa62a7407b8cd28e73000c0aa8029041a132c39c84eb0a121fe43bf873f16f64f5411089f48e7f132c27585090fee213c014936b0e7b084c5eb47398e5e32246318b87147e123c454472f8426) (q (ReplayFast.packedGroup 6 0x7042e8815d0bf60afc1388199063905760e08e7701c209ecac9412789d6120c26585030ff21dfc3fb884f28de1294156938702b90246b3d84eb0596120c26585030ff243ec3bf87f7109e0bfc6d3812729d2086404843418d064e6407795d913e90bfe27584830996140c3fc87f7109e59ec3bf946f094a0ab49c388a48597000c20980bd0fae221c3fc877f0826107416582ff0f6214842b542ff89d61b9c7ff87e527be2062165c41d1fea104c1658f4f25ba3fe4b3d848f11810b2e48a8079281e281215bc29d0d3654fcb0c824707ea4c2214bc18519e1092e0c28c2c839304546aa41a994ae061639083ad0c2e44949c483ff089e0adc3d741819ad61ad467c411da1ce476c85f411589961024205410997b220046fa402d9ab220045d94003800604249e481c9087e116c0848029005a047408a948d2ad61a0c23482ff0f721e842348d09179232bc119824b02e22cca08ec1c90052116c371802d2dbe04540c084c2822b0b8416e8d14805b00a4084845b087e07240018115005a04741708654805b000c21f8109022a00a40e484ff03521384a4681d70d3218cc2d581992b6a046c0c2924d005a03341a095eb0b721b7cb7041a98392116c0148003087e042408a84692dbe370c170818192760bfa08ec469023a158c1128bc8823b0bfc3dd87f11b7a43d46d541158da60bc414e8297046a4f0439f811d2446064408a83c329fe06040118267038e025a084c43f077257c40d481c908b6042401484c3095a0b2c5e444ad85c2597429a87b7109e4d44245c4151a0d0ee60e4802908b6042411183b8835307242b9845a821300a422d843f0212072400195b5095a06a426185730ad20b2c234848b045e2f3a2b9c02908dd15a617085350a3710546d544ad8052116c0e491a30dc611bc25684c384462f52256c48f05c2441c0a1853488df088c5e8446985960b245c5445b821207246a3443f82125bb221bd369193110d6b408b2087732f445e38bd3173e13a416e85c0829335344358cee82130ee40278029039204245ea8221167d04261dc8109039210d40aa893109d65c5428487f90efe1fdc427802902924f7c53a967b2c5a29520a4c2b1178e0524b168b9e886b04240e4815500522f3c53e93e11b610ee60e48109077200a41138bc8877300a46d884e902aa29f46eb88bd179d0a0e53a88c3195904260aa8108828710546da410980060a0cb3d9715267a04240e4841502862cc453a8cad1cb2341a141c10900060ff44a1802909d604240e48415178e36cc45e8a7482130554084800303920ff4014828315062f549f08db685074cf4b8a802909d614243fc877f0869042600183fd02aa0a0c01481c917aa0ee40848a831196142a141c15500520724275971505065c5428487f90efe369c21ac2b127be29da1c4d369195d0cbe53f936919690ac62f48a1885070a0c9ef8a7f087e2952141cbd1087e2e7a0e4c1c905060ac449842838392000c9e4828285af132c5dd8bb91766177487a87f70ff245243ec884108d90a0e16b8223065e00a414182d68353051c23781a903fa4acc15542d783920b5caf882d7065e13fc21880290c1e0e240aa80a521be15741f9c5e11ae90e260148155177647845dc42d789fe07241978431005202f416b80c31fea029418fc4cb0146285450d81950eb202fa16bc029017a0cbc27f84310392000c0ad929305ae02fc31b93350ce211a42b490db1676123c397893328122a6216bc0bd09fe10c4307840f05ae123c28587f90efe503c0ff42d7863e13a441082d715650cbe0e482b187fa000a0e4c41d071207241588223005208bc60342b18712132c275850910061d9c2618389039200a4141c229045e2b2a0e4c389044600a45f78283086a0e24014888710061d9cb348223039255ac5c741c9865e132c1c48223110e200c3b387f72dd21ab4b988615086a0a0c27087232cba0ac48a484eb0e4200a427d800305ee132c36083ad0f6610dc26383f3028e082c9fa81c907790fce27d815308f6030c22d432f8712088c44388030ece59a43fb8283086a00a427d800309fe56d408d848b018603341a0914909d61c842658b8d172e0eb4197879306620ac428d84370f650a0e32383890052000c256857307e60b2c14143f38ae6000c01483890c8e12b460682cf05070fcc14145738712088c1c4888710061d9c014965d059e2fb2256c4cb03da56d406184ad050613a40ca87f70ff2452487d965f065e15f41118c0d11d65a9cab785e30bae18a440f88070d0a1a1c6058149173512b644388030ece088cb3482e109d612b40a48229157512b61148acd0b822b3a21ad76707130e244988389099610d40aa84ad014a15cc6bb85e10bce16b428445e78ff21f649f88d5a8ae70e243118435095a029444387f90fb2089c0aa87911aa912b60aa802917722ef444387f7109e45242568773173912b6ada85e7176510d61c48435005212b427593df0442280a21ac623071213fc0ad80290ca62fbc01480bd143a221c3fc877f0052132c27f80a3113251bc7fa82ad086a2e3cb9f84970d5a15ca329c02917de00a439180030996221c3fc87d90ca61cc405188990d964fc4360828f17191cc611689f28d97221c3fc877f099651bc156864d231d1b065ef843f1741194e6018a21118610fc5ca8ba9051f56d408d86cf03f2) (ReplayFast.packedGroup 6 0x2b82093c2fd0fc6120c27f82d5024e095a16ac0ed15bd054691183c304ce4e64b0c8151012d0b2e34d81a52ed90a5e3488c0884d31c8c3c2424b859e4b8c271421791764b420e4c1c9003a221c40187672cd208bc1148af28393007444388030ece59a411181c9171e221c40187672cd21fe43bf955300060bf43f184cb083a5ba435a82172a52293c3628a28842f221c40187672cd21fe43bf9553042e54a44fb41c9803a221c4018767116d02462418996803b00740488d66834b52ac14e85cb10ae5462048c091003a06163708bb4818b10741f28c370aba2dd2048c4cb000600743f193ed00420244134841d110e1fdc3fc884f22924d5c0628185053a08d4aa1953f05e65504123917b261201ac08888f3034a52ac458800110290316001801d0fc64fb4265802104d2221c3fb884f26ae1fe48a4841d018a061614b8cf6818b007400187e327da120c265802104d2221c3fd87790fee452442787f9083a07241258185018a0bcc0e088b10476576446481c105e602bc479837d032e08120c2c021000600749f68269110e1fdc8a4884f0ff2107400187e309961dac0c28d608497221c3fc87f72292213c20e84cb049630ca0e4c483099621b40e4426980061f8c44387f7109e4d5c67982f3127a08060e081a91106076e2fd82bf04e25682083d16f020d06a60e082f3223a39dc0548201058e0814066889a8123000c00e87e3090613fc20e80910343127474741278f0a045624e8f26818b2c640c28b1081230084001801d01224fb444387f7109e03b43f18483018a53a461740918006007401093ed0122523434185ff00061f8c44b88870ff61d8424196670906031661a81151aad024600e80030fc6120c20e809116362c742408ae4812301e4155880480435bb400ec01d004101d608786d0804305540018021017a01d4363809105423faa048c4ff0122132c16a877f0ff206542d28df6813b2ac41138a2680eb107403a8a270442283a03ac075281e2fba048ca2704421ed203ac77f0ff216944904021883a132c20984e70906141403a802101224cf45ab822d04323212048c7f90efe000c048402180ea132c2098483083a139c28287fb0ef21fe43bf87f70f4a008404e8b6f141e51bc15682af26aa2c3204ec079025a043c1168d38811b1e6404e80c70119008603a84cb0826120c20e84e70a0a1fec3b08779000603145ab8079024e5764077812d1672042c341969d0041049e1168e40818b132c2098483083a139c28287f90efe024627f87b5012208b45584091ad9a08b467340758996104c241841d09ce14143fd87790ff21dfc00184ff05da01d4b3d8e5d0f6a01e4096810f14c65b3464b407585da132c2098483083a139c28287fd0ede000c27f80750bfe4dd47239593093a12cc045809104be09840f591dd20a602643e9851f20dd024624184b9087901d626584130906107427385050ff61de43fc877f0fee1e9406280750122298c08786d109610246a37958d055a0abc9aa8d3c80eb104c2658483083a139c28287f90efe03146d38075156e12045294075ab1a076a00ec155003900ae35f939c803b1074165802b017a01d405e84cb09d6120c28387f90fb21fdc8a4884f0e42287405282211cfa3fd47fc886125ba3d3c03d89fd072e28047fd83ad046e4fc43d98439003901d624184eb01464f7c7fa8ff925ba3d3c03c8ac48057107416584eb0906132c28187f7109e4d5c8a487f901220684176802b038222c403a81270352348a093c1c10ba259ec09386150ffe2ab40c28a8c824f479c18e80e10332239a03ac4eb0906132c28187fd0ede1fe43ec877f0fee1f9c42784ff014651bc09c8899055a03c407a87430e8218542bd91e70862030c06580cd01c2037c2e9807900f601d409093f1079a0f2c25783af0ab2115483d833902ce1f3c48c875480570b2c0d084eb0906132c28187f7109e4d5c0158d230b3e307a015c2cb03420244265802b09d6120c28187f7109e0d2a015c4eb0906132c28187f90efe1fdc427946f0272226415680ef270e00ac666859f182100ae14d823504d200aa048c41d059613ac24184cb0a061fdc42793570342024409382ff14c20ee499e83fe85ff13ac26585030fee213c9ab91490ff20bb4252840b1a46297c2ee933d087d049e2658127094a34dc2cf8c24824f348c2cf8a2a812313ac16584830996140c3fb9149109e1fe40d082ed000613fc0488da7024e0a7c17f82890ba610fc5578185151d10fe87d84eb09961af40c288fb148d0a266d381c105da39dc88e80e103ca0b1c008966f008248e4144810108621aca17fc4eb0996129444c8ce5030a3312093cda709d6120c26585030fee213c09382ff155e10261168a0c85ff13ac2058a4f11f62ab20d0c41d059613ac24184cb0a061fdc427935705da000c27f82ff0116068436284088343564c72385ff09d6120c26585030fee213c9ab84091cba1c2c38688850342439c829908b0362021a204c48309fe1b9c24e90ed0d6a3492045d5931c8e17fcb3d8da7093a59f408281c320a6021c03c8fb52876022c0f542ff859613ac24184cb0a061fdc427935705da0bfc2048a58881707049c387ff055a18540ba820b0ba60382204c7f7109e4d5c1dc8e5d07ff129444c8c9487731fdc42793570ff21dfca3784a5055a4e1c69d42ff8122)))) (q (q (ReplayFast.packedGroup 6 0x42626595f103e61ee43dd90fb0fe20f1c18f810883e752bca3f95f1099607cc18f87f921f6084410e853a84232c84400821d16e507ce0f98b21174a084461041f397ee084463b40a9805a132c00180a90f761fc418f81fe8153000c00e802d018a0b5c15a95f109fa132c0ff84e70906141c3fb87f9229243ec0f981c101260bfc05480e701860c74a56846c863b08bc70040a98126070427e82fb0d9a220c11d94c3015214fc1e042ff8996092cb53823b0ba64474054c0af01520fd444f41f3abe208740f9822f190507ce26584e70906141c3fc90fb0ac207ca15ad5f105fa132ca3f9335295e1ab43f184e70906141c3fb88030f4a1d9c17f821d056a309217fcb2105fe0c7218fc4e70b910b5e062801d2be20b5a17fc2cf1d110b5e00184ff05ae120c17f81a19262068218ec22915a50bfe00e802d043a51fc016822915b10b5e00185da856b0b7408791232af1039e17d80e683ff0bf43f1415185be5d8a062d7670059015e31a86ab28d900b600e84cb0006107402b81510fc6139c24185050fee1fe48a487d921f607fcaf8841d099600b41d680c5056a029440083f307990ad6a5682d6818b51fc0608329018907feb768151803a000c02b815103fe055405e841d09fe0ad47fa82b7814a028c50e42b5818210c432f96bd063507fe2ed84e7090605540ff947f056907fe05e841d09fe10c430781ff081d0ad6265841d0a0a1fe43bf87f72292030430a8155056e0ad41098738856f0bec72e85ee856b286c7388a1083ff10749ef81fe82a3000c15a96d302a10ad60aa801d00ae09d4241841d000613fc05e849d21b63fe421880a50146186418f947f01922842157c5232636072c14bd4d9252509d600184ff121a1f5c05e96d7047b12747fc408d8012001c057823c80af023402b849f0039015e001801d0996104c241841d09ce141404684ff0fee45243f387fb0ef209d414b8431295e0abc37782fb0e4a030430a82b5048654e41b0854502fa1a7483d82b72cbe030c949810b076a275403593350d5a5e0422b90e32afa3ec421c807700ad0ade26584130906107427385050ff61de4678807516210ad630a80930382104c27382fb00061dacb2f80c301cf039c94942af8906139c61784cb083a14143fb9149295a39c410f8d54852f13f4a3f80c10c2a4ea414b8c1900ea2b5214bc2191ce22c4213ac08d0826120c0a8c01d02a213fc20e8003034107d6087858082a351fc07ccb13043230ba046c4130906007427e841d09fe023499a80f32d7e467c18d81f508621ccc37f90da81e702fc99a858d2be2104c241800309fe127486d84312b86391c04591f4811b104c241801d09fa107427f827528fe10c40798155011903ce40d95a50e0e436a046c01d04ea024c11884ff000651fc21881c125a607b426584130906107427385050ff61de43fe876f0ff21f643bf87f709fa0bec15b82ff011a148c99a408d8996120c20e84e70a0a1fec3bc87f921f61fdc3f387a510060a5c0a883ad055e2acc5308a51021e01d4a8f86b926aa09dc07c80f308b20ad404642ff83821e94051946f02725634b66851f055a0bfcad280fd02d65cb409685d320f601e42ac83ca85ff32549aa8ce8856f132c2098483083a139c28287fb0ef21ff43b787f90efe13f417d8da7056e054420487f921f64ec416ac22d13ed0ade05181392b1a5b3428f86d115ed0abe27393b125c6293c52082ad116909d626584130906107427385050ff61de43fb9149003a13f400181552332570c99a8615055e030cb26965f23b209d4383927f00cd0abe99a929302160a1ca6c87d3025a02e4ad74275a66a1ab40aa84cb0826120c20e84e70a0a1fec3bc87fd0ede1fe487d877f0fee1e9427e82fb056e028ca3781392b1a147c15682af0dee09d472a8d1e856f104c24182971caa280403a8a56852f2a3c54693bd148d09960da907e84af21245494151a1f61dfc0a88a4d277a2ab20d4c7250d3651dcb5f85f30aa9054667293fd155d044687d877f2aed008639294ab03860bd411a954102fa05ec18883f529860994949401d803a04443c6801d00060bf43f18229004204440a881a904ae03b41178b6c84af070420e947d10061d9c3fc87a10fee1e9411782f704ae22c41188297192e339c16e93550d8a33aa14bc4e105923a646918e212c7219e212bc257192e2c8467642579d32349a0d4c2fd0fc6132cbaa848309ce08bc00a821d059e095c6424151803a000c17e87e3083a51f411487f921f600840888297099608bc5b681a902a2174cb538b70852f0074088881684af54a464541c9890600520a8c5ff0351049e0e0877b2b1d045e11a82f31162070caa082b68223007417e84cb0006072420e87e32dd2088c35a86bf0042049c0888bab022e1074bd34117aad62eb2088c003003a07240108127110e200c3b3822905fa1f8c265841d2dd21ad4111821d022255ac5664111846a132cb7486b50d5a0a5c14e82f325a245ec088811702a25e9c5c24127910e08a4265841d05fa1f8cb7486bf0d6a049c10e825709c24e8c585425790061d9c27584cb04ae348c12583771a3d095e0768ad2824f08a417e87e309961074b7486b5046a0874093872309c2095c14e869b2eda550c13382f30a5d095e3c28ade824f0bf43f184cb083a120c114821d2dd21ad4093831302f2) (ReplayFast.packedGroup 6 0x4664316831128fe1dfca3a80992b8650cc1439271097a05fc57492932bae557a00bc017003a02346a8808b0ca9023600e801703b2000c00e80171b9a023468a810f090616943fd87790da22cfa046c01d002e076400b801d0006373426785a50ff21dfc9b48da71971005e0458091002e007400187e3005600b6687822f19dd00ae24184eb05ca1afc01584a728f5005e045802d0e46005c270808d02f2045c16541798116024400e8179031208bc65996690f761fc4498947c831300740a2cd4b045a2c3a046c179005a00740458091002e138439193cb291a1a0c17981452956172c1f5858b011a077c162925f0c16243c0ce8b62828b05141178dd71a3a32ca0a2c4831a9a1ad40a2883882f3024400187e2802f05e400b8483012200b4045801d05e6062411a829d1a8e5c541f887690c950626275801d0312133c5328a7d148a0b24b02861714e9062618f87f70ff2200c427877f0ece099cb3482e119664e2465640178122022c00e81892e2a0c7c3fb884f1b7e1ad400b91251a8906266a58dd70b4229f20bcc091011600740018dc71a9223b41bb8dac81230554001801d011602446dc81792e2a36f418f87f70ff2213c3bf9357119a295460d9369267a32320bcc003003a022c0488db9090613ac0bc8189094e133c0158a548313007418f87f7109e4d5c68886b5224a0c520bccd0f1bae062453e4091840200b404581550e4600740488179053e5c5418f87f70ff2213c3bf88cd0366045c34d81a528ed06ceb8a95a50d1d05e600e8091090605e42678a7f084a1ad428587f7109e449453a4179803a02446d3831f0fee213c3fc877f065e1ad421291250505024653e84cf0b4a1fe43bf93691b4e32ca016c01d011600b42668dd9012208bcb754091805a0554b82402d8116000c2ed802d003a120c0bc80911a9e08ac59e4091803a0c7c24187f921f605e404881a3803a351a0bcc4eb1a9637641708626805b0554001801d0116176c18f87f7109e4d5c3fc90fb090605e46e0802d19de0244687402da1f61dfc01688cd06320244532826718562ec411a878500020442016cd4b14fa170c47b8575036621cc6eb8cb3179e1a0c01641798006007404585db063e1fdc42793570ff243ec3bf817914aa344c68794750fe650d44668099173e174c88e8c1a82f3007404580030bb60c7c3fc877f02f22a049b48da7196d05e6176801d063e1fe487d87f7109e13ac0bc88cd0632068c14f81f303fe28641898a2e83e743ec00e817906321dfc00184ff0562109434782892256174c52282d322a1068e18f87f903460a6c11a95a526fa28ba0d1c31f0ff21dfc3fb884f090613ac19782b1042e52242058c0e82f31dfc53e93690eb632ca048c2e12d4e19349c5408b811623f4048408b82f20244264808b003a000c48681a32746055465797232cd21eec3f8851b28f9068e001801d011602440bc890d090613fc0aa8543008e1274b91801705c2215442c81a30fd21fc42cd845326e20cc41ac8407073e36020bcd6df012100ae9ab810f0055024600e8091042235441148b3e8123022c0bc801d012207ccab5824b0906192c35a8dbe8497092c04541f381220b84275801d2a5211a40e4824a82f300746e181f301160074001890d090605e46e0424b80062432108c155011507ce0458091803a05546a3408bae2a022c00e8003012207cc53c8a8309060c7c170864b10061ad435f876714fe2954bb18a450153559c05441f3800600740458db9090621c46e140918b8607cc53c8091150507ce2e18db909ce0c7c3fc88030efe43ec3b3972726d255e41088de119723454b53824b03e6377a125d5791a2a08d404c85af0b3207540938bd48423120c43841f383fe37020d9d48302ea1fe43bf89a481175c540458201003a0c7c3fc877f029223846a34149871229da09dc0a1173d022e00e820103e604ec391831f0fee1fe4427877f011635445328d4d029253a411a8c2b2b1e4f545d8408b863e1fdc427801d01162a0c9ab8da714a9022e18f87f7109e00746e1800309fe1274241801d26ae022c35a94e921da1b9c14d95a51891022e24184e7003a000c27f8d1101164f8c5e8413b83e60c7c3fb87f9109e1dfc87d813b1aa229946a68d4f29d251d4a1a8c2b0132174c88e94a7176104ee09d8a76827b071c011413b863e1fec3b087790ff243ec3bf87f70f4a213c241813b1bbe378488290fd01de1a0c59c8d15021e1ae409682770df606ccb85413ba1f61dfc9ab8211270e53a4156813b027a03bc04c824b1b4e344a125c17521fa174c3418b3918364474a538b9e842337743ad8d1083e7084418f87f90efe0cbc12581f284cf10dc532424b863e1fdc4279387055a53a43fc877f0906139c53b9369027a4f8c607809912722e2a108c31f0fee1fe4427877f21f60cbc10b9369197232dca7482d90421085e5408481148908469b4813d196e303c04c94350ba64474a5382b08403000c00e8db883ff0a7440e41f395064da465c4109818218b4a3f933505f61c9433a867d1c8e0b1c0e594cb052d03162418e9681531a6ca3b829d046a577204bc2f3040100b6179829d046a4e64b0c82672a8254fc04b8247042d00762658003005a0bf400e87bb0fe20c7c3f1401d8006007401680c505ae02a408481ff2be207cc1178223180907ce27394af0495)) (q (ReplayFast.packedGroup 6 0x4cd4010806701c6570c0aa9271082600a40c4418f831e1f843c4418f882a03242014189890613fc24e908b03de40ccb45964d028e49fc081886880cf00b4033821f031d019e0aa8067018218b4392823505361b3c98d818880cf030431693350b1a055407181cb0daa16f40dc81ff011213fc2518d930c06572c03341ff885254220e5c58d05f60aba0d4c6f127c6086a0c7c21317d1062694981cb0012586a0bec41501925742010c16305b605f4010818900520bec0609335287e16340e28522831309fc010c4ff02b6062455c8d53082a063c01087bd0059063e241850b0fee1e9410c8b1b15f6043c35c818e8313104c55c417d82c613f40c482db02fa0a1a0c4c29d0d9a06220bec16302fa06a414b82ad0432139c27f815b003e00b4241810f0a0e541c0ff87fa855b05f413f429782c613fc0be81a9122e04ca144cabd163220bc58e428784322bea0bec31b0d3a13fc0ad8ab902fa17ec2e3952a831f33cc0c78b1285070604472423fa6d60a220b1c16305b608fc143829702aa00b4aab8282852f0a5c2548a84852f055411fc23f1acd0a1e143823f1ace0a1e470828702aa0a5c01482ac852f0a5c2ed42ad950a4dac42c87f1082a142c10986e4852f120c14b936b10b21fc420a850a852f0b9c14b831f099a2a3a14bc7f7109e4e1c5464289919a2a2a143c15515390a0e10f8ab082c70b6c0b1801705063624aab84a904260a1c241848f0826302a143c641099e06543fb91490952032420a84dd0e4613a427f86f30052445c24e86971052100c81783ab2d16053c22242838952084c5f78413041a08645b8420d89060a0a0b1c01705b60a1caab8ded077e058c24184130e79058e1738647099e4e2cbaf861f0c4a0a2420984eb099e141c3fc90fb0efe04d49f1820d05b21cb433981628513133c173938b0c4a187cbaf86b50d7613ac32393e302c635644708e0482c713ac26785070ff243ec9c5872102620b640ba872d02c61fb2143c4cf050e21b46f34287843e380a141c2d9099e52043fc90fb0e5a1a0c3bf910501de1fec3bc8d6716ae2ce403a8d2684eb007465b42678dde237c35c8bae83530bec34d81a90e660304b4488d2811b1d240464257884a105462e424b845e31a2124c415198108ae26684cf14a1086e21284151515085e27f849d2dae436a108c03723d908365f093e5151d080620a853483ff1de488141c989ce0b7416784cd039107ee11982e3049107ce9d5933f0ccd077e7c38f8b06ca3e0a0d6c1ad03b3076422e810883b30d8c1b783711f3506ce7d696ff06ba3e820d6cf991f5506967c7903d024241820d1c891215106860d08d991c4906762c68190822f24042448e12811b045c060819d0c62023205fc0bf22d1068624384891b3d06762bf85f483130bd48bd9309041a1d420bcc5b104e105462d885fb0cdd03ce07983428293070417585ff1c8e0c04b124109a16a43541b58fac81e714e405fc58f22c20822046d33502121ba2045c5052ba21fda016c017005a57c4b768015805a005caf8801d2e2a022c00a8483063e1fec3bc80751665005600a841311c209d2045c01d000600b400b82ef002a022c6858a5509ce120c9f1848b173e06a4079402d8116005c00e800309fe04cc241808d005a02fc6da84150a161fec3bc8148817f007400b808b09fe000c099808d005a133418f88030ece2c846a3402d99de087460d947f005902360aa84ff000604cc241808b003a5c1418f87fb0ef202fc046814980ea2cf2071c2ef1cb9023627f80030266007404580bf2e0a0c7c3fd87790906023403a89fe811b13fc00181332e0a0c7c3fc877f28ea007404580bf021e1fec3bc8483011902feb82831f0ff243ec3bf848309ce344c52a93e328ea50d45cf80990ba6447460d821915fd005600a80bf2be2005a00ac003017e243424184e70116005c00e80e3002a323465b8c99099a0b3c45c4015921a120c2738149021e351c16482dd1d3200543db84a70fce54f422b41499a2633bc26682d3045e0054687947f0c91038e0aa80bf803a000cb8a8105017e0c7c3fc877f029102fe20982570fae02f47e9408d81b204b2045c0bf002e038c39294ab01160544366883d011a530c0fd827e82a3022c00180bf0fc6120c27f81a0828724c4747408b8286022c00e81511892025c11482231581054610e8143817e068a071c08b002e57c400b94af01c5044626696a681c702fc045801d000613fc3f184830342038c08880e3012e11bc0a1822317a5050e24082231715044624184e702221eec3f8850b10ca050a088c11102f232dc0a88c5282f3139c24085c105be303a088c21d18a1038e64c8d4d0902353a05fc1550117005c00e80030116038c05f8117022229f41178a648223045ca5784cf0222139c0bc82cd1b7e16bc16f8dbd045608945e482350e4a563c56c4179817e351a08bc74701824cd431886d70622074423141118fc602fe39294ab017e0a6c99a85cf0dba0c440d684630ace5462071c017295e007400184ff0c7e1274082917520a5001619a83370009024611a80210221022e04596ec811b1b34a61883d0b2208d417a87250e05022e00b8e55002e52bcb828003003a176c18f87f921f61dfc197821726d232dca3a94350132174c0458cb301c64474347821b15d1022e3bf808b294e2e2a045d33509fa) (q (ReplayFast.packedGroup 6 0xe0c7a640e789fe43b482990db20de1144219812112a102fe39184dd0e6a51c439b802f088e5b5c0a580e907a2012c10b4095858208d4073402f805e0634143802f0006555c121800500520554a3f84ff2b4a369c173823d017e051c08e80950946105486d4095805e090c002828728fe055400195572b4a369c05f8147023a0334014823d05ce13ec27c87c9051e025486d8291033e0d1c0d74095873a105429b8094851f0bdc336866f03fa53c40dc411d80520b9c00184ff085202542518089035e53e4aa740bf850e00bc121800528fe000c0aa80291b4e555cad2823d05ce0bdc27f95d3023257d40e388c504aa047425180bf0561047612180050006555cad28da704aa13e43e48243000a082400183230052555cad28da704aa5c0c173823d09d2141c3fd8779023a19741f780370b99047614790db21160474819428f8216119cb4b83a284ab10a40448d9309fe128c04a8fb5035e06ec90e90e6847b0b9caab9703059a141c2758dec833f0b9cb818415059a520c5a5402f89fe104c0178003121a02f43eb8901047900be20988dd005e104c02a822d04422fa202ac05516810256b8182ca80ab2d545a8830b158900be14384dd005e015439a91450d3e1a5c2f88191028e067c04a84b7067a0e9c20095d6833f0a1c209802f00aa137439a81470d3e45142f88697032213ec327815509fe11f4251833d0096067c1c8839d257211ec26083ed02e659ca0cfc4dd0e6a1a7c8a285f10d2e0644121800500aa13fc251833d069a1c8c0a3815505ee067c130825504be4eec163837d03fa0c8c1d195f3071d067e12195a50009015626e864f0e4613fc8a285f10b1601542518095812a067a02ac243000a0bdcae98119051e0cf402a82d729c10156121800505ee574c22f83d701f5012e10684eb035100be1218005050e13740aa83bf05ee13fc017804b08660d3439a91450d3e1a5c2f883d907c2064414d8571067a2314012841305ce42fc81990d100aa0cec93487ce85af4af48bf82088097090c00282f7005e574c39184dd08be0f4439b402f89fe090c0028433069a03341438723051e1374327815509f60efc209804b05ce45142f883d907c2051c2c590bf1ff241bc16b8571067a00bc87390d10b4e5112173c72f12664f842a842d7896e45cc148c29108e5012e27f8243000a10cc39184dd09f60bdc1c583990e6a45141e883e12bca0df4181826104be012a166c7f7109e0eda165c52716a50b161029131225e163c0b442b587ee5822158d03321a20fe486d42af87f60fe4875858f21a10a6e0e39286850f090c00284ff0fc6000c13fc1cb02b508362128ab1180e4f8470141cb85ee22b49eb837d2c1e23120e2c5290a4a1bb20c6c09b0bb505f6335866d0b5606e2099c4cf152d03d62668dea81e3133c519409baaae00b2048c4cd18d9023620a8c2c800b0014608809b011a0014078801702aa02446c482a101ea00a436d8483031a1fe451987a718d903d607a8c6d18d2528c5bd40f5947e28e45088835147903c6016809b011a001427f8091009e13f4006813309064ea40aa818d0ff61de40be4091812203d40e280f102aa07140c68c6b08261fdc4278c6f0d6a31a48928c56838b123c2418c74831b142c2128a390b4a31ca07ac15501ea00a4078c0f1038a13ac6428b87084a4f943c38c8910065daa078c1551465027e21882168123005427e84ff001a0634099848302aa027c07884cd063e1fe43fd8779146602440be40f189fa0034636409f89fe04cc24184e7013e03c40e2d3e316f50636014815501ea027c12b818c81eb00a424780f51475063628587f90efe03c49f28b7a81e328e43a68a10813f320c6438b85050e28f2046c09f000a026c60884ff02aa023407881330906570c14d818d15c2309451e8075231616920c7c07513e90636266831f0ff61de4241817d983e01d456c40f58e36317a04fc00505b6026c60880172aae31b426684ff2aae03c409988e102aa0c7c3fc80f50c0205f4ba4829b013e08320bec4cd063e1fec3bc8483147e28ec01586b51456063414d834081eb133418f87f921f61dfc24184e71466441487e80ef0d062ce49f180f481e3055401480f1146503d65c38b8310d62dca078cc5727c22dea04fc02b183d026e00282db185d007600e8cb280cb007464c40218cfe0902002c27f00420b6c0e58297055e01940be8413005a51c404f87f921f61dfc3fb9149000a087c67240058492104c2738ccf031e4414a3a943521fa03d4078809b0a9e1a1465d8ccd123a03242ea80050c3610120c7c21f149905f627e93a9233e206c27e82fb021b1c94a6481c511b5019601082db039609fc14b8413005a0abca38809f090600a427e91990c2a4cd4356830505620194667409f863e16942668a5080cb00b4300848309fe1fdc3fc87fb0ec21bec37c859b0a9219bc21484a121a20194662833319550196241821909ce13343428aeb031e05f419983b10766043452180651226027c00242b1ab8646643ea93a90e0e1c14044938f2ef2557c03d8ae6855f008416d82972dd90ab69f18b8e852f055464e4287884a0c1c9f24249884a092213fc02104262e3a10ac5a925ae50620f7c421082a32920e5c02104322bac2548af883130c1495394c282c7286c4448a8e81c72ab410a8a2280cf1214b00402182c6) (ReplayFast.packedGroup 6 0x432208eca3d0c9e28b2053c131014d04561178e1c81ff2fbc9f08dec81fb010caa240fb94c20c6469140e99ac20c2c6a940d38352058c54540bf952e20bc54d40958a16141c212813280fb08a41118ac280e708a411189f280ab493c02a87c880d7028c09d4067ac2e182a030c1b10376422cace8fb480ab165423b404b8d6a2c32007c00f005900be8b39262803f0d6c866400f805e090c002801f0cb24cf427f800f011216dc214813d23421c9c34a82392676056c025826b027e03ea007c00f0486001400f8659005e51fc27f806103964f5c48680550936019c03592ed090604aa035c29d00e6097c0c381c50e21019e121800500c2072c00f805501e613fc24d890d27ae00bc007829d0cb251fc03580950dfa032c06692d927b2140202ac06127ae090c00281cb005e007c32c85b70852468427c828f276601cc04a400f8486001400f8659005e02fc044807d04860014017801f0cb201849eb8067001e36242ed82f7012a01542e640bf827a468434a82392bb9015627f8429093601541dd85ab266214b4a8181690d2a544a04ac4ff00fe180c30885cc80fb090c002802f267a13fc13f404ba7ae1964025807d0bf219a2035cafd00562cba02ac4ff0936120c84e401f803e090c00280c1005e1c946c4806127ae01f401793350486001417b919101820f04bc089170e4a0254035958f00a901f617b80cb019a07f420d406ba66a4a4ca6f828d2abd01860178243000a0bdc27f8e5d02b5007e01784ff0486001417b801f00c2003e11a82f7001e488c1e14061853a034a00fc243000a02fc0e5890d27ae00bc00f82a11b1201ac24180e900c21c3c976807d00b604aa030c02f1b12007c15080bf048600140e5890d00d603a49eb82f700c2575c039955f03f205aa035c1c10355018600f80bf00d6090c002960f039624349eb802f0542362424180fd0a02045407480732212018c809806101fe1c1c03e40ff836e03fa08ac0e900e64b74030883e81fb00bc6c4801f0542090c00280bf0396243403593d705ee13fc12892d9030e4ecc91185290a4a0714388849b022a11c40a980fd24f221e208ac39906fe18ec104918701d203fc0dd8fbd1f5211447b840ffa1de434c228907081d3139c144822f01cf088c565406b848600140e5890d005e362417b870d04c2097ca838483056a01aa05fc02f003e0a84b764073862e2762035d0e721d241fc0e98657036e2b2a00fc243000a0bdc073801f038202d42629506803f039c9eb84df048600140e5802f1b120bdc033801f00d61c4c05f8073041501ae0e29513058208e4ab1820a803f090c0028067121a00bc00f87090285019e06580cd082e019a00fc243000a00bc34e8187003e1a5417b811d02a612fc035811503360d1412d827c80d716a402a401f921a090c00282f70216051cafb95732b0a01ac00f40bf858202fa073c243000a0bdc27f80d38606056a05fd71b2a2501ce2c28609269a4ac431d8715072e0e44286401f81de120c00f8957063d012e06580cd030e1402017c02d01a6012c121800501da00bc22382f709fe4f5c0738235093a5b5c793878f038e0fd48378073017e0a1407480cd2bae105c48f40e981da51fc17b903302a60824319818b24aa14a40c3826b027e03fa05fc23523d203a2039c44700e6453c05f40e7805e034c0aa82a901cd050e24190a081a7034c016412b84ca3ed2069c02f04860014025947f09fe056c6d382f706061964aab812b028e111c37380d3017e498c27c80f28257555c121812b000904f621484f9037207fc47a412b8906111c27f849d2e0640cc18f82cd01a6436c15882af033e453c8a98063035d034e22386e70852095407980d2823f04f4afa406b8fa6442408f806b28310486834845121850476afa82c1038e5784211411580c248e4afa92492b0903a620b960081cf111c27f849d2dae4282069c44709fe039a05fc44709fe1274b6b80be8097012c074814704860014017844701a613fc24e96d7022a41ba069c2f701a6030208ac0cb019a105c82980170242137caf58fb481d3012c0178243000a03a417b8447252603f40a984b309fe1274b6b906f21a2114487686e7233608d49fa82092446066414281970b16105cb6d40fda29e0b1410440e9805e111c27f8243000a012cb6b849d028605549eb960f07ea0a4a073cd9d094202fe83790d108a243b2025d6ed005e111c121800505ee02fc0a7804b2332034e99a81fd0c72148a025c243000a0bdc05f83030096070407e832b03c6090c00281c1019a032c017844705ee13fc241802d0166045420d404b809602fc0a38da701d200ba04fc6b504cd012e017844709fe012ca388931013d012e01784472dae369c3738243000a0bdc05f81470606012c22396d709fe127401684dd0e6a098407340bf8486001417b83031b4e00bc22380bf0e4a13f48cc93352526025431c86ad29da042c3e9958f23ea061c13580ef090604ac27387750ef21f9c3fd8457094e141a05fc02d0486001417b8303017e070407e860529e20b0a05fc0bf1b4e00bc06980e9888e1b9c27f849d2dae012c87690db20de0154219845121a2453c1c083832abd034e223927929b21f4c05b80d2817f00bc22384ff093a5b5c0a1802f088e5b5c27f849d1b4e1b9c39b9471017e012c87690db20de114421994d521a2))))) (q (q (q (ReplayFast.packedGroup 6 0x26c04a84eb28e203c404987f90efe4ff451c82271421025600e8065000a003451f8c63190a133c37a401d82aa0194002801d012a031cb3487b90efe4ff4519409580ca0034637401d812a007406380052cd21eec3f8809180ca02440ca8c56818f01946174095812a0034209819e812b120c06380e3003b007404a40e380ca0014617809101a70b244cb40c7812a003400b8065000a30e463182c9082a51f43fc88030f421d9cbb182b3033e1ef4b549506812b01941258c2e8127019412b850880cb001403287210952031c04a809b01a6024c241848d0826176c0718a851b0e2f5c09893fd05a2069c0df877d048a345a071c48308260b9a049c0d3012a026c03284a9000a13ac07a80930a0d025603284a909d6001406980e3012a120c20980e997ae04ec54240e38fee1fe4427877f27fa08fa069c155018f0194254821d1aa5024e3fb87f9109e1dfc9b593fd150902368b8866880cb0014032805900e3104c00680ff153901960aa800d043a359a02cc00d01062a7200ec00d1c92005a006c059001a51fc002401591e64472006c00f00ca01640468093001a13fc0ad841309ce0164046801519ca13340328071049214243fc90fb022200742e994b0802b0054038802d00ca0164184808d0127088c5ca408d845e019600684ff02b601640068c9f011a328c038806519360c2c0498b88811b01640068c9f00e213fc032815b001a0164184822717110196006805900c901c60028059802a0164af88071001a0234063947f122e52bc3f184e703fa120c0e481bb04462dca063c08d00c201c2046c41309ce01c402c808d018e51fca578483039206ec60f40c7882602342668071005a541c0778483063e08bc3fd87792bb22d42046d5f100e20234a3f81fc811b57c4038822f1c3501c6038891700b101c600680592be213f40468d6128fe03049d493350c2a1ab4038408dabe200341218647005a0234074809385f61c94a8381c122de058a046c00d043e30ba03bc82f1769016600684ff00b2056a030c22f04462fa202cd5f100c2016403b802904462faa02cc06100b20054016800d0fc6139c2418077037631ac11782231c32006c5f54077801a358a030c0592a7a1a2202cc01500b200346bc802d045e38fc0308c870036088c6044061801a08746bc405980b200540168061045e386c00d807584462fb2030c059059231b46f582df040101660068d64802b5bb4006c06100b200a400a800d267a01d200ac6c300e900360aa8061001a016401485db09ce0054124822b0a121fe4668912b05aa293203ac09303824b4c39293350502569202cc08d001e003400a815500b201d45c7830b2946291a03ac00f198229349f08b9480b3003c528804f97324f84662400d89fa013c006802c809f13f4121806103da0054177872502aa016402794af0bbe206c8cf80c10bb61ab430a83c109065e0403a81c101265694145853f275e150442e94f720a6557c1ca40758106086c241850b0ff243ec27380d300ea03ec50940758906142c3fb87e709ce043cb08807480b3055412180590826020c0a14059802a016406380eb043601dc07184e91519016602c8ab30266302202cc48f00b2289454784e9017d0166306842500b1038e03b9079018e288a030c061011b193c01640599c7e01647004061802a00140aa808d00c2104c2ed804f018e03ac212807701c628ea075caad091e4ef4425821b2db1031e9fe96350f0e213470c84250fe61cbc3064061800a023426684fd02aa03ac00a84830106120418f87f70ff61e943bc8a99295e206c35680c70e9a01840c78a2a80c30bbc27e8155295e206c356919f03ea018450940c7947207d4691408d82aa001400a808d0826176c0278a9b099e4ff43bf87f9032a0774212976b1c0902360aa800501062a6a03bc6c92779018627e810c802b055404d80c7063616c4a3f8005295e030430a93350d5a013c0ec818b001e176c04695c30bf6054442e8701080e031496f8077002a120c3ea90d121ce42fc1a9806113f9023600282fd010600540468a31023a28ac20a84cd00e9031e04d947f000a4cd435680c7040e104c1048a23042628ea104c689147a084c5124207a8fe001454c84811535031ea3f8005266a1ab4267808308264ff43bf87f9018e06546f440c7800a1a24a4484e917c2084c630408bad760a2a03ac10f0906139c282808b0fee1fec063807483ff1e043bc95d883bb30141098c82818b07940f5856f0386010c1ed80b8811b086410989f280ef139c06240718bb607742668cf30906139c08781ff05c630b4046878901161fdc3fd807100eb1e943f3877904ee115c22c8075025a10ec03b879883ff043c24190ff0f561fc43c48d5283bb139c61b8d5919f6032417184150906043c0ee41fd8452087457041dd83ba43fa0fcc1f9193906060c08d7b0d7233f20fcc0f714cd022e273808a83bb1ea43d587630fd6573a0ecc305266906ee16f8644835f054418d41a98e760a0a0c0c4470301067eb9c838c822f5b5c08b419b88fa07620bdc17b0b39065e32e88ae831b364cac1418b8a4a0c32075c243000900860758020830f0b040ee416b85e2081a0b1c8a70209053e2788236829733444178ccc82875c0c54c8a49153622cc542413b90fe379a099d3e11c0903a66b280e9176904ae83590d90896) (ReplayFast.packedGroup 6 0xdd41af90c485372204849408585361c5c0428874853b3d847b283651ecd012e35c804a8393068c0e481bb033613542c1429b8e2e0a6c1b3834f1f490a6e7cd835b215d0a6635a82e110b506a60d481811add098eb7e826283ff03dc0ff9104834f05540d34297828e09f2149c0f72ca259aa148c095098d0a3e10c81dc831704442488132823b1bac0c5840d02390a362af85650cdd000600096b0834300040d0428b80022242144c00129ad0a1e0009550850b00045fd428380022dfa140c00118f909fe0008e3884ef00046e9427580022aaa133c0011b5d09960008dd084c30004611425f8002297212dc001192509660008d0c84af00046984255800234ca125c0011b1d09260008dba84870004690423f8002319a11ec0011c2908ee0008e16846f00046b8422b80022e4a112c0011995086e0008cde842f0004670420d8002338a104c001174d081e0008bfe840300045ed41fd80022f320f9c00117f907be0008af083d3000456e41dd80022b220e4c001162d06ee0008b66836b000453d41ad80022a520d3c0011551068e0008b68833f00045a7419b8002281a0ccc001166d06560008b26832300045b2418f800237f20c5c0011bf106160008a8882eb00046f241698002346a0b3c0011689052e0008c4c8287000451b413b8002316a099c00118f504760008dce822b000465f4111800237ea086c0011b4104260008dd4820f000471e40ff800238ea07dc00118fd03d60008c0081e300046d140eb8002360a074c0011b3d038e0008ca881ab000462040d380022f02063ca6b0146353a05fc1b7036a395a056c61320a901461708050813b09c40b4820a8137156c91340958e4e1ca40c840838a3a4cd200bc001002e308a03fc00117cd01de00094fa80eb06b40cd807502120d9c85d407586e65bd2038c0011abd018600086130345013e0008c30808b00045db402d81aa035c06e8f5480572d543458aec8053000412c4017800234d468d84911a19003e00095b8801b00046ff40059c220006007800080070704093816703c50006001800d008a00a4275802d000a005c00093e127c64f7ca16848f0ba6330c8d081ee800300040018b8e800b00b400080450006026c0274001800201c403a800300c201140028149082609d4015860100b2325203ac00100c201140028149000600340388cec800300040018061008a0014209800d14a6005c015860100b22902038c413090601d2022c003000a00a427580450e5613340168ccd0296109404a8b8e808b00a42758003005a0114666887f171e120c2094045805a00a40018005001a005c0308cd100e2104c015804480e300a42758003055901160228c8e805b000c0008a488053000c0068cd28007000c0148083005a01dc03f8071091a4ff43bf87870ff2213441894350ba646846c34071800600a4038807700fe120c20984eb00024ff43bf87f9106203a204ac6af0a1101fe26793fd0efe1fe40ca8dea80ef00b403884eb0106000c014800100fe120c209809500ee1234537407785a613340008a8510621fe487d8076812b000405f8a1c80ff000454d4071805200042418070800701840418029012a120c209967b00fe000c26e87350d064ff43c087a3049a2e8c1108b0280ff120c20984ff00fe08845f2409580520004241802d0826555c54b82271439020e0148083082600041734083890600a203ac00508261abca4040599cee020a022c7230c0e020a014c05909d601d400080292e06016427585070fee213c04a802d14b20b949ab85e52716104c30a8a9b143a2a641698175017e174c8d081f3008a280a04ac00100525c0c02c84eb0a0e1fe43bf93fd00b213ac00080292e06034c5338a9b09ca59ec54c408385e2070488e82c7016602b411d837d0b6a008a02cc059001a020c20980fe80b300040068a9c805300a4275805900eb133c732850680b300b4aab8001152e08b45014029800200b40068029082601643bf87f90a16555c106406180025bb202cc02d0052104caab93fd0002003404e402980b20006030800d002e0014014801b0002003c1118b8e8053000400780610052120c2098ccd044a2e3a014c07500c200a43fb884f044608a43fc90fb0002003c04a8b952c3e2e3204ac001001e003400b800503820c2405a8af726da044203ac061001a0004007822f19cd0186000800f052d00a6000800f0492142a000c005001a005c014801b0c8e000416481ed012a13ac17096692c0a1edc3dc87bb109e43ec3f8939f0af6018426694072ade20c42e2854f0d0e264c31540618052003400b80050002006c0308074812b00343c6409385ee0fd40cc912110a60a62030c00d002e3924014c0010052024c00096690f761fc4486867728f900a6014806081270004006811480ef4e048d0404581120112000c155000a003400b800100360612022c07902e23dda000c095012613ac0008483082601dc6b04001812613ac04a82d302ea174c007800d002e00146b0882f176a104c0e080b52a0e07a4b248cf3008a00041788106812b359400680171c9235946b08005001a005c18482271769024e0aa800d1acd02460e082f1110609c4032c1c105e2220c89981990ebe0afc0f2401d8bfe225c33c4005800a024c00e93fd0efe1fe4048401d803a01945194093803a003400b8065000a)) (q (ReplayFast.packedGroup 6 0x140b58a6f01c603dc075871f2c6658d423f877d0f0203a42e987a300ae034c67f829f02d629bc07180f7039a40fc0ea88451fd5034e00280e301d61c7c0b58a6f2c661df4b1a80e901ee11fc2e987810f46015c16881d32cd5015e0b58a6f05a204c4069967b19fe08ccb35816f01e2079402b81bd048a0352075c16b14de038c07b810d2aae03ac0ca8089014601e47a78f6b015359bcb414027804e087461e40278446092c0f6816b14de03bc01380a909ea03f40b2822f0315059653780a919fe092c17b855709ea08bc21a8da481fb092c17b855709ea08bc6d2856d2c6a0b74074853d19fd02a60548d9681df092c0548bc509ea446a054c177015208a459640a9849602a40b287b90efe03f412582fd01de33fc3db884f26ae1f8c0c780e9092a13cc11794851b21063e16793531b0d03be1258193031e08d40b287b90efe43eca3a9105286a43f404c80ef0ba61a0c13580fd08c21d3a0c7c18f04522b9a0cbc60110c5064e11782291651063e0c781771b29063e12585750151062e5e18ccd0f0a310a0bbc24b02ae0b845378177031606fc3518d808317092c537822f05c24e443288dbc82ef51c41179557223105ae0ab824a81d303a46a18229165503a60ac80e881fb554c6c040a982ae29ba049c327065a03f4a424067896a12ea027c4f30eed011e3958647009e01ac0ac804680a70a74029904306e64112029c36d06ce412a023c04f0e56191c035882b05461cac323804f00d6055c023872b0c8e013c03580670a2e014a033c72b0c8e013c03584d90cc64512029c72b0c8e013c03584d9228a1cac323804f00d61c648ce882b020a4e440e88595042a021c81f4047aaae1cac323804f00d64e444158053093202240ab804700ce04140c5817700f6077a033c72b0c8e013c035805309b2024a023c72b0c8e013c0358499008e0c9cb7e9591255d014e3958647009e107c035404f809e136402984f700ce198c28c80938e121cd2033c053009e05642ff8ab900ce013c02985fd0bfe055c05e80a9020a17dc2f58247008e19b431e888f0586024c28b87108127014c2fb85eb048e011c391869303a205ac0e3809280cf013c02985fd0bfe055c05485f70bd6091c38c8499092a5bf438987192756019a0c5c0bd1f963d7c81d903706da06fa033c089017a041403380871f963d7c03d81be80cf02f403c861d1c1a3d248b18d85037d013e02985ff0bfa02a40338155009d019e02985ff0089014e9e5967b228e056a023c72b0c8e014c03580470b56075c0c74047808e064a027c001020a02f40528fd2808f1cac323805300d659ec2ff85fd009e02a40cb815b0316011c270806703ae163caf583a283171cac323805300d659ec2fb85eb048e126c0ad84e103ae16e42c8811b0529013e395864700a601ac0c985f70bfe17ac123967b0e22062c0274193832e19ba000c0010449014e0cb84d9256e014c32e8709255d014e9c9819700a612643498699252e1c340c5939110560f4c33781930bfa5bf410a81e715ae084c55f41e7811202120cbc65f0e56191c0cb914700d5065e32f9147032d06fe1648a16832f197c9e5818facf6056a0c5c69909d904e6277829881ff06b407f81078052089207fd63500d6191c00240bf80d24a9a045c19b0432050a008c1c105d605bc0f289252aaa065cb3780112bea5b0c05f82c703e216ea035c08b00d600140ad952900890326132818b01fd011603b8044814b0adc05281fc80cf39243a58066811701ac11b8229037501ae002806b04aa055417682750052085c083872528fe13f40609335031e185406481bd01160b1a064c25505020b8c064823305a203dc255816f027204dc3be879f050e07da09cc0990146028413b955d040d041e0028029042e08cc0aa827505a203dc0988107056a0b940df828103ce0ae43b281370272026405082771116081a0f3c0050052055413a81bd031e07ec05081e683f706f410b82d101ee04dc149878302de1f6c0fd81cf040d07eeaaa81e504ee174cb2a41bf820e0b9415a823302aa09d416880f7000a06fc10381fb037a079c09b82930efa05bc8a4955504ee5a540c741e7840e026405181e7050a09da0fdc2d104660ad408382e5037e081c09882b903f61d940b7813702720264aae8276837f04c405081bf2c9501ae014800500d6093c12f95290359097e9ba84c91c8e1a0c112825ba27a0932127c00500d654a40828e470d06555c0a485ff04b2096c12f82612d9a03dc16887810f46093c0b781eb002205a48f280c9200d06ce0aa8a1c80d701ac0aa81ac80d70014aab81b304b2096c104806b2d9a134c07b82d10f061e043ed87a302d2594c9d241b3826a0014aab81b3045607f4b6682b709a61e0c3c087db0f46093434187330ba64e9410041b3844a0014aab8135014a02f407b96ac803f06cc150801f055a3e8a04fc09f11bd0b3626888010f7e07ca015c02b16a50b2e04b815a814b029405081b48593073415b80a114d904967f28fd5024a3d22162c71d0a550b0603d8f851f120d447c140fb843203ea078c0f101a60b9416042c3a7561d5a147c213051d0b06a9d87ac856b1c8438f81068567351c0518a6680a713cc24a8052856341747c38125212d0abe24c83a6855b0a841ac8fb2854306cc00f836f06ae3e9200fc37306e2007a0d9c1b32dfe) (q (ReplayFast.packedGroup 6 0x22421585cd028e05f40878afb043230620becf6d0e1e3dba096c16500f6185410e822902022b4c087812d0eea213cafe831b15c50406101810082f305f40bc80d50cda0a3413841bf808e13d424c863d0b6e22ac27c88110c5e4a348ce83dd2d6d01f603e8b1104422eca089c11316d608a46b94113845e08b458d402d85ee044c0a9959f09ee00a4151802c837702f40e086b083734a7c38283de804f3edc0138f9e83530a3c0f48221050504f650e82210335043608681a901ba04f486341a99f4e04cc7d7404380860f6c8ec41a5844208a40ca93911769068607384f5157100ae0158229041d03e616d80f8816f097405b40e781ce08a411682211771039e0738227045e2af2073c0e71631012e0258b0b0d7e2dba028c04704460874114819f158a2b645aa8a0328da2d5c0288099014659e42158b32833b32741148aec832b0654117822916a106566b0822d162502a609f80a8832721f40c9909108a2427a0c9c44b0535064607b819a820318bc080418f8cea067205bc18f016e087c56a418f816e2c620c6c34d0b45062e1a6926e804f0da401341878832009a0bbc411004d05ae1b2802682cb121c013414986b2009a09ec355004d04ce1a78026803b09a400e411f85a258a2059d1670165046e168829282334c8c131409b8cba026a08bc82b0051045615d81868223025433d4101812a0d2207ec647275201aa079c1c105d60b1a075c05d2d86109c921407b80f6009a06cc0d92e21035602b93330cd902de11480b6819f033c5608223161d033e1108229176102e68008123201102de1168219186501d603a83a9004d014e013805322721e6a059d14f24c60812058c5d9004d02b608380f7026a029405e80292d59010600c95572cf6041c07b8029026a041414580ac8033041c07b80b72ec21e043bc80b90bfe010400c85d1057e02cc3c58027016257640cf40b188fa12242ed833d2d5d010605c85ff0ba6041c07b80b72ec21e043bc967b0216046c2ed804104ca012413f40418912394a00cc0b1038602e42ff85d3020e03dc05b97610f021de43c187db008259ec174812f0032099405196550221006608380f70052122400c85da8173041c07b80b72ec21e043bc80412cf60ba401480b100b2070c0978117003304d400c95b52c9a033c05c810100ba3d1c0518248816f132426a84d326ea09da059d67b008204cc10c8190816301e40cf40599cee5a1c0f2404185d2041c07b8029026a07040a485d100b2023473b81e500820b1c0b7807904625a1426a81ba811b07040ed40418382447473b81e501c2526cb37804104f604047af40598c02016200dc15500360112043d23d0119021624c85b7058901b693c95d702a501863098087005640f2007c06d00c2003c27b84fd0109003e030800f07ce180406a802708520bdc05880b302ae3f1405b93e90422054a059c06128fe01b404240b180c201b400783d707d218042fc85ed01aa009c21484f9012a19ec24e854d05ee055c05b815304220aa404f4061801e0f5c1f485f901aa009c27d8060815717e407e81b880db003c2fe864702b205540554061885213e407e813c801f03540138429001e01848a7806d02aa02cc034883b1f8901b6007806101aa009c21482f7016213dc075806d02a602fc2c4866480db0bdc05b806d028e4a9c8aa40eb82ae02c60078061016202160798084815701ac01480ff034e095c10d84d50516096a030c0d5004e003c19f8429249e491407580ab022a01840aa802901fe0a9ca0c819080c3191c035872b0552056c0e58060822b0cf427d84d70926165c23c83a9113e0c841ea846b052102ae07580d5004e003c19f84fb08520e141bd8597079e02ac23a810b0c8e04540ac806b005203fc0d381912c76086a08ac4fb290a056a075c00f07fa13eca2e94850c8e01ac014872b054e0182059d2a704e6454a058c4fd060a1532007c0b1001e03540138429016613d40ac8157055257cc04fc6e701d606a41148223013e2b32059c0b100520a9ca3f8084801f196400d890503820a9c2ed95890dce044c059800f01fe418c08782568167070408980b3120a196406a802709ee227c09e86130885044e17b81472bed02c606a8027022a10a43238113064602c401f83a1092601ac014872b054e184c14580012079044e32382f702ca051c08c8113023d0596013811509f6227c2208473092601ac014872b054e4a94309828b0349045627d82f7006e4424353815281fb0254b5240b7a9b21f4c05b40d581fa03540ac82a8821b3e7406e90b681fb0354079864700d600a40aa872b069a03ba079c029054903c60889635022903be0c684a30c260414145800120a1035697880d481d33fa406d909881ab03a406a80ef1f26426c1ad909481df03341a6933322e219b206cc0dd01b23f8a075d09901ba3e42074c647085601ac395802900c1035606a834d01d20564aab947f0bb603cc00786e701d600340b49649020d03ae1a684a10666068486740e981aa0d34079834d01120aa4016842b09420b0402283db07b202ee05d81ea81c7035c06d8fc081ab035415482a702b200a206ac2f72ba657dc0e080d50856569402240d5869a0224016409d8d3a1a5404e401f874e007c0134085801e585202bc3a3010a009e02b80271a81015e0ac805681a7028cb2a40578052) (ReplayFast.packedGroup 6 0xc15182a9022e001c0078499001210b405b80e70382109c353815705ee0334a9880430d4a540c04d9165074a245c0c44003801e0024003842d016e039c213800b0026033406580030d4e476401f82968027055c003400b801e0024003842d01ce02dc21384f701961454005872303c245142f98021268d002e0078009000e10b405b8157019a032c0a38427001608bc1148dbd1612282416e86508017001c0048517001e10b40738427028a002c13e8013246e028c092401393f608b4534400b885a109c1cd80eb247207ac352959d0b522c6458e962f13f5001e0398029000e0a2402281c10012056c0a680cd0026002c057801503c6058c310950703e210c432f9132802701140ad80070512032c066814d0382008c009813f01c9004e00395d7052d001e14480450382002401482f700d257d410584bf09fa0b1c0098007022a09040f2865f2261002600d8289008a0704016801b00e60024353801b005600a401c814701521aca004c01b008a0a2400495d700e60362004c1c10012001c35480528037003c012801f2c4e006c3f189d5006202049228009007a015c24c803324fe0bdc01b80e70382000c01782a30802064c02d92b1226500de24c85b70c8618f2019c01b003e00c492292392c4e275427b8153057a0bdc0f18ab88063007cb13801b13aa1f8c012800f000e017403180310552126401981c50e0a164c8f192b6806700cc06b812b02421134224906680670134019844d08a2409a019d00d201500c600f805d001e00dc24c8031006602dc0e0802c806f006c3f180250095006e01b84f3001e124c3e6801b213500de279800f0926007c151803701ce02dc0e095a901024424031806708e500de01b82a905464f04279800f0926007cb1388510c7a204428c84db287a00ec1e281510a66021201dc11715724ceca0b82f7005a0274ab8403785520a8c00f927f00ba575c353924900125dd400180e710a2033c15b8ff5081a01f200fc00f0b9a007c2498037055200ec07380b7028e070415484f30926013c38287cd0a3201d4ae384db064a476429f403b89e6124c2db8811028e013c1e9851900ea235c19283e2806f01442e6401f8b9a003c01b82a9032a12642db863d017e007a01bc5cd004a003c0158037093200ea01bc05f0fc5009600781a1006e0be40e08025011e02cc04182a90125020e04182ae81270094015909a811f00942e6800f0926245c1548051805600ee0a382b0804b00dc0d081c105f2567caeb95a90546009484d4037834202dc028927f29be4a4c01b803b24f205040f54051816e06842e6964d2d1606bc0ab82a900a2040c0a386b280971b9c025902301ae426202fc6e70096426202bc2a90fc61b9c02580e880a30aa4012802a809b40a4818844b201d012e0258229030100e6a668044805703747c9402581b6003c01280d700721a9c015901e8073036c0158fe4806716dc31e88ab0e3205441e9818e8063003c55c81bf01cd006e203801b0056173406c9201052d00ae06b80db0056038caeb80391f96048c0a38fd480571a9c922805f243202e200dc0d701b6003c00d802b203e1a9c7f2402b81b600961ce8393070e00c40718fdf1fc23f9caeb805d2472152c0128fdb0056060a018c38707260e7406b86a7006e491480c901b2042058402692190aee196c2a59015200206c401991ab0319006e06e8407001e173406c8f8924023d7c00d839106f24c7ca6d8f8b1f0a3dcc7c68031036e060c8bb85528037037420385cd01b248047af800f1f0600cc00d8f8b00ae196c2a5924f1ef250642bc818d0057204c3e1818a8037037420380d90b9a003cb18801b0512011401482f70382590489981e50cba047200dc3851f0a023c24c84930a1e144c3f181471eda11447c8858729da582c1de8110801f0224007807b0036173401580d91f0e4c8c7c1816b02663e2c9838f84805700ac0c380508057003c0158d46810f359453382b305b21db4a3740518112006c03d8fb0805700ac154808900a20652015c157005601ce01482a28057006c007807b01123e1c013c18702ee099a00dc01b00f602242a3802b05520a8c044819501f2009c111822900a203b4562402780560aa4007819501f201ec0448b1304422ed408c802703820bdc13c402b80f655fa00dc42f001f02240078289008a07040ad801b086600aa034c2f72bee054a007c00f0329014e06c8003054500ae0d580b501b1003e044842b0b9a00ac999800f10a2224a007c089085601a455c82a9001e0362015c0690342022421585cd09ae01cc2fc85fd00a60aa404f80d909e647141eb9441015614c43508173021a09b40154053811201a455c842b0b9a05e4039808701b2471402980d4810f02242e6853129ee1c9c0d08ab9054608e434a80870cda015c98d820329b64b64129977500a255f458940878e1e06e4033868080e710ac03982a90cde16c438780932eed01ce0348ab9011210ac06c800f011210ac06c80690b9a19bc029d4fd10a22ae421584f702ae0334a4281732baa014c384826d03f2088c114807301ee2aea034c08908560404151860101a21734034807b1f0e043c7c2406980d2021a087c14902663e2cb8c8f82820310ac0cb90a50b0a04042df82a902d9040621590a5032e161404485cd10a205443f1812d020221443f1816500f6)))) (q (q (ReplayFast.packedGroup 5 0x393433340178052191c0359189002e1f7c9d281690026059c0c2802b8022046a00bc64700d61dc43c394750336022c03c851122a90036214842d020e002406080ff0c8e01ac8c4871f014a00940068017075a00242168407079a52e42e9892703e500360b4800d04020614172811b039e029a012c0a504b204240fe81b504660b9408d81cf00dd005e3ef878728ea06b2004c42d0cbe198400180090c6a0bbc0d495c3002e00a4153891702aa4cd427e831b03b2217438080c525be05fc03683a4802f06a40aa8020801f07bc110822a8013000c32f8429085a055400b80250012057414f80bd014a3faa004c42d0852000c0aa82ed020e197c323806b001e02f40528009005900960aa82ed0c8e00940359189005203fc08381a70056070402c402582aa0574012402d830a06d43ee81b2805758d407882650fba07ca012c155027a0554011c0a5017a041c004c0f700123f4a00bc00302aa10a42168017019203fc010801f815a007a00bc00302aa10a421684070c8e004c00a8107075a59ec035801723120b4c119808b01ee0124051946f2a6a047c2f185d70efa1e0c343815f109e45243ed83c9006a062c3e087cb0ea61d740a780fb0aa50086020808a803f05540a18213036500560a582190331004e09d821902cd003e88e80e10375002e110816729720662004c15500520412001c0f900060054004822901f2000c17984f7001e1cac0098157032a299c00580791aa61e140ce81f903fe4d0c23e810b02a6030ca428d47081a021a005c2f30e4e002a009c009044208a45da400f801208841148bb5001208b411480f900060bcc0e080131aea003c6ac807902ae29ac651846501ee007c010946f026e353c04c842b01760fba010c15714d6356465180f709ee0bcc3c187810ede1de4097812908fa042c0a980c3290a353c063840d01bd007e2e986011a9e51bc00dd34b01a5004e0d280099626088c5628195033e00249c88b54801303e4001872b0012004c022802903de00149d3809703220722009c009000614f407c8b1316ae088c56281570626280c2ba819c80131cac07c800300261f8c58980150446055c00482ab020a0182004c0f9000656d4065819500122b12009cb1301f2000c0098015808a0b2c0024013859e088c11780f90006004c07381130382055c09c8a0916da58d49598ccc80270b3c179801302722b340e08157141615d40078af4802713d41798ad116de07040ab8a0f2c6a2be4007c78529e2002e0468e76801352640484003801e0024003842d016e039c0e0800309ee01a2001c00f0012001c21680b701ce070400182a30016078c12881268017) (q (ReplayFast.packedGroup 4 0x15d40d6821d047e025c03b400d8002191c0358071047615d400681ac80030004003c00d02b5000600380290001001e0aa81ad28fe191c395955700d6006400f4001a8fe05540828001020e003c145861301de001c82680dd01b6035c7b48fd1200a5344918400fa66a1ab40aa81ad28fe0bf427e80fd2752245c00786d90efa1e9411f81f50485004607a81a302e20832007d10501ee041a005c007085d0026323800900d6003c011813c8013001c00485b70cde174c014800b0332059c0f7819b00365b32005c0070012002c0a8967b005216dc33785d300f2004c0c281b50116103417584f900220254187907b01e616cc0bd9382802759ec0149189020e58cc00a878301461f6c9d28013005605a2005c007001216dc33785d3014a551c09e40098012002c007c2e9004205740e085d10119002e014800f014a04f4a3a87830f0e1f6c426800b059a07f2004c0292cc1001e0038009085210b4006815b002e008e00c8022802f04f404591e701960192006c1550005001e006842d05fa001a006c00d02aa10b4038400d885a056c214842d0052041c00482ed080e0034181802d0ba6005c04c8029002a028c0459133124a1adc0bd8620802b00a4323806b2312096400a8199036a08cc0089684802f00a400b8259002a066401581b4805b) (ReplayFast.packedGroup 3 0x1a0c08380f7008e005c0bb85b70cda185411d868d05ca13c43a285db0d5a004c3884017820e03dc09a8131002e3f34050807e802f08cc9428fc5002249141728f650f5a01e40e781dc8017041c26a813504de1c7c00580a5017a242c0124009820e03dc09a8005002e002c8ad8009011201ec01381051ec9005e00281072c66135411980f7023e05bc3be82d902621c7caaa81bd0382091411f401580f60594097401388fa125c058400b801610c2000c005001a06b4000804100fe003e110819e801b0554000c029044a01c4007800d000208ec11e96690f6e213c0ba815b26d6138411f801d00ed003e00680010476))) (q (ReplayFast.packedGroup 2 0x191c03581ad0012090a006c00d0009002e38f8135020e03dc16c84d52c6608cc89a811f0efa1e0c3c0876f0ef20024005815b020e08cc07b813104de001402382ed0026101c214807b002a04a409785db021611f4ae980c30022022406f82e5035202843d680cd03ba06f402a82790b75004e00287a5109e) (q (ReplayFast.packedGroup 1 0x82400582008027001c0aa81ad020e004426a93690f021e8c395800101fe00a412b828b049900460028647000201aa006c1a900130004014800d000a) (ReplayFast.packedGroup 0 0x302b200340048029000e0014000815528fe00440d68013001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34562 : (runProg 6 (evenMask 217) (s34562,get4 s34562 0) p34562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h42 h64 h72 h76 h79 h80 h84 h94 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7042 u28 28),(R u1 Z3 1)⟩,⟨Z1193,(R (R Z5080 u84 84) u103 103),Z1193,Z1193⟩,⟨Z1999,Z5502,Z1999,Z1999⟩,⟨Z2776,(R Z5833 u103 103),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4174,(R (R Z7556 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1393,Z5163,Z1393,Z1393⟩,⟨Z2248,Z5581,Z2248,Z2248⟩,⟨Z2942,Z6108,Z2942,Z2942⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4396 u42 42) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u80 Z1638 80),(R (R Z5355 u84 84) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2440,Z5666,Z2440,Z2440⟩,⟨Z3082,Z6572,Z3082,Z3082⟩⟩,⟨⟨Z929,(R (R Z4593 u42 42) u106 106),Z929,Z929⟩,⟨Z1850,Z5427,Z1850,Z1850⟩,⟨(R u49 Z2589 49),(R (R Z5754 u42 42) u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3454,(R (R Z6817 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,(R Z7122 u28 28),(R u65 Z32 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5098,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2048 8),Z5526,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2803,(R (R Z5852 u42 42) u106 106),Z2803,Z2803⟩⟩,⟨⟨(R u8 Z261 8),(R Z4272 u84 84),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u8 Z261 8)⟩,⟨Z1452,Z5179,Z1452,Z1452⟩,⟨(R Z2293 u76 76),Z5605,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2993 u106 106),Z6216,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4443 u42 42) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1750,(R Z5373 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2499 49),(R (R Z5688 u42 42) u106 106),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6644,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4639 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1866,(R Z5446 u103 103),Z1866,Z1866⟩,⟨Z2650,Z5781,Z2650,Z2650⟩,⟨Z3564,Z6848,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,Z7248,(R u65 Z67 65)⟩,⟨Z1304,Z5115,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5546,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2837 u103 103),Z5870,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4310 u84 84),(R (R Z7758 u64 64) u128 128),(R Z299 u72 72)⟩,⟨(R u93 Z1493 93),(R Z5318 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z5628 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3023,Z6384,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z710 80),Z4504,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1811,(R (R (R (R Z5390 u42 42) u84 84) u103 103) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2520 113),(R (R Z5710 u42 42) u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3234 u64 64),(R (R Z6708 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4670 u42 42) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z5468,Z1936,Z1936⟩,⟨(R Z2679 u84 84),(R (R Z5800 u42 42) u106 106),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3632,(R Z6890 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4125 u84 84),(R Z7350 u28 28),(R u65 Z117 65)⟩,⟨Z1349,Z5136,Z1349,Z1349⟩,⟨Z2220,(R Z5564 u103 103),Z2220,Z2220⟩,⟨Z2872,(R (R Z6028 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z408 1),Z4356,(R (R Z7814 u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R u29 Z1557 29),(R Z5338 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2365 109),Z5645,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3045,(R Z6512 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4552,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R Z5407 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R (R Z5734 u42 42) u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,Z6754,Z3333,Z3333⟩⟩,⟨⟨Z1140,Z4714,Z1140,Z1140⟩,⟨Z1966,(R Z5486 u103 103),Z1966,Z1966⟩,⟨Z2750,Z5816,Z2750,Z2750⟩,⟨Z3680,(R Z6983 u28 28),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,(R Z7057 u28 28),(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),(R Z5084 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,Z5506,Z2032,Z2032⟩,⟨Z2781,(R (R Z5838 u42 42) u106 106),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4180,Z7612,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1400,(R Z5167 u103 103),Z1400,Z1400⟩,⟨(R u12 Z2252 12),Z5585,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2957,Z6144,Z2957,Z2957⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4414,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5359 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5673 u42 42) u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3092,Z6596,Z3092,Z3092⟩⟩,⟨⟨(R Z933 u84 84),Z4607,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1854,Z5432,Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R Z5764 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3488,(R Z6832 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,Z7143,(R u1 Z39 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5102,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2068,Z5532,Z2068,Z2068⟩,⟨Z2809,Z5856,Z2809,Z2809⟩⟩,⟨⟨Z281,(R Z4280 u84 84),(R (R (R Z7731 u28 28) u64 64) u128 128),Z281⟩,⟨(R (R Z1464 u76 76) u84 84),Z5184,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z5612,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2997 u106 106),Z6244,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4464,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1760 u106 106),(R Z5378 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2508 113),Z5693,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6656,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4651 u42 42) u106 106),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1870,Z5450,Z1870,Z1870⟩,⟨Z2654,Z5788,Z2654,Z2654⟩,⟨Z3577,(R (R Z6855 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R (R Z7264 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R Z1328 u28 28),(R (R Z5120 u42 42) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2197,(R (R Z5552 u42 42) u106 106),Z2197,Z2197⟩,⟨Z2841,Z5960,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z310 8),Z4326,Z7774,(R u8 Z310 8)⟩,⟨(R u29 Z1501 29),(R Z5322 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R (R Z5632 u42 42) u106 106),Z2329,Z2329⟩,⟨Z3030,Z6416,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4512,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1815,(R (R Z5394 u84 84) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z5719,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3258 u128 128),(R Z6720 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4682,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,(R (R Z5474 u42 42) u106 106),Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z5804,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3639,Z6901,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,Z7370,(R u65 Z127 65)⟩,⟨(R Z1356 u94 94),Z5144,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2225,(R (R Z5568 u42 42) u106 106),Z2225,Z2225⟩,⟨(R Z2889 u88 88),Z6052,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4364,(R (R Z7826 u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R u93 Z1580 93),(R Z5343 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),Z5650,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3049,(R Z6528 u28 28),Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4562 u42 42) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,(R Z5411 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z5739,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3370,Z6761,Z3370,Z3370⟩⟩,⟨⟨(R Z1146 u94 94),Z4724,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1970,(R (R Z5490 u42 42) u106 106),Z1970,Z1970⟩,⟨Z2757,(R (R (R Z5820 u42 42) u103 103) u106 106),Z2757,Z2757⟩,⟨Z3719,(R Z6990 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z7082,(R u65 Z24 65)⟩,⟨(R u24 Z1203 24),Z5088,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u8 Z2037 8),(R (R Z5514 u42 42) u106 106),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2785,(R (R Z5843 u42 42) u106 106),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z227 65),(R Z4254 u84 84),(R Z7698 u28 28),(R u65 Z227 65)⟩,⟨Z1408,(R Z5171 u103 103),Z1408,Z1408⟩,⟨(R u12 Z2262 12),Z5592,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2970 u42 42),Z6164,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),Z4428,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5365 u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2470 80),Z5677,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3099 u128 128),Z6608,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z959,Z4620,Z959,Z959⟩,⟨Z1858,Z5437,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z5770 u42 42) u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3495,(R Z6837 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7156,(R u1 Z43 1)⟩,⟨Z1254,(R Z5107 u103 103),Z1254,Z1254⟩,⟨(R (R Z2080 u72 72) u103 103),Z5537,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2818,Z5860,Z2818,Z2818⟩⟩,⟨⟨Z291,(R Z4292 u84 84),(R (R Z7740 u64 64) u128 128),Z291⟩,⟨(R u29 Z1471 29),Z5189,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2312 45),Z5619,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3002,Z6268,Z3002,Z3002⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4480,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1765,(R (R Z5382 u84 84) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z5699,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3183,(R (R Z6672 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4659 u42 42) u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1885 45),Z5455,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2665,(R Z5792 u103 103),Z2665,Z2665⟩,⟨Z3593,(R (R Z6862 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z7275,(R u1 Z92 1)⟩,⟨Z1335,Z5125,Z1335,Z1335⟩,⟨Z2209,Z5556,Z2209,Z2209⟩,⟨(R u24 Z2847 24),(R Z5988 u28 28),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u8 Z354 8),Z4334,(R (R Z7781 u64 64) u128 128),(R u8 Z354 8)⟩,⟨(R u29 Z1506 29),(R Z5326 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),(R (R Z5636 u42 42) u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3034,Z6432,Z3034,Z3034⟩⟩,⟨⟨(R u79 Z767 79),(R (R Z4526 u42 42) u106 106),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1820,(R (R (R Z5399 u42 42) u84 84) u106 106),Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z5724,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3263,Z6734,Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1107 24),Z4690,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1953,Z5478,Z1953,Z1953⟩,⟨Z2731,Z5808,Z2731,Z2731⟩,⟨Z3649,Z6914,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z139,Z4148,(R (R Z7387 u64 64) u128 128),Z139⟩,⟨Z1380,Z5151,Z1380,Z1380⟩,⟨Z2236,Z5572,Z2236,Z2236⟩,⟨Z2893,Z6076,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z460 12),Z4369,(R (R Z7848 u64 64) u128 128),(R u12 Z460 12)⟩,⟨(R u93 Z1590 93),(R Z5347 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2396 45),(R Z5655 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3054,Z6548,Z3054,Z3054⟩⟩,⟨⟨Z894,Z4573,Z894,Z894⟩,⟨Z1836,(R Z5417 u84 84),Z1836,Z1836⟩,⟨Z2575,Z5745,Z2575,Z2575⟩,⟨Z3399,(R (R Z6778 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨(R u24 Z1155 24),Z4732,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1974,Z5494,Z1974,Z1974⟩,⟨Z2768,(R Z5824 u103 103),Z2768,Z2768⟩,⟨Z3739,Z7009,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7118 u28 28),(R u65 Z28 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5093,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2043 8),Z5521,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2796,(R (R Z5847 u42 42) u106 106),Z2796,Z2796⟩⟩,⟨⟨Z247,(R Z4264 u84 84),(R Z7710 u28 28),Z247⟩,⟨Z1412,(R (R Z5175 u42 42) u106 106),Z1412,Z1412⟩,⟨Z2285,Z5599,Z2285,Z2285⟩,⟨Z2983,(R Z6192 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z556 79),(R Z4437 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1734 u42 42),(R Z5369 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2482 u128 128),(R Z5681 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3103 u128 128),(R (R Z6628 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z980,(R Z4625 u103 103),Z980,Z980⟩,⟨Z1862,Z5441,Z1862,Z1862⟩,⟨Z2626,Z5774,Z2626,Z2626⟩,⟨Z3505,Z6841,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z7240 u28 28),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z5111,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2095 45),Z5541,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2831,Z5866,Z2831,Z2831⟩⟩,⟨⟨(R Z295 u72 72),(R Z4300 u84 84),(R (R Z7747 u64 64) u128 128),(R Z295 u72 72)⟩,⟨(R u29 Z1483 29),(R Z5313 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z5624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3009,Z6284,Z3009,Z3009⟩⟩,⟨⟨(R Z693 u16 16),Z4490,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1788,(R Z5386 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2516 113),Z5704,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3209 u94 94),Z6692,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1005,(R (R Z4664 u42 42) u106 106),Z1005,Z1005⟩,⟨(R u109 Z1906 109),Z5460,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2675,(R (R Z5796 u42 42) u106 106),Z2675,Z2675⟩,⟨Z3615,(R (R Z6877 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,Z7330,(R u1 Z103 1)⟩,⟨Z1342,(R (R Z5131 u42 42) u106 106),Z1342,Z1342⟩,⟨Z2214,(R Z5560 u103 103),Z2214,Z2214⟩,⟨(R u24 Z2856 24),Z6012,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4343 u42 42) u106 106),Z7801,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u29 Z1510 29),(R (R (R Z5333 u42 42) u84 84) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z5640,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,(R (R Z6448 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4538,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1824,(R Z5403 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R Z5730 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3325,Z6741,Z3325,Z3325⟩⟩,⟨⟨Z1120,Z4706,Z1120,Z1120⟩,⟨Z1962,(R Z5482 u103 103),Z1962,Z1962⟩,⟨Z2743,Z5812,Z2743,Z2743⟩,⟨Z3672,(R (R Z6931 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z4162 u42 42) u106 106),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨(R Z1385 u28 28),Z5159,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2240,Z5576,Z2240,Z2240⟩,⟨(R u113 Z2928 113),Z6092,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z473 12),Z4384,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1594 93),(R Z5351 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z5660,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6564,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z908,Z4584,Z908,Z908⟩,⟨Z1846,(R Z5423 u103 103),Z1846,Z1846⟩,⟨(R u49 Z2579 49),Z5750,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3434,(R Z6807 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z1186,(R Z5076 u84 84),Z1186,Z1186⟩,⟨Z1984,Z5498,Z1984,Z1984⟩,⟨Z2772,(R Z5828 u103 103),Z2772,Z2772⟩,⟨Z3759,(R (R Z7021 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,Z7045,(R u1 Z6 1)⟩,⟨Z1194,(R (R (R Z5081 u42 42) u84 84) u106 106),Z1194,Z1194⟩,⟨Z2001,Z5503,Z2001,Z2001⟩,⟨Z2778,(R Z5834 u103 103),Z2778,Z2778⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4175,(R Z7582 u28 28),(R (R Z189 u72 72) u76 76)⟩,⟨Z1394,Z5164,Z1394,Z1394⟩,⟨(R u12 Z2249 12),Z5582,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2946,Z6120,Z2946,Z2946⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4400,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z5356 u42 42) u84 84) u106 106),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R Z2456 u64 64),Z5670,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3086,Z6576,Z3086,Z3086⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4594 u42 42) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1851,Z5428,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z5756,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3455,(R Z6829 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z7126 u28 28),(R u65 Z34 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5099,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2049 8),Z5527,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2804,Z5853,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z262 8),(R Z4274 u84 84),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u8 Z262 8)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5180,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5606,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2994,Z6220,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4444 u42 42) u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1751,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2505 49),(R (R Z5689 u42 42) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6648,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4640 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1867,(R (R Z5447 u42 42) u106 106),Z1867,Z1867⟩,⟨Z2651,Z5782,Z2651,Z2651⟩,⟨Z3566,Z6849,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,Z7249,(R u65 Z68 65)⟩,⟨Z1307,Z5117,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5547,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2838 u103 103),Z5872,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z300,(R Z4312 u84 84),Z7769,Z300⟩,⟨(R u93 Z1495 93),(R (R Z5319 u84 84) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R Z5629 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3026,(R (R Z6400 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z712 80),Z4506,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1812 u103 103),(R (R Z5391 u84 84) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),Z5714,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3235 u64 64),(R (R Z6712 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4671 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z5469,Z1937,Z1937⟩,⟨(R Z2680 u84 84),(R (R Z5801 u42 42) u106 106),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3633,Z6893,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4128 u84 84),(R Z7351 u28 28),(R u65 Z118 65)⟩,⟨Z1353,Z5137,Z1353,Z1353⟩,⟨Z2222,(R Z5565 u103 103),Z2222,Z2222⟩,⟨Z2878,Z6032,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z4358,(R (R Z7816 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u29 Z1564 29),(R Z5339 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2381 u106 106),Z5646,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3046,(R Z6516 u28 28),Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4555,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,(R Z5408 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R (R Z5735 u42 42) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3335,Z6755,Z3335,Z3335⟩⟩,⟨⟨(R (R Z1142 u88 88) u94 94),Z4716,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1967,(R Z5487 u103 103),Z1967,Z1967⟩,⟨Z2751,(R (R (R Z5817 u42 42) u103 103) u106 106),Z2751,Z2751⟩,⟨Z3684,(R Z6984 u28 28),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,Z7059,(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),(R Z5085 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2033,Z5507,Z2033,Z2033⟩,⟨Z2782,(R (R Z5839 u42 42) u106 106),Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4182,(R (R Z7617 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1402,(R Z5168 u103 103),Z1402,Z1402⟩,⟨Z2259,Z5586,Z2259,Z2259⟩,⟨Z2959,Z6148,Z2959,Z2959⟩⟩,⟨⟨Z512,Z4416,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5360 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5674,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3093,(R (R Z6599 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z934,Z4608,Z934,Z934⟩,⟨Z1855,Z5434,Z1855,Z1855⟩,⟨(R u113 Z2605 113),(R Z5767 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,(R Z6833 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,Z7145,(R u1 Z40 1)⟩,⟨(R u24 Z1219 24),Z5103,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2070,Z5533,Z2070,Z2070⟩,⟨Z2810,Z5857,Z2810,Z2810⟩⟩,⟨⟨Z282,(R (R (R Z4287 u42 42) u84 84) u106 106),(R (R (R Z7732 u28 28) u64 64) u128 128),Z282⟩,⟨(R (R Z1465 u76 76) u84 84),Z5185,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2300 45),Z5615,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2998 u106 106),(R Z6252 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4466,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1761,(R Z5379 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z5694,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3158,Z6660,Z3158,Z3158⟩⟩,⟨⟨Z992,(R (R Z4652 u42 42) u106 106),Z992,Z992⟩,⟨Z1871,Z5451,Z1871,Z1871⟩,⟨Z2659,(R (R (R Z5789 u42 42) u103 103) u106 106),Z2659,Z2659⟩,⟨Z3578,Z6856,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z7266,Z87⟩,⟨(R Z1329 u28 28),Z5121,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2198,Z5553,Z2198,Z2198⟩,⟨Z2843,Z5964,Z2843,Z2843⟩⟩,⟨⟨(R u79 Z340 79),Z4328,(R (R Z7775 u64 64) u128 128),(R u79 Z340 79)⟩,⟨(R u29 Z1502 29),(R Z5323 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R (R Z5633 u42 42) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3031,Z6420,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4514,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R Z1817 u103 103),(R (R Z5396 u84 84) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z5721,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3259 u128 128),Z6723,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1091,Z4684,Z1091,Z1091⟩,⟨Z1947,Z5475,Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z5805,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3641,(R Z6906 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,Z7375,(R u65 Z128 65)⟩,⟨(R Z1358 u94 94),Z5146,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2230,(R (R Z5569 u42 42) u106 106),Z2230,Z2230⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6060 u28 28),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4365,(R (R Z7829 u64 64) u128 128),(R u65 Z452 65)⟩,⟨(R u93 Z1581 93),(R (R Z5344 u84 84) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),Z5651,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3050,(R (R (R Z6532 u28 28) u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4563 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R Z5412 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z5740,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3392,(R (R Z6763 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R (R Z1147 u88 88) u94 94),Z4726,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1971,(R (R Z5491 u42 42) u106 106),Z1971,Z1971⟩,⟨Z2762,(R (R (R Z5821 u42 42) u103 103) u106 106),Z2762,Z2762⟩,⟨Z3722,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R (R Z7094 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5090,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2038,Z5515,Z2038,Z2038⟩,⟨Z2786,(R (R Z5844 u42 42) u106 106),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z232 65),(R Z4256 u84 84),(R Z7703 u28 28),(R u65 Z232 65)⟩,⟨Z1409,(R (R Z5172 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2273,Z5593,Z2273,Z2273⟩,⟨Z2973,(R (R Z6168 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u79 Z551 79),Z4429,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5366 u42 42) u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),Z5678,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3100 u128 128),Z6616,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z960,(R (R (R Z4621 u42 42) u103 103) u106 106),Z960,Z960⟩,⟨Z1859,Z5438,Z1859,Z1859⟩,⟨(R u113 Z2615 113),(R (R Z5771 u42 42) u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3496,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,(R (R Z7157 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),(R (R Z5108 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5538,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2820,Z5861,Z2820,Z2820⟩⟩,⟨⟨Z292,(R Z4294 u84 84),Z7741,Z292⟩,⟨(R u29 Z1473 29),Z5190,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5621,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3003,Z6272,Z3003,Z3003⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4484 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1770,(R (R (R Z5383 u42 42) u84 84) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z5700,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6676,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z999,(R (R Z4660 u42 42) u106 106),Z999,Z999⟩,⟨(R u45 Z1886 45),(R Z5456 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2666,(R Z5793 u103 103),Z2666,Z2666⟩,⟨Z3595,Z6863,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R (R Z7277 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1336,Z5126,Z1336,Z1336⟩,⟨Z2210,Z5557,Z2210,Z2210⟩,⟨(R u24 Z2850 24),Z5992,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4336,(R (R Z7786 u64 64) u128 128),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u29 Z1507 29),(R Z5328 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R (R Z5637 u42 42) u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3035,Z6436,Z3035,Z3035⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4527 u42 42) u106 106),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1821,(R (R (R Z5400 u42 42) u84 84) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R (R (R Z5725 u42 42) u103 103) u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3318,Z6735,Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1108 24),Z4692,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1954,Z5479,Z1954,Z1954⟩,⟨Z2734,Z5809,Z2734,Z2734⟩,⟨Z3651,(R (R Z6916 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4152,(R Z7490 u28 28),Z141⟩,⟨(R Z1382 u28 28),Z5154,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2237,Z5573,Z2237,Z2237⟩,⟨(R u49 Z2895 49),Z6080,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z462 12),Z4372,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5348 u84 84),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2409 109),(R (R Z5656 u42 42) u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3055,Z6552,Z3055,Z3055⟩⟩,⟨⟨Z905,Z4575,Z905,Z905⟩,⟨Z1837,Z5419,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z5747,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3417,(R Z6795 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u24 Z1158 24),(R Z5073 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1975,Z5495,Z1975,Z1975⟩,⟨Z2769,(R Z5825 u103 103),Z2769,Z2769⟩,⟨Z3741,Z7011,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3816,(R Z7119 u28 28),(R u65 Z29 65)⟩,⟨(R u24 Z1208 24),(R Z5094 u103 103),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2044,Z5523,Z2044,Z2044⟩,⟨Z2797,(R (R Z5848 u42 42) u106 106),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z249 8),(R Z4266 u84 84),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u8 Z249 8)⟩,⟨Z1440,(R (R Z5176 u42 42) u106 106),Z1440,Z1440⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5600 u103 103),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2985,Z6196,Z2985,Z2985⟩⟩,⟨⟨(R u79 Z557 79),(R Z4440 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1735,(R Z5370 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R Z5682 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3104 u128 128),Z6632,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z981,(R Z4626 u103 103),Z981,Z981⟩,⟨Z1863,Z5442,Z1863,Z1863⟩,⟨Z2628,Z5775,Z2628,Z2628⟩,⟨Z3506,Z6842,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R Z7242 u28 28),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z5112,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2096 45),(R Z5543 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2834 u103 103),Z5867,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4302 u84 84),Z7748,(R Z296 u72 72)⟩,⟨(R u93 Z1489 93),(R Z5314 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5625 u42 42) u103 103) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3011,(R (R Z6292 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R Z694 u16 16),Z4492,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1789,(R Z5387 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z5705,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3211,Z6696,Z3211,Z3211⟩⟩,⟨⟨(R u24 Z1008 24),(R (R Z4666 u42 42) u106 106),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1917 109),Z5462,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2676 u84 84),(R (R Z5797 u42 42) u106 106),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3618,(R (R Z6880 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R Z7344 u28 28),(R u1 Z104 1)⟩,⟨Z1343,Z5132,Z1343,Z1343⟩,⟨Z2217,(R Z5561 u103 103),Z2217,Z2217⟩,⟨(R u24 Z2859 24),Z6016,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4344 u42 42) u106 106),(R (R Z7802 u64 64) u128 128),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1553,(R Z5334 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z5641,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3042,(R Z6496 u28 28),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4540,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1825,(R Z5404 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R Z5731 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3326,Z6742,Z3326,Z3326⟩⟩,⟨⟨Z1127,Z4708,Z1127,Z1127⟩,⟨Z1963,(R Z5483 u103 103),Z1963,Z1963⟩,⟨Z2744,Z5813,Z2744,Z2744⟩,⟨Z3675,(R Z6948 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z4163 u42 42) u106 106),(R (R Z7545 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1388,Z5160,Z1388,Z1388⟩,⟨Z2241,Z5578,Z2241,Z2241⟩,⟨(R u113 Z2933 113),Z6096,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4386,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5352 u84 84),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5661,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6565 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z926,Z4588,Z926,Z926⟩,⟨Z1847,(R (R Z5424 u42 42) u106 106),Z1847,Z1847⟩,⟨(R u49 Z2586 49),Z5751,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3439,Z6810,Z3439,Z3439⟩⟩,⟨⟨Z1187,(R Z5077 u84 84),Z1187,Z1187⟩,⟨Z1987,Z5499,Z1987,Z1987⟩,⟨Z2773,(R Z5829 u103 103),Z2773,Z2773⟩,⟨Z3760,(R (R Z7026 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,Z7050,(R u1 Z18 1)⟩,⟨(R Z1195 u88 88),(R Z5082 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2002,Z5504,Z2002,Z2002⟩,⟨Z2779,(R Z5835 u103 103),Z2779,Z2779⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4176,(R (R (R Z7587 u28 28) u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1395,(R (R (R Z5165 u42 42) u103 103) u106 106),Z1395,Z1395⟩,⟨Z2250,Z5583,Z2250,Z2250⟩,⟨Z2947,(R Z6128 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4406,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5357 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z5671,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3087,Z6584,Z3087,Z3087⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4595 u42 42) u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1852,Z5429,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z5757,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,(R Z6830 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3824,(R (R (R Z7127 u28 28) u64 64) u128 128),Z35⟩,⟨(R u24 Z1216 24),Z5100,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u8 Z2050 8),Z5530,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2805,Z5854,Z2805,Z2805⟩⟩,⟨⟨(R u8 Z263 8),(R Z4276 u84 84),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u8 Z263 8)⟩,⟨(R Z1462 u76 76),Z5181,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2297 45),(R Z5609 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u106 106),Z6224,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u12 Z574 12),Z4446,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1754,(R Z5376 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R (R Z5690 u42 42) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6651 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4644 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1868,Z5448,Z1868,Z1868⟩,⟨Z2652,Z5784,Z2652,Z2652⟩,⟨Z3572,Z6850,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7251,(R u65 Z69 65)⟩,⟨Z1316,Z5118,Z1316,Z1316⟩,⟨(R Z2133 u106 106),Z5550,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2839 u103 103),(R (R Z5950 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z303 8),Z4318,Z7770,(R u8 Z303 8)⟩,⟨(R u93 Z1497 93),(R (R (R Z5320 u42 42) u84 84) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),(R Z5630 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3028,(R Z6408 u28 28),Z3028,Z3028⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z4508,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R Z1813 u103 103),(R (R Z5392 u84 84) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,(R Z5717 u103 103),Z2522,Z2522⟩,⟨Z3237,Z6713,Z3237,Z3237⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4672 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z5472,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z5802,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3635,Z6894,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1354 u94 94),Z5139,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2223,(R (R Z5566 u42 42) u106 106),Z2223,Z2223⟩,⟨(R Z2887 u128 128),Z6036,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4360,(R (R Z7817 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u29 Z1566 29),(R Z5341 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z5648,Z2382,Z2382⟩,⟨Z3047,(R Z6520 u28 28),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4556,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,(R Z5409 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R (R Z5736 u42 42) u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3337,Z6756,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1143 u88 88) u94 94),Z4720,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1968,(R (R Z5488 u42 42) u106 106),Z1968,Z1968⟩,⟨Z2753,(R (R (R Z5818 u42 42) u103 103) u106 106),Z2753,Z2753⟩,⟨Z3697,(R Z6985 u28 28),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,Z7061,(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),(R Z5086 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2034 8),Z5508,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2783,(R (R Z5840 u42 42) u106 106),Z2783,Z2783⟩⟩,⟨⟨Z218,Z4184,(R Z7688 u28 28),Z218⟩,⟨Z1406,(R Z5169 u103 103),Z1406,Z1406⟩,⟨(R u12 Z2260 12),Z5589,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2964,Z6152,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z516 12),Z4418,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5362 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5675,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3094,(R (R Z6600 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z936,Z4612,Z936,Z936⟩,⟨Z1856,(R Z5435 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R (R Z5768 u42 42) u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3491,(R Z6834 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R (R Z7151 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5104,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2073,(R Z5534 u103 103),Z2073,Z2073⟩,⟨Z2815,Z5858,Z2815,Z2815⟩⟩,⟨⟨Z283,(R (R (R Z4288 u42 42) u84 84) u106 106),Z7733,Z283⟩,⟨(R u29 Z1468 29),Z5187,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R Z5617 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,Z6256,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4468,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1762 u106 106),(R Z5380 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2510 113),Z5695,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3181 u64 64),Z6664,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z993,(R (R Z4655 u42 42) u106 106),Z993,Z993⟩,⟨(R u45 Z1873 45),Z5452,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2660,(R Z5790 u103 103),Z2660,Z2660⟩,⟨Z3589,Z6857,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7269,Z88⟩,⟨(R Z1330 u28 28),Z5123,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2199,Z5554,Z2199,Z2199⟩,⟨(R u24 Z2844 24),Z5968,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u79 Z343 79),Z4332,Z7776,(R u79 Z343 79)⟩,⟨(R u29 Z1503 29),(R Z5324 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),(R (R Z5634 u42 42) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3032,Z6424,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4520,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1818,(R (R (R Z5397 u42 42) u84 84) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z5722,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3260 u128 128),Z6724,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1095,Z4686,Z1095,Z1095⟩,⟨Z1948,Z5476,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z5806,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3642,Z6909,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R (R Z7376 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R Z1359 u94 94),Z5148,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2231,(R (R Z5570 u42 42) u106 106),Z2231,Z2231⟩,⟨(R (R Z2891 u88 88) u128 128),Z6064,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z455 u77 77),Z4366,(R (R Z7832 u64 64) u128 128),(R Z455 u77 77)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R (R Z5345 u42 42) u84 84) u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2393 45),Z5652,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3051,Z6536,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4564 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,(R Z5414 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z5741,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3393,(R Z6768 u28 28),Z3393,Z3393⟩⟩,⟨⟨Z1148,Z4728,Z1148,Z1148⟩,⟨Z1972,(R (R Z5492 u42 42) u106 106),Z1972,Z1972⟩,⟨Z2763,(R (R (R Z5822 u42 42) u103 103) u106 106),Z2763,Z2763⟩,⟨Z3733,Z6994,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R Z7096 u28 28),(R u65 Z26 65)⟩,⟨(R u24 Z1205 24),Z5091,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u8 Z2039 8),Z5518,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2787,(R (R Z5845 u42 42) u106 106),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R Z4260 u84 84),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1410,(R (R Z5173 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2274,Z5596,Z2274,Z2274⟩,⟨Z2976,Z6172,Z2976,Z2976⟩⟩,⟨⟨Z554,Z4431,Z554,Z554⟩,⟨Z1712,(R Z5367 u84 84),Z1712,Z1712⟩,⟨(R u80 Z2476 80),Z5679,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3101 u128 128),Z6620,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z962,(R (R (R Z4623 u42 42) u103 103) u106 106),Z962,Z962⟩,⟨Z1860,Z5439,Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R (R Z5772 u42 42) u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,Z6839,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R (R Z7187 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z5109,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u72 72),Z5539,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2822,Z5862,Z2822,Z2822⟩⟩,⟨⟨Z293,(R Z4296 u84 84),Z7742,Z293⟩,⟨(R u29 Z1474 29),Z5191,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5622,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3005,Z6276,Z3005,Z3005⟩⟩,⟨⟨Z671,(R (R Z4487 u42 42) u106 106),Z671,Z671⟩,⟨Z1782,(R Z5384 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2514 113),Z5701,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6680,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4662 u42 42) u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1894,(R (R Z5457 u42 42) u106 106),Z1894,Z1894⟩,⟨Z2668,(R Z5794 u103 103),Z2668,Z2668⟩,⟨Z3613,(R (R Z6868 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R (R Z7291 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1337,Z5129,Z1337,Z1337⟩,⟨Z2211,Z5558,Z2211,Z2211⟩,⟨Z2852,Z6004,Z2852,Z2852⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4340 u103 103),Z7797,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u29 Z1508 29),(R Z5329 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),Z5638,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3037,Z6440,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R (R Z4528 u42 42) u106 106),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1822,(R (R (R Z5401 u42 42) u84 84) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R Z5728 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3319,(R Z6737 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u24 Z1111 24),Z4702,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1957,Z5480,Z1957,Z1957⟩,⟨Z2736,Z5810,Z2736,Z2736⟩,⟨Z3652,(R Z6921 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4156,Z7494,(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1383 u28 28),(R Z5157 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2238,Z5574,Z2238,Z2238⟩,⟨(R u113 Z2921 113),Z6084,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z470 12),Z4378,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1592 93),(R Z5349 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z5657,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3060,Z6556,Z3060,Z3060⟩⟩,⟨⟨Z906,Z4576,Z906,Z906⟩,⟨Z1838,Z5420,Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z5748,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3432,Z6799,Z3432,Z3432⟩⟩,⟨⟨Z1167,(R Z5074 u84 84),Z1167,Z1167⟩,⟨Z1976,Z5496,Z1976,Z1976⟩,⟨Z2770,(R Z5826 u103 103),Z2770,Z2770⟩,⟨Z3756,(R (R Z7015 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3818,(R Z7120 u28 28),(R u65 Z30 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5095 u42 42) u106 106),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2045 8),(R Z5524 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2801,(R (R Z5849 u42 42) u106 106),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z251 8),(R Z4268 u84 84),(R Z7712 u28 28),(R u8 Z251 8)⟩,⟨Z1443,(R (R Z5177 u42 42) u106 106),Z1443,Z1443⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5601 u42 42) u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2987,Z6208,Z2987,Z2987⟩⟩,⟨⟨Z558,(R (R Z4441 u42 42) u106 106),Z558,Z558⟩,⟨(R Z1736 u42 42),(R Z5371 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2495 49),(R Z5683 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3105,Z6636,Z3105,Z3105⟩⟩,⟨⟨Z982,(R Z4628 u103 103),Z982,Z982⟩,⟨Z1864,Z5443,Z1864,Z1864⟩,⟨Z2645,Z5776,Z2645,Z2645⟩,⟨Z3531,Z6845,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z7245 u28 28),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),Z5113,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2107 u42 42),(R (R Z5544 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2835,Z5868,Z2835,Z2835⟩⟩,⟨⟨(R Z297 u72 72),(R Z4306 u84 84),Z7749,(R Z297 u72 72)⟩,⟨(R u93 Z1490 93),(R Z5316 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R Z5626 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3016,Z6352,Z3016,Z3016⟩⟩,⟨⟨(R Z695 u16 16),Z4500,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1799,(R Z5388 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2518 113),Z5707,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3232 u64 64),(R (R Z6700 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1042,(R (R Z4667 u42 42) u106 106),Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z5463,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u84 84),(R (R Z5798 u42 42) u106 106),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3619,(R (R Z6883 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3958,(R Z7345 u28 28),(R u65 Z115 65)⟩,⟨Z1347,Z5133,Z1347,Z1347⟩,⟨Z2218,(R Z5562 u103 103),Z2218,Z2218⟩,⟨Z2867,Z6020,Z2867,Z2867⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4345,(R (R Z7807 u64 64) u128 128),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1554 29),(R Z5335 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z5642,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3043,(R Z6504 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z830,Z4544,Z830,Z830⟩,⟨Z1826,(R Z5405 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R (R Z5732 u42 42) u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,(R (R Z6747 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z1128,Z4709,Z1128,Z1128⟩,⟨Z1964,(R Z5484 u103 103),Z1964,Z1964⟩,⟨Z2748,Z5814,Z2748,Z2748⟩,⟨Z3677,(R (R Z6958 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4164 u42 42) u106 106),Z7546,(R u8 Z160 8)⟩,⟨Z1390,Z5161,Z1390,Z1390⟩,⟨Z2242,Z5579,Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R (R Z6097 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,(R Z4392 u103 103),Z491,Z491⟩,⟨Z1606,(R Z5353 u84 84),Z1606,Z1606⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5662,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3080,(R (R Z6567 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z927,(R Z4591 u103 103),Z927,Z927⟩,⟨Z1848,Z5425,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z5752,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3451,Z6811,Z3451,Z3451⟩⟩,⟨⟨Z1190,(R Z5078 u84 84),Z1190,Z1190⟩,⟨Z1996,Z5500,Z1996,Z1996⟩,⟨Z2774,(R Z5830 u103 103),Z2774,Z2774⟩,⟨Z3761,(R (R Z7030 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R (R Z7052 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),(R Z5083 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,Z5505,Z2030,Z2030⟩,⟨Z2780,(R Z5836 u103 103),Z2780,Z2780⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4178,(R (R Z7611 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1396,(R Z5166 u103 103),Z1396,Z1396⟩,⟨(R u12 Z2251 12),Z5584,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2953,Z6136,Z2953,Z2953⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4408,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5672 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3088,Z6588,Z3088,Z3088⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4596 u42 42) u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1853,Z5430,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R (R (R Z5761 u42 42) u103 103) u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,(R Z6831 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7138,(R u1 Z38 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5101,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2067,Z5531,Z2067,Z2067⟩,⟨Z2807,Z5855,Z2807,Z2807⟩⟩,⟨⟨Z267,(R Z4277 u84 84),(R (R (R Z7729 u28 28) u64 64) u128 128),Z267⟩,⟨(R (R Z1463 u76 76) u84 84),Z5182,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2298 45),(R (R Z5610 u42 42) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u106 106),(R (R Z6232 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z580 12),Z4456,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1759 u106 106),(R Z5377 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2507 113),(R (R Z5692 u42 42) u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6652 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z988,(R Z4648 u103 103),Z988,Z988⟩,⟨Z1869,Z5449,Z1869,Z1869⟩,⟨Z2653,Z5785,Z2653,Z2653⟩,⟨Z3575,Z6853,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,Z7257,(R u65 Z70 65)⟩,⟨Z1327,(R Z5119 u103 103),Z1327,Z1327⟩,⟨Z2189,(R Z5551 u103 103),Z2189,Z2189⟩,⟨Z2840,Z5956,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z304 8),Z4320,Z7773,(R u8 Z304 8)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R Z5321 u84 84),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5631 u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3029,Z6412,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4510,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1814 u103 103),(R (R Z5393 u84 84) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),(R (R Z5718 u42 42) u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3254,Z6714,Z3254,Z3254⟩⟩,⟨⟨(R u93 Z1082 93),Z4680,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z5473 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z5803,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3637,(R (R Z6900 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,Z7362,(R u65 Z126 65)⟩,⟨(R Z1355 u94 94),(R (R Z5141 u42 42) u106 106),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2224,(R (R Z5567 u42 42) u106 106),Z2224,Z2224⟩,⟨(R (R Z2888 u88 88) u128 128),Z6048,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R (R Z7822 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u29 Z1568 29),(R Z5342 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z5649,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3048,(R Z6524 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4560 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,(R Z5410 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R (R Z5737 u42 42) u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3339,Z6758,Z3339,Z3339⟩⟩,⟨⟨(R (R Z1145 u88 88) u94 94),Z4722,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1969,(R (R Z5489 u42 42) u106 106),Z1969,Z1969⟩,⟨Z2754,(R (R (R Z5819 u42 42) u103 103) u106 106),Z2754,Z2754⟩,⟨Z3716,(R Z6986 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,Z7066,(R u65 Z23 65)⟩,⟨Z1200,(R Z5087 u84 84),Z1200,Z1200⟩,⟨Z2035,Z5512,Z2035,Z2035⟩,⟨Z2784,(R (R Z5842 u42 42) u106 106),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z221 65),Z4188,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1407,(R Z5170 u103 103),Z1407,Z1407⟩,⟨(R u12 Z2261 12),(R (R Z5591 u42 42) u106 106),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2967 u42 42),Z6160,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u12 Z522 12),Z4420,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5364 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2468 80),Z5676,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3098,Z6604,Z3098,Z3098⟩⟩,⟨⟨Z941,Z4616,Z941,Z941⟩,⟨Z1857,(R (R Z5436 u42 42) u106 106),Z1857,Z1857⟩,⟨(R u113 Z2613 113),(R (R Z5769 u42 42) u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3493,(R Z6836 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3849,Z7154,(R u1 Z42 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5106,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5535 u42 42) u106 106),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2817,Z5859,Z2817,Z2817⟩⟩,⟨⟨Z290,(R Z4289 u84 84),Z7735,Z290⟩,⟨(R u29 Z1469 29),Z5188,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),(R (R Z5618 u42 42) u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3000,Z6260,Z3000,Z3000⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4472,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1763 u106 106),(R Z5381 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2511 113),Z5696,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3182 u64 64),Z6668,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4656 u42 42) u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u45 Z1880 45),Z5453,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2662,(R Z5791 u103 103),Z2662,Z2662⟩,⟨Z3591,Z6860,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R (R Z7271 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R Z1333 u28 28),Z5124,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2203,Z5555,Z2203,Z2203⟩,⟨Z2846,Z5980,Z2846,Z2846⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4333,Z7780,(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1504 29),(R Z5325 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),(R (R Z5635 u42 42) u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3033,Z6428,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4524 u103 103),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1819,(R (R (R Z5398 u42 42) u84 84) u106 106),Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z5723,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3261 u128 128),(R (R Z6730 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u24 Z1096 24),Z4688,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1950,Z5477,Z1950,Z1950⟩,⟨(R u113 Z2720 113),Z5807,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3644,Z6910,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R (R Z7382 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1360,(R (R Z5150 u42 42) u106 106),Z1360,Z1360⟩,⟨Z2235,(R (R Z5571 u42 42) u106 106),Z2235,Z2235⟩,⟨(R (R Z2892 u88 88) u128 128),Z6072,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z459,Z4368,(R (R Z7842 u64 64) u128 128),Z459⟩,⟨(R u93 Z1583 93),(R Z5346 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),Z5654,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3052,Z6544,Z3052,Z3052⟩⟩,⟨⟨Z883,Z4566,Z883,Z883⟩,⟨Z1835,(R Z5416 u84 84),Z1835,Z1835⟩,⟨Z2574,Z5742,Z2574,Z2574⟩,⟨Z3395,Z6772,Z3395,Z3395⟩⟩,⟨⟨(R u24 Z1154 24),Z4730,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1973,(R (R Z5493 u42 42) u106 106),Z1973,Z1973⟩,⟨Z2764,(R Z5823 u103 103),Z2764,Z2764⟩,⟨Z3735,(R (R Z7000 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,Z7101,(R u65 Z27 65)⟩,⟨(R u24 Z1206 24),Z5092,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u8 Z2040 8),Z5519,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2795,(R (R Z5846 u42 42) u106 106),Z2795,Z2795⟩⟩,⟨⟨(R Z244 u77 77),(R Z4262 u84 84),(R Z7705 u28 28),(R Z244 u77 77)⟩,⟨Z1411,(R (R Z5174 u42 42) u106 106),Z1411,Z1411⟩,⟨Z2276,Z5597,Z2276,Z2276⟩,⟨Z2979,Z6184,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z555 79),Z4436,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1733 u42 42),(R Z5368 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u80 Z2479 80),(R (R (R Z5680 u42 42) u103 103) u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3102,Z6624,Z3102,Z3102⟩⟩,⟨⟨Z979,(R (R (R Z4624 u42 42) u103 103) u106 106),Z979,Z979⟩,⟨Z1861,Z5440,Z1861,Z1861⟩,⟨(R u113 Z2617 113),(R (R Z5773 u42 42) u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,Z6840,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7238 u28 28),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),Z5110,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨Z2828,Z5864,Z2828,Z2828⟩⟩,⟨⟨(R Z294 u72 72),(R Z4297 u84 84),Z7745,(R Z294 u72 72)⟩,⟨(R u29 Z1475 29),Z5192,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z5623,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3006,Z6280,Z3006,Z3006⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4488 u42 42) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1783,(R Z5385 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2515 113),Z5703,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z6688 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4663 u42 42) u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1905 109),Z5459,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2671,(R Z5795 u103 103),Z2671,Z2671⟩,⟨Z3614,(R (R Z6873 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,Z7318,(R u1 Z102 1)⟩,⟨Z1341,(R Z5130 u103 103),Z1341,Z1341⟩,⟨Z2212,(R (R (R Z5559 u42 42) u103 103) u106 106),Z2212,Z2212⟩,⟨(R u24 Z2853 24),Z6008,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4342 u42 42) u106 106),Z7798,(R u24 (R u8 Z363 8) 24)⟩,⟨(R u29 Z1509 29),(R Z5330 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z5639,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,Z6444,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4532,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1823,(R (R (R Z5402 u42 42) u84 84) u106 106),Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R Z5729 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3320,Z6740,Z3320,Z3320⟩⟩,⟨⟨Z1114,Z4704,Z1114,Z1114⟩,⟨Z1960,(R (R (R Z5481 u42 42) u103 103) u106 106),Z1960,Z1960⟩,⟨Z2742,Z5811,Z2742,Z2742⟩,⟨Z3661,Z6924,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4160 u103 103),(R Z7516 u28 28),(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1384 u28 28),(R (R Z5158 u42 42) u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2239,Z5575,Z2239,Z2239⟩,⟨(R u113 Z2927 113),Z6088,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4380,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5350 u84 84),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5659,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3066,Z6560,Z3066,Z3066⟩⟩,⟨⟨Z907,Z4583,Z907,Z907⟩,⟨Z1840,Z5422,Z1840,Z1840⟩,⟨(R u49 Z2578 49),Z5749,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3433,(R (R Z6805 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z1174,(R Z5075 u84 84),Z1174,Z1174⟩,⟨Z1983,Z5497,Z1983,Z1983⟩,⟨Z2771,(R Z5827 u103 103),Z2771,Z2771⟩,⟨Z3758,Z7017,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R Z7121 u28 28),(R u65 Z31 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5096,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u8 Z2046 8),(R (R Z5525 u42 42) u106 106),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2802,(R (R Z5851 u42 42) u106 106),Z2802,Z2802⟩⟩,⟨⟨(R u8 Z258 8),(R Z4270 u84 84),(R Z7716 u28 28),(R u8 Z258 8)⟩,⟨Z1446,Z5178,Z1446,Z1446⟩,⟨(R (R Z2292 u76 76) u106 106),Z5604,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2990,Z6212,Z2990,Z2990⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4442 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1737 u42 42),(R Z5372 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2496 49),(R Z5685 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6640,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4636 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1865,Z5445,Z1865,Z1865⟩,⟨Z2649,Z5780,Z2649,Z2649⟩,⟨Z3536,(R (R Z6847 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u93 Z1299 93),Z5114,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5545,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),Z5869,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z298,(R Z4308 u84 84),(R (R Z7753 u64 64) u128 128),Z298⟩,⟨(R u93 Z1492 93),(R Z5317 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R Z5627 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3018,Z6380,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z708 80),Z4502,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1800,(R Z5389 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2519 113),(R Z5709 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3233 u64 64),Z6704,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4668 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z5464,Z1924,Z1924⟩,⟨(R Z2678 u84 84),(R (R Z5799 u42 42) u106 106),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3620,Z6884,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3963,(R Z7346 u28 28),(R u65 Z116 65)⟩,⟨Z1348,Z5135,Z1348,Z1348⟩,⟨Z2219,(R Z5563 u103 103),Z2219,Z2219⟩,⟨Z2869,Z6024,Z2869,Z2869⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4354,(R (R Z7811 u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5337 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),Z5644,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3044,(R Z6508 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4548,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,(R Z5406 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2551 113),(R (R Z5733 u42 42) u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3331,(R Z6753 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z1131,Z4712,Z1131,Z1131⟩,⟨Z1965,(R Z5485 u103 103),Z1965,Z1965⟩,⟨Z2749,Z5815,Z2749,Z2749⟩,⟨Z3679,(R Z6982 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4168,(R (R Z7551 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1391,Z5162,Z1391,Z1391⟩,⟨Z2247,Z5580,Z2247,Z2247⟩,⟨(R u113 Z2939 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,(R (R Z4395 u42 42) u106 106),Z502,Z502⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5354 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2435,(R (R Z5665 u42 42) u106 106),Z2435,Z2435⟩,⟨Z3081,(R (R Z6568 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨Z928,(R Z4592 u103 103),Z928,Z928⟩,⟨Z1849,Z5426,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z5753 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3452,Z6812,Z3452,Z3452⟩⟩,⟨⟨Z1192,(R Z5079 u84 84),Z1192,Z1192⟩,⟨Z1998,Z5501,Z1998,Z1998⟩,⟨Z2775,(R Z5831 u103 103),Z2775,Z2775⟩,⟨Z3762,(R (R Z7036 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34562 ok34562)
