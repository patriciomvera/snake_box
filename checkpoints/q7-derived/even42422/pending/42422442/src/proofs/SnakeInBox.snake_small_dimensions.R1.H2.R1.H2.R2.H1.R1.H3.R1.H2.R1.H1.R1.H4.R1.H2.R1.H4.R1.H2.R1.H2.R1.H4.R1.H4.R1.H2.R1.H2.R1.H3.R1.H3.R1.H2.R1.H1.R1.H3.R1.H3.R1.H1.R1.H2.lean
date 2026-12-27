import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s30668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 8560181053094384680996) (lf 90117)) (node (lf 130304812884133) (lf 1080962874132037660) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 1117015860944044110) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211053) (lf 5534653800828964536328) (lf 7584211053) (lf 7584211053))) (node (node (lf 11476787339) (lf 954857689941966892) (lf 9076897090125446414440) (lf 11476787339)) (node (lf 134702859493557) (lf 963857187447881758) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401685) (lf 1130538755527983112) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040563618382004) (lf 9076734907762302648328) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 116558232961156) (lf 1080981571400237142) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564851) (lf 8264952088618760306734) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 1130517865612050452) (lf 843877) (lf 843877)) (node (lf 8389599345) (lf 1044912086343942156) (lf 8389599345) (lf 8389599345))) (node (node (lf 1835200) (lf 1008905279020367888) (lf 1835200) (lf 1835200)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 101165472350264) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227973) (lf 8781478922788425629716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 123156241842192) (lf 828753596807315494) (lf 1335443)) (node (lf 131403384938639) (lf 13690830876) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079633) (lf 136353669906516) (lf 16175079633) (lf 16175079633)) (node (lf 925777) (lf 639585919782993928) (lf 925777) (lf 925777))) (node (node (lf 918828891447050372) (lf 963869287243235380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957911) (lf 7527055302971760164908) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810643) (lf 1130517865075179532) (lf 1810643) (lf 1810643)) (node (lf 1117028513516142774) (lf 7231790286609372577804) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 118208171532423) (lf 16912769148) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 9150503890549486485550) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 1130512368188047382) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 675618015336906766) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 963882476215304208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15637979273) (lf 136351656640566) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 1062957274601717828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 6789140491931134230550) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 105564055535644) (lf 1071957873766629432) (lf 11074183301)) (node (lf 532525) (lf 1135043453861691420) (lf 532525) (lf 532525)) (node (lf 64327135043605) (lf 138555109113976) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 675614716802023432) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206178758790) (lf 1135012670153392192) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 7822284272944942678060) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 1130493675953225742) (lf 6510321741) (lf 6510321741)) (node (lf 8121131113) (lf 8707538819708075819020) (lf 8121131113) (lf 8121131113))) (node (node (lf 5973155861) (lf 774706000279355408) (lf 5973155861) (lf 5973155861)) (node (lf 12953575607) (lf 131953073193006) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 891802896575283236) (lf 16443580645) (lf 16443580645)) (node (lf 3277079) (lf 828740402667782158) (lf 3277079) (lf 3277079))) (node (node (lf 7046750245) (lf 14362001424) (lf 7046750245) (lf 7046750245)) (node (lf 44535388872717) (lf 8855401031261475225664) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1044949473161969744) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408225) (lf 9076680872263355498518) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 810737553727979550) (lf 1062963868517204048) (lf 11208302727)) (node (lf 16308920467) (lf 7896017198347805163550) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 1130511267736879112) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641320629) (lf 7231952413996934955016) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 116561319460942) (lf 1204243) (lf 1204243)) (node (lf 136902151184565) (lf 8265096202707324796972) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510338135) (lf 1071941932995690510) (lf 6510338135) (lf 6510338135)) (node (lf 136905708437688) (lf 7674674273965792755724) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85837127663780156267462668) (lf 1116987273641295888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 91269867700262) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 6789077440436839301140) (lf 3309861) (lf 3309861))) (node (node (lf 7046897673) (lf 783720896249823260) (lf 7046897673) (lf 7046897673)) (node (lf 130305886822541) (lf 9150593979034708475980) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 1071984265065775208) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3482023) (lf 747687704002871332) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 107213926793232) (lf 9076689887159191650340) (lf 1106053)) (node (lf 1062944631225090188) (lf 12214255644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 16643981390) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 7231754255613330292744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 9150539910550412492830) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 1130484879725854732) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 9076870015751124008968) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 7527136368864564609070) (lf 1466539) (lf 1466539)) (node (lf 942183) (lf 1130531059751780372) (lf 942183) (lf 942183)) (node (lf 8389533761) (lf 9076861010750892507148) (lf 8389533761) (lf 8389533761))) (node (node (lf 1368227) (lf 864791188308672528) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 112162400469046) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803301) (lf 1062950677531951160) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162439) (lf 936830092259754004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 138549404860432) (lf 1044926379995103270) (lf 4630585349)) (node (lf 1071952929991475342) (lf 963886874261880860) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839151123) (lf 123159664394326) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856721) (lf 6051198663690790535176) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 43431850270727) (lf 13087703092) (lf 43431850270727) (lf 43431850270727)) (node (lf 101717107859607) (lf 8264925065921484406828) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1044920335097200652) (lf 1827027) (lf 1827027)) (node (lf 1112522164304265398) (lf 8559955859918876213260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963857191810515078) (lf 95660598853648) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107741) (lf 1008901980485697582) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 1044920335768289302) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 6789140487533087719438) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952352403462) (lf 1135019264605519888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476048404616) (lf 9150503900445091135552) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 68727060930637) (lf 1130538759554515012) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424597) (lf 738672808166719510) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 5235040284) (lf 9076689904751377694788) (lf 1105927)) (node (lf 7583670289) (lf 7895981169550786134046) (lf 7583670289) (lf 7583670289)) (node (lf 102762974726246480931749908) (lf 1130481580922486792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867123) (lf 6789140484234552836104) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95668115988614) (lf 112161125417036) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362543159) (lf 918828887218683948) (lf 4362543159) (lf 4362543159)) (node (lf 6241820701) (lf 1130504671069667342) (lf 6241820701) (lf 6241820701)) (node (lf 66528306077753) (lf 6789140486433576091660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1261056277933637652) (lf 963857187447488528) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819292319) (lf 7084369478396991160372) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 1130531060825522212) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 891790797451083790) (lf 3490073) (lf 3490073))) (node (node (lf 3825524745) (lf 1135039055815114768) (lf 3825524745) (lf 3825524745)) (node (lf 100344237589254090412032012) (lf 9298239982621621616704) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823917) (lf 1130534362313244752) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162467) (lf 936831191771381782) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 1080953531370700830) (lf 8707908152260916215888) (lf 13355835527)) (node (lf 31339638464533) (lf 819741998834958366) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1130517864806744072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028069) (lf 8560117987306438590472) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 131954482479182) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261812) (lf 8855401020266358947884) (lf 136352328261812) (lf 136352328261812)) (node (lf 6376054815) (lf 698140415546802196) (lf 6376054815) (lf 6376054815)) (node (lf 1024123) (lf 8781478918390379118604) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613777399830) (lf 864786790262095888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565911115702338) (lf 8265096207105371308084) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577798375) (lf 1062940781927301158) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 8559964871516177481748) (lf 3326247) (lf 3326247))) (node (node (lf 15772000427) (lf 1116987273641295900) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 131955086458956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61030076637231) (lf 1130538761970434152) (lf 61030076637231) (lf 61030076637231)) (node (lf 3162487) (lf 7305739405685070168100) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1597573) (lf 112155286855696) (lf 9002947946860493013028) (lf 1597573)) (node (lf 1433647) (lf 1135012667535654940) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 9150548947436481200212) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211025) (lf 8707493781512778776584) (lf 7584211025) (lf 7584211025))) (node (node (lf 42334217805837) (lf 954870335063883822) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 9150548917749667250206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 747682759690207244) (lf 778333) (lf 778333)) (node (lf 136905775538391) (lf 6789041407241773760524) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838921751) (lf 1117024657037197347) (lf 5838921751) (lf 5838921751)) (node (lf 2056363) (lf 8855301942174068244526) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 1130537656821645332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8120967233) (lf 7674512145478718750734) (lf 8120967233) (lf 8120967233))) (node (node (lf 3557138469) (lf 12214255632) (lf 3557138469) (lf 3557138469)) (node (lf 14027382981) (lf 12214452278) (lf 14027382981) (lf 14027382981)) (node (lf 1117024664621465828) (lf 1130538758749208632) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293511) (lf 1044916484390453268) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 548880) (lf 9076680890955053170744) (lf 4630814725)) (node (lf 385069) (lf 1135023662652096540) (lf 385069) (lf 385069)) (node (lf 16309215443) (lf 138552827412566) (lf 16309215443) (lf 16309215443)) (node (lf 132507124990160) (lf 666607517547266056) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 43433863667727) (lf 12214362166) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322647) (lf 7822230229749414133804) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728715) (lf 1071941932861472780) (lf 1728715) (lf 1728715)) (node (lf 66528440393817) (lf 9076464693983683182604) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1543675913) (lf 112155286536208) (lf 1543675913) (lf 1543675913)) (node (lf 12685058221) (lf 7896161322331974303790) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 1130534358420930582) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 738668410120208398) (lf 3244301) (lf 3244301))) (node (node (lf 819750800901554310) (lf 136347495546896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302231115) (lf 1080969471202017344) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 1130531063107223622) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424599) (lf 9076536757075279380502) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1543626759) (lf 131954482479132) (lf 9076861041537218084932) (lf 1543626759)) (node (lf 7583834129) (lf 94568603549726) (lf 7583834129) (lf 7583834129)) (node (lf 990909030104334484) (lf 1130485978969063432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329169461) (lf 8781388844198808289288) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 954875282128011340) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543157) (lf 9150503889449974857772) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 1130512367651176462) (lf 15101305045) (lf 15101305045)) (node (lf 8120901689) (lf 738667310608580620) (lf 8120901689) (lf 8120901689))) (node (node (lf 253979) (lf 810742494416699408) (lf 253979) (lf 253979)) (node (lf 12953575609) (lf 864790089736650804) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 828753601303609382) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 8781587005880947834894) (lf 3473693) (lf 3473693))) (node (node (lf 303113) (lf 16912449552) (lf 303113) (lf 303113)) (node (lf 100344827939109294114897932) (lf 138551351017536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 138004279394392) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211625) (lf 1107967979624792086) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 9076861048134287851600) (lf 7305658333200028598407)) (node (lf 101716973740197) (lf 100066161770526) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 1130531058946473992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641205941) (lf 7674728314962298044424) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220629) (lf 1597518) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 123156845821996) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 1130494775867523092) (lf 14967038111) (lf 14967038111)) (node (lf 2072701) (lf 891789697939456012) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 963865983540641808) (lf 12819095695) (lf 12819095695)) (node (lf 14295867589) (lf 9150593965840568942644) (lf 14295867589) (lf 14295867589)) (node (lf 16040911047) (lf 1098969578946330662) (lf 16040911047) (lf 16040911047)) (node (lf 3506485) (lf 7674584206371291693076) (lf 3506485) (lf 3506485))) (node (node (lf 1417261) (lf 1008901980485435420) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 963886874261880910) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957436268774) (lf 1130537662727225452) (lf 131957436268774) (lf 131957436268774)) (node (lf 3449251) (lf 8781478931584518651940) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 116559171977232) (lf 1107975676206186532) (lf 1597575)) (node (lf 96218744414351) (lf 963882476215304220) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078755344) (lf 9298167936022699835476) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 925805) (lf 6051171642093026263048) (lf 925805) (lf 925805))) (node (node (lf 94567463469188) (lf 819754099167117364) (lf 94567463469188) (lf 94567463469188)) (node (lf 65424633159703) (lf 9298275992726942973982) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 882790748511567884) (lf 778315) (lf 778315)) (node (lf 136905775308983) (lf 5534689831825006821388) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985488019) (lf 1135043458626453624) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 918829986730311726) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 828747553654112278) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 6051207674188580175886) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565637) (lf 1080969471201902608) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027382921) (lf 9150593966940080570422) (lf 14027382921) (lf 14027382921)) (node (lf 15906726059) (lf 1130517868833275972) (lf 15906726059) (lf 15906726059)) (node (lf 3440973) (lf 8781695095570539806740) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221568645) (lf 94568939094044) (lf 8560226100085774745656) (lf 13221568645)) (node (lf 385041) (lf 1135030259721961500) (lf 385041) (lf 385041)) (node (lf 1744981) (lf 138553498501216) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 6124994647185017716744) (lf 16577896691) (lf 16577896691))) (node (node (lf 81605370723245044590043146) (lf 963877535526600768) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 9076653869361651925142) (lf 8264961094718503436332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 698139315632504846) (lf 1663131) (lf 1663131)) (node (lf 8121147449) (lf 7305586270103599759372) (lf 8121147449) (lf 8121147449))) (node (node (lf 5972877321) (lf 131948911755280) (lf 5972877321) (lf 5972877321)) (node (lf 4362592287) (lf 9150593962542034059310) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 747687708499165220) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 9002749776382260445198) (lf 3375377) (lf 3375377))) (node (node (lf 8486322024707295297670) (lf 1080980466318344208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 8855392024062220468288) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 1130534361642156102) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473755) (lf 8707691947592964833302) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764917767) (lf 548892) (lf 1071965570348023878) (lf 4764917767)) (node (lf 12148170899) (lf 9150368773764572102686) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 1130494775062216712) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434528969722038816768052) (lf 747672310840082440) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140957193) (lf 1135019264605519939) (lf 1140957193) (lf 1140957193)) (node (lf 991289) (lf 1008900880974069804) (lf 991289) (lf 991289)) (node (lf 16980353237) (lf 1044920335231418382) (lf 16980353237) (lf 16980353237)) (node (lf 136905775456441) (lf 9076536751577721241612) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478020865789331144716) (lf 954857684640038928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 105565196386356) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 891803996086911014) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 1107963581578280974) (lf 3408159) (lf 3408159))) (node (node (lf 7046733833) (lf 918821190502694940) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323589) (lf 9150539935839179931724) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 138005084799064) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162479) (lf 6789149506826970382372) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1006739467) (lf 918828892922937388) (lf 1108015258624950360) (lf 1006739467)) (node (lf 134702322573477) (lf 8855355976573503766558) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553853078) (lf 1130534357481406472) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664330421) (lf 936823495189987336) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 1135023667417153620) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 9298276000423524368428) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 1130511268542185492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703804) (lf 936825694213242892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1835166) (lf 819754091852234768) (lf 1835166) (lf 1835166)) (node (lf 15369543813) (lf 131953475846196) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 1130511270958104632) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 6789149498030877360148) (lf 3350935) (lf 3350935))) (node (node (lf 90673421238057828838834188) (lf 918833285130780700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465414) (lf 14227767374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957436235950) (lf 1130538762373087342) (lf 131957436235950) (lf 131957436235950)) (node (lf 3416479) (lf 8560172045895129923620) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3211649) (lf 8707755005684329529380) (lf 286725)) (node (lf 130303739076749) (lf 1116991671687872540) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 15033172046) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 6051162634893771505672) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624270987) (lf 963877534184423468) (lf 9076870070726705397868) (lf 13624270987)) (node (lf 101716973625493) (lf 1080950779504345118) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 698136016963354636) (lf 6510288983) (lf 6510288983)) (node (lf 9150688575524852891828) (lf 1071931485487562760) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 116560313360530) (lf 1117010368419266646) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564843) (lf 98967723868206) (lf 1564843) (lf 1564843)) (node (lf 876645) (lf 85222083985428) (lf 876645) (lf 876645)) (node (lf 8389599329) (lf 1062926485121859596) (lf 8389599329) (lf 8389599329))) (node (node (lf 303139) (lf 1116991671687872528) (lf 303139) (lf 303139)) (node (lf 12027664488512300269574) (lf 9150449851752004452406) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803303) (lf 138001058037816) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260741) (lf 9002839851673342902292) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 131952334995472) (lf 8560118003799113007142) (lf 1597587)) (node (lf 131404458745999) (lf 123151745400860) (lf 131404458745999) (lf 131404458745999)) (node (lf 131956429430988) (lf 138552693194836) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107241) (lf 8559928836122088685576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112161729912964) (lf 1135006073083625524) (lf 112161729912964) (lf 112161729912964)) (node (lf 135802102669491) (lf 783720898397323308) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810635) (lf 76971719745548) (lf 1810635) (lf 1810635)) (node (lf 1117028513516011702) (lf 7305577262904345001996) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 112161863598126) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 1130517865746268182) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 8781325797102559870990) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113556504708) (lf 1008918473160097808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077577) (lf 138550679928886) (lf 15638077577) (lf 15638077577)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 7231862349700968775702) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 112155286855708) (lf 1107986671322464312) (lf 13221666949)) (node (lf 368657) (lf 16643981340) (lf 368657) (lf 368657)) (node (lf 102762974726248130400632900) (lf 698134917183275016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 8781325793804024987656) (lf 16309182643) (lf 16309182643))) (node (node (lf 86871016292486) (lf 12886237248) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558581) (lf 8265006130714777223212) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 747682759824424974) (lf 8389402717) (lf 8389402717)) (node (lf 8121131097) (lf 8781325796003048243212) (lf 8121131097) (lf 8121131097))) (node (node (lf 5973155849) (lf 810734797835190288) (lf 5973155849) (lf 5973155849)) (node (lf 12953575599) (lf 9298276001523035996206) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 1130512369127571492) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 9002839848374808018958) (lf 3375385) (lf 3375385))) (node (node (lf 466983) (lf 1080987063388209168) (lf 466983) (lf 466983)) (node (lf 59928820162573) (lf 9298122889031309770816) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1130531063778312272) (lf 130307900154029) (lf 130307900154029)) (node (lf 3440993) (lf 7674737329858134196246) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355786375) (lf 819744752982736926) (lf 1071971067906162768) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 9150395795362336374814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 891797947497889800) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576213) (lf 7305739390291907379208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 117658683621454) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 8855392013067104190508) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338127) (lf 1130534357884059662) (lf 6510338127) (lf 6510338127)) (node (lf 1121531563521933496) (lf 828739303156154380) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302559) (lf 1135001672419213328) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1135006070466002996) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 137999850078246) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 7305586274501646270484) (lf 3162407) (lf 3162407))) (node (node (lf 3154485291) (lf 918828887084204060) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 9298167931624653324364) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007367613317292) (lf 1130534363923857512) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3195253) (lf 8560036937906308562980) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1138821) (lf 98966985670672) (lf 936838888352776228) (lf 1138821)) (node (lf 1062952877763674252) (lf 954868679756480540) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843434513) (lf 16912449614) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211049) (lf 7674476113383164837896) (lf 7584211049) (lf 7584211049))) (node (node (lf 24740957921293) (lf 11543273516) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 9298113863140357341214) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 698140415009931276) (lf 8120901717) (lf 8120901717)) (node (lf 66528440148023) (lf 5460875833932270125068) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2080563219) (lf 15033720928) (lf 2080563219) (lf 2080563219)) (node (lf 1466523) (lf 864786791201767470) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 1062934734143586324) (lf 843811) (lf 843811)) (node (lf 8389402689) (lf 5534689832924518449166) (lf 8389402689) (lf 8389402689))) (node (node (lf 1400995) (lf 954863182198259728) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 963870381587415094) (lf 14430036103) (lf 14430036103)) (node (lf 16175145189) (lf 1130533261190987832) (lf 16175145189) (lf 16175145189)) (node (lf 3211591) (lf 8560226080294565445652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 138546787147792) (lf 9076861025044543668262) (lf 2483134469)) (node (lf 1071961176664260750) (lf 1008922871206674460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 9150666042126304673878) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587536) (lf 6124985639985762959368) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 25840603766799) (lf 864791194952532022) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 8855220876281263800364) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 1130531059214909452) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 8707529812508821061644) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419851410) (lf 98959536390160) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 1080959575597367342) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 1130531059885998102) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 7231862345302922264590) (lf 3383707) (lf 3383707))) (node (node (lf 100617059360903) (lf 13690830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556637982856) (lf 9298077853035035983936) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930605) (lf 1130517868967493702) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539285) (lf 8560027923010472411158) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1543577607) (lf 116559171977244) (lf 936856480538820676) (lf 1543577607)) (node (lf 532497) (lf 8855211861385427648542) (lf 532497) (lf 532497)) (node (lf 102762974726248130400518164) (lf 698139315229851656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 7674584199774221926408) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 783713206178758790) (lf 112155421147203) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 466999) (lf 7822338316140471222316) (lf 466999) (lf 466999)) (node (lf 8389369933) (lf 882790748645785614) (lf 8389369933) (lf 8389369933)) (node (lf 66528305946681) (lf 7231862344203410636812) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1261056277933637640) (lf 1116979577059786768) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819226783) (lf 819754093462863924) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 1062939682415673380) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 9076689875064563744782) (lf 3375389) (lf 3375389))) (node (node (lf 7046897703) (lf 16107044880) (lf 7046897703) (lf 7046897703)) (node (lf 100344827885064449117683724) (lf 131954281152576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091597) (lf 1130537660848177232) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195235) (lf 8560226081394077073430) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 1080971123556745246) (lf 8781695128555888640080) (lf 11208417415)) (node (lf 93089501971846011145191444) (lf 7896026205547059920926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 85221278679048) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028053) (lf 8781478916191355863048) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161207443) (lf 138546787237955) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 117659287601196) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 738675560972320788) (lf 6375989279) (lf 6375989279)) (node (lf 2072827) (lf 9076626823570268815372) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399822) (lf 918829986595848208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953868503918561476612) (lf 8855392017465150701620) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 9076473705580984451092) (lf 3457325) (lf 3457325))) (node (node (lf 11745452171) (lf 11543085084) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 9298276018015710412876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110620845065368920025317422) (lf 1071986464089030764) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3252619) (lf 7674674287159932289060) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 112163272884240) (lf 9076734923155465437220) (lf 1138823)) (node (lf 3154436111) (lf 12885426204) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192721) (lf 9298122900026426048596) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194665) (lf 9076428662987640897544) (lf 7584194665) (lf 7584194665))) (node (node (lf 81000834017446539126980612) (lf 1135014320159031342) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 117658348077086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 1130494775330652172) (lf 761939) (lf 761939)) (node (lf 136905775538359) (lf 7305550241306580729868) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 30238650327059) (lf 16107462768) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056347) (lf 9150449847353957941294) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 738675561106538518) (lf 1892581) (lf 1892581)) (node (lf 7584096321) (lf 666610816082149390) (lf 7584096321) (lf 7584096321))) (node (node (lf 88255274414894044026257412) (lf 105558351282192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637995717) (lf 8855401025763917086774) (lf 15637995717) (lf 15637995717)) (node (lf 7449976939) (lf 891820488761327684) (lf 7449976939) (lf 7449976939)) (node (lf 3342663) (lf 1071938082557329428) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 1597456) (lf 891813887195267128) (lf 9463472261)) (node (lf 3154485265) (lf 14227767324) (lf 3154485265) (lf 3154485265)) (node (lf 14430134419) (lf 131956428636256) (lf 14430134419) (lf 14430134419)) (node (lf 132507124957392) (lf 8781316786604770230280) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 81604190059559036492267526) (lf 954868685058244672) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135801968320663) (lf 7896017206044386557996) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 1130534357749841932) (lf 2056403) (lf 2056403)) (node (lf 66528440393785) (lf 6051207673089068548108) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3825393685) (lf 5234720784) (lf 3825393685) (lf 3825393685)) (node (lf 16980091061) (lf 8855392014166615818286) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 1098963531296833558) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 8560027918612425900046) (lf 3162383) (lf 3162383))) (node (node (lf 1035927981531652258) (lf 138546787237904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772262603) (lf 1116998268757852224) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630988) (lf 1062958374113345606) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277145) (lf 7305739397988488773654) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617368583) (lf 138549404860444) (lf 936857580050448454) (lf 2617368583)) (node (lf 1466419) (lf 7527055295275178770462) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 738675560167014408) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187077582389332) (lf 9002749773083725561864) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140973577) (lf 963882483530252364) (lf 1140973577) (lf 1140973577)) (node (lf 466997) (lf 112161729380396) (lf 466997) (lf 466997)) (node (lf 15101305037) (lf 936833944174329870) (lf 15101305037) (lf 15101305037)) (node (lf 66527500640313) (lf 8560027917512914272268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1302683) (lf 864785690750451728) (lf 1302683) (lf 1302683)) (node (lf 12953559225) (lf 7822284277342989189172) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041038983332) (lf 1130504672680280102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490077) (lf 1044913185855569934) (lf 3490077) (lf 3490077))) (node (node (lf 860197) (lf 774706000279355420) (lf 860197) (lf 860197)) (node (lf 130306155323595) (lf 1080976068271784012) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 129752774836312) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309929) (lf 9076843001849941131286) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1071984262045827160) (lf 1122313)) (node (lf 101716973740181) (lf 8855301933377975222302) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917328870719638) (lf 1062934733338279944) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641074869) (lf 8707745983091911983112) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3557007381) (lf 963886874261880899) (lf 3557007381) (lf 3557007381)) (node (lf 1007679) (lf 9150666019036560490540) (lf 1007679) (lf 1007679)) (node (lf 1843297) (lf 828747553519894548) (lf 1843297) (lf 1843297)) (node (lf 8389566573) (lf 8560181039900245147660) (lf 8389566573) (lf 8389566573))) (node (node (lf 8191210140077751713934) (lf 1080959575597105168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369609413) (lf 9298167918430513791028) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 1130537658029604902) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 738671708655091732) (lf 3359031) (lf 3359031))) (node (node (lf 3020201997) (lf 1116988373152940060) (lf 3020201997) (lf 3020201997)) (node (lf 44535523106831) (lf 1080980466318344270) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 1108015261108060268) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3187075) (lf 7305793448880598712356) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 116561319460880) (lf 8781695104366632828964) (lf 1204363)) (node (lf 131403384971431) (lf 1008918473160097820) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206733) (lf 9150666041026793046100) (lf 15101206733) (lf 15101206733)) (node (lf 7584194641) (lf 6124958618387998687240) (lf 7584194641) (lf 7584194641))) (node (node (lf 112159649513604) (lf 864790095440904244) (lf 112159649513604) (lf 112159649513604)) (node (lf 93694038668630720082395158) (lf 136350046027806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680011) (lf 891797947766325260) (lf 680011) (lf 680011)) (node (lf 135805995245751) (lf 6051198665889813790732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532435) (lf 16644333688) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 7822338317239982850094) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 1130504671606538262) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 6789077437138304417806) (lf 3195139) (lf 3195139))) (node (node (lf 810742502000967812) (lf 1135012667535654928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15637995657) (lf 123157516910646) (lf 15637995657) (lf 15637995657)) (node (lf 16040943819) (lf 138001863344196) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 9076861015148939018260) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 107213926793244) (lf 8707800052675719594040) (lf 10000375941)) (node (lf 925743) (lf 15033171996) (lf 925743) (lf 925743)) (node (lf 64327403610181) (lf 9298276037806919712880) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 6789077433839769534472) (lf 16443662547) (lf 16443662547))) (node (node (lf 81605370723245044590043142) (lf 1080969471201902627) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9076626847213796245654) (lf 100067101294636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 698140415144149006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440295513) (lf 7674521151578461880332) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5973155863) (lf 136347495137296) (lf 5973155863) (lf 5973155863)) (node (lf 4228309039) (lf 123156980039726) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 1130494776941264932) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 9076536752677232869390) (lf 3408145) (lf 3408145))) (node (node (lf 319525) (lf 1117009263874179088) (lf 319525) (lf 319525)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873101) (lf 1130537660177088582) (lf 132507057873101) (lf 132507057873101)) (node (lf 3539291) (lf 9076626829067826954262) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4765048839) (lf 1597468) (lf 9076843028238220197958) (lf 4765048839)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 828747552714588168) (lf 1761367) (lf 1761367)) (node (lf 112434676557187076642734132) (lf 8560036922513145774088) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5435957261) (lf 13691543628) (lf 5435957261) (lf 5435957261)) (node (lf 106115288719541) (lf 1080958476085739564) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 1130531059349127182) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238713) (lf 6789149493632830849036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164980977407000588) (lf 963864884028997648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 7822338320538517733428) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1130512369261789222) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 9076861011850404134926) (lf 3440927) (lf 3440927))) (node (node (lf 466953) (lf 963857187447488540) (lf 466953) (lf 466953)) (node (lf 114912724033677) (lf 9298113888429124780108) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 138005219033176) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3244399) (lf 7231871364596804927524) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9597722763) (lf 918841537910636588) (lf 1108019656671527000) (lf 9597722763)) (node (lf 134702322573461) (lf 9150503881753393463326) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 1098963530357309448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134705544077493) (lf 8560226073697495678984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283283) (lf 14228414548) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548459) (lf 136350985551916) (lf 1548459) (lf 1548459)) (node (lf 15101321425) (lf 891797948303196180) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054572732) (lf 8707800028486463782924) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15033958558) (lf 918833285130780688) (lf 15033958558) (lf 15033958558)) (node (lf 125908377247941) (lf 136351522422836) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 891813891691561016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 9002758786880050085908) (lf 3547567) (lf 3547567))) (node (node (lf 95119232770189) (lf 954862082686615580) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 1080981565829988430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407344877742) (lf 1130538762775740532) (lf 131407344877742) (lf 131407344877742)) (node (lf 3441021) (lf 9076680879959936892964) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 90119) (lf 10938974224) (lf 8781541981979301953572) (lf 90119)) (node (lf 846771849111306380) (lf 1135006070465789980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523155985) (lf 1135039055815114830) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211053) (lf 6124949611188743929864) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624500363) (lf 1080958479508570156) (lf 9076897092324469669996) (lf 13624500363)) (node (lf 134702591025317) (lf 1116979577060179998) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 1130481581190922252) (lf 8120901719) (lf 8120901719)) (node (lf 9298262528114529304756) (lf 1107960283043397640) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087049461892) (lf 1135024764781297750) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564827) (lf 7896026214343152943150) (lf 1564827) (lf 1564827)) (node (lf 942181) (lf 137998642118676) (lf 942181) (lf 942181)) (node (lf 8389599297) (lf 1071933684510818316) (lf 8389599297) (lf 8389599297))) (node (node (lf 319523) (lf 1135006070465789968) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 105565330604086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 1044936279022436408) (lf 16175145191) (lf 16175145191)) (node (lf 3293509) (lf 7674728321559367811092) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 131948912074768) (lf 8781478932684030279718) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 131948912164892) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 8781289765007005958152) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 7822203208151649861676) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056413) (lf 85221547114508) (lf 2056413) (lf 2056413)) (node (lf 9150697582724241866934) (lf 7674512144379207122956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782145159) (lf 16913031292) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 954858784151945262) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 85222218203158) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 9076473702282449567758) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 1080976068271767568) (lf 1368103) (lf 1368103)) (node (lf 127557309087940) (lf 918839882334961728) (lf 127557309087940) (lf 127557309087940)) (node (lf 68726792478797) (lf 1130534361507938372) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244369) (lf 7305649325995941199894) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 112163272884252) (lf 9076861034940148318264) (lf 13221798021)) (node (lf 925741) (lf 16912449564) (lf 925741) (lf 925741)) (node (lf 102762089264516544363790356) (lf 1130480481410842632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 9076473698983914684424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95667109314694) (lf 12885450816) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 8855301941074556616748) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 1130494775464869902) (lf 6510321693) (lf 6510321693)) (node (lf 8121131065) (lf 9076473701182937939980) (lf 8121131065) (lf 8121131065))) (node (node (lf 1261038683465875464) (lf 819741997224149008) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575583) (lf 136351119769646) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 90170356072484) (lf 15638241445) (lf 15638241445)) (node (lf 3408153) (lf 9076626824669780443150) (lf 3408153) (lf 3408153))) (node (node (lf 319497) (lf 15033171984) (lf 319497) (lf 319497)) (node (lf 59928551661581) (lf 117660629778496) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 1062963871671484496) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473761) (lf 891795195497594902) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134610055) (lf 918821190502998046) (lf 1098992666073038928) (lf 10134610055)) (node (lf 1482805) (lf 9297969747952281223198) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1130512367248523272) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 7674674271766769500168) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 117653516173379) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475188) (lf 9298113870836938735660) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510338079) (lf 1130537656418992142) (lf 6510338079) (lf 6510338079)) (node (lf 136905708339384) (lf 8560117989505461846028) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10551816850382935736334) (lf 11543085072) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 12080234548) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 7674521155976508391444) (lf 3227943) (lf 3227943))) (node (node (lf 11745468587) (lf 963864884028997660) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 123158993305676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1099005862830047336) (lf 1957999) (lf 1957999)) (node (lf 3277173) (lf 8781397866791225835556) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 112155286593552) (lf 8560226089090658467876) (lf 1204357)) (node (lf 8707709974640019669132) (lf 1080969471201902620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 8265105231896812109908) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 630578720528236552) (lf 7584211025) (lf 7584211025))) (node (node (lf 42333143965709) (lf 13087637548) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936804533563976614036) (lf 116558836432926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967257) (lf 738675560435449868) (lf 8120967257) (lf 8120967257)) (node (lf 13798705064518622167126) (lf 5534662810227242549260) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 3691241495) (lf 15033172035) (lf 3691241495) (lf 3691241495)) (node (lf 2056371) (lf 7822284274044454305838) (lf 2056371) (lf 2056371)) (node (lf 942187) (lf 1130533258775068692) (lf 942187) (lf 942187)) (node (lf 8121098337) (lf 6051198666989325418510) (lf 8121098337) (lf 8121098337))) (node (node (lf 1466531) (lf 1008906378532012048) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 1008906378532208694) (lf 15503777927) (lf 15503777927)) (node (lf 16712016101) (lf 1130534360702631992) (lf 16712016101) (lf 16712016101)) (node (lf 3227975) (lf 8707800032884510294036) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 138551552344080) (lf 7674728341350577111096) (lf 4630618117)) (node (lf 1071961176664227982) (lf 1080980466318344220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 131955757547606) (lf 16309199059) (lf 16309199059)) (node (lf 132507124990184) (lf 6789068426640514777096) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 43432789811215) (lf 954863187500105782) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669463) (lf 95669054717996) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 1062934733606715404) (lf 2056415) (lf 2056415)) (node (lf 8121147509) (lf 8781316788803793485836) (lf 8121147509) (lf 8121147509))) (node (node (lf 963870385950048390) (lf 100059182235664) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 1116988373153202222) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 1062934734277804054) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 7305649321597894688782) (lf 3178765) (lf 3178765))) (node (node (lf 127005875364007) (lf 117653516173328) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557309087880) (lf 112163071557696) (lf 127557309087880) (lf 127557309087880)) (node (lf 62129722466349) (lf 138001997561926) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 8781388851895389683734) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 117658683621404) (lf 1062957271447437380) (lf 2617319431)) (node (lf 925761) (lf 9150359766565317345310) (lf 925761) (lf 925761)) (node (lf 134704470204565) (lf 1130484879457419272) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867061) (lf 738665111585325064) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 112163272900684) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 7896125292435443646508) (lf 8120639543) (lf 8120639543)) (node (lf 6241755165) (lf 1130511268139532302) (lf 6241755165) (lf 6241755165)) (node (lf 8121032793) (lf 7305649320498383061004) (lf 8121032793) (lf 8121032793))) (node (node (lf 1261056277933621256) (lf 10603446288) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1581121) (lf 9297978767246163886132) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1071946881670430756) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 936826793724870670) (lf 3391773) (lf 3391773))) (node (node (lf 7046750217) (lf 1135043453861691408) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939109294114947084) (lf 9298276011418640646208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 1130538760359821392) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309923) (lf 9076734915458884042774) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355901063) (lf 1134996726899245086) (lf 9003056057440805912656) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 8855256897381701435422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 137997836812296) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 9002839845076273135624) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161436819) (lf 1335374) (lf 14161436819) (lf 14161436819)) (node (lf 499763) (lf 9150593961442522431532) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 1130493676355878932) (lf 15101321431) (lf 15101321431)) (node (lf 2056435) (lf 882782498684698636) (lf 2056435) (lf 2056435))) (node (node (lf 10671546511) (lf 95662746484752) (lf 10671546511) (lf 10671546511)) (node (lf 11953940561512599404548) (lf 116560312827956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 1071947981182058534) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 6125057704176870785044) (lf 3391797) (lf 3391797))) (node (node (lf 15772016811) (lf 864786790262095900) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 136353133035596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 1130534364192292972) (lf 132507192090799) (lf 132507192090799)) (node (lf 3277175) (lf 828752497295687716) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204359) (lf 5235040272) (lf 1044925280483475492) (lf 1204359)) (node (lf 7449468967) (lf 112155421147164) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540220432) (lf 117661971955796) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129722695761) (lf 5460875831733246869512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552835723) (lf 11678277678) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 9298239963929923944478) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 828747552983023628) (lf 761931) (lf 761931)) (node (lf 136905775440087) (lf 7674485122781442850828) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 9298023799943902789678) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 747682760361295894) (lf 1925349) (lf 1925349)) (node (lf 1729450434685173824) (lf 8781316789903305113614) (lf 1729450434685173824) (lf 1729450434685173824))) (node (node (lf 99517413499013) (lf 954868679756480528) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277897) (lf 9150548930943806783542) (lf 13356277897) (lf 13356277897)) (node (lf 16040960235) (lf 1130512371275055172) (lf 16040960235) (lf 16040960235)) (node (lf 3375437) (lf 1098959680724205588) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 89620801110044) (lf 9076689898154307928120) (lf 10000343173)) (node (lf 7583686701) (lf 14362001436) (lf 7583686701) (lf 7583686701)) (node (lf 16309182611) (lf 9298276029010826690656) (lf 16309182611) (lf 16309182611)) (node (lf 132506990739664) (lf 9002677715489687502856) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 81605370651179753903570950) (lf 954870336271843392) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7010591510958326464662) (lf 8264952087519248678956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 1130537656284774412) (lf 1728667) (lf 1728667)) (node (lf 8121147497) (lf 6124994649384040972300) (lf 8121147497) (lf 8121147497))) (node (node (lf 5972877333) (lf 116553869918224) (lf 5972877333) (lf 5972877333)) (node (lf 16980091053) (lf 116559910174766) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1130537656955863062) (lf 7047258181) (lf 7047258181)) (node (lf 3211535) (lf 8707601871202370748430) (lf 3211535) (lf 3211535))) (node (node (lf 1035923583015338118) (lf 638992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 1135012667535769664) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 1130533262130511942) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359067) (lf 7674674279463350894614) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764852231) (lf 138546787147804) (lf 9076734941847163109446) (lf 4764852231)) (node (lf 3691421747) (lf 7895990176750040891422) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 1130493675550572552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434676557187077582389300) (lf 6789149491433807593480) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44531361898505) (lf 1080976068271767619) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639541) (lf 954857684640317484) (lf 8120639541) (lf 8120639541)) (node (lf 16980386013) (lf 1130517865209397262) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554793) (lf 8707601870102859120652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269907) (lf 918828887084204048) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 9150449850652492824628) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 882796796832153638) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1071934784022446094) (lf 3522845) (lf 3522845))) (node (node (lf 3825508361) (lf 810734797835190300) (lf 3825508361) (lf 3825508361)) (node (lf 112713566560397) (lf 13690847308) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 138004547862616) (lf 130307497500845) (lf 130307497500845)) (node (lf 3244397) (lf 9076861016248450646038) (lf 3244397) (lf 3244397)))) (node (node (node (lf 139273) (lf 783720904101576748) (lf 1099005860212703320) (lf 139273)) (node (lf 134702591025331) (lf 918821190637289502) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951382) (lf 1130533257969762312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664461525) (lf 7674737322161552801800) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704491029) (lf 1117009268907638868) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558540946620442) (lf 9298239971626505338924) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338137) (lf 1130504671472320532) (lf 6510338137) (lf 6510338137)) (node (lf 114852565098911132447113276) (lf 8781541968785162420236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15101075615) (lf 1116988373152940048) (lf 15101075615) (lf 15101075615)) (node (lf 13758931077) (lf 123157382692916) (lf 13758931077) (lf 13758931077)) (node (lf 16577781959) (lf 1130538757541249062) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 9002749779680795328532) (lf 3424567) (lf 3424567))) (node (node (lf 7315234853) (lf 11677319196) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806735) (lf 1117009263874179150) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 1130538762238869612) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3219847) (lf 7674728330355460833316) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 117658683621392) (lf 9076861023945032040484) (lf 1335435)) (node (lf 131403384971407) (lf 1117004865827602460) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948557) (lf 9298239993616737894484) (lf 16174948557) (lf 16174948557)) (node (lf 925801) (lf 6789041405042750504968) (lf 925801) (lf 925801))) (node (node (lf 918828891447050372) (lf 98966985883700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 138549069316126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1130512367516958732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 6124985642184786214924) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145171) (lf 16643981379) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 8265060175009817395246) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 882790749182656534) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 7305586271203111387150) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682631049378) (lf 12885426192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638077637) (lf 9298239977124063477814) (lf 15638077637) (lf 15638077637)) (node (lf 16040943787) (lf 1044942876092203076) (lf 16040943787) (lf 16040943787)) (node (lf 3539277) (lf 9003083046053221351444) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074117765) (lf 98966985670684) (lf 9002947957855609290808) (lf 11074117765)) (node (lf 4362461201) (lf 1135039055815114780) (lf 4362461201) (lf 4362461201)) (node (lf 48933972254741) (lf 136355548954736) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 7305586267904576503816) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 1080971125838446656) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 7527136367765052981292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1130485979371716622) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 675616915825278988) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825377289) (lf 138546786828304) (lf 3825377289) (lf 3825377289)) (node (lf 4228309023) (lf 9150666020136072118318) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 828752501791981604) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 8560036925811680657422) (lf 3457297) (lf 3457297))) (node (node (lf 3825524773) (lf 1135023662652096528) (lf 3825524773) (lf 3825524773)) (node (lf 42336231399437) (lf 9298113881832055013440) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 1130538759688732742) (lf 132507057873069) (lf 132507057873069)) (node (lf 3318163) (lf 7305793441184017317910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 774708756708950046) (lf 9076861042636729712710) (lf 9597689991)) (node (lf 12282388627) (lf 6715425577628246376478) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 1130504670667014152) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 8781397851398063046664) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435957257) (lf 13690830915) (lf 5435957257) (lf 5435957257)) (node (lf 136901614297269) (lf 1116987273641574444) (lf 136901614297269) (lf 136901614297269)) (node (lf 1135030266232471756) (lf 1062934733740933134) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905708437736) (lf 747674509863337996) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10478164998020038606868) (lf 1008900880973791248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 8855355988668131672116) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 936839992360697894) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 6051207677487115059220) (lf 3473695) (lf 3473695))) (node (node (lf 860217) (lf 1080950779503951900) (lf 860217) (lf 860217)) (node (lf 130306960629957) (lf 116561923440716) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 1062977065811017832) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3285391) (lf 7305658340891777351716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476770955) (lf 94568939372588) (lf 8781713156148537688168) (lf 11476770955)) (node (lf 103916265447589) (lf 9298077834343338311710) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 1130537656016338952) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298276040563618513108) (lf 8707800026287440527368) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117110136283269) (lf 14227767363) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548443) (lf 138550008840236) (lf 1548443) (lf 1548443)) (node (lf 15101305041) (lf 1130512368053829652) (lf 15101305041) (lf 15101305041)) (node (lf 1139548160517701820) (lf 9002947933666353479692) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15033958558) (lf 98961281417232) (lf 15033958558) (lf 15033958558)) (node (lf 117111747289221) (lf 138550545711156) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1130512370469748792) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 828743701202665492) (lf 3178821) (lf 3178821))) (node (node (lf 130303739125925) (lf 963869282075574300) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 1117010363385823310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 5239505895649074839560) (lf 1974385) (lf 1974385)) (node (lf 3506557) (lf 7674737337554715590692) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568939094032) (lf 9002902910864219226148) (lf 77978150488493595035746308)) (node (lf 1062952877763674276) (lf 12080021532) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192783) (lf 16107044942) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211049) (lf 6789032397843495747592) (lf 7584211049) (lf 7584211049))) (node (node (lf 7453250302387237781643) (lf 1080971124496269356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 10603839518) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 698139315498287116) (lf 66526963769429) (lf 66526963769429)) (node (lf 9298276040562678857908) (lf 9076861008551869251592) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 116560313360516) (lf 14362632278) (lf 116560313360516) (lf 116560313360516)) (node (lf 2056383) (lf 8264961095818015064110) (lf 2056383) (lf 2056383)) (node (lf 827459) (lf 1044920335634071572) (lf 827459) (lf 827459)) (node (lf 8389533793) (lf 1107962482066653196) (lf 8389533793) (lf 8389533793))) (node (node (lf 1351843) (lf 12080021520) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 8265060179407863906358) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 1130531062167699512) (lf 16712016103) (lf 16712016103)) (node (lf 3342661) (lf 7674737328758622568468) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 131954482479120) (lf 8560226090190170095654) (lf 1089541)) (node (lf 1071961176664260774) (lf 639004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 5534689829625983565832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 43431850270731) (lf 12080144436) (lf 43431850270731) (lf 43431850270731)) (node (lf 135802505339063) (lf 7895990184446622285868) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810587) (lf 76974069055500) (lf 1810587) (lf 1810587)) (node (lf 1117028512710705334) (lf 666609716570521612) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 819742003734659206) (lf 86863432089616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107757) (lf 963865983540903982) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 137998776336406) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 6125057700878335901710) (lf 3482023) (lf 3482023))) (node (node (lf 3691372583) (lf 1117004865827602448) (lf 3691372583) (lf 3691372583)) (node (lf 114362498449544) (lf 7822338327135587500096) (lf 114362498449544) (lf 114362498449544)) (node (lf 68726792478765) (lf 1130537660042870852) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391829) (lf 7674584207470803320854) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7231862348606289805445) (lf 10939383836) (lf 891820484265033796) (lf 7231862348606289805445)) (node (lf 4362444817) (lf 7527046288075924013086) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400632852) (lf 698136016694919176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 6125057697579801018376) (lf 2007157) (lf 2007157))) (node (node (lf 95668115988618) (lf 13087801408) (lf 95668115988618) (lf 95668115988618)) (node (lf 3825655861) (lf 105564659515436) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 828747553117241358) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077785) (lf 6125057699778824273932) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1261056275651919880) (lf 918821190502694928) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292335) (lf 138550143057966) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1044925283906158628) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 7674737325460087685134) (lf 3424537) (lf 3424537))) (node (node (lf 860199) (lf 1117024657037197328) (lf 860199) (lf 860199)) (node (lf 100344827939109294114947140) (lf 123158187999296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 1130533262801600592) (lf 132507057823949) (lf 132507057823949)) (node (lf 3514795) (lf 8560181045397803286550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 963859941058854942) (lf 1107999865461997648) (lf 11208351879)) (node (lf 64324987412517) (lf 98966650126366) (lf 64324987412517) (lf 64324987412517)) (node (lf 103366625961301253300994070) (lf 936833943771676680) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 828737104132898824) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161191059) (lf 131948912164931) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 116559775957036) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376054863) (lf 1130538755930636302) (lf 6376054863) (lf 6376054863)) (node (lf 136905574121656) (lf 8707691942095406694412) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10551960965571011592206) (lf 810743593928343568) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 7896161325630509187124) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 675621313871790100) (lf 3309863) (lf 3309863))) (node (node (lf 11611234443) (lf 1080958476085461020) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 9298239989218691383372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 1130537662458789992) (lf 62129856700463) (lf 62129856700463)) (node (lf 3309941) (lf 9002758795676143108132) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 112161125400592) (lf 8781587017975575740452) (lf 1335429)) (node (lf 1062952877763625100) (lf 1116998268757737500) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395921) (lf 8855401042256591503444) (lf 53331750395921) (lf 53331750395921)) (node (lf 925807) (lf 8559919828922833928200) (lf 925807) (lf 925807))) (node (node (lf 42334217707533) (lf 918841538044854318) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 8855401012569777553438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987498068) (lf 1130493675819008012) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113038991888536552793096246) (lf 6051171644292049518604) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838725143) (lf 15033983072) (lf 5838725143) (lf 5838725143)) (node (lf 1400987) (lf 8265006131814288850990) (lf 1400987) (lf 1400987)) (node (lf 942147) (lf 1130534358286712852) (lf 942147) (lf 942147)) (node (lf 8121098305) (lf 6789068429939049660430) (lf 8121098305) (lf 8121098305))) (node (node (lf 1351717) (lf 1135007169977434128) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1135007169977630774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712081641) (lf 1130537659237564472) (lf 16712081641) (lf 16712081641)) (node (lf 3260743) (lf 9002947938064399990804) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 1335312) (lf 8707746009480191049784) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1117009263874179100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 136353804124246) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587536) (lf 7674512142180183867400) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 43433863553039) (lf 12215148598) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968418967) (lf 7527082324569524437036) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826971) (lf 1130533258238197772) (lf 1826971) (lf 1826971)) (node (lf 66528440393833) (lf 9002677717688710758412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870386419851398) (lf 105557411463184) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980123837) (lf 11677581358) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 1071941933532561430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 7674584203072756809742) (lf 3195149) (lf 3195149))) (node (node (lf 127005338427527) (lf 131948912164880) (lf 127005338427527) (lf 127005338427527)) (node (lf 127557309071496) (lf 954868679756595264) (lf 127557309071496) (lf 127557309071496)) (node (lf 68726792429645) (lf 1044943975603830854) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408215) (lf 9002749780780306956310) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764803079) (lf 117653516083228) (lf 1107993268392230980) (lf 4764803079)) (node (lf 925713) (lf 9297933719155262193694) (lf 925713) (lf 925713)) (node (lf 1098999269653364932) (lf 698140414741495816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528305913909) (lf 8560027915313891016712) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140973581) (lf 954875276826345507) (lf 1140973581) (lf 1140973581)) (node (lf 4362543157) (lf 8265060173910305767468) (lf 4362543157) (lf 4362543157)) (node (lf 8389369885) (lf 891797947900542990) (lf 8389369885) (lf 8389369885)) (node (lf 8121032761) (lf 7674584201973245181964) (lf 8121032761) (lf 8121032761))) (node (node (lf 237595) (lf 783720896249823248) (lf 237595) (lf 237595)) (node (lf 532537) (lf 7527136372163099492404) (lf 532537) (lf 532537)) (node (lf 16443547813) (lf 1107975678689460260) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 8560226076996030562318) (lf 3440925) (lf 3440925))) (node (node (lf 466981) (lf 16643981328) (lf 466981) (lf 466981)) (node (lf 100344827939107644646129676) (lf 136352327729216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 127553751547992) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178857) (lf 1044917583902081046) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 1134993975838007326) (lf 8781713142954398154832) (lf 13356032135)) (node (lf 93091568025198314593222676) (lf 9150404802561591132190) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 1044920334828765192) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641205973) (lf 9076626821371245559816) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 639043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007677) (lf 9298167914032467279916) (lf 1007677) (lf 1007677)) (node (lf 15101321375) (lf 747682760227078164) (lf 15101321375) (lf 15101321375)) (node (lf 2056427) (lf 7674737324360576057356) (lf 2056427) (lf 2056427))) (node (node (lf 12819095703) (lf 954858784151683088) (lf 12819095703) (lf 12819095703)) (node (lf 11953940565910645915652) (lf 117659824472116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 1130534359494672422) (lf 16577847527) (lf 16577847527)) (node (lf 3424565) (lf 7305649324896429572116) (lf 3424565) (lf 3424565))) (node (node (lf 8633859947400709554314) (lf 95662746484764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 138552156323916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 1099008061853302892) (lf 132507192058031) (lf 132507192058031)) (node (lf 3309943) (lf 8560118002699601379364) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1335431) (lf 13086867472) (lf 1071946878650351652) (lf 1335431)) (node (lf 7449468943) (lf 954875276826345500) (lf 7449468943) (lf 7449468943)) (node (lf 12396716473473078771728) (lf 9150593983432754987092) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194665) (lf 5534662808028219293704) (lf 7584194665) (lf 7584194665))) (node (node (lf 112711552835717) (lf 13087653934) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 131951999451166) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 1130504670935449612) (lf 778323) (lf 778323)) (node (lf 136905775440055) (lf 639588118806249484) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 84023517546408279781031942) (lf 16107724912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548349) (lf 105564793733166) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1130494776001740822) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 9002677718788222386190) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 1008911876090232848) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077639) (lf 117659958689846) (lf 15638077639) (lf 15638077639)) (node (lf 15906726091) (lf 936856485035114564) (lf 15906726091) (lf 15906726091)) (node (lf 3391821) (lf 1107966880113164308) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 86865915133980) (lf 936849883469054008) (lf 11074084997)) (node (lf 532527) (lf 1117015860944044060) (lf 532527) (lf 532527)) (node (lf 8929188018558074372242) (lf 136354475212896) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 6051207670890045292552) (lf 7986913395) (lf 7986913395))) (node (node (lf 81605370723237347941498886) (lf 963875884313002048) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653869361651925158) (lf 98967589650476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 1130538755796418572) (lf 2056395) (lf 2056395)) (node (lf 8121147481) (lf 6789077436038792790028) (lf 8121147481) (lf 8121147481))) (node (node (lf 3825393673) (lf 123151744991248) (lf 3825393673) (lf 3825393673)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1130538756467507222) (lf 7852630117) (lf 7852630117)) (node (lf 3244303) (lf 8781388847497343172622) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981061849222) (lf 963886874261880848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053954476615417994) (lf 12885540928) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 1071965573368102982) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391835) (lf 828744800714293270) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617434119) (lf 1335324) (lf 1044943972181147718) (lf 2617434119)) (node (lf 12282405043) (lf 8855220868584682405918) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 747682759421771784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582258228) (lf 7674593206973476683784) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5435957263) (lf 1080976073842098252) (lf 5435957263) (lf 5435957263)) (node (lf 532537) (lf 963864884029276204) (lf 532537) (lf 532537)) (node (lf 14832804045) (lf 85221681332238) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554745) (lf 9002749775282748817420) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269899) (lf 94563234840592) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1130511269750145062) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 1098956382189322254) (lf 3359007) (lf 3359007))) (node (node (lf 7046897701) (lf 819741997224149020) (lf 7046897701) (lf 7046897701)) (node (lf 130305886871693) (lf 8265096220299510841420) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 138004682096728) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309933) (lf 9076870023447705403414) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9195012228) (lf 878297596391964716) (lf 1108013059601662040) (lf 9195012228)) (node (lf 99517816152213) (lf 7896125284738862252062) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 1071941932593037320) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461493) (lf 891787498916200456) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 1135023662652096579) (lf 5704687637) (lf 5704687637)) (node (lf 1564861) (lf 131952938975276) (lf 1564861) (lf 1564861)) (node (lf 6510288977) (lf 882790749048438804) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703836) (lf 9076689873965052117004) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1573022) (lf 11677319184) (lf 1573022) (lf 1573022)) (node (lf 14295801989) (lf 9150666023434607001652) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 882806692436803640) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 9076536755975767752724) (lf 3359035) (lf 3359035))) (node (node (lf 7315234829) (lf 864790088797028380) (lf 7315234829) (lf 7315234829)) (node (lf 61028197523471) (lf 1135023662652096590) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268718) (lf 1130537662861443182) (lf 131957436268718) (lf 131957436268718)) (node (lf 3391869) (lf 882795692824231972) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597579) (lf 117660831105040) (lf 7674674288259443916838) (lf 1597579)) (node (lf 131404458746023) (lf 1135019264605519900) (lf 131404458746023) (lf 131404458746023)) (node (lf 132506252353741) (lf 131955623329876) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584161873) (lf 7674485120582419595272) (lf 7584161873) (lf 7584161873))) (node (node (lf 112161729912970) (lf 954862087988478004) (lf 112161729912970) (lf 112161729912970)) (node (lf 101717107957927) (lf 7084333445201925619756) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 936833944040112140) (lf 1827037) (lf 1827037)) (node (lf 1117028513516142806) (lf 6789068428839538032652) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 100615985488007) (lf 16644595832) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 8855355985369596788782) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 891797948437413910) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 7674521152677973508110) (lf 3293443) (lf 3293443))) (node (node (lf 1026915284114751620) (lf 112155421147152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027366537) (lf 131953610063926) (lf 14027366537) (lf 14027366537)) (node (lf 15772246187) (lf 1130531062973005892) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 6125057705276382412822) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 100066497314844) (lf 9076734934150581715000) (lf 13221601413)) (node (lf 7583686673) (lf 16107044892) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610133) (lf 138554572243056) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 7674521149379438624776) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 1116999922857476160) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 864785691690139692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 738675560569667598) (lf 6510321749) (lf 6510321749)) (node (lf 66528440164409) (lf 8559964867118130970636) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5972860937) (lf 229392) (lf 5972860937) (lf 5972860937)) (node (lf 4228243487) (lf 9298239972726016966702) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 882795697320525860) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 7674674275065304383502) (lf 3522833) (lf 3522833))) (node (node (lf 2617548809) (lf 14227767312) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162629) (lf 116561118134336) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 138002668650576) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375457) (lf 882787996242837526) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 878296495940796446) (lf 1044949469739286608) (lf 10134560903)) (node (lf 16308953267) (lf 7822230222052832739358) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 882790748243132424) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641320661) (lf 9002758780282980319240) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035389073414974177288) (lf 13691805772) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 136902151184567) (lf 11543363628) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1130533258372415502) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 7231952416195958210572) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164998020038606860) (lf 1080958476085461008) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 9150503893848021368884) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1130517866820010022) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 6124994653782087483412) (lf 3522847) (lf 3522847))) (node (node (lf 860169) (lf 10603446300) (lf 860169) (lf 860169)) (node (lf 121509793800333) (lf 117661435084876) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368015970476) (lf 1130533264412213352) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3309935) (lf 7674593222366639472676) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13624254603) (lf 107213927071788) (lf 9076861061328427384936) (lf 13624254603)) (node (lf 103916265447573) (lf 112160789856286) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882133) (lf 1107970729612066824) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618513076) (lf 9002947931467330224136) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 98966046916740) (lf 14228676692) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056381) (lf 7084360467899201519662) (lf 2056381) (lf 2056381)) (node (lf 123709958095056) (lf 936833944576983060) (lf 123709958095056) (lf 123709958095056)) (node (lf 9335178535360133824700) (lf 9076734909961325903884) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15033958558) (lf 954862082686615568) (lf 15033958558) (lf 15033958558)) (node (lf 8412670172895966150788) (lf 8265006136212335362102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121098345) (lf 1130517868027969592) (lf 8121098345) (lf 8121098345)) (node (lf 3195205) (lf 8707691946493453205524) (lf 3195205) (lf 3195205))) (node (node (lf 130303739125901) (lf 1008905279020367900) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 14362001486) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 5460866824533992112136) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539325) (lf 891802892078989348) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p30668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cda22cc1892169115622a84a108b146ce09d900aa2e70cb410247379ffa0d648c98e4b201a473c8e88fa7231e3f7c02d85650742402c7fa8077001a009c01a803322e63dc47678387087a1e2c3c8878d0fea1ef43f5877f0fde1cdc1b78505236645840b1816d1e5e01e410980b2a3670a5415691b32025474680591c7826a471a38fc71f0f1945ce22d845f22e604b28b3d18308f11c7e3f5873701651c6e2b2805b030a0d6403c821322ce1c8c38f871b0ef21ef43fa87930ece1cd41c381a9022a02ca8e7cfeb201605048e351cd870a472e05b91c9a2c61e328bfd17f0351471e7b891c5806a01da8e1c5910a5e07b42f6822aa38300cc03b51bf85f608928d6c791235a1a3a139c27f04e60c528dec5930b6d46ee35b8c2e8ea7164c3a951b982da030a8dbc5210a46009287fc359070e116c87f43df87be0f5425d5181a3023faa8dac03b013546ce35b868ea363013c8c351af8c7a0c528c9d19320191f2e3fa87cb0a2146b63de87ee8f0b00a421d84790ca61c8639087848fd31fcc3f451ab8f2217ac3de87dea327464c7f591ab038a3f7a8d5c56d220e46a67d381392015469e29f8590a34b16542ee51a3842a17aa8d0c2ab036d467e1ab802906dd467631185670be9466e31190d8a33318e435051978e9a1d628cac1ed0629464e0a1900aa32300a423c518f8ada441a8c6c7f923171f0427c5189831206da8c3c3590ac2117c1c351858c6e1a3a8c1d0b70f15460609b8fa6a2ff1ef43b351778f2245dc2c0517d89560f928bdc56f0d5245e629285faa2ef1ef43e951758f121f3a8b9c2ad202545c6292867c88f30d5c29d843b06dd11de23b84a908f145be2158474a2db18e42a6852ea2d710f41b751698076450a15ec56108ca0e1a15dc2bb06020af28b3c05100f2001a8b2c67d04b6178a8b1c7eb0e6d45860068009024d457e0048128a2bb18e436b86a48e831f743a050b580de42d2097c03300ee004c04e412b825e005409542cf859e45628adc187007a066a8acc2d905ae2d52343c0e301fd1a06328864d145d178e34385170d01177e2f185150bbd455e20d84d307dd1dae3f0876aa2ab19343278bbca2a715440d145f38b2a17ca8a8c07b0131419631c867ea0bf18e42a6867e8d970d1c15a46c98d924194365905ea29f038c094506d8a2a17ca81ec40b2079419636490388d971b2c836503d815e179c7a846c9a07a41943649036a07b1b4c363903c8d4f16542f046a38d46147c35341b98aee06e28a6c34321a1452e1af84d109a60dfa3bac7f10ee94526103820f03ce026a8a3c6a10d3e0acc2395145855a11ca8a1c07b013545060ab809aa27f10b4322513d8f161f8e3fa87e2a27701ec061513984e603fa89bc18b03ce009289ac0170a5d44ce2b2838586b20e12898c35900b60e1a3f2c7dd0fc944be12b8314a25b06242b9852ea25715cc03081b4a253084c4b65127a24e2614325897ea24f193432789bca24b1e243d050fd802a43f2891c6af1b9944860f282248ff71fec3d4c7f10f5118fe29786ed0c7e12ea88fc5670b210db61ab836c8f131fcc3c4511d894e12e41f351198dda446288dc3570a6a0db288cc63b0975445e33c86fa8147038c080409f813e002c051511589ae0dc41f3511382a20cf40868168a223054419f80b102d51c962c7841d0c690f4633a86630a5d0f2e1e5849507a111a623487250eb5443e6198701186d1bf626d86fca21b1bac37d86fd0c72151c297410382060034083510b830e00dc2a7828503411c76003871d0e350e3e036838ea2131f0c3a3c7f10e8d0e3e1b0846f0aea0e3a883c189055206da882c1890ada06d2881c5410b2144060b690ff825243f600d80c2a1f7097c18a50f98ce61b8a87bc257056d27a64b08a1d011e27a287ac0e302591f9e1af8187008a00921eec54907ba0dfa3ecc7f30fb11c8639087e6a1e7338c67084baa1e31ef43c250ef82da031a876c0e50629436e0b690da810f055c04350eb811a023c4f347b38fba1eca874c0830185439e86583aaa1cb15c42bc8226a1c72bec3818afca1c30d0c1aa50df87f64376393875ca1b7030c00d8126a1b316542f850d78aee06da86ac0e9024d434e0718126a1a3079411550cf89ae1142866c57521970d841c750c986c215e41c750c7831215e40dc50c589a6106c1f350c3865a0d52860c7810e631fac39847d58fd61f5285fc6390cf942f626983e6a177135419990b98dd61bf285bc7f50efd42d62bc81b68f631f543f587808f5b20043d6479f8e9a1f02393c7270f3d1c9639287b08ec31e143de8760a1670cb484b50b18ede1fc43a747538a221d4c3be50af8efe1fd43e850ad82a6055c06150ab8b2a176a854c76f0fe21fea853c56f0be142960f28226a147144c35050a18a3e14942f8509f8a2614542f8509d8e521ff284dc56f0d4142660c5818d0629425e0f2820aa12b1bac19a85d70dfd424e00580c28e9b1fe43a6476d8ff21db2848c42708d1423e13887628f93095c3b1c1e506620c52395c14f099e05722fcc72b0f5a11a22fbc7f30ec503262fb851d0bf1031e063801301911c6638c87c90a2142360718024a11710ac22947f78ff21fda844c05d01851d5e400875695a30cc410347538fe61f22394c7290ea5269e3a687f90e7525864d38ad1011a25824d3c08b0122269a843c3b307c9) (ReplayFast.packedGroup 6 0x4345c55217a1421aa290ac5310c2a45da909c5330b01484629886150b01483e02f914ea41b11844d6520b8ae2432a904c16302ed4816143844e816b0d5c0688079078202d490252078f6a1d2a902c77d06d502d63998007016a3b3e0708ecea4071344228520182823c328ffc4d307c93f961fa90cb0ae23f9280dc3f5219615c480d4503816e140c1b551fd9f4a3e8c75983f300aa01e41e09139a27202da8fdc0fb01dd1fe601687f8a30b1aac36c8f3b053246128fcc53b06dd47de08580b2a3eb190414951f39f42070c7cf51f188ca40628f2cfa908be3ec27d5cf9f038e3eaa8e7c4a909fd471e2b486d523a11f863f08fef038e3f628c7c50106d9460e8c18386a01311842319008a2db1e943c051538ebe12728a3ceb308c23b42802c3f507e640121dac3b5010d350e6a08d43097544961f98055224a44fc805856d036a084405d873522c642dc3c683850a0215847fd8ed907820db289fc05507e63b1c7ed911700f202d489cc73522c642dc3c6876586da14041c245639e5a3b3403c82951fba44e40298213055a02cc80491630ac61d9289ccfdd03863fa2892c05522661e348b182130175400680081c71fb91d963b281a8a22f3b1c1e08fda9003200486350db8ab60e1279bc55b0c3e0e14400d125082d1fe61e0911a8feb1b9c31c86e48fe73ffc0a08f6e8fe3428434f47ed8ace43623f5c3f307e23cda3f0c1dd03863f8a3eec57303691f3614a812a8e37033c38d47c78aee451a3dec03b23c91eee03290da8eff017403b477b8c0a1dfa3bcc35f22d90af61ac82bc859f0d3416740e581ca44e237ac6eb222d05760a7815c82cb05440b2416b82a205aa0c9c6e90de9060e0c1819282bf053c0af4161829e05820acc14f02b1056e0a7815a86d30d5c1b4436b86ae0daa0b4c15102d1059e0a88166835306140d4438786b20e1a1c1c35907051d7e3bd875e8eab1dec3aa473f8ef61cfa3a4c7c70e911c8e3bc87228f231ef43c8479b8fc21e6a39ec7e10e791dbe3f8876e8e2f1fe438b47978ff21e5a3dac8010f691dce40087728f731f743f647a58fd61e92397c7f50e5d001e3f980068a231f34288449d8f7612723dbc7b909391ed63da849c8e2f1edc24e40078e2e001a391c723000d44ce2b2805b07e60e1287fc05521fd444602f91c0a20f061c8a950d78dda44fa863c05b22651bf637586fca12b13ac88843dd86be0f72809c06b220d03be0aa80ee8c8b1bb432241ef831607ba0dac189036906ce0c481b2876f0d8c1db41a3830e068a0d0c187034106760c3819c833f061c0cf41b1831206c21bfc35f06fd168637785a08df71bac37d46f98dd61be237bc6eb0ded098e0c68262886f0d9421b419b830e066a0b9c15302e51bfe37586fea01701ac86b4ffd80d6463a7d3c06f218d392e26d90948ecf015402d8f268d1b0b9419582e680af3e9c7fe868d1c96015c02f80550ecd3f7e21584709f4f392c02b805f1f4e42d48e74f2f8bfa17c23b3cf2f0ece01da7d3d0131fbd140e399877c841f140c2f5420984120bec1074f718d321b8a02bd00b1c96015c03091c71f4d015e7d38fdf201604d47b880570d1a392c01a91ef80c601da8f6c079016d47ae017916aa3cb03fc39bc01b01311a3634691e50e6d47a68c18384a3cf017c8efc077056300e41d2416f856205bc093512b806a403a346c68d2027071c39b500f80be01da3e4c3470f911a367ef868d201d06de0308189225615cc10d821f036d403e7258f711fd700d43f7c06100ed1a367258fdf00c2062439b8ffd0ab63fac8f1901323be1e443de87d30fde402c22f900f0d19477e72591e32026018439b8ffd0ab60d641c382bd08b63e9c15491de9fd73fac0a0900aa3cb1b3480551e380c246823b4c7790ed105fe1a5817e836f06dc8f0c29f062945fe02e807700160312807c2a922fd1a360db8573201e181c2c085050d19477e725812d001a01da8eec6390d51435e0c482b321ad440602f9100a127424c03b51db83120aac2bb81b2820f09fc08351a1831246823d3c7f90f4d45ae1ab853522d547660b1817ca3670d648d9436f86ae0dba0dcc06b03120acc0dc4e4b9c96077c39b50b5831242d28ebc4d109fd46ce2308386a16b0aa485a51ad80d2432a8c6d18d0f4d46862bb91a0a353165c25d518180de4322808c6f318754036034913a9feb14ec22086589d9f058c09447338fe61cca3edc7eb0fb51dfe0fb8539078a46f23bbc16d02511d9e00591b885eb20043bb82f48e6f1cdc3b380631c9601b48d447678e6e01248068ffd230246cc02f80611f4e3f7c3b385650d561b6436d900b2026404423091870c6e0a648d6476780c23f7c02e8f2f0426012402f8fa70aca06141ac80090026402c23083870f161e443fa87bd0efe1d9c0d4829505ca0e847fa81351ee20a1c8088479087614ec01683691d9e0ee404d51b38e6e46cc7ef81c51c9547561988292a3a702fc0bb51d18c721a7a8d9ce4b00d646a28c0d1811fd6017c8d98fa6a303392c7f5918100d607247ef51938a7e165431185dca1ff157c1fb83848e6f40348c98e4b07361cdc8c98e4b201a3ff48e7807723a2463c87f8fdea3a3464c7258077006a3dc4805917f826a3e9a87fc56500b60614005800d00663b3c0678f2f02da030409390ff04220a548bf87908e6f464c725900d0736)) (q (ReplayFast.packedGroup 6 0x3f540038f5b00ba140c1c0805908c211dc38f907f0ab61c6c8ba83868e3f02241d083a320a241c40db83c113411c6e02e81dd038e074c822902b203a041c8859083210a182c36392128a07036c8388399073e0e8c8e2905d20a241fc7cd805908c200b42ad918322d5001e7ea907900f2033c00381630a064714028806300c2417481584610aca084c38f83868a07140c7ea410b8ada1514015d189036a06843e4819e800f033c03c8fd500a241e4003905d08ee118409d8949208a04d40858f9b00561c6c7f5902a805700d4015802d203a414414187338aa20682003c089072a0e6c1cc905120fe41c40db8357005a0f043fc880d128e1df408580068a0704d47cd450180c24702247c551033d0fbe01b819a87d301740f7427fa3823c220f7c03700ed06de1f484a307dd045e2e7862e820f08843ee40b7a3ca11848f8405386920ae2000c0b70002014c030805700ee00cc06d8e8e81c301648d940b98cba14ba05bc00100a607bc79680b91e32016479884610a02478c79d82bd0f1e1d043d980b7198232fc0308573036e462414a81351e1a00d413f8353020e0ba421c80ff0d56123c07084f323b2045a280c00101723c64798813b1e5102e6000805300c23cc439a8ffd01723ca20ffc63708f21a3c3dc87828173471490040b780ae1fac4d6400180ae035c029873500c247042b681b504220e841cd80570a020fcc02a80b90a0607fc0008ed100f20f040169138800301842b681b5042247041f981ff00aa1ccc8a38eb3191a323c1c1878b0f1a42dc8b180b7026a000474d84791dae04ec76486db050e06dc1a982e88e6701541f98079005a02dc8fe916308c21e341c141ff80aa07fc3f891c90705140e05c850100aa015c1f980530e6a01848e0856d036a08443d283f300aa1ccc3c69163016e01e491240b98a02015402b83f300a61cd403091c10ada06d410883a11ffa402c05c8ed1203201e42b091cc817301541f98ecb0a06453c0b180b9224a458c016878d230e3b62281c7f300aa0fcc03c802d016e140c8b1843d0f1a461c7bb4ecb80aa3b2c7fd80792396461a3d2d0170f4a3b423f9cec902823a6a3d2d0ff00f2472a280c0530e6a01848e0856d07420e6c02b8ff31d9a0f0428087a50166466c801450187420e6c7f9857d0a0201848e08ecd005a015c2b681b504221fcc7d280510a0610f47f58f6e8fe701847fe8fe9238a1fca0ffcff708c23e8a03ec1ff0b3201f2281c0790782140a795c34106a91d9601683c1082a1e8c3d090b70f121d92767c05521fe085c8e54ec784ae0a32400c57703691fc67d18ecb00a247b23e6c1ed0a5d02ee2a386e6817302ec00280b88f4b432480247678fa2160239ac05300c207bc8ef473380aa43fc1c184611f591c768bb83848d4b11341bf468d8a3a17620f7c05300c2432203ec07d03dd142e8048fa48a033ffc1cd9014816b47ac857858080a7014c798805300ae140406d8e8f22223c6479380b51e5a15943b38461070e1e3c3c987b90ed2142c79981c31e52461411c81a9052a0a643518f3a8a17014c0e38f268a03014c79880531e4e015c05a8f2d0aca1d9c31081c71e660e8479585010fd613dc28586ab24523cd41df853908321e8c3d090b70f120da423f83868a1718840e38f3307423cac28087eb09ee159c2b281c31e52142c1c3878d0f1e1e943d98419091e0efc21d8f351e721b6c914450b88c2117c78c8f3b00be1b64156868d05ca1a948ae90f523e9140627b8800822715bc3f840b58736071c799405382263f8402b811301ae014c1f980b5241a3e7a20bc673089d02d606b805f222202d41d084171fc502d6763805507e63f6c88b802d227e058c8a78f6d087a02d41b5850b23d1105e06b805507e6156c30f83850f1a1e9427b84168227014c02a805707e61594899878d0f26458c3b480d7042602ec0d481130a0204347d4450180a6015c899878d0f4a140406b83f3091a188420b450180a6015402b91330f261da42b2821303520fcc06b878d22c602ec086805300aa015c89987930ed2159410983f301ae1e348b180b70002044c28083a10f1642dc8f98fa308f23ebc36d89b08ac70fcc4d6450180a6015c89987930ed21e348b1856500aa0fcc06b8213017606a4089810d1f55044e3e680ba80a7015c0298fdd01ae0e6c03183951fca3f8c8e08fdb0c3e445c763841522da1fe2059c53900f200b40fb809321820db2029c0570e6a40041d08ff31ffe084c06b8053030a02cc00980150012017c90f8fa50c4204d427b8f6f02263b3404d80ff02020ee414384390832401c3d1853b216e0da2089c35700f200b41e08ece81671cd480083a11fe60d5c7ff821301ae014c0c291c11d9a01e401683c10ac63e9431084f708321e8c3d090b70e3a1ccc2fb836d0166140408981a89d9f10643d187a10e3a1ccc8fb45639d9a0f04016807906ae035c2b18f6f087a0dac3be8733000e3b3c0594563a29e038c0b1856302591cd61cd8063072a470439a4ed3838e405239ac0d700c6071c109805320363fe47698079005a0f0405b87350e661cbc3d08093048a10523e6c1630f9a06a2914c5670a7e188c2c8522780664704009809aa30b461436d8f38a44b451c4d652238a8215a436a8590a44313bc27f521f9f4a04ec7f4521d82c6486e2798178a43314d42c04b8b9502) (ReplayFast.packedGroup 6 0x217c4498aa09bd7010c6754aa198a647cc0ef81b50ada351a449c85f100e47cc0e881d3036a15b46374877990e04c4645485f900e217c64681d3037632a48828c9090bf129c25c81f500720fb417e830f0416201c43f803910ee217c69f48778072074c0dd8877078a36748828d5490ef2a8411c8954900f129c25c815702aa1f9c1f681f5006e0bf4187820b100e310c0e28c91036a15b40ef8ca8900f07dc403885f878a2b4a403cc5f038a35540da856d03be36720fac2fd061e082c404880705fa0c3c1058155060a055c0fa887f10be089c0c4888d0049217e43f815702a621dc42f8deb042e030466e485f90ee055c0a980cb02aa055c41d8189004a0d7c42f487f90fe47b465641f5900e0bf4187820b0972055418284a702ae0fb41af80250312089c41c883b10ee21fc0fa8cac90ff07cc0fb8d4a907720ec10b82131ad920ee25c84af094e12d4661821521e520e60ab8153019507d66488c83191a084c0fa8876901305540ab8838900f20ec17e830f041620240aa8157100e07d40fb8c8d030e21fc012488f87e647a243fc1f702ae05540fa8c8d0fce129c25c83ed19220c3c18290ad044a320c43f82130b62223a43fcc91061e0bf418284a7044a320c10990b9112520e60cf81870a320092403c2fd061e082c404883b100e129c25c83ed215a20e243dc87b07860efc64c487b993e0f146cb4839861e0554182815702a6089443b885f004a21f442e883910f1217e0a9887f10f6217c41cc0b119960f14641480785fa0c3c105880909720554253815706be1f9c012887d107247c41f58879100e10140468c9ea3eb221c1d091f3a3e606ec0e88c56a3e734e40e28c52a3e30e74443c88703a6071c69c48879a8e06ec6b2483b85fa0c3c105880902aa055c6b4883b004a061c443483b85fa0c3c10588091ad220ec443c1bb1a9520ee28c819e901312e40aa84a702ae0624012835f0a320fb44048cad1076067c6a5483b83e647ca404c4a709720d7c1f691f103ea21ec404883b03a632a241dc4a709720d7c1f681f510f6202464c83bf110e327a404c1f51076023440448878c4e1864443480983ea20228f8c51923e207dc8f9c87b1076023440451f1833e323243bc15502ae21dc43a8024a3db07d464651e9a15a320a8f2c10f02cd1bd626c83330de900ae2bc806f0055477e142819ca3b302440af45bb8b76171c29751cd88021304048815f1eb6460a8e5c5490a8e113a8e4c4f10d32048c23a51b98dde166c25d51b3898a3eb28d2c11b024200928cdc42b08a146160f5822aa307130481551778b8a16e4297516b8cca19dc297516389c22f128aec51f0a261a0a8a3c3af074e15ac865513f898a449289cc58507120e92899c4b1095611d2892c3250116057a88bc62523491fee263865103261fec24dc4270902111a1ddc5250d0908b624d83bb088908a61168303045143262e583e4a183135485c50a98aee06ca846c65104d9421619790b8a107128423a507f80ce06c283cc54b033d41c637d90b90fe7151c3f985dca0bb152c0ce5051890e111a822c2f104d940ae1d883cca03b19b437d501b892e111a80cc5c90b7a14ba800c3352001405e12b8290a02b19ac803500989560faa803c335200b135437d50038eea1d6a800c4d51fb93fee2b981b29ff3019c1154ff78eaa1eaa7f9c2051fd7152c0d04fe9885611ca1fec3b107f93f9603380249fbb173485c4fdb8ade485a7eac56f0d3d3ebe2d183cc9f5b03cc0ae4fa5a15209b27d1c5b11479099e088829c83f3099c0fc4f9f9eb60f227cdc0f902c13dde79b81449edf0f347adc79b0ea13cee2a7819c9e730edc25d4f378e9a1d1279ac5491e6308140f485d88fe301043f84f2d8082066a76ace111daa07547734f298a8a067256dcadb17a602445124e8780ca42323f8c0e701fd1f761418102821711048fc410780ce041a003c0071d0e1f7481587f1037e042c020901c8fe7149434147f18fe63e6a3eec0071d0e1fc43ee907e998301046604f19862a3c3631e826280571544022802a9e131544022837e9db3098c28b81a08a2b149428a86829daf038c14181049d9b010414587a49d970a140d04e8f80ca46e26fac3cd1be71e6c3db4cc18a8a323e14181a0935b14f41b649a1876616824a4c257057120360b6806522751fce003880d1d0d1f763ee80071d0e3ff4822814320f1042e0038e870fe241fc085901d037e075481590451ffa1f763ee8fd48217001c7438df51be615140d087f31faa042c81581c912924112085c06b021525260038e8705063e6c406c13f20f11fce0038e87026e04c482282831f351fc600381df1d0d1fae2bc81b48fbb04e483c47b989e606023d9c037033d1e962a781a08f1f01840f74741893e11d239ac331212d1c7e2a2819e80a30fcc79b400780a2001a38dc43d06dd0146028901d04ff00dc807405183a606ec0e7907f20563ff4822400780a24174031800704fd014638d9079070211dc39a907f00a2071c81540519faa11847ad80510e6a41fc2ad83870f1642dc030871f20e20e7c82891eb238a3e6a38fcfd508c21c7c7ad47359faa11847ad83a320e21c7e1f980d713591c6e0038f090a0700cc3bf4007800e3d6c02e80891faa41e4281871b20ba0e541cd839920a241fc83881b70c3e0f044d2862f038e041c815471ba0f2))) (q (q (ReplayFast.packedGroup 6 0xf9c62f8c4b08a231ac1e0843d1ada089c63b8215163535b629f830b096a1654914852f0db61b643224b31916a07140ed91f31aa23304677813f1ac122e632e86fa916b3b3c45c41ff9d9e07fc63788b5166248d41b0815502ae0624012804123f12cc676781ff18de341c09f8dce916b3b3c0ff88b5061e0c146d791e916612f060ed8d8496633b3c0ff88b51bc232a40ab815300f2032c66c48b9a46a31ba0ffc8b501660c3c17e853f0c5222e41028d6d18862cc41cb8c6318ee157c0ab81550fce317c016830f05fa0c142c8807918d6311c41c822723120a540ff8c7f20161b6434c8c4f06aa316c230860f069e2f020ffc5910d56117c0ff8c7b154a3b3462d814118952cc663b815702aa1f9c18783050ada15ac2b4887b18ae089c0208215189631fc6318c5f095e129c25a8c6b08e2114421e845f166135b685688b51ada15b42b589729adb42b418788b5060a08ac1cb81b512e707146488d6d1ab201e466148b9916a0e744b988b8a20b0bf4182835492e742b48fb830f060a08ac059862912e6441441d4973929e09144b9523183a2076c69e4aa58db6164245cc8b5188602cc314853f02aa055c45c85db0a4e14a428e8025154a48c462b81c323e6477c62d5231916a02cc29f86291172176c28e830f060a48c2552c30f060a2a94918d0ad045606d2552cc77061e0c1462b8227042a20e462380cf23e631ec62f84a7096a01046258457088225ba45ccc5f18ee18a429f830f060a129c25a88b92462315c1138215246e477c6608c7b1896115c2208aa5048a2cca91bc53f0c5248c462b821518b60bf418283550c1e0d3c588523185fa0c2c2b685911e5220248c4866d00820b7414848b98c5214fc17e84a718a648c40e788b8a46315b48f948b998b6164436d86fa916b02cc2ca8625246602cc45a8ecf117231ba8f8d16b0df522e62ca81c503a2076c6b28d471b0a06242b9854b101247c4008852e916b02cc76788b5246222e42b99235838a35922f9c6250be548c691880b2a467159c2f852318ace22e631290d8916b3b3c05985950c4a0bf418782050a96055c0aa87e7030e129c25a8c5f18de159c1cb8c6b116a00942978041032a312c2288591087a48cc62b923118d6318c25784b5117148ce6358c63095e12d48c48693117331fc238845f16ce03cc51448b598d60e5c2b3815702aa1f9c62f854b0c4a0bf418284a7096a004445c8c57231206842c882dd18b648cc36a8355089e31ec1a7843b116948ce0aa84af060a0c2c25a815308e204a415c48b9802231ac63185670a96189425784b50b2206849188c7f08e2117c480824d038622e41708c5aa4631b64917c1c318b548b6048894ea45704c468e4ecf83be3b3a912c5710be148162a4920499970fcc8568ccaa43f14942f04c9f81ba036464f51f781a603646414ecfa3ee31aa03cc079019e0fdc76751f782aa055c8fb81df18be1f9c90bc1d318a5484e0218686a40b0f6488b51f78d9a077c8fb520182aa010408051f783ba14d46218c5b005a074c0e38c5318ae47dc8f5847918963b3463d51f7a34231fc2ac84af096a1df485b87890fa216043058c770ae6404c627847501c2432c63151ed8b2a44b28e1c2fd060a054c1aa8176a36f055425384b50202481407f490388ca240a6cbc077075121fe33586fa90f705540ab91b68f0b0b7c0bb43ed8a761e120fac56b074d067628e85e0816707d417e830f041612e425380b3195a21ec1f68da1033a31cc01b887f1a96365c6e283a303a637726cbc0db0782255264cd0ad19b9067605982fd061e082c0fa8011001e06744f1c1df1bb906760e88d4b0a8a12e41878305038a076c0ce8d691b1215b40da91f1231214bc16e85a1020e470a43dc0450072352c0e88c72900f04fc6e940b383ea0bf4187820b0972129c25a80b3100e07dc64c8039006a0fb422889e323da21ec1d181d31b39278e0fb83c5159625544f180cf215a32e24f1c0f513c5331e03c80cf012532660fa80b305fa0c3c1058807193212e42538d9706ce0f141f68cc69b2f47b462f839d03a631ba663c1f501660bf4187820b100e07dc8568c47019e255264ccc6b03ee0bf4187820b097212bc25383eb18ce0f0c27f84f7159d21ee43d8d9701b62552403c4b9094e310c01c8037006a0fb443f8c8d03a632a41d1887b190e326425384b5194a114421e8aca816702cc40390ad03be32a42b38ca903ea003c00882fd061e082c18281c503a2076c6488c8d23ee32540da91890a8a067429282dd238502ce0fa8cc70166077c8568cd88167077c0598d9d008a47e60e88d46816703640594d71878a0db2663c1d1198e01cc8f981f703ea0bf4187820b0972055425384b502ae1f9c020854507da076c8fc91df08ae07146aa8cef1ae20f142208acaa3f307146a84cc783b6201c2b380d903ea003c00882fd061e082c0aa830502ae041c0da918924021f9c2a28f2923f214948e182dd198d480669e91fd9ffa344c09c8d44a3f3041c008815502ae1f9c2a2912d23e2331e6638d7701670f1405951f1861612d48d091f0a3ef0c2c25a8c8d195232542a2856d234247da3ebc7d721e20db28fbc52f23e3477c32251eda3da011401c8c52a3db317c01b8d3e900f0c3c182880723d342b411548938552458242fc15502a604f40988d3d1a260aa40934807900e) (ReplayFast.packedGroup 6 0x313c62b8c63095e0c1418584b518fe0afc23d846505322c122f9c067077b071c62b41f7809607dc631806f18ae0ef40e38c6e877b012c0fb8c6300de01b4187872d189e002417e83bd0be60812396d22f18ad17ce6608c6b026a312a2b1c20b077b1c7c8f941f783ee31aa1c3c3bd0f6907de1c08769009612bc25a879318ae01ac627847308c207dc2b18c6683ef012c3c98c5700d6313c23084af096a0e042398c43061e0bf40a983870422085c63b85f3041631cc0fb8a4901622b5a2f9c5730be50e1e025879318ae01ac62784af096a0e0423987a1070e11846218769061e0bf41058c7303ee256a1c3c30f014a0c14115804b00d6310c02480090e5a0e1c0f9907918a50e1e9028c4f08c20e041c3919307551cb618780a5060a08ac3128595009606bc0358c4f08c2310c02480170012006417e84a703e208142a581a1070e47c42ec438787720f6462f802d198e1cb439887890f02463c1c347a1809601ac6278461095e12d41c084730ed225c23c9c0a50ed2012c004830f060a129c25a81a5042608948f981c7038631bc62d854519820684625828518f6114c21f896e8ed31e843b480cf01a6310a3b4c7a100961da46218c8300ca322c09c8ca48ed31e84025804905fa0c140a980db01b2319c623806900ce01946318c57189e15940bb835518d611843ec87930ed208e43d181a9053231fa3eccc570aca0e1a3d1c7a118ae012c004830f05fa47cc0e38c6f0a8a1c7c36c8569041618a42c847a18096017c031805d0f461e8464d80cf199d1e8e64580cf19751e86025805d0fb2054c0bb830505fa11841aa804b00ba1f64257815302f2018400484a709fe1e8c3d087fb826a33ba3d0c04b0012054c0bb8179094e12bc27f87a300ba1f6402f84b500c611cc182830f00c208943d0813519711f6665280cf19ad1e8e1cf91b68f4305540a980cf0426295409a810d190e2c1416d80fe812729540578a808097012c3d18035006e024c3d0815303ba074c4438d3d19d6351444981351a251e8e03b804a8127012c3d180cb01251e8e3d081870312221a049c7a11b3a1e8c654804b012642b466c80cf01661894187815505fa129c25a8157238a373c2288d07087a26e440d8245004a256401b82048f471e8402580b30f4642b43d08de1061e0c141158cd9042e1e846f08ca900960c3c17e88390fd606d466c8daf10f60fdc01b82051a8e07cc55147a39bc236741878155060a129c25a81571aca089c10a88870386152c01b81a11b0a009488582831bca115c683844111211e8604983a300951cbe21c80f5240233fa2fac1d300ad10568d08475219500161e08004841f03dc3fd41ff99b2084c6b2417b8b2a4672065c15502ae0d7c01c8024812712bc2538153009b13fc0bc404b83fe012c633817b02aa055c0e8880900ad012e025817b0126013406583c1111e326a065cccb1b250136025804d012607fc1dc8ecf02f622d405984b9061e055417e84af094e12d40ab87e7040a464c44183f10195024e026817b012607fc76788b5038a07440ed8c91191a32546608ffd10ed024e026804b1d9e07fc0bd88b50782024c0e281d103b6355469f8d7719823ff458d4093809a07fc02583b91d9e05ec45a80b3061e055417e81570fce08148c9809315b61844065c1d11a99024e0498091144d024e0ab81550fce0d7c25784a710fa00942c7837709fe2b7456a81d115b2121c6a2404d80960ee476781ff02f622d4059830f02aa0bf40ab8c4318c6036c1e08c5f0fce0814629919303e62212025c0b31d9e07fc0bd88b50972055425381570096310c42f8c530fce0f9c62f80cb0099001601684150eca1e8c002872f0125032e2b386230b2a061c63185f501960fcc623822118ae188446b8d6d245d032e311862117a50136631802d01b6055c0a98c770c220fc42af8079009a311c3d187a1019642dc3ec8211041e0db242fc04b05fa0c3c0c78205188607cc06d817b18c6217c442cc7707e2255a42fc2fd061e063c1028c4303e602cc76781ff02f622d40aa81570c46464c88e835f06ea217c012488383a2350a025c1ff02f605540ab804b03a22024646404b83a2012a42fc6211109012e02581ff1d9e05ec45a84b9061e055417e84af094e12d40ab8aa1040a350c8f9923103123ff48d08d1308f6353c2328883159a217c0128deb22392a860ff817b15412c6e9158cf69543055c0aa88098fce0e9a026c61107e21052025c1f303e207fc767817b116a2a84027804d009635646a08d1f10123ff40208d7b027a33ea550c1f303fe3b3c0bd88b5038a076c5508d591a8235ec7fe8cc11a3e04c467d4aa1848a076c0e281f303fe327c767817b116a02cc0aa8157154210543d08789070a15542af91e906be1f9c69c8d4d163634f2550c1c503e605540ab83f107e647a43f38d391a9a2a841108cbea3d307fc0bd83a6916b31bc0aa815703a2351c3f383a882f73b3c0bd8c6f02ae05541b088b5031200940e88d470082341c598815702aa0d840c4802503a2351c0208d07216a04f46c24b31826234a258dc1891ad905ee45a81ff095e12d41c9817b216a468423a914682f707fc17e830506aa129c25784ff02a605ea0bec4ff06aa05f245acb3118ae07fc6338c43116a15ac059836109720c3c0aa8305094e12d40ab81c323e6316c0c387e71982)) (q (ReplayFast.packedGroup 6 0x13440380cb03ee012c0388c8b03b6071468c8d150f2601bc0338d2f1a3e01e465d4071900e032c025804d061e0c140a9817d0ad615b42b3888300e105f640380cb0096002438f853f0342006402681f7030e0c2c25a817d19821e4c14286450a5e16f42c882dd101e071420a480f861e0c14033822b036505f629f88070196012c00481a1003201340fb8187061e0c1418584b5057205f42b18067036608ac2ca852f0cc219122b1c1c50ac505f618284af0a7e0bf425381530b2218a40be40cb807a032a403c04d23e621dc62981cf18b63ff441d9229101e31fc62784af096a11d44038c6a907701340e78c5b189e12bc25384b50db61b6423a8c6b18f631fc231883b0c52319c27f84f7185120ee0268c6b08c612bc253887d1076319a43ec397073a318c62f8059057a00c48b34877809a47cc0e891fd246120ee27f862109ee3092407c30f060a476c7fc91a0900f118c8dd47fb88be46ea3ecc45f18291e8e3ec87a318dd1c863908ff48fb31f646b281bf1a8d1f660e681d91a711e8e62b81c118a5032e2a58203033d013606584af094e054c1d1804c83ff346467981351b01032e3d180cb1b0a07fc0e18d648f47032c0ff81dd038e35420ffc06103fd032e1878305094e12d406581ff00ba0184031805f044a345465d8d1f038e06ec1098d291a261e4c660910b1a5e0e846748d3308ae0fdc68e872f88822c920ffd1c10095032e06580330012012a065c1ff0ff6032c03b805d00c2018c08484af096a11cc8db841503760002065c1ff0e5e032c0c491f48e5f01848fa41ff8ff60c3c182854b221606840cf82830406012c02e8061044a07fc1d0872f0f46173c06447a3894e12d42298f088e5f012c02e80610f461cbc0318305061e08943b48877107625b2397cd5d038e37020ffc203009601740318305061e018411287690506442c25384b508ae07fc3c9883b125225bc4b687d90e5d07fe025805d00c60c141878061044a01243b481530f4605e427981fe8ff70e7c03b83a300c246dc20a81c71a0e04d46e744158ff63582059c153016637144078da1100e352c018853d082a31cc1d183991ba637746d9855b0382075c6b48d8910fa34b4070878b216e1c6c6858035236d21f6449900e907300d408044159ba626e40398415101e0eac4038d4b037e07546b48ffd1b11105620a88079ba6201c01b8c73008220e2403c0b31b8a21f46ee83a318e6374c4648cc1100d232643e8ddd016637146e983a3107231ca43ec80f094e12d4464844f240202cc6e2887d18e6374c4648def0d8e203c6d0843b096a129c22783991b66156c29a818702aa0bf4185815702a6342c017871b0efa1e240708d2d00be009428c88f503420a4416e8126919321f46398dd32216362446481411a1523260aa828b01fd21f60c3815502ae21f46d98361004a374c03689b8910f153c765487d80e615f4407884787020eaa407c0b31b8a0e7c6398dd3101e20e609f8d0a901f203c6a58045016637141cf8c731ba605540a180ff05063622407c0b31b8a0e7c639839d10f9201e0a18d888fcf2544048897a89730c3c17e81570136027c01e8206834b05540ab818900de0092059c1a5016632b41ff830f05fa12e220acd4b037e07640ea8d691bba10546c444b9840e12e42538157013e026401f83e4834b02cc65683ff097205542538157007a06944078db30fce35a41878305100e33741f9822501ae44a2403c05d100d203e031880798e6201c3f3c0b3195a00f43f3806700c201bc0358cdd18e636cc1f9880f0a8a068441c81db1b1120e66968db3095e129c25a8cc1050a342c6f784531ba611cc230843f17e1203e4f18c728fcf02cc6568157007a0ffc25384b902aa06963f383e5228102ce04480b319ba211c4078c73034a20e40598cdd039225646c48cc11a16221c03281311a59221e0598c9890fb07646ee4839816633740448839108f35a4033804a9073352c40781bf18e5203e059888719b902ce1ff84b9094e02241f5815502ae034441c8c73016635a442383f31b660d8403183951b420e6c1e08ddd10fa203c012487d806e256a423c83918e6034425784b5108e018c02f8db31a5a11cc9068dd2908f20e463980d107fe12e4253808907d6211c6d083c1133d211e044830f02aa0bf40ab80cb0fce211c464820d012221f2059c83918e6022403080b2907303441ff84b9094e02241f5830f05fa201c025820b00de20e46d949b9827234b220acffd0ada12bc25a806f082925c685a806f0af21052403cd69039225640df8d891a9633044038d0a90730fcc41c495b8382352a4accd69039a37724abc71f0e5922d68b6836c911f160485787f8910f01748564885938a267438889ce9107089c06347d98fb221de1fa83f31b6d1fae03787ea90bf468423a48399266255c048899e9013258449d47d9897212bc25384b519a643cc1f88cce83ff07fc6ac81c71b5d1e8e66c81c7198507fe3d18dc107e607fa3d1c1c700a235720ffc1ff1a0e27bc07a8b248f43054c0bb472d838a077c6b245f382a605e22b1c1db1aa107de025800903ee311c03385f305fa0c3c2b185f3009607dc623806900ce019429f8c5718c60c3c18281c318b61e4c63b8227042a1cb42b486d90b2218a463383f1165d1e4e00b80190ace35b22f9c04b03ee311c2f98c6e8e5b) (q (ReplayFast.packedGroup 6 0x47c08c8024a47b48dc0358224a4770cac8705239867a05aa65dc6ed197548de1158225246b15cc8c452318666407262dcc5b187148be8e0803300260262606c48b181948ae3248718a14718e4851867c84cf1a2c1335217886612ea906c75b240b1d1c0a44da186923682900c349056d316e62d8bc698bf095c62f4dc189d212046e051fd899616a40c94d0b851e152c68551f980ca049a8fbc2d900ea05328fac03f22a147c62788172a3d3163c3734d659aca2f1a225c4c901ea122c22541478e9e1d1c0a351e589e2048c0b951df8aea1a820bfc17f15e142462bb86a0a0a31d548284f7784ae42447bb82b8a3b3395472381d71cb54736372867ca38712cc25284509acb359461b51bb892e46de3d3844682ff05fc0c044698d16109c2748468a33b3cdc0a6511d899244728c9c5850c5d463e264831b223b03d40ae4d8580ba01841124279861209e41034b0f849608e45874b3b8992053479b815a82ff05fc88e8d851675460e375833118fe081c25382850dfd36160f28d850b9a30ce1278c32a05b0cc4138902ca2db03d424d516786fe3c2401f82049b0b0cc46c286f8a26b148429385f09bbb0cc40ca8ddca253471401a801502014476198910f82f20d141aa4677866219dc2e986f8a20f15b42c850f5802606c2879c5cd0c5937be2b48def0d4133ee046815a82ff33ec59d834302fd430619488c8a11f076c0ef81c520453fe6847875a8e570ca43954f6f88621a44330825a9b83109c2344cfb99f636dc5e34cfb82f22cec6e08ff905b60b8461c8cfb0ae615b4887862d0c66168c2e783ff1a0e300c51d8be507620ca40468f6f119133ee0a981e52026332c8c48ceb02e600648608cfb095a165463f4cfb99f644b26e0cdc102f1430600480130662065c10382050baa026a6e0cb3b02a6429461c8ff905c23704887509184ae0ad26e0c90f12163702847c747029541e631383a6a0a31ffc0c94b3b84722cea816c1fd0629201e40382049ff30cc41aa495b92b63c727facc5d03ba31c27f2c05f024d3eb63a6896c9f4f0c241024f778aee019c0da40c180ba01dc00580c09d9f45848074ecb886e12ea6f7c5170b2137ae1948f770e5509de13b83149bcb1dcc3a54de180be04b26eec0330409374e03088009b9f08ac11285731b8b01848c44dc1978217b42f7849519f71bb467d4db7869a06026d9c7730e851d8e1a58762978317245e04daf890242426d0c69902460ae26cec10d0539364e00481b09b1342a47d381b100d611da621c2571a8e1f243768c429aef03c46bb4d85850a081a6c0c3331ac135ee2e6897a9aef02240ac4c4384ae1f241a386ef188535b62b786a89ad3465c4644d658e1e30ca6b0c5cb0df935762e782069ab30c6c4644d55871611da6a8c18d19fd353e1e2902c9a9b127c8044d4b8dde07a418a4d478662065c338828e9a8b055412c87629a2b02fc68a4d43883a045a6a0c195228534fe31b86af0e4134f603581b48f63120460b45b78f6216da646c4d7191931ae26585b118d534be0f28cea9a5b16541034d1f86e6326a68ec30905f60c3c3e64d15817a009212dc25b0c891c86390810a9a170a3c1488041033d341e26584cf143533fe12c802499f70cc43b1909904b614ba67bcc9b001200e486583ac99d7089c665822a99bb07ac1174cd9807e0eba3e6d0990f9a0c5266bc03d0e3d334e01e9150999f019c8d04ccb80ce4622661c58f0c6532fe2b1852f003e031265dc25b062932b618a909903d214ba63fc33118fd32a68f383ac994b00fc1bf4c9f803604b264dc3af074a018c8654c9980c206c2648c1e5066201c48478204991b0dc41f2416b815a13ac0b54c8b832a082263fc20718e709c418a420d84e20832635c08f18cf101481549a183d22682631c74d11910596086816498bf0d2418a4c5b8e0a30da62bc11509d205a2629c4b107c9313e2679124988714bc61281ad056d309634986970a5d014e12b805297830cc40cb8b3183ca081a24ac5ed0bde14ba028c0d700a108b624a822c964b0c948e64b1b897e4142552c56d1549083e191820e960b10048c14add89d2479256dc3211f591dde03287768e3700bc38d4aa1864a2a824bdc33312f525b6194896c935b00c44d64ad78a9e477a085c02f02150af62a281a080b3016415e45eb87ee18142af82170b2617aa352c54d0d4906961b081a4891f01142474ad5865e4302551c045220d2a8626691d894df131c07a832902b9295634986970b7527be269841f09fd232626688c893c719cc229446988d205a24dcc4e9021e05a24bdc66d0df125ce113822b00f63f924b6c4cf02bd256e792895988be3c824a8c5d70df92326046815e82cf13ac86f81668d4b010c35248bd806214f41b7489380be43d2441c88303be071479e48839c36071c711487d821e0444537417d82aa055c0be48778b2a489241dc3d90bb1203e1a788bc900f173c04d479380ce44ea2b1c019226910562ec80970bb50c2e07b80f5125505f60c3803d004901c6059804d80e20134185854b0196012c004817d03420a0c396806b03be2cc4683430b83be47e2026c071009a07dc63780cb242d05f60ef8bc080e3470c038817d0a7e201c065804b0012068425784b50db21e8416d86a3071611ca038c07102fb013440380cb03ee012c035806d00ca158c3c9897280e3) (ReplayFast.packedGroup 6 0x444c163920ca65b00a429c836ea4a30a14928532b87660faa898c699024d1f5e2b291308ef70f1401687d70ef5060e09b8fc8806300c40c14e6d887639b2994c4ed1fd14c9e26891cf089d4c9626b844ea49b0054926532382b61e7c27c517d89a645f427f5321865e1be28c6c4bf09c2463424d51cb89a2422a106c331061208328d4d1cb0bb21bbc8d4531f8e56465c0b452f995b6465c4dc528b8b9649e249dc32f1ac124c626284bf126a4be44988939251624ec9588713125d4a2e26289310e1a24e2498c4c525f212fc49a89310b9649e449d84bd210a1c44497415d8642057267dc4cd19f5014602a80509e770cd479d4d078986341a552c541154946ce19091b284c30984945531d861e01c42d182fd041541c626a907092e749044b9531b86ee0964012531983a606ec81353178d3211c298ac01b02010cde19b8314a62707740ed81cf1c9d4c462a6837ea61f13944a6530d80d6453a985cafd218227aa705c0d3019e035c705530981ba036c6fe53078026002404c53058af214ba97fd2ff1c42036474b4ca587c23292981d00b08e14c060ec81bf204d2a7e54f930101ba3882980ca9f1e994bfe06780d31c194bf6120824b12c9039e0738100a5f706ec0e88e56a5eb061c97a4d418662081c6a0820a8103020418a52f98986131449e52f78612095c6754259885e0962498c4c5098224c262fc15318bd3fd67fa81db03be361a97ac18b040d4bce2a585e0a2e3151c8b885e0a5e315042a2828ea5df036c70652ed94262eb4046899c982712242418c12a5d73edc821829920414ba63458fd0a5cf131426084bf142d487e70380db1cc909e619882789ce3382c73e83c51ce1423e847921f038e077472a521fa11e396c0e18e68a3f7145c90f49d393a639640dd8e4c93a707440e28fe090eb02344e9423d848e08f443a425984b247ea972c51b0a5217823d9c54b0f650676289819c943f130c26284c1143d4b8e8e585e0995b0cc465652e18986131425f8a309a9f353c81d52df8e9a2a82652c54919494b7618082f705252766047808b13b131ce13e8c72a3b34b7497092df038207648ec52e1a5ba07840e591d8a5bf39240e68fd8a5bb4b7496f81bd03aa476296fd023037e39a296ecfef1fc60724727495386120bec149494f929e254a67fd09919fe0c5254fc0d301ae39e24a9c953153e090c4b4494f8496253a96dc4c3098212fc5ed52d9890612342448c10929f08dc120894ea5af3d0473380cd1dc5327e0098c9e92a708e411889528cdf197c337452b8a561464341527989b249e296ac48f20ba456c0db46fd894e1bf4038506da23e159c83652d3890a043c90689b8a577151c1dd85d8853f0c5414f8224a157043c7fc4775867a1dd27abc53f215530662a7867e96e73d5c60c8b729eaf193495d4f439e861b143688f569e873d043618f4283472a8c0d1854b07c903a615780e8a5a3382c77c813f1d49424e02e9092a59f00cc8a15277801649da966c63d0d054b2e005800901854b2613183149e77174c33486f88def3cec82e86f681d303a4963c64104c5400e19e9002a58b136485c4f9b86423e6a10cc219057d3e6e2648f9aa587151c34252c1838239ea942c0f325094afe34e8476a57b13c48b752bb8c962da295ccf3b20ba1be295bd1c5006a005408252b58d3204a2959c32f24ff0d0493f47fd84aa1ff2958c32f10fd3e967d292a6a55f10c425d52ad8d2210c423852ab8d221a5480c52a9886603bc18684ba8c7f15d431f4d9d81ee126a3bac75b0eea09541638d9ca54f0c8c0c952a58a3e45e23a4c74904d94a8e3b6826ca5430b1c136529f8d321b826b4cd6902d522e619a88b8a53b0cd418a529b8a9617623fec3210ffa498294cc01b002a031214ec2c7053930663278c18a16342c456d5297862a063c1299295864203cc92bd25715b54a4e01d80fea11b0c8493090b121194a46321843304c54a3e2e692530df14a3612f82b6a51710d432251dd8dca477437352898036003404d52878036026a135c2c704d54a1607b8a2a92a30cd44a85283841607a42fd5281868a0b941aa527f85be0d5243fc4d910fd1ff607c87fca4fb133463346fd8b4642122e8d0b102b116fe19786fa8173136c37e86fb0b7e174405c527b8ad614ba93cc66b0ded49de00480c4a3cb0d248f25205815a2b723b8d2050e9d1d263a48770a4eb191c36f526d8a9649b2939c1e5212e49c6103926f807a0af2936c037034149ae03a926981e637aa933c5410b22147c33f52658a8a0822846c0f92119498e2678adaa4c30c8426480f902b9497e01a80fe98af0cf462b525d8a2619fa92dc0e904c549660228732a4af1d3c3b7826aa0070454274829d200605a23fed0b104d91ca63fe872915b54956006801500ed19be337852ea0a3133c194905112d9494e105820724a300f43d2465b803a003c04d4657973630dc3458c288a0b196c2828656a49f3b8c3668ee4a49b0024080524b8522010414750cfa45221dc1d44679866619e426c86fe86fb0df407e90ce96ff0b5c1658b7e99bb14842b78cdd0049492663e86f318e9491e1c483aca113089c11481eb21114916215924386e2433a0bfc24302fd49060c58189044d1e4e1158793044d48fe02e913aa32b1bbc8ca46cb84321b2a2edc42b09ae0dc4227411f8a7e164428e85da8233))))) (q (q (q (ReplayFast.packedGroup 6 0x1848d088b51b521af42c047d78afa03841c083e907511f1e02a83f321b51c6e37686eb0cfa1b6c6df81411afd1ae637786ed0dd6061c065854b195614bc2c285d88bef00b46b84565877e0f0468680cb191110f62a7882c86d70a148e1868486d3077c63a40e186d60e041d5836906d600dc2fb8ecd22161ae421e80e103ba33d221ec36b06d200dc2fb910b0d7235e40e587ef1aad03861b58369006e17dc766910b0d72156c8e191eb087a1df43c480e10e361f1c2b281c71aa51f1e1c084ad096611c43ec8d908e3705041b446b99b0e403c09d8d2a8bef0da41b584a50966113c2fb86b90e3609fc695471b8276361a35cc6531a1209fc09a8d2a8bef0da425984a5089e00dc2ad88b50bee369c35c80e1201e34d235cc78b216e1c6c688865303ba363a2fbc8b50ab60da436385f701c21e443e9881e8bef1e3c13f81c71a2d17a622f8d748acb402c8f181dd1a350da61b58dd106d214ee0ee8d828353367c29d87c71ace016c2b2818506b2129437584b301e2110408584570efa17dc3c486b90fae431c2b7845b1bc61a8c14a81a90bd230849158c228f8f1bb42bb82ab0d411ae6376869f0d42116c15587d71acd0da61b4836b07021bb425684a5096637446cd8ddb0ab623d42278dd90d7224043e38d051122144c34f91450d411f1e1c086ed096612b43e38d6300b6042c220877d0bee1e2486387d708b6044c3518dd7052a06a42f38c1e920323d46ec84b3094a113c6cd8dd10a6a1aac4808d05021642dc3e8881e9203194c1d548f58dae306235cc5fd1b36374429a84a509660eac885844f1bb2194c682810b216e1f4436085808ca700dc141925502090da61b583810d7217f44808dd111ea0eaa001c5350c6e1abc2c087d1216e1f8c8cf836f06d2194c0018c7492031ae42fe856106d60e046cd8dd1267614d42c087cf0f120164693827f075523d601b8d9b0a6a158425284b32216113c6ec86af0b021f443e790b70f12042c02c8d051dae349a35cc36b0d72374240dc6f31bcd1ae635c881b1bad1c7666f8da300aa14d438e481b8d6a158437785f10ae6206c3e781c71aae14d440fc61d0b01206e3c480591ac607346368037201e349a35cc38106d61ae4289881f103522460208c8e903f1a2440f8607187a0eac36e910b0dc9207e35586af105a376240dc36b1ba11f2e35a86ad1bcd1ae62b0868906d60d646e88d9b0a6a1ae42a5854f1baa37642ff85930c6e1abc2c087d10f9e1f2c3c48185122201646b186e32026349a35cc6ef0dda061c297860b122d0dae35c85451036207c416836b1b3637644488d051982076c6c1489182161df43c4805911210dae40d86b923621e2c85b81db06d6464409f8d79198233e21b5c6b910361a2440f8545105a076c8d8878b216e369c6c7836b198210f4688436b80524cb41b5891907724d3240fc5450dde1bb40c3858f0b0e14bc256838109661a24238881f08be1194448cd27038a076c6b18ffd1b05207e480824f103d206e35c85450dde1bb40c3881b0b0e14bc2b18011057a224436c88f52016076c0e28d5291eb076c9a048919bb630448c482dd0286364240dc6b910360e0437684ad096636a43e381c51aad206e25984a50a8a20b422786b907021bbc18886ed095a0c1c0c388f50ad21f1c29785910c4e089c448881b038a35ca448c1c51ac5206e21d881b0472224247ac4b3094a1514416844f0d72061c6ed8dfb087632fc37786ed0a5e1b0c47a4cbf8ada30460e28d74923312cc252844f095a0e042388df11b4637546088006905b1bb43758ecd238619f2409c82d0b52204a3fdc1c51add1ae61d186b90c52032c3778c452466151437783110dda0c1c0c38c7900f231243fd852f0b2232fc0088ceb057a0b7462e82ff24fe183c40747fb98da0e0425684b30b0e15a464084710ff51ae61d18c750a8a0e0425684a50966318429c86b9123231f492485910ad2113c63684711902304621d86b108be3042924cc7d18c2151437786ed094a1bac2598187269e32042b4852f089e31b4924843b11f14d3e63e8c610c6e4d3c6268cc10d121b829a7c6ab18fa042c22087830fca492432949198a8a1bb43758ecd189a470c636867d0db6050462e46b998c214e42a286ef0dda129437581870c4e31e43bd8c4524de1ae464085690a5e246476691c70daa466c33e49198dd631f4924858f12321b0c63646b998c2129437584b30d7233041428457189a31f4924844118451ae617f830718ba0d5435c834f0b1e2f3a9a6c6ef0dd618a42ec43e5896e12941f380cb07c9066e18882ff033606842a5820aa69749ec0c385510b4a4d260e28d668d7b1aac35e86af1af230646d353479bf21abc6fb5305838e316293dc1870a8a49ea2d2c6ef0dda0d8498240038b4a000c3e553458aee1a7a8efc6ed23bd306637686eb183120ee37786eb0bfa187c30b8c69107631d28cfc535233d30661428c188eef43f43bb527b8dde1bb41b0927aa687050c09e8d04a683346c09c8d82a67f1aec3698d90a67b357c02d8daaa6771af435d8d82a6731bbc376818706be154429745378a6e10ec1df8368a66f156c2ae8d5a916b14d42998da688330efc29c88b508314cd617090e0935326a44e485b1134926a62d685ab1351419636a9064a66703d43b8911ca663173c318501d8666135480e532f821a) (ReplayFast.packedGroup 6 0x456c6e3819f04ca153c6e5804900b20a0c6808613009d01660028dab24f614446e1404f8a6a042c39090b70a121d9a024c6c71b7d0016070804f000a06a46e1855b0a6a0d3c6e580491b8e01640cd8ca122b614441418d01021642dc3e881df038e185c6348d5f0b02478c891419b81c20f9402780050352370c1a78dcb009201646e3855b06b2066c79682830a2307746bf419b8a6a17dc85b87d121e20f146e584a50dd612cc680845708822b2c4678bdb0b4e14442d586490b010126065854b03be07740e38c691afe357c01b91e31122066c6e680491a0101660f8804f01c200140d48dc30a6a371c02c8dc90b2617fc2af8ca1078a16dc2fb455f800a03840d48dc3007a077c0e38c690fde357a02cc00501c2371c02781a91b860d3c6e585350ab6077c0ee81c70c2e31a46bf8d5f23c615cc6e690130d5e348c2c0917500b10e062a7819f15ae00dc6bf81e118d10d3e0ef81dd18d2442c6bf41a9800a03842a281a91d9a34048e1871a8353038400283e50a8a157c0d48dc90196328403c8cd50dde1bac2ec83810dda12b425981871b9615942b68067231214bc00881a1069e333c7fe82dd1b9a348c23d86ad12050d3e17f83071afe0d541a786c50ac5159600280e11b960f942a2855f035237240278311060e12942598d5f044e08540e18d7f1982340422b84411669157e2a28005009e038437783110dda0c1c25284b3030e15946e4855f0a5e15b46af8227042a07140e18c691afe0fa48858cc119aa372c680845707ee1cba2afc00501c2371c2b28dc90c0a004438f831105fe082c183855f0c6235fc1aa880e8acb00140708dc70a8a1bbc18886ed05fe0c1c0c385670a5e004438f820b0abe35fc1aa834f118d158e2c788be8abf001402780e1094a1bac2598cc124a2340422b8dcb088200be37988f8800b013c07083e50dde1bb40c38005005e15142b385630a5e004438f81a906220bfc105855f077e237a2afc55f020e35ac0e291c118e9157e2b28cde83531bbc37586230bb100be027802f077e0f040d48ddf019632aa0d4c005009e00bc1e086ef0dda157c0d480cb0a961404642912d0acb0fcc47841a9800a013c017855f0ab60efc0d485fd06d215940ee81c707e6362c6b5871d23c6442c00386af1be106a607083e5070a06a46ef402f800a03841f283810dd600bc1c286b91bbe0154083861b1ace2f9c0e183a91b0e442c40d46b9805e00140d4c55f00ab1bbc18883070be203242b98224805f001407083e5005e06a40658cab00aa157c64245658ab6337c1c1857303be07746248cc923c6442c8098ce719ca32f4357921500b1157e08381c703be0fa462c4501838e324a0d4c0e10c6901561f98bd4805f038431a804f0bfa0154002854b005e06a42808cdb020e359a280c04f01c20f9425284b3038a070c6388d87221622446f384571a1211045ee41a98ab614d4447402f81c20f942a58005005e14040e28501038e06a463845018d56359c36086cf1ae630646a941a98d56071c0e18d87221622446f387cb1a1206a46f4405580aa0fcc06887648707336c0e38cc4805f1bb446f91ec800b013c07083e50dde1bac0c3802f0a0217f41c18ded0196152c2f08cb303e20f0406d800507e6338c2af8c790aca378c2ad85350ff207740e390b71b1a35bc3e8910b23c64d1c2c045658dda237c2c290188abf0e0437684ad0966077c0ed81c51bc636346b78ffd0ada333c23d8d31203237e423288d2870700bc070838318f2157c0ed81c51b1a35bc6608ffd1a1e04c4698455f87020ea21c1c04f077e168c280802f01c20f9431785fd0dde1bb40c385450bd60fcc1c14501805e038402783e5070a37b41df861b17d10e0e1f48ce2805f038402783e507e21e3401786bd070a377c3048bd301c20f9402783810f1a0fc401786bd070a0ea41e08caf0a020e0a1c2c6ef0dd64a6a017c0e107ca013c1c0878d07e21bbc37684a50dd612cc0c385fd0f22032c2a585e103e20e140179019119a0ea41e081dd192e224488584570aca32d422088e0805f013c1f880cb01c20f9437786eb0a9617840f883850a4200bc1e081dd03be071c64b8c451926224488580370aee159465a81a1196e01261328d3e805f013c1f880cb01c20f9437786eb0a9617840f883850a6a0e041d4802f06da42dc02443859956036c002402f8a96032c017802d19121ae444881dd192d01261f8855f0f160e1402481ee8f2303841f2804f0c561e361f886ef0dda061c2a287c70a8a0fc437786eb0ada16142ec86bd07070c44183822707051af61df860317a50e0e6b58611042a2caa027c0e107ca1bbc37686eb030e366435e8d9f0a8a013c6d185d90c4636941f888f10ac1013e35e8d9f01c23664377804f0bfa180c9198da4809f03846cc83831b4a0fc41c18da50abe1e343ef8791070a012402787d287070e0c35e8d9f0a8a1bb43778567020e355c2b181c50fa707bc630478d8d7a367c2a281870f1a15542b3856d1b4a355c2c991a28f1b1bbc37687c68bd72f4c46685618b0a14ba1c1c6bd1b3e15140708d99030e33341f983830bd61e321c1c0550dde1bb41c2838321fe15542b0845b1b4a36a42f8858f0d3d17ae1f986ef0dda1f6c2f58da50ace1f1e478852e8d7b03846cc855b0fae33343e387910fa607740ef81c70c3e35e46308d572216)) (q (ReplayFast.packedGroup 6 0x8462b39348839707146b381db1aa63304678813f1ac5042e188830718b231c42b3822718f20fc410a8585165500b60ef9304800b000c2a88187005a042c00280590396319202cc05918e1072e016810b000a31c4982810b005a001463886150006168c1ff855106be1bbc376912d0c5e31e4017c3f1180d001600285a302160ffc1f4802e830b331465e829919cd00162d1831102160ffc18380050c5e072c1f4822b030a2cac11c89ae839701246dc810b07fe168c31780050006154425284b3072a36c46d6819b03ba35f488588911b7633f422981a9887e2fca0cdc003072a01141fa83688217000c01693390aaa49ec2b3856d0c360e84085418587e60fc4671410b98ca31e462c859307e208548d590c681c319cc373404f88e61a8a016c5a3005a000c99c8585009d01560e28d5a809f0ffc31a402d80e60ffc001933903be4d2c30d83ad0ace15a42b687fb038a12b425984711ab6358c1f885e917f500a64488452800b18543018de28007000c039800524f600b41ff83ae800b001401683ff000601cc1d44005800600146ca8029005a0ffc1f281870a8a03846da8539077e0db43c087d5009e07c402a810b1b71015630191bc809f00146ca802d01c236d41df8003005214e41b6877d0a8a0d5c37786ed030e3ca438f80110a5e15b40c28d5b1b7607241428d7c800700b41ff83e5000a1bbc37681870006151493d8d9518ca01540708db5077e042c6dc85eb07d2013a085c6ef0dda159c46f852e81c3001493d8d950a8a00b41ff83e50dde1bb40c380cb070a32741e088df0ac10156002800324f600b41ff83e50bfa186c1c28db4800700140018c65000a36c43c7834e809f0fd4668402f8c6a0152001c1870006013c0178c750a9601662d29304805f018c0cd81cb0216066c0d481cb1baa061c37686ef06c237b42b8852f0a9e37c421d80e100b214d401683ff07ca0f043fc90b70fa23cbc0c386ed0dde0d842b8852f0a9e37c403185810aba00bc6b541cb86c21bbc37681870a9616942978571038e35ba0d4c3610dde1bb40c38da31b4a152c2b8852e8337061c0cd8da30a9616940e38d568337155c01686090a6a03842c087d1216e1fe403181870216032c2a585a50a01042e8e08cae81c30d8401683ff07ca1bb40c386ab087a038436386bb1be237ec1c281a90aea4062070c3610dde12dc18984ad094a061c6ea8dd90a961abc31f8dda80b3129425991c31d9a113a027c00306c200b41ff83e50dde0c443768307030e377c6cf80cb0a9632ac2d2852f0782359c2b880db1bc6089c10a896a80070124001402f830e16942a784590af2432c017853b0d8e3dc45ec402f895a12cc85a885e8007000c1b0802d0dde1bb40c38c7118f231842b8852f0a9e31f4017804f24221f4485b853718d9013e638855d0ab23164640806f23423fd2017c6c718d9000e016804918c20efc1ab8c710aae14c430185e50b460d841ff83e506220c1c375830d096603843bd862f163e31145f3802f044e00f47fa8069216a46844b9821101de320463e8283000619445ae4049806e47ba017c5e506220c1c11587eb163e085c1c1402d800a0124027802d005e066c6d8402fa4f60e8c632402d809e012401680050dde1bb425286eb0966061c02c8d951b620d5c29c8545039633041088cfd08ae36ec08584410efa0614017852e830b15542b385690ada36e46de8d5b0b2618dc0c28718839700140ed8d7c80b3013c93d80591ba249ec0a18d8680b30124016927b009e01646f185931b3e14e41088de71ba2464421d87810f061f543f286010de61b0c2d985b50a0a0f140f8826522b632aa02cc04f24f6367c0148049005a14e41b086ef0dda129437584b3030e15c429785f10a9e17f46f3844f1ba210ec37984790d860fb44de87810a1a090c3ea85b4809f01240ef802d0c2615f4002804f00b207746be405987323fd2027c04f03960162027c211005a14c40028c651b76013c85b87d11b5a1b1c2c08559266e478c6de42118dda1bac2a78ecd06d5072e25684b312e1038610882150fd63162027c0051b2a1294259910b1b76042c67e844f0ca500b600280e11b2a36d42a581cb1b620aac6328037034209940168db90c1607740e38d7d1ab6478c88582831b7a36ec67e86af009d0da63bf8cd0805b0aac63287b303e2032c64e802d039636c431283850772446c3c08731198e3344083834f838e356a155c1cb03be36c20e5c0cb193a152c37786ed030e0e8c63280d9038a356c2b688330a5d03860c3927b01c2377c2a585a51ace07140cdc39918e103860c380590b4a152c1cc836880b3071c0ef839918b1012600281871b5649ec6e180491b8e152c2d281c71abd012602c80051b5649ec6e1819b1b9601246cc853501c2357c22c90b5052a0aac6918dcd0c6e156430b85810f9e1fa434784631b7d03860028dab0336372c0708d990396066493d8dc3039a47bc63441cba4f6370c2ae81850a6a0d5c1b086ef096e1bb418984ad094a061c31f88910a5e373468085710c6e042c3a98dc8833700146d5927b1b861bb437581870a9e3b342d2836b1abe072c6bf40e1800a36ac93d8dc307ca038465081a91b8e066c1c08dca83531bbc37592f2833736641e286f30c8e366425286eb096636fc227843b17b503860028dab24f6370c6cc80cb007a) (ReplayFast.packedGroup 6 0x160648f857d8e0624922b2c4e309f1158e001831105fe081a2b0c32f06a9157e0878f208abb16b45924559811a072a2abc13d1ecd155626285188a1b0cac286455181e6095494a81bb1ebd0c3618684070826205a29dd11d01ea467229cd2df0f8114ae19a84790b9a4b142954537866a42e229ac34d0f7114ce24484f90f3e4472298c7270f8a13e2293c0f7265d146627c879f2365144619f92f88a1b0b841aa450982224cca282c2cb0322095494a450181e6052225bc4c509822112252c58f05c911e619a85cd0df1110619a8fdc819b136c066443fa4c23fdc223443d880640aa21dc4d907ef173484243ed8b9a2cc2011c023002203fa1f4c2db1e550e0e195838287cb136c91843859fce0714729438384ae0b6c148438184ae0b6c1b6c34105690dae2c7863486cb16c459243638e7a037a186c827081223a20e5c0f52645066e05280de8167066c05940cd86c60d7c86440b38166033426a81cb05fa013485c41cb8dd6072a059c369016603361b0835f06ca0e9a059c5270a3202cc20d85d88167149c29085f1003200441b581cb02a642b4059841b22820e8c066882711ae21ac428808d061a320a066c0112282006485688130c0232c467080cd18ed0dae20d88f10a4e14842f8891706c2006400f892511be16a46da8ded07ee1c2466f88c702ea030a1b4c35f06c20eac1b2c019002201da1a7c0751bfd0c4e2768470861b02b447442ab83a606ec81442a589da11ca14cc3432241085e26a821589da13fa108c4651d79078648b87071249072e1b1836509fa13ec25d41a586564cd20cdc361003200441af842100ee0e9a08bc45d0f69042e0468f9e816b1d3c3d4844480f300cc66c405b8ab214d435d80b480b30a948f040558a2614742ee402ba0f2447a014c4d50b7d00160228003034a00aa001c029000a01546bf8dbf00064ce42568307061a12cc02c8dc324f615a42b68471056e04ec0a08d23028634044498c6880b300a4002851100ab015400280291b7e000c92c82652672154424784a509660a144488dcb08a63404784843f00b6370c29980591b92182c08b8c1e80b315c42b9856f1b564cf402c8dcc80b700140148dbf000649641428dcb0aa22244680843f094a12cc22980552672161c6104055800a00a46df80032672496402d8d7f050a372c36386b100a9016e35f86d300ab37342b48dc28053066c03c805b00aa00a4766810a83531a54238407980b6015400180291d9a0e7403c405b80aa000c92c8029050a3b3467a805b03370e7c001410b83c2050462640798282342202dc13f18b90156001925900520a146c18ecd073e4d0c636402f8d820152014c003091e00a42a88891094a12cc229802e80ab184c808402f9e120f6c18882ff07b2082a014c003073a0e7c7fa4005805e000c99c8029000a15dc0e5402d871211c2002c00500aa000c92c802f0afa00a487c9339005a15f41ff84ad096614ec30f933f039615e42388633185500b6014802f000601e499c4005805200bc001933900f20014014802f000615440c3810a800b00b402d80048217042c2d281ca80f315cc0e5402d805e14ec014c055005a000c2a884a50966442c014405b805a0e5400140058bca116c02a802f0afa00b40028003267249642bd805b0336032c03c8dbd0d76118c69091010bca0c44183822b19a2326410b82a921f22cb203cc45b08c2117c69b8cb700f24404673419b9b6a117c003405b88b600b41f883f51b7a334423191011a41015625680030aa200b41ca84b3267201542bb8471091e00bc2be8f090dde0d7c376912d1a86187c022805b0352303c0cd8dd703ba363488588911bee10fc687419b805a016c1f8819a8353042c1f88dad1b7a118c8078d20821736e46fc845f1bad016e01780030aa23c2402a86ef06be1bb4896861f091e15f46a18c0680ab000c247802f0afa3c2402a8d430c3e15440168395038e072c6ad8d631ade442c44883f11ae606a46784055805e01540e38d6280ab000c2a893390ade00bc02a805b021622440e54055895a000c2a8802d072a12cc99c856f08e23c24017857d000a155424786ed0dd6084402a405b80061544016802f0afa1bb4375843f00b6084688591cc8397071c0ee8d528217071c678405b838e35ca02ac05b1be2173c02a405b8a661b1c30f80550b02173c3e78db51ad6001c3c4805b230d016631b9187227a196202ac61f181e071c2f48d5a805f00b4002800326721544247835f095a129425980490742377c6d88dd1019632ac06d802f221622446f384531a123c2421f85cf00aa01642b78de908e2117c4db40599ace0c4418382271bc6184410a8b3280ab37446d886ef0dda12b4259912d0aee378c6f4847107e2117c5f8402f805a000c1d08dd1009236c41ff933924b21544247835f0dde1bb425684b31b0e070c6b3912d0aee378c6f484710c220fc435f845f17f62ff408b90f91e1100b6001802d005e01649a58003267236c42b6805480b3077c017c003005a15440c38c6524f60162016c10b07fe1bbc001835f0dda1544016912d267215b431981df1bc61844017410b87fe1bbc001835f0dda1544016912d267215b46388c790c3e0fc43198c06805b000c99c8551005a042c41d861118e2159c63c410b805a187c30887fb0006084499c402d80064ce401681cb0215))) (q (q (ReplayFast.packedGroup 6 0x1aa4457810d0cb6106c04d804b213206140698c508cb70e9c3c883710cb51f1e2108cc28f8b003c00b802102ea04a403b87c5031206341b647c58a46062429686a9115e043416392eb1ec204fc71d434f8042005c1688129001e007440588611142043c061889d015a3c84785813f00ee385a168c4d109da10ac16884ff07221142168c4ed002e00847f491310da504160ff892102ee041446184ef04d323ec26887cf07b104160ff851b001e008429684390d0a041419b817704d21f1c16888a50ca20d3a168c8a305a2214c41489050642120403a853a852f1204284426983fe0cdc0bb8269052e1f1432888a48f8b07fc19b817704d2126e1258828852f229445787c510ad09a621c889b1082230414b84c90ca21d3c3d4849b116e1f1c45582690fa7095484647c7831206341a481230d320afa294c0751c690f663848912869f06247bd818703763dd219bc0f501ee20f20ffc8a5001e008407f834f02c60f643e3833701e61bac0c5818d0f9a20642948c8702ee0cbc18a834106a207fc456452981160234440895111a10cde19081630dd6062c0c680f9066e340c0bb832f062a0d041a881ff115d0cde3e6816309aa1bac88e84810e961d5c0bb832f15aa0cdc27684ff0a52146c0c58187083610843ea433782c6062c00b818d003a207406188e3015a05ac65c833687b31354335845307b2473a3e3c34f02c6008400780ff114a1354294851b0316061c3e687d3109603dc3e38481109a13b427f8177083610841978ad50fab08142ee47d3a56205da3e3c6eb031606346818177065e0c541a0835103fe20fa1a7c857069e20ba1ecc3d90f8d0d3e010800f01fe0d3c45247c789aa19ac22987c709521f3e21084fe869f1f3c3e6818b030e0d3c045808d10f20cd4102434f801e005c03b87cd01e60d3a3e7c7cd09aa254428587cf09de1f4620d84fe87b349e433583d908a91f3e42e824910d11f36007801d0132254432d47c78a52146c43f9279066a1772285c4d513de107c2e59008860b02dc2858ffe852f210493088b2842700a40bb41ff8f96229442b818b03fe0634010800f0f9603fc16580f319ea0c5400b829703123de41a58171112a084c7874297824e3d84086887084d30b1c164889a83ff003c00b802102a61f2c07f8305024e1f1c0ff8861021a346467481411a4907fe010801702a60c1409381ff0312061c3e682691a260a5c69c47cd99de0a5c67447c78042005c0a98305024e003c3e580ff107e22640798cf319d204ec6814305860a054c0c48017004206343e347cb801e00840c68187051e0a3433981008f8f0ad495a82b685a3228c16888c0853b095414e47c585861ff21fec40307f91e7e2b591ac8f23382c9848e1f01b23a523c7c08f011a27aa3c6c9a912aa257c2d489628c7f08ac31f82248f171e0c91b47898456490435c47838026002404d47818ee21caa234c47f08d11df637484c70e2d1dee1d884050e7a1e6c39380df07920fec0398367108d1d9e2a090be8ecb10cc08d84748403126c10089b88eb7114c909844e82d348340b4475386661bea21fc4c901f210fa399c10f1b8108063d4875a83fb07f410083148e6330cc410455b8ab64862008c07b00760042397c48f0f6606da390c33511723cec85c85c107e91c7e2b790b90b2a14ba38ec5950ae20fd238dc58f0db91c6605683b1080a059a369c4ed1fbd01fe2cb807f076d00460088e868d8f004498d46c5802232b235fc0111aa11af60088cfe8cdf004433741198022046235dc011255502e600880b88d73004468a46af80221f32347c0111a3919660088c428ca700444b946498022295231fc01123d918de0089018892b004424a461580223092309c0112349182600891768b7700442dd4603802245aa300c011226d17fe008912c87a300441e8452f802244321fac0110a5d0096008802487e70fd47aa83f320b10fd61f883f51e9117de16e90f68bd700ec8a845e990020ae40d8404f895a12cc8ef804e8b7f1bbc375853f0bb116de2b68dc48b6b000c0e981c71a7516ce0e981bb1acd169e0dd81d118b116065ff8b370bce30b22acc42b089d056e07a815a8a570c2417d828c808b011424787350e6505f6008817d009512de006915e861b2eb43888bec83c307841868ef9077e3bb2186c3c3078a412a0f0d0611e060f0482640b389122b9a008c0b303020c3400885b30166243c0f085592562254425b430d802202cc186890e8a430d042d340cd85b643da00cc3432149004600880cd0b660cb493f80190a420d0c69740118166243c2c085b3016600442e6893b264214ac1969149050a443a2d9c833048622322d3c2db1291164e3f081cf03a606ec811457d8b1e1b922acc91f0e1a245a1b4d2fb00ad0d860e881bb03a6396a1afc003040908b67ec81c51c91006600c80b3121d008e21380f5045a1ed200fc32d05c2443a00cd13506d20064311836106be0e9200cc01911be20cc20783690022007c2be85930ab225ec93c885b013622a401188ff011a03e4752457d803220cc008801f0136090c44690b301990fa619583e8896f23fc24484b6839712240e54559918e1c4448f4369a26a189c1b444b7896e237c41988f110b623fc2718558819b20cc11c8896803344d420e913506c20064008835f019a15f448f858f1b2d164e492870b118d) (ReplayFast.packedGroup 6 0x23f240ac35906b60ffc41088ef106202b486f816a8f6f4c1c8a3477d86b20d6c20283fa8ebf37cc1e4449d86ba0d6c266808d1be9119e491846707fe106c41087b688cf248c23384cf10b1119e40a892308ce134427f890911de137c374815106ba0d6c24e875f103e2b72233c6e902a20d741ad846711e6213c2638a6f0e961ed427588e488cf23f4274815106ba0d6c240877d08cd208e03191c0902b13b427f84bd042a248c374815106ba0d6c41087b50e9623f453788588f5f03d425e835706b6023467d87510f360f2420288ea88cf1ebc2334811902a208c46a840b1021208e20284031049205646588e7082220523e8c4d30fa1208627588ee8f6f1edc26784cb10851ede374815106ba0d6c24e87b70eaa1c9c41088cb102a4304424482186b20d6c1fd881f815a20c2233c35d06b2043c233481d89e23fa240dc07505a6053240cc32b225d205e40b80af01562a0a40bcb2b015a295a405cc5b10161c2c3888c409017316c4058bd0869f0aac1a7481383f6126a407c60302e5202e3818bce900f079417c825d040e425c01e801c900b0794929429d95b6379414e47df8b1e10741d7477996e62dc460b865118691c8601d928702011c7e2e790b28e3b0b8495881028d8f118c22f8fb28393072473381bf1fd907260de81c91c991aee7f081d520411ae67d98fbb08be3eda05cc5470b2e0092007c00f01711a3e00787de8023003c008466f801e1c7232dc00f0e3d192600787208c6f003c3634615801e19ba08cc00f0231184e00786ba8c13003c3474603801e1ae228dc00f0a3516ee00786488a5f003c31b4495801e1252294c00f0c290fd6007861287a3003c304423d801e16ea0ffc00f0c05061e0078778820b003c1e840a1801e14ba012c00f07e900760078024802f46bc37d400f8142003c294801703fe196a00bc00f0a52005c082801d112a08e411d81ff1045005e0078187002e470411e8529065a0d541a082cb115d073e0e181cf1c8d062e27690ca830f062c0c391730a5120067f88e6b037e4092398c4ed13dd196e4008730801f196c00788c28cb7196c485480192421c1c48947fd89a21f3a082c2e102090286050882e8ff70d2c167465b8cb6230a3fcc459260502e619780b88fd318cc2ca86348fcb065435f46938d26097c15c47e1895612a488a8d7724851f7e26c866b24f217142dc86fb0dba0be42c190d707e91f6e26583b109391f662778176825b0034004812c8faf082492c81b68fab3df40988e668f9b0d1c184825f0c7d07f600181fc88d30cf4234415b8992056a3b1c1530ec5085626882148ecb188c7ab45a589e21d922acc32d21c103361a080cc8a7b13442ac40318a7a00c22a0c54120c90fb618183ec80ff0f5c03f4189831216923e5c5c313411e860018d3a8f03000c62a429f868e0a7a347c57719b9196619790708a5b0c0497b4267859a099a291c0032059146e16e86588937000c63943ed86221a3a1ecc25f0c890cde2178450859f1bac94e423d8312061c116c22d0376074472a4185866a0fb2050c23d014206140bc42b58642232211ec1810143028446187cd0569028619b823d06660b3c11e8333014240041a687cd066e061c42b8889114a022c0c882e91d9108f60509001069a1bac3d09099069a05dc1a5823c8143028419bd01d02090ad60c58187065e0814294418582a61bac19b40a192261c3c48d404d81e61e02010c0f305a637aa00ec32d031200641a192f5009a48a428d400f8fae248408280210f960cc4444810500421f2c198818509da215c007801d0e12244c4f788db01424b942d8809105ae3b9a010c7d7020a061442b831b0936133c38480211226191c33986db0faa1d543ff81930b46108431a418da10613fa010c00f00420f6415a81010482063444442b589a2108410a418d831a061c8ea4269884e10fa0c2c2d70fae041442b85230312005c010852d031a061434486a905ba1f2c17b8331056a04240948921120e22243ec826909ce23b23ecc08b105d09a648384ef12da1d2c3d68daf04d106163eb8105030a215c3ec83311242041448388af02221f6c6f58075105d1f6e0c6818701e203d4149867311f51f664448247105d06160c482dd030a0aea3ebc9210e0a246a234c11508d11f568c788fa8f8b122c999465b8e1624822dac477086d16ce20485648aa30bfc1aa45299112090c417451b8312061c2da85b31a910e160e38e4e85a30b441c2436d83223dd21a7ced31fc101360c5818d065a4bd40268314866f0d14197909885a307440dd8e5e83ff0cb4007818b030e007440392f4830b062400b8021031a04a4900812c820b0614010800f020a03fc0c48017030e07fc44f880b066e0b4403b80751c5a38a40de8e2a85a3003c00b835106a601dc1b641ff830a0084007810501fe07fc00b82d106a20d4c03b834f01e60db60c4818b031a061c8f983150b4e33b21a7c00f002e01dc28d852d0d0a008407f884b100a214c19b86510a510b46010800f01fe005c03b834f10960cdc168434f801e005c03b80f305a306240c382d3045a06ec7bc41858042003c08280ff02ea07fc0c48017031a0b44094834f030a20d44368867099e154443182df06d915460c482c7022215420c2c82f0042005c0ba82d10252148c0c4800f0a5a007406190cb00ee1f141a8835305be)) (q (ReplayFast.packedGroup 6 0x4672422ca35011a2f7a421c0590f5e12541134841985e1c34616483fa212206a41ecef9019e3d3241dd2d9181a309a41ac4950c611f3e0bb818109de20d439184d50f9d20de20d8371074d20d66168bc504a22702419c33510fd201619a85cd100a11e2418ce4b030a0cd42e59097007a14943d2482f8ba61704012482d978a1c4c616482ba142098a414c24f04862ba20afc32102bd20963c1913a8987428496440938986024a408c811011e02344f24811959a022c50c48038e0e30ca391c72318611ebe37690fa8e470ff412589c08217042c391479983ce04621fec3fd13822f1451a83290f5e200c0ba841f0a0e20a44088a9315d6313c3a5874f0eae1dbc617879907d22ffc5b7882502d603cc16a9044902305d420f8829099e06942c787250f8e20442e3874b092a1d5c3fa82df0f3229ac524850514c120a619685cf03ca1c7c31a82070112025c4b682bd15261d2c1f487570f3120963268b6e8e6f1cdc09443578c6a168c2dd83569023133c56d8c4f1565200e4e0824f18591f8e0868b968f5f2f7c1fe8a351382430404687510e7a05d45498bff015a101403a80de8f57168c038853f065a15640f2914d003216f42b68ccb004a1bb402c4799972e48e45ff4789865a49fa3bac0f301ea2d9a39ac4c70ca24a9a38ac1a5065a173c0f2871f24e218d232ac9a701bd14c6210836a8a4b0d2c0a985cf066207945e087351976158c04b84951a8a1e2228cc33d021a03d498f44c3815602b459344a3874a15d464d444386e21f7a1fecc291862119c6148c310886141c61883fd1382128c51a81a516de46cc3a8879b1382130c5ff84e30a32122460a858f0a1e2f7c0468c6b0ef6319c57580a50b460cb48a68299216649fc2f787832311143e20e83710c66142e2f78c9a8a0f270411c8b36894710245ff4487868a1432233c70b1789112661884438e0e30b21fec703185d0fe62e787248537069c14d43cf821a2e521aec23904862a9a1adc521261a03321acc52f100d0ce6275833886af49d40c943398bce02c484a90dd07f90bce3ba911282170bcc48e810b06b617941e7833910b21314224893b11ba0d5c84284d907f20d64477435b88920bcc48e810b06720f3c49d8443091a23741ab9321210a191c26c88fd06ba209487988a70b0a07fa1abc859021613141ab835b0b461734233444388861126179850b0215110e28e8525079e0ce449d83d12642421432384a309b216840f4835d05e624741fcc10b090e23f21aec859021613141ab835d11ba23f444584431fee2a821e7c92305e6042c381891c878f162c31a433985e6042c462871112390bce42c810b098a20ac19c89230dd20f1c17088a715b603cc3a782f30e8e13d440d8830878f20ac19c83c711fa248c1fc8345079e430c44543f98dd2216408584c510e6139417987af01e203cc45383838ce60e0a1e7c8310672248c08586e910b213140a7835d06b6313c3a583f90f690f1e19c885912460f1c3d5875514dd0f1e19c89230dd221641e380f505e50f1e085885909ea14c219cc82b10b2042c262832f25620f1c3a8874f0f361ea447e83cf0672237426d92310df6229c323844886732164085840d067220c21e7c82b25620f1c47e874f0f521bc41e786ab10b2042c262850f06ae0d74283871510061f8c3cc86551022110a3ccc8fd0216204441443c790564ac447e882b10b2042c262835706b64984453897b05c248c433685a309b62374550888b0b9a3cec2e08915081a0f1c3cc87a9105a11f43708827121120b642c810b0a6303d4298482b918a0f3e08587130e160f3a414c10b10b2498407c874f0f5214c2233c88b0122119c55043cf879e216408584c506ae0d6c491891509b249e437a928b0882168c45388dd111646cc048846788ce1d421e7c3cf11f91a3e93c868f0b8a16e4413c6950d2200921e7c10b10b212241e742f390b2053c1ae835b05e5042e085890c904b21641ae849c889321641ab835d01f21122225cff7089520862319048903f13c41fa8172902b07a40f38f389023122447e47af86ba0d6c43988b102a2454c889453186ae0d7425f844486b3138c200835887f3138c477435986b20d6c29883f88a172454386891c86730d5c1ad808d099a0f22179c72b099e481a0b3c4ed22dd042e418885905e6059c210841b0215059e0b387af106e0ce43d7850b10a91ebe19c82f3069a059c3d7886f09aa1c9a3d7c33909de1ebc3be882a8f5f13bc3be87ae8217204408588dc8f5f13bc19c84ff09a6134446c87af11ed1df626a84fe8e4f1f6427f450b89aa488224ec64f087d0f3e1ab835d099203d405a918e867320c442c8339093a133c179835706ba0d6c47e88dd011a35643a8874f01ea1e6c3d484490de60f3a24ec16709a6488443943399062216426884ff02ce13bc19c44678f360f3a1fdcff722390ce619484cf029e1ba41ae835b09be1ed43a587e121822192179c167118a05d4439416782ce106c1ff8467067220c40a88815118a237441082f315aa168c24e885882cf119c19c883109aa0d641ad88c509fe23bc27680ad1212043c38c816711ba102c49d891482170d5c1ad8d59099a042a19cc8ef067220c4275881508ce0d641ad80ad02d61d643ae874d0e4e1df41fd88dd081624544f78d610b96142c2558333191a022442c88a71f36) (q (ReplayFast.packedGroup 6 0xc24077860091f33cfc0678ee091ef0eb41d38543223d23d60568f5291e347946c9881e91db3cfc0698e6491d739ec0698f4e8d4310c435048db97de0ad45be48d58aea4662228c039006a1142461c05f00c63fa21ecc43107b106e60dc847287b31a6c1ec48c1940e2d84046815b140d0ac68b0878305610aae3dc84f30556225c0bc48b782e617bc80948a38f7611d244bc32d03ca49fc0d2834302a62314278888f112e1eec23a83f90c2622268598889040d225e278834305321fe40b9488f865a07940d2834302a6231427888eb0f7611d4239869519d6427c43b88b7040e00340d042ab8f720cb4279910f05563cec3dc832d05c2223444783f70b9a11e4250849f24a6197436d847103d200942b8862c911f1ee419682ab111a49fc6c482e112a213cc4318423111e1b6c37d84a1093e1d04238839b0f7623c2447c2ab0f720cb444686dd0cba0324279927f1b120b8479d81790f720cb40a983450b4a3c346a588a30049223634888d485571ee419684f30556443a26ec4dd0156230a26eca87015e296a155c2ab0f7213cc17084dd02f216f6215858f065a49fc0a984f1068a006c44b888f10b9006e00d800d2532207a26ec2ab0f720fe42c782e1065a49fc279888d11b613740a984f1068a16f42b1862d10ba17ec2cd887e8b7b16f42e486130a5e230436e86ed0c7a12ec18a81e7076d217642e862c91af49c4105488f8b7a184c30a86dc85571ee419684f30556443a42dc6bb0dcd0fd673c80d91df10aae3dc832d24fe13cc6c482ab0192108c42d83f502f1216e3e585db11da216c36d88a287eb1ee4196834509e60aac21180c90f960b8493f888f253249dc8bf87bb07ea1b641cb847687eb13c40a9888d11de0fd41d5838b0c02226618a88c5258e11d2447c7b9068a13c40a984f30556108c170832d24fe05cc08d8121076a025c44786d90b1a161c1cb88c108e1223e27982ab08461ee4170888d111e0e640f792ad10ca0822447c8d725fd0ac69438126855713cc0bc80c905621f2c155842b24862264895888e85571ee4196834501920ac43e5927f1b120b8447b88f5111a23bc1fa83af074a45fc1c581ef055523de2048413180d0aae06480570556122459a8c1f207a1c1c5fb43f589e2054c1b983751182209c1ef85a507ea11d2158c4f302f2218c3dc832d24fe36241708345056223d627881530db216342c388c108e211d41cd816d11e31e44937836885631ee4196834509e249fc6c482e111e245fc0b98121056244440f786dd0412151c46e48f190c60ebc92c83689133216c278888f0b4a22640b683b5012e1e42477c6ed10ca158a0d4c4a1093e06a246ac6950dae23ba35dc3a511e20eb20e4c8d503921aea479c4b5118123c601c931083af015c47881d7037a409a478d0390382407a477c82f0df123b62ed87cb0c290ac6807846f056123ae8f2882a91d307941968ff32165239e0f7820491cb10ac1bf468d8a261a32471d1e502f1238625a88c48dc705b40bc46179e1a4b1c371460b8c0a41a4305906e8c0b181430b906a91bf055487648dd9e6208221c2c0750709236e2c792db111a23641ff8239166a296c272883f1605236631987e90bf5235e244823916690e161b083851c8d23560e48e5890570d0c196914d053220ac850909f232a17fa469c13f01a63c42415c34303ca48dc8a68015105523467c48e7902623f22467ce57038e39ea466c8270dc9232e6c291c0918f082c2a58204918b12cc9488314918702b459748c188624a4445fcd4b004922de41392c71a9522d605780ab150922ce1918321142122c62c7862c915f095407992a08a67131429948ad8e26272a455c8ab0e261c2c61f483f81ee122441f84f891572f2c3838bd091532f2c3868bce882f10ac20b48a794262f44976896c914b0e9401c83ac8b0718cc31885830a5d228e1c4857a91431284629489f8ce21624373489da2c2028a44dc9ab080226d233dc5750ad20eb21bdc67b06f52266215847100da45ba44bc3890351225607a8bdc912710ac8e4488fa57a216e34a885a8ff707943fd488d8a3e144c34a86850db9222e5d4808d141d222601e914290cf449c43348818b9a49e218ec31d063629123ebc0970fad219e43389ba90ff055490b42c385861f4a1dac3b5012a007243cc30b126a03cc4bf440790f2101c20089a490f326bc206899e90e70eb41d3854306fd21c603290d290bb4a9442e85fa90a32144544486f90de2d545e68651177521be8aa8b570c962d4a436c2630a3e4622435c489137d21a627189b48e8312843a04867939a19444c148658baa170c01243b5876a0072149c2bd24b20eaa146c2930dae0a32431c4130812103c5e94277800609da430c5870b1a009242fc409081e2f52407c34b101d1e962188474889f49643d2844e90bb098c6a5485b88561854413837b86f64c921fac12102da0fd41dac6010769216600d84331e71215e2468489184121560f2820490a714bc2b148518ca2192c531484f909e273438689c8909f1c1c38189c6909b273c38189d09097274438389ca9093267438589d0908f01a400e4507a436211439187cf108e0fdc26c84a708f2173419786eb068a0d5428381e5030a460c18a854f2599211e42088458f9e1c8c95987230f9e4ac44e08951146a211460a8b9701ea122403a815b0596) (ReplayFast.packedGroup 6 0x5400484b911d2207c24f84ad236a0c54786908b0a4d101e3dc832d00b2101c93f83b4880f1ee400f84f30be601641da832d06860d540f282e11056223c87e92cb080e23a4329909f2142165413182cf0bb112e61a182e1118a404c22c847286b307941ac44078686079419690b30ac6130c3c9428780e212e498e401f803e486a077c977129a02c44da401f8f720d1420380ef065a0d541708059003e10ec42640ef8f72101c196834506aa13c400f8153085613cc00d82870246238c23a881d24ee1a6c34e82a3071603fc36291430a5e03ba143c7b9003e101c2de832d2501069e24689ce803f13cc0bc80590bf6007c3dc840707d213cc2f9832d068a15ec1aa884d12a2173423c85d5050e08249138977137e24fc4c880f5034e38ac0e88f6c803f1ee4279801e8bf713cc2fd81788a4f4c3c435894d137e261c29389908bf7016427985f30f72101c19686f9109a25442e6890d08f21454196834506aa17cc172812311c617ec30046f98f72101c1a284f10036163c3dc832d080e49fc1aa82c10df20fdc2e6888d094200b442e46f980b21be22bdd07f0af51be64e88991137e261c3e9893e8b87170c4bb46e3806e00d42958ddc8cff25d405889b085531fac8ed82a908ed101e02c84070769175629182850df1105698c8056880f01643dc832d09e6105495889512436108c203834506aa143438e887910d63e222e1c9b5212a25322dfc8c308a201da2bdd1e521ea23c20bdc3890b0e05ea23dc7450e8e1e9c3e1901b09f1105602c884a876b272c38689ce85571a6c946417b8d2a15ea02cc7b909e60aac0bd8059076a1dec0bc85cf0ac61c7c04a834303ca0cb40a98525017e0c544039280876b486c3dc817b120e01642ac834303ca0aac19684f1076a05b444485c9082a14bc24a83890032333c23b44158f5e32ec17243b58686453445b829880b313cc0bc84f30f720aac0bd83b50ef60cb41a185590332254416081e502a605b420a83e91226016400c909f054619fc88f82bf0bb60e1412992e10dc501660f281ad11de016220ac16d09e2054c4a885590686079419682e51232148c65d85c30baa081443284150b7e180c219838908f51dee2ac8343229a0a642b9901323e205e22dfd09b212200621dac4f302f21ee4196817b068615640cc83b510c613cc211890703ca0aac444877b10ee006402c85bf18d2077c6e14877a45221dc1d6477b8f7205ec19683430ab206641da8889017a13cc211890703ca0aac1728523040a026c01f90cf003233ac22c856d075106660f28d8503310ed63dc817b0686156414c914d0ae6404c8f8921a8333079446588e682f71ee40bd83b50332173c20e86350c62161419680c724ee054c1a285fb03d2245448c82bc833305ec4a882ab03310ed60bd895105561ee427981990b9e0ed40bc4199847206621dac32d09e20d148f2817300364a0409083b5012e322a0d9c1b31ff615b431646c58bb6491414380fe8cef1c343818c3e88632fb462090c1148505ee279817b02f1083682f919a83332444487417b920e1ee40bd82ab065a13c41a28355033219dc0b6860107d241fc8bf88b5081e1dec93b914311ba18a41cb858b0b0a083423984310ac61b1246ec3850a4618b245ac23916451dee318852306d11806196834506aa4a0400d92772286180431682bd229118062e48feb05460814184860100ce0afa371c18f116a1c0c5be9295148919de0cc87b9068a479419682ab25020d54483817b0cee1b8c3818239168d1b8e11c8b448cef1bac23c90f30cee199413a85850d8906c63bd875083331ee4196834506aa241c15584f310c6108c00d81b124ee45fc8a1819907d241fc1b482850a461be403a8e7d1cfe093c11c86f3167d066607f819883630aac3dc84f30846218c196834506aa13c448391e502e64a0409081b10dc647040f78057263223f441e88dd0dea215a371c79110260da20ccc86303321c343714199947e2fa40cc8b7891cb1c1c62042a38d361a7415146a18d4211da45acb7b252a290a371c23f1689082e45a8b2d015a29620bdc2ab0f720cb40bd92772286082c2b392292505082e3dc817b018e49dc06484f3065a1b8c8a1917f09e2245c1f488e50c4a082c8a481e90342144c2fd48e5819223642b788e4922f13cc3dc832d055605ec063927722861b8c064917f09e24a6448b88e50c4a082c300806908ed2396064863511b217242b8847b11ca0ea213fcbef0e062fb20ccc08d01e63a92077c8c704120664077417b84fe159c0bd89070f720cb42fd81e9040e082c93789190f720d1490d49198ac60cb463f835484ff13cc47182ab0f7213cc064891712362464913891d0c4a082413f8476923b0cb4887817906a213c48f38172923713cc0bc82ab09e61ee4196910f05ca241c7fd83451236148c1c2491b8f720d1427881730242006c15584f3065a443c17289071ff6158c63f8601032a0e1248cc3990ae2236248bd09b0ade45e248ac1e91a59244e1a087ae92231c0c3868b3e921f2d0c3838b3c921b42e437c84d922b90d660d5835902fa0c52485c00d10d922260f2832d111124260a08e2e920f01c43b484b98b4612e21acc25f035a0d62482c1ab0531240e5ee8b6d056a28ca45fc64f15150a8e15188be9203138c47fc4c5039523f629f926491f70e242b4847681df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99e26081a709e6202c391884d09c2120c20784f90f7e1f043b9874d113610c41c383e904cd216620784f90f86213e3a3855c809b0b1c02648198662317a3ccc2db1d8d1dd617588c88d1f0444087894486771dd44fe80f714510a6e19d829a85df053c213911d02b603d4177435f866207941af87628acb261c8d9893e80a71e64029429b85960a6a2aec111029514ce55088b502b61bd457344f5834a1396127823916810bb620784c105da28fc5038707107e29149588a328847093c61e42ed856a093c5bc42679192430417582ed04ce2e8a1c3d0c111b50bbe22282ef070d0c9e07b85bc864b2dac9588b76846b1a2c53841b18222043c53841a78f72069c0d88013046a26ac56982f525624acc5ee8b89112e28820a5c0750596052a11ac1a703622fb43868be8834f130c0d381b1046a06945b0868f14420c9453f88cb00262e242828ad2864b46cc3a5875709ca444c4318b88846b06c40098ad317da1c0c5f7921b10b228845ee83250a66138c5ea41b189861ee400981b1064e108c95884f50166023c12484c1147e307c40c82348167130405944f592ca272c49f855d1369108e0d8884b00260d9612181e2864f06c4279842300260c9c04f840710d6200c55087510f360d942d18b05180e1c346044365a10a3bec26c85ad10321592193c8b3109e023c2ef84f30846130404f8efb064e16b42d88aa1180a30ec3a684e3091a462a0d8c1b10f71072e563870b15f906c6009921b034e2444401836510b2245c46581a50362159427a81ca922f215c48a856589822a8411a874d17f21f042b2436586ca2456121893e86cb090c4da836513a1072e26081cb0486262c282897e9223486c0d380130982259456f89eb1006138c47f8ae710b22bf4871930b119606943a8874f15762adc3cd876f18ce1bcc144490f83a63aa243ac9e721d623fc57140b3900627ac57380b30469216637584f102a6136443a90850b722162465c2df1195243617c8da09217284c3858a4483c713cc0f148fd949616c454a48f1868e44ba473c92701222502200c401176d201e2f78806835f06bc114435980060d62454c8a90e221c4c61e48e585a64562471c5cd2305231656d8aa1156d210e0f28855263a231c001884290bb21fc00e41a7834e2c8c3dc885d118a4ac426081a7166a12244bb844713e923765a38707168123160d38b4713ea069c0098aad0b622c94597485d834e2c8c26081a70f721e1c009897710ba2ab44fa808f081e0cbc55084470ea21d3459a879b0f82136427c90b909323eba3edcb450e1a2d023c3cb450e062d1a0d3c1a7098211c62628a20888f103c046823581ea23fc0ad8499092e1d443a7879b0f5208d2193c5ad1f4508d61e68327088d069e00981a715a608cc4d5410b82161e1a0d3c1a7046a004c3ed440795ee1c3457d4235834e004c11a41b188e24ac4197809f140e040c20388dc834f069c12188c4834f130c3dc81b1118a24fc197801301222a8404f87510e9e1d343cd87a90f82069c9588471130e21e408188dda57222320d3c9cf034e13e424c8497079a168c842932109b2191c4df80f516352316009823912c906c60d889ab002608cc56941b1802606c43ed884a83f316c461f41e395fa17ec57b41b18362238c00989ea83631ee490e88c511ba06c411981e3029e27444a68991068a0cec0fc850d130d06c600988c512ca200c2c781b091c708cc49f48dd802608c416f8a511197368417c927e918b004c45bc84d0486438a45ac96d15422bf2435ca3f0e1a290a3b5cb790e1a2dea193c5a310d50bd65f4870717dd07e619385b10dd22a84048874b0ea2414417a876b03f122ce4598af50e1a2be2459c7070e062bca33bc67711ca30f2457cba30e062e82451cb7b0e062df244dca430e06291244bc48900ea0b2c447c3250a7522360c88e9a90ef12241a74875865e1bac278834502a610ac37a84d921721bec25d85b9076e020c04291e51e311a3e50f868f25cd21ae323932090c71a6416f857c8363130456f930b09c602bc0d8485f811e21d242ec48d168921163818c0a905701ac093459f8b3e0eda40fc5a90b5a293a238c32f0cda25ec6bd850d05c20c0468541b9837211c240cc489183d201e2c286328a030b542804805900a023404789e0900b48b449448038f1e24fc04889648fb708cc11f8af6846b259411a89ca8b3f167c18a40ef89ba03ba3e9c00912151dee0aa92a88ecf1ba43ed42a985523622302c61b0c090a2619088ae84ef0a2413b46f9802621121fec6f107f91b161a088188d370c6445946019af620122fdc5fd1005141e00985068bb31b543b345bd890646322bdc56318fd149e26284f88987217c44d44b98e16302a203ca3301ee281a0e5c4c10122072a0c2c0f516a5016657b85a915f9007e7b786710049004e00989510f72007c279805902f2225c42640138f72007c19681e500b2101c009878907d24a3c4264013803e101c3dc84f30be60cb41a1835503ca016400984b90936061225cc7b9003e0cb41a1835500260b920c2c1851099004e00f84070f7213cc2f9832d068607940d288c500261eec25c90fd259623a489d80690986184c23b44c3868607941968563040e3b6418a44b989e2228c30988888027007c20387b9034a016419684f30be60d0c1aa81e5229a0a6491b85ef0026) (ReplayFast.packedGroup 6 0x24ec24387868a6b0ccc29a8b168e1b147c92e46438c86098a2fdc08d01162aba199c5fb06661dac2fd83330a6a228c33c8b588cdb192c4fd45fb866613cc386866d0bf61c464a880228bf7212c5bc85fb16f91c3633686f987f2008a33cc93b004519b6199898704662ada2ffc58b1a3d02ce059911c878f10741e345899156136c2c445f98d1626422eac67b0d510cce01182390baa0ccc26d8d6124620ed22eac84d090e21222dec71316f1162691888aa8ad31c445bd4565806645422adc70b16f914e691884db004514ce82e8f290c5914a60e68f268a4f33dc98843bb8a8e0eec2f04509a0b241cc7aa805120c513e627c85090282050c71945099f2604f474144f9a0823e0409f8e6a89eb15bc01244d9867a4be2261c12d0d0d130600480fe893b127441d430d89b20c3224ec4850f6112662cd85fe814703cc0a480a304fd124e02a91a6819b0b6c12b92f10b22441c2b480cc891b10ac3ad40a381461d0a179d11305e64cbc3ac86b109190b3608682cd0f8912363b6828888ff07b48534471862a086c15f446789024cca229d15d22051126194865124c242748fe4447884e11fc24e4441850e07941a1832d1086244c4128793053e17bc429443f89a2114a21ec5890b9218d2211c651087d103e3258192870719941e8432783ca0d0c19683f70b9a11e4253891924a50b3e26685ad01222a847ad843c802f00a456a8547065e1354375834303ca156414382cf002e05d413a863f104a4b2c474430d866a1bfc33c925284f309e492942f585d223c417341f583ea0eba177c10f04fd0bb6169827e851f0b1c13fc44115b5052e1768ada8147124c2fc405380a627e407b8a1680a703cc07a8b5a8047008c0518be900a61c4c5d640538046028c0d38bdf00a62e245f481110906138451089ab0826149c0a587c280a7008c05182f517d21c345f692b117ba069c5ef848309c213cc510889502f226ac20988ff0aaa16f40458b610c8e014c569424181e20e0a0a5c7470295078e6d9814a8147008c23880a3069a008c0d3870b061a2f7c5108bef09060c6c1208b611af61bd41478bdd03c62e22120d1b30e9e1ea413f824115a509fe23c88810c8e36745ee40a385de486c011832701462eb2059c0b30e95028e24384830046069c13f8a210dea2fb444a83e90d462e24088868b0145103603a888e81473f447cb812d01450c9e17780231442120c2708b6109861552192c74f0e8e47da17dc1eb00390bbe01181a717bd0bb607982d50ee1008e29a802283c70b24284402380461ee2059c7ad1b5d008e0d3802303c60c9c26082ed05de4ac4192840d05f6200c27084f901661f042d6874d0f2e2c145508a26864b4ac419382fb064a24e412189e6864b138426089cb081e13e429c887485f70c9c2608a351382111c60a42ef89822104203886b09c22a843a687c109f2103c1da42ed834e008c0f1832724360d14260850709c20bbc206870d09f21f043a682fb0a1a0bb42b242fb88460ed2177c507064e0d1417786ab2562143427084c11396103c17d8a01107e28b217dc40f0982111c2aa832485df141c27084c1076a103c27c87bf0f821d343d3886b15b60bbc3b586f5183d078e01181a70cee1124270848305f6078c38381b30aaa2df427a884a83c7008c17d81a70892120c2708a3f08ce130427c87c110961d3455081e288cf008c51f81a70892120c270867709820cb4425840f09f21f043e1874d0e8e43042ae927f173911060798770864f120c244882d10824ac460a42fb881e212a0d9ca3f0e0e2912026c4830aa9008e0d9802324361ee4026832f090e4ae404f92b109820bec24184e110060c9c20784f90f821d344628903107e281a193c10310f22594446898685f7027c1a2832f2562069c4e0840f102201d428686ab0bfa040c95c833b1d4a37fc74d839f0732163c7538ea11d463aa424488bd215e156a026c1a70e461384241880305f60c9c24184e109820134522893f13d6103c27c87c10f2e31ac51342fb90060b7c17d8327834a110445a8326888313043a687c109f2103c4b2823112ed0bee40182fb064d100612189ea85f71304462874d0f8213e420789d112ca163c2d890510c8e1b9a147c3330cda25ec16e82571a15008e0d381b3116e0a3c24188b71006027c17d86f5194e328c193848309c21304299874b0e9e1d343d487c109f2103c01189be85f70bec193c91513d50bee24184e1098223143a687c1098613e2147c4c1178a2bac51a8c2f01222a8424689c10ea21d3420784470f361f0460a84f909b212647d7908484cf0bec1aa41b38366099c23c86471af620cc37c8483064d09de3288d9c84cf069c90d81b304ce100424191631426229c424874d081e1f0429340538662054c1a482dd04ae405c925828f1a96351c13b852900a510062338bc284cf13043c483450e4614342708483009a24fc42c8a08809b120c133840f13a226444c381110099099e24184e1098213e413385550f820ca4631898684cf120c27084f90aaa1f0c4c2884f169906ce90d850704ce110426c84790c8e06cc5098bbf01ea10042de41b3834e13cc133844109b24b6423c86470b9a0cd40a98345221e06cc193c4c1064e103c4c389bf070f09a449f432789c213e43e0874d0aca240c19388c083670fa447185d503ca08240d9922713a5)) (q (ReplayFast.packedGroup 6 0xd1c0f2832d21660c5404b809504ba180c482801c834f08643d740e583ca0d1c3d78495016307941a387af214a06b41ac852f040d013605880ab12f9008e49980b11251004e026801301ca13cc41f88ab00461c4c45685bd147e16244bd84c506362fa42d188c9011a1d443cd8c67180d008e026801301ca2164011401380260a3c01181a7009a039411981e303660ccc30082a701164a2c0e58b6d081224020d9d21d0365069e0f180e509e6221429c81a6854f013455b428f809a281a119c56916b1078e072804d0026156a072c01303c61c4407241e3834e01341218ab681cb0394026870681cb19e4009804d1146069c011921d0366054c1998a070396102427181e3156e156438f80e5011223fc5b641e38486069a0e5c04d16c906ce0268a66834f01344c340f9847a10741f5404d89e606040d980f9034e4ac4197804d03c6008c0e5895109b62b9c37d84890c8e206c25f8745054e1d34209815d13cd078e12181b2839703cc07b8a32836703e40d392b1065e099449f8879004646cc4a884db0e9e259437d876f1101069e02681b323661d3c3a380f3009a212c40d84830a0e0d9207cc04d0cee008c1da804d12a2101a026c7b90cf203e425c804d01f21c2c424840909c611ea07cc1cb03c6013413284f325c203e411987230a0e069c176858f083a4b543198807051e0b1443b8a32858b21d43a7874705890bb616f927f121a05e2119c1cb0df2008c132841d25aa08cc42087db00ad08ce0f1841d100e072c2c7863304ca4b5407c804d25c221d43a7874d0eaa1d1c3e087ff04660a3c162c41509ee03cc40d428f844237148c493070f2108ce19081cb0e4a10742c7845b009a0b7c2dd83570dbe304c32385b308fa2fe207cc04d25c2072c0f18343127e0c8401184e105da04241fc876d01f20b7c34940f9a5c224fc4df899101f20954162908d24ae06444b141cb809a1c0c25f884d10ae03dc40d87470f86143a026c1cb0a0e01341198848809b141c0f1826509e615642f9804d004603963c4832d0686079438f85cf09ae1c5404b83db0ac6494c18a80ed01ca115a026c04d1099072e14788490486072a147c28f0e46078c0d388b70eda197c2ed428f851e008a287c5b30ed50a3e22d81e3051e143c026c89b009a10243b5428f909a24fc49889d1064246cc026828f0eaa0ffc4c887ff05be163c1ab4553883a154a119c90b009a102425c41e38f72008c0f185070aaa08e444741e390d227d43c3886909061554119878903c62822119c8690aaa08cc4f5486990d21552447c243155921d6892926115cd1e1e49d855511361e1c43485070466438a434d1b30e9e1d1c0798483103515562aa80228bf317e44e745558aaa13cc49d81808aab13844248869109a24fc8d980f30e9e1d1c3b7855507fe163c43a872310c626441638289029a191c03986dd0cf6236243ac84d10d213842aa83ff0046212422d828f13220b7c2a989bf10ea27422a9c58f06e2128c2be44e18046122427084d7137d13864268489090626fc391841d0bb60dc489c865f0a6a185214dc05f025100fe10382090aa6079c01f83db0135078e12a811103c50136270804c83c7078c14d488d8dd23102440c647063f0c7c0c882d304dd1c1e5bc870716f90a3e262828e90eb194423e428f89060a3a23ec47d04d1143e2c7850e830b217c0c2486b979e1a2c5c2455b8ab62d6242fc0f301ee282a147c111051d108e21384228e2f117438b48598b122d62420c84113d5214e03483a68b13162445440cd8656033213cc30904f11f4e264916c878f171c1e3449da5b2127213bc4c704ed06560ca87d28f57188c3d5483f915235923fdc32f21c1190e0a987fa890f121c58040ed81da190a23dc4bf107d0a9e25f847a85470a9c15145e98bd2296a131c2630d5d213e03385a0908b2f5405689aa908716ac5f748418322281a404c9e9101120ee40189aa906b15d48d6482d9f9a419c23090548bff144c2ff47db927e1024513405980b22b4a3dfc85f13b2291a2d0c459231215b41d6457788b215dc8c444b189621682385cbbf0e16308a009c01324351ec622c8dc50aef15dc23b47ada10e17c23b9cecf08ed004e2798181002609940d28486897312e45db455da1ca46b21bdce851c82119473b427b845208942b383ec8027099424384f3002609ec1bd86f51016120c011884d07d2226c29288af21c61efc2ae437b80460994243827b09e614946c0837b10151db620e8807047a0f1c41a42fb85f648da304c1ed045510367e4846520a506be2f781ae86fb46043b9822884f719dc01189510f5900b682784651f7d004e3dc87b10eda1ee413284870656069c009802d017a02fc13d40138f721ec40d3893b04ca121c009837b86564384160884d21c6226c3818857081909ee922837d0fb500b6215834b23e2046c09084f102a609ec2ed837d06f6465433380250c1200b2408c3ad114a1dfa3edc0fb00391efe79b913e8f63141c3d6c3b5080f090c20346a18d4211ca3b9c2252142427c2b883ec86fb10ac1be4115822a4ba23b8c5170a261aa22abc5571c811db633c87228ed72114604470398461c0c6104743a32e29ba13dd24504f6176a2f4ca870bce2a5a29ac23d210d121e199921a87cb17a41c0433386662c0c243833300461f6c1f288dc890f0ccc29a8b030046) (ReplayFast.packedGroup 6 0x173c20f917c8e0f03cc3f24703811a49f2365d2892525125e0a48497236e1d12233c7771e9900be2e7802e8637119c36186ad0635119e23390810d6e41d2233c6b50d9a41ea0a3c48101ea051c88e42c982220b24233467993c6128625091ce831b13b40c645fb8bf61f9a33bc7bf11ce251a2cdce1308c63802109c6f10bfa166c10983268cd721a4753460985962d222cdc59b0427084c3e345559d263a342308e9684271bc42fe82130b360c9a009c0130cee1552293c5271935084e33c85cb0c12135427f84ef042619ac32e885f07a119e626a8ad50c121c9a028cf651ed23d8c0288f0a8c930f141e18f848c131bc42fe860908420c9a304c4210b374acc0c043b7876e166c30443e580ee018c1d24019865a49cc914853f0031095e12b834107c90866119817f0432195c2b486ef0bfa0c9c267864d0511176e278916f0bb6235440e458386561e62283d261213a1cd2282c06924151386084812308ce1c8a24ccb7b18421944620448796f21e8461d865118350b1619386f110150a1e11c84e0831f07941a1832d031e081c42a860b0f564a243c18287246e4b3c162831510da0d8223cc43d092a160a193c327030102160428314876b092c1da408f8f1e023c2dd4327880e16ac24c85070c9214142b483f7097a11e43238327051208e42434289a1620a22324c4990a0e0c9c28282390e05141e2b484990a0a141c12186228a0f1264282893b0a0e1b042dd82b50f1e13343a8874f0f361dbc14486472642168c63385bc8a0f1264121850592761e1c38386790a0e095416380f3064213340ae874f0ede09b432384790a0a192224cc21913950c2618486ca87930ec420283c8810f07ac8c28087044a427c85084988033441c00c437d8aba0df2440c10f022229a241dca9d0e022a6a327ca410c9e28c2386c70d23a11e86326864f183911fe112847f04511e06169883a838b1e840e2878090ef2de40c88a4a90770b6432f408f811e1c1c0488506811f023c045855a83f307c40fc883a90eb3b8c75b81391c0d21a6434813f026a3802434ce99027237fa42fc58f084215c42b786bb8d761c6a42cc9cb133a1c244e84185830a217c4fb47ad96f203cc3d648578c1e18747cc48518bc6040c43c88671f05213642688511f4204e472448518276050c71b484d9f523fb409b8e4c9097212c7e29033026e39da425c84b1f6604e4731484b8276050c71e40e98da603a47f4467781ea19da3b5c23904861daa424cba7011a282a294c1f50b2107667da8e65027240da0dfc1d91c463cf40df8f3283b3076470d81c11c3107660ec85289087015c98092c11cad205640a8be88d8f1b1c81a484188be11847e9483f81d604a216bc2d705b20b2c5c1481fa05e40ec1e08ee6902b2c8c2f38bd4861f0c3c40a47e585aa4b4a3d6cb7901ee28b23c6c0290cc610ac27684d5210a1bac25d80b90d3a0e24369475389aa1d4a399c67323951cb64358bc48ca71c0460545d18c9a192c55845ad843208ca2d5c17f046509ae07985d104d5155e7558ee702823c0a1f5c41309750ef61de85570286050471343bd9c763edc09f8f6086670fac19942fda1b21eb20fcc8030116288202cc05903f216b442141f983f22fa215ec81f148e16ac53e41f791fa29e20bec78d15aa1c1c32485ad0e65055e087811114d900be20f863480570bf41a1835500e2168c187815505fa0d0c0ab8287263a081c04b850302fa194c032806700d20af41f481a5032e0a0c0158cef038a312a015d25100e2168c01583db03ee18d403885a3094e0bf437f83bd026234cc0178d28877b168c25382fd0dfe31bc0178c7a83ef12bc25a911f092a11cc351825a805700ac1de415782ae054c061800900ce017498381f712ae47ca15ed1f3057a00240be42bda3e60af41dec72d077a31ba3edc2c704aa19447d2460b865a3572135c25501e609aa2a4c5430a9218d2302c6050c16184430f907c8f873f8c0e28e4e8f830be47d3401380264a12284c0130a111de600987788833004c20c47b980262dfa3d7c013161d014600980508f0f004c4c6476b80262aa2399c01313851c4e0098be28e23004c51c470b80262f82383c01313451c0e0098b068df7004c5c346f980262e62377c01317351b7e0098bd68d83004c55a46798026260233bc01316d1197e0098b708caf004c5ba464980262572311c013157118060098aee8b7b004c56c45bb80262b3a2d9c01315c116260098aec8ad3004c51d455b8026286a2aac01313fd14e60098a2a8a1f004c51b4507802624da27bc013144513ce0098b8c89c7004c58e44e1802627c226dc0131651135e0098b38898b004c60044bf80262f1a25cc01317c912260098c368907004c578447d942202345d5447b99360e2c1d242c583a6074463842a7890214ea147c2c5054e0a3a072c5a30b9201c4072445b89a2466a051c2d50145115e24a822b87da08aa100c73304021acc96944138dda1bbc0124237847608dc4cc440989aa1922203c01318710fae1f58a5f0c9629921f5c64d117d0ed60098ac30486265a1b2c8ed01ae037470e43578c46235a199c85115310c6e3609076858b31045e7870918790a9e382870117950a3e5e8870f187d05fe009817e84bb004c32b42338026271210cc0131865078e0098c0283970794198835f0fca08120d9c56302a6))) (q (q (ReplayFast.packedGroup 6 0x5040f041d9898e133c29c41838306076213fc0f3067a043413f849105e509fe16a828904fe1ac414e44c58f9e421439144c38d221e92237c46f0c3a12364208fcf08ca41da237c61d087511b60f2832d08d70d0c18a443b9f8e415c231905a82ab055426984bb09de43f220bc41b259d0f7e1ef89ca8393167c25d40e3839244ac20b80e307560eb420d86a481c7038c1c7806d0dca0b7c0ba8126882f1b9c16f82e1057907260e486d5082e1a6421d8175096d10ee07183e901fd105e15e8175025622742688215073a105a0e4c1c905be0b8436d82bd8206130c268848c839305d40e48343057a10ec2868102887708541cb86d2857b12dc15e41c98b0e34f43708ecd2256163c0ba90ef039201d4077835b9c3a38640de8e1a839303244e583df039220040a18e5d037a394215ec0e302560d6c07f41f7857a07da12cc11d04b10c2631786051395089e08d81768317089c184406f8af201bc0c5442d89da21fa20cc0d71c2d101e06c83ef9016487a06cc3ef01ba036496843ef880e05041f744079c5e036c6ff4227844e0ef20fcc1f915a50fbe97783f487d738bc06b8e14878f092c1e343e38486092c55e43df936a179c4bb420b841619fc4a543d79e1e04d478d43c7849e08e45884309877a1f5409a81391c59079e29483ae8307079c0a1818284db23441368135027e38fa159c5e9021e1602151ce831c6604d4721426d9f123d9409c8e2e844f04cc09d81371c6108861e18d4e83cf39e409d8e3e839b46048d6822480b7108411981cd00b63ba20e6c42102fe189c3128ee52166079c70380d3039a3a441108eda83cf0fbc0e98ec880b71084119817f0bca079c02d8ee5074618a470390b30a66074476441e7868e089c11481eb1d1e0c2202dc5fd0356077c703839f1dc63b7c8e28e9f00b63bac09a82b31d6d06ce17d832101e6023c0ac874f0ede0c7c241415d85f60c8407981590e9e1d1c121881b0d8616220a6c2fb064203cc04781590e9e1d1c04f817f0206053475786c3103505360bf810305f603cc04f808f03020b5474f835106a63224483832102b21d3c3a3876f0d56191c8ae826f04da094c3b5814d0b161abc31c815d1d610536047809f121d046612186008137026c00d817881371e24244817f0f120cb43c0834102f217cc88785cf12760bec19080f30546133c0d981e7083a0f1c3eb814d023201d404d42a39276101a0aec6b710350536267801b0f1205fc2e78153065a0d0417d8781036607a4012841d0b0a18d204dc51702a60cb40d08209011205643a78747029a121439184f105461e9200dc153065a0bec07983e302ba1d3c3a3809b0b9a0f5c00d89130a5e0f7c40d84850e460e2495f43d78f1205fc084878100ea0faa01ec4850a01006e03a81e7013617342d182fb01e60f8c0ae874f0e8e1d443cd803d0f120d041eb814d00361c2c046927d0989006e17d80f302fe1214245801b0e45026e17d80f307c605743a78747007a054c3c4832d068205fc03a83d707be0fac08481b303ce0534242848b0036127421d8722803713c400d91e524ee031404d80ff00d201746ff8fe9011a1b7a1f1c4bd099e13341f143eb85f603cc93481450e8a1d340ae82b5097a0f8e1fb871287bf1e2401e823909ad0f5e19682c1221d06ce2b19297040d00f60a98789065a0d0417d80f302fe079448987810366039403a803c81cb07942e480e5017a18fa01ec1e5065a42cc2b182071112489c944803d053e03fc71641b38b9e06ca17dc17f0cad0b1607980f5156109862c786ba84bb17e44e0411b8bfa097408d84ef0589046e130825d02360f841eb83e30b9e171c2e5841d02a6201c11e8413097610b41a5930710da432c0b985eb0aca334c1d4876505ce0b5c675852b0a4a2142130c11b07ae0f8c0a984f104c216141c4889484c3171c442823c84bb046c1eb83e30b9e171c20e815302ea0974278841d100e22143b6411b883a046c17d918107be09840348299260d0f7e08d82fb083a0d2c3d584ef07be05cc282879f0c550f7e1a5886d00da1eec90590d085f7046c1c5841d08b2470417d83df07d608cc0bf82e5211d0fae1c484f102a6134c2d28079075e203c1b983d508da0faa1efc2fb023613c420e8393114211d408485fd07be05d4119832702fe08643c0850f24d6197a1efc4f113de060217dc11b0716470422c838909e210740a991df08d611bc8cc83df0bb60ebc4f785fd04660c9c0bf86f10ef249bc1684261a416464c865411b8236098420e85fd06960bec27781750d461f3c17382d7245e21b40b9915123ea009c29285f9000e40fc20c90308a4b1a8c3f3824b0e590bee08d8261083a0976119817f0f020b9411986a304ba40fc91787be84c3149441881e505ca1c8c351812104c21e0412e82191f76044437c426183ca048404b88310a4a13bc40787fd0eda178c130412186961eec91e411b911e107408d8375074d046e1a588970f76048408d82fa912f13c4407843308e52256447841d0759223e278834b0066403c2818172910b104c957486d993e04b404c485f95b603cc8ce48479dd6036c81f481d93a2273c382899c9017037406c8ee08fcf40fc3dfc0dd1cdd1eae2fe82c4808b011410447a191f219c606b80db1d21115e338866108ad1e6640f8edf077e3b820d3c63d034d020e04188468f0f) (ReplayFast.packedGroup 6 0xf1c11481e51fb61c2c358843f021e256a062c0350f9e0b5c07d4035802213b406280d9078a04844a7917f09ea0b5c36387a12382017c461806308ee00d435090a311f61b22090c0d9018a13b400885a505ae048403b81ef238a00e489c8dc5035e116c01a41af80ae06ec80f412180ba017c0d780630d41036631f83c703ca03142768011042a12843e880d902ee0d2c0908d850aee0a940f7839b03ad0316276801105c6031431f83c703ca377403b900f00c6128423940c5818a0b9c1718f6f0022495439887c70a6208540bb883903ba184c21e866f04c10776287894f0f6606741a5870b08ae254a062c2e705c600448bf805d0efe140c0f7800b2596072c31f87310b1e1f1c1f18107082a10141d4401183ba031400882e703ea18fc1e384ed23ae1eec0f282e306620b9c276818d0db21f441d7916706f2450c46341f589da163c29887bb042a06343f484ff075e209c1bc83dc818b07743e7801105ce07d41e3863f03ca1eec10f80dd01b6089c062837b1c1a157403483b4818b036c06e859b0902031431342278cf61b648d683ac843f0774008884f05c61eec1b4828304d907d62c787c70a0a0eb2008c1dd00221eec0c140fb8d4603ec7a280d7207d070e16b82e70f9e1a8c07d8846806b0b5c1738035002105c620d88250d75046e7a58f5908c23c9207dc24b10d503161ff81dd00f6004436a82e305ce031431f83c703ca046c14180fd01f62b448a1801d07c2214a08dc4d10cf10316339807b018a163c8da9327043e0eb2008c18107fe07740e1807b02e20044062811b00d2030c0b6822682370e9c1bb9142818b110c1b883a700d201ec08d80c480230ffc0ee817109a2070c03d863f0baa0dc404b83a703ea0ebc03488ef003a0cdc2178011264a05548a39223226517561ff81dd0ce2070a113d1b5031505c60b881c387fe0fbc0ee80db01ba213c0e18e0482e306041ff81dd01b205c42f682d70e261be41e391d3012e01ec35f8227074e32942b184358ec605da113c07b012e1afc32f822721ca0ed61a5913a844f23bc3b180c282e303741ff81dd109e03642698e67086a089c0fa83b50e261be40bb817105fa42921dac0dd01b20ffc7338435044e39841d781f5076a07742fa8627220639b221ac3c70e0a123424586c6844f0f541ff80dd044e399c62e81dd00f60ed400e8155086a03ac2198e3b0f9e118c2ea8e6e876b0ffc8e981dc844f025c1da894f0c7e1c4c113403581ae1abc28180351e811abe06d80351dc513d62c787c723d21b9421e87e909e9036606b80db07fe1abc3dc85ed05ae036438986e300ee1dfc02f87830b8d1c4e4a785a50c7d036635780db01ba0ffc0ee867101b2383409d8e0102da21c2357c3ff0e2600d40ee83ef0ce345a4357403581ae036c39686710efe00d474f81351d6e05b4767472d8a06470402f924d07ad1c4e06b80db0e263d042818ee28e2703747334655977a282c42483290caa232236ac5ab05c51abe3dd818a8ccf093c5f44609869648f40b945f580f6046e08d80c28bdb092c16986088b4b084c3e3858f23d2201c29885ed23ba1fd400f8615258510fe12586ae8753092c1218abe83bb077438983a90c6a035c4758791019617d21d4c7130b1e1b5210fc6330c6a12842a48ca50cde199c21f41dd8daa01d4389821f06ca07742c78e22843f1c4c6618075188e1c4c2c788831c4611647fd81d30752086c10f85a51c311c4e1e3863f03ca05dc385c34b024205cc6e784ef0b561c2a20cc4191c7d1c2e3dc82e306c91c162c787c7075a0ebc3f485710a924a9401246f98fbe0f8429846df813e07943c546d585ce0b5c1b246c7849608e458946bb8836108431f83c70496093c28b8a73141a2e045f4833d247235a43ac83170f2e425c2d187028d733d1c2308f1e8d63092c28b80ad0d5f093c5394517849e2ec21c1c3830a2d1a4611c89ec8d17090c125862720022b0233fc24b10dd00de01980370f81197e0f581e501311236125848c810713442158fe9010612ea324c24f0472090c55545eb8bd62e7a31fc24b049e090c562462984962d4a313c24b049e2ee2302c4a1054917fe2028403139517ce3878bac808f011c00e45eb8d1630f22f2c6b90bca40cc23290428bcb118436345dba126373a1e2c421042d0f061e083c51cf90efe1df8e088b9b05d411943e587ca0eba2e5c4b7260e1cda2e4c48f23fe032c85e45c79d2e04ec74645b18dce1b9427a863286030b8428683011a8e16ac2bec7c723d214c42ca84f50af9169624d92588b3f1f641194581883644522b2c0910b620f320b0c32909960ec43b3875f0eaa0d9c0b080f12405119e2338fc8830f480c0c3843e89eb18e427a41878ade061a29cc08d015a101406f87390e761d5c3a6816b8eea05aa299cf891eca11847c3452b9dde3be42308eba8a533afc77984611e0114962318eb8805b00b48234237878e08dc4b4448d961a08e44ca443b8642495a188c48d087507e640181f8839b43940e6425785b6095a187c311061d05f62d1817c84d70c84135447d88fa266a17cc41d0bfd03a627680e8846f08e411b427985f209e228bc7530b55143e80e85aa88e30d1c2384359868e0d62280cbed0e0a2fba278cc090e0a302a26bcf8d0c923a92260c0150981131e25b8686889f01043f8844e89231f3c958872285e7)) (q (ReplayFast.packedGroup 6 0xcb4052805a808b108411980fd011e011420e84210466241c119818102f2026c2008287065a453405e80b0811f10840c0841d084208cc05485ab05f601141a283ff011e0cb41aa81230b46042c044832d06aa0b042d58233120e037c04680bf214a2154474819503f9037e2d585fd064e341c37d80df0ab609540c79294821716ac08586fb01be044c2ad4123894a18b2085c2330b5617f41938d0702161e7463384f3018a13dc089c18f04d5042e2fe832704661cfc3aa896d017e01d40cd90d0811f10742108233043217f41938d07011e12e40f1810b0f3a1d544b6840082170ec4022842104660ffc1e68c6b0b4622c42c44045808a02a6210817880b7090c3604045808a1074210823300b602a407480fd8486120a074c09b050d02a611985fd064e341c17d80c50152037e119823909c502a611980a9017d0316119823909b502fe1438232815303cc39587510f361c0c37982890ddd029e10c848880b710742108233008a0d1417d85fd00b60c9c31280a52166222436f40a59a0e023c200815f0ea21e6c12186230b7616f414486f30e05016e0228625083a1084119890705f601fc04f808f014a0b7c169805a814b011420e84210466241c312806700ff0cb42b1855903ca222414f406784660176200808f02ba06ca022c4211b6e12fa01ac4ed262d009e0bb80118496090c563824b142601d4127824b0302004400581530012011401a85630f9201745e484d50c860cd4013405da0022d5c16983210a76122c2988bcc806b01140c0800b0496054c0048035200201745da87c902261a6c5ab40358b460114127824b0016054c0048bc90dd6175c3e48be916f20ad43a880350a2d0116005815300121bc4022851b0f9201741474045802229bc3aa87ff0ea21e6c1258067008a168c2e78735169e1c0c5a84067802229bc3a8873d06521bc403a824f04960604277800906922de416984e10fa205cc5f492ed0a2e02940a34045802210e40c08a6f0eaa1ffc19486f10992092c0048045032614c433f404594de1d3c3d484ef0de61f4c3e791e5014a2d64537874f0e8e1d4439e80f500ea206c245853113de2ecc5d4888b028d009e13c86fe80230604125800b00120d240a984ef008a1bc403380110c4e282c02e8075175e1f24314818505a637ac0848173014a27bc5d384050ca9004603a84d10016011437884ef001200448f281231fd2059c03f8893017e031447282e9238a113c07e884d0a7a074c2a08e6880230024005804500ce01d426884ef049e092c3e7814509ce03a445d8011004e13fc267814f09a21bc437484ef0692054c1ff841b17d2023486083b10e961d443da873d0f36109406f83c9235202941b3856302e6480c3e48686804f133c0a784e70dd2009c8eb83ff08362fa404690c107621d2c3a887b50e7a1e6c21480df0e060f2405480a70b5e042c1b7405d86920bfc376805c828b13bc12587fd0a2d019e27782430496019a074c4ef0ff90116277824304960114033c63f0ffa2b02022c24f0496002c004834902a607940748bc900ce2ed403a8a1116ae0b4c34d80f30226051446481591756022420f8045036d05165088bb516ae03cc27783490ea21d3c39e8747028a04240b980a513de2eac23e8147880a037a089c5a30b9e2eac4648f5b0e0503a600581e500120d240a986eb0d1640043218335202a0c343e4825f05ea174c41787cd035a43940b690a501d2044c15d40fd87220ddc1b8914307dd0316268820d239501fe09191e5017a02fc26882590c6e180c07e919a80cf1f241988cbb00bb03942b1400b84961ebc004894f0d220f1c80084ef047201d458a800b1612023486087510e7a019c3e7805d0ffa123202ec3290692051c084805d02e5019e8f280a501be1014585405d86521204153842305823ddc57f400b8f5e13bc4f783c6801300240c08421078e18fc0f2800b02ee13bc304400b8012060421083c70c7e079400582e30662019c102827106be0172033c00b05c60b9c2878181001210841e3863f03ca106c033834b1a821a3486c8cea80cf00240c0841b084218fc1e381e500160b8c173880d22d213f427d80890662241c87e913b00ce01a403f857b040e088c0cb80c50f9e0a9423b84b1104d03160048181084210fc05283ff15ba1d7403a836280ff143c198868d019601fc86c90a50a5a0c1c96e828d0976198433985b4801700240c08421078e18fc20d800b00ba02fc05e81cb0a06450c01d880d0315002e005805d801205c40c0400b80120604210863f078e106c48384ef017a13f400586eb0c860cd485c85c101da3ce2005c009030210842f683c7017e02f40b6824b001500d63cd87028017060400484210c7e106c333800b031600448da808d10e900461278a0c8017108420d83a3082e07bc104868d1b8a164a004c1810022495401a87cf1bc2002403b91c1001600e40e1805d22fe4b2c1a580c50c7e07940e5855d05c617b445285e50b6e3f6c85240c58b1e142c3e3405d806a004400491c103de49546f0817709de05cc17b8303069608144a740098022495401a8de10f9e002402e8063018a0b9c08d87710db2128c8a5872682431ae47a6411b81b2035c07dc82d081a118c22f8fc281b3046c06c846308ca3d2206cc9591e390316008806100c6017492a80351bc21f3c062871309ea) (q (ReplayFast.packedGroup 6 0xa32068c843037e034406a8e0f1c060704702404380860f72009c1910025063e0c7801283030604009405d80ba004a07bc0f700250ade85d8012830f061c00942b5a652004a153c60500250a962e48012853f1e1c009429d878a004a0b0c16100250a562be801285230a94009428f8b02004a146d203002500d601a80128107020c009406f80de004a071c0e3002505560aa801285131ccc00942878e62004a141d0bd002509e63e88012805f00bc00942778942004a0c6c18d002509be8eb8012842f085c009426b8f1a004a134c77d0025098e2048012802f005c009416782ce004a130c7fd00250966369801284ab14f40094253a396004a126d17d002509069938012805300a4009423793de004a119cad5002508b6803801284434004009421f8cb2004a10cd14b002508568ab8012841f4314009420d89da004a103c4d1002507f6277801282eb05d400941f58836004a0f1c4ff0025077627e801283b713ec00941d989aa004a0ebc4d30025073e10a80128397004c269856705f907263088e88838b0c4c00941c385b621e20dec063241506ee08d80fb0c3e272a0bfc1bd1c7105e60f28ff3212d051641b8012817708b40ed81ce814f02ec46640579932201c6e24013846605e402b817f002606ec2b480a70486051431140a78026029a0ddc5ad0bfa06ec193405780ae06ee009817880af015c05341b9808a0daa0dbce4501ae036c792923f1d89051617d80f3099e0954163843b028a015e2d6805707f216b20d9c8df01fe010401d87c0806f00dc23641af90762a5a0d6cf41027e3c3a0cdc06921d1065e03980dd04d9034e06980dd1e21065654f80dd11a5064e38b8758832310cc152418f866a401485c882f0c721e920c2c501175905f626e8f4282e3053405fc23302ea02fc0b88329129a264416689be82e308cc02685cd129a011410a812b138212144c886a3022902fe4e7804d830a0b7c02692b102e2272c4d584cd13a20ca42d4817d13824a7c05f8647130e1ca40c9417d935605c44e5804d256208cc0c289d10b5205d44a682df099a13a4087817d0ab225dc19f8511263e09044c3417d813e177c0fc855701c6044a026c04d1322063c0b889cb13564acc0be89be831f0cac93f8185809a26420b8c233030205c4109804d0466163c29885a3030a0b7c3c483bb0dcd06164c589790a0e263a0b8c2330426013426887fd008a163c29884a90fd24b8c3c48990809b17344a6823302e201344d584cd067a011410a89c125f206044c341718466013495889cb0b9a26ac0c2832b05c219cc37386e1129a05c429e839d042905c634489ab138205c44e84185929a08cc2688295099a0cf4086898725f20a2414e89c10c8e1a2484582bd02cd01364df823302ea01320bec98708922742026c9ab009a03d40be8301034a272c4bb894d067226d20bec2e10872027c165817d0212043433b8e9f225221d20bec50f05c208cc0c0817d0bbe3ee40718f7e83030b8444f857c809b06040c2843902060c2c14a82331356133437584d504264214014832f0a8e191c32e804d0686005c04f80550172063c7538c870902098c21689c0831f0a242fd404d84260f7c0638f150512250c0268966830b08cc0c084d50426421401485950a8e177400b80c88303261c4d584cd051219444e841718652044419e84e918ae4c7c3ac80f10fee47f4323829104a60b2c80141658fd216c20a6c701139502f63c78ac901162852052c4410ab1026e19e816480bb4004109880880b704c475e401b89d604347fc9112802716b40c085690466026c2d5818100261e042b4823305f602f4190801b1276051402d92630e9e1dbc137864d0486162200dc23300ba004e0c085ad0026224c16f855300ad004e2d6801b0de215a40ec83290b56004c0c0872b04661d3c3aa876f0f521ffc0a685e30ef202940c983d9008a026c2d186350c62162c24a876a829b08cc1a6878905da0ff417d82770b660c7c17d809b0ca2090c2d9401b846606042b482430036026c300401b830215a4109893b003605342c4415f82be12041348a451b6e1204134820f0e12168c2988a3e82bf12040af826904a2084c51f415f89020e1a052c779093a02920aec3611f55056624084851375054e3f581b8810b02140e44147a60a31c20a2c4830322195a094c237024709344e540bd817a15a208cc783251204a2089cec11e0604ec77340a38e0226c201ec10f09d2121438380f305aa00f405182f10e8a1ab4951410b871e460415b40fd8c9e281207bc4ed08b21fe41524085810a12ea074c5eb1859039640f82210f31037e07a80f713a9031616289ea817f0b74339929e817b03cc17d40b1808a330a054c4cd15423d6c2b240a58bc6004c0818f94811f169c0e2407f86860794196914d0f2600ac9659097040a126c7f5406785ee46fa02bc181046617f402b832700fe03f202dc5fd064e1c4404d811880af0114033805b065a443c160843d0f1216ac2c786350b4608cc4838075011e13dc2ad8287080a0d0c403818f0826066402b846d119e06547f5408f8f1216ac683823305f6498c06f8751011a1e6c63380c5022613ca02dc04500ce16ac2c786350fd21bc4119819d0bc2016c2a480a510c6326a033c08f00ce01fe19683410466241c074807f03ca05e448980e4811f16ac11982e5221e) (ReplayFast.packedGroup 6 0x99e00f8c08844f07f413c422382ea04aa10dc30304cd086678086b51e0d071e412914d013d06e6013881c8353308c60f8709177d05b60bb82e302da47920d1cbb7158e284c5e582cf175906760ce91fb0d3d060643e83cf152102c603a8418809b495414d401f803e0604022827702ee0d248e4804d23d21c6c15680b0809b068c022801f030205dc0fe826f0099068e2c78045003e06040bb81fd046e09bc13b91c90a26149a0c0c2df037247a42a3829482e70a04137416583a60c42058c58f008a07f40b988351021013602282770b1e084c0fe83492392078c0268cf7114a147c34b91810e3617dc342404d84320f92021c06f219601b415f401f803e168c0dc401f8426007c4e8804501620c9c25e8043003e0a1c0e7804d127e4144323871b133a02c40dc861325f901361098181009a06e443c892b127a24b449a85a306461f6a058c01f02ca02c411b82ff133902c6022801f04261c8c05887710086163c25684af03fa167c095868f0c660a542b78d6d22f60d441a98cf70c820c5432f821b1d7e071c75a4165869a084c39180b1003e163c022817703fa08dc13781a3058247742ba885a8163007c2c78213008a1b9416080b103fa05d4137872302ca068e4c8893f063a0a5c4df4165931224bc4cd899506520a5a058c043003e084c39189d11322253462b87591f5a24fa021c01f042627440218165008a07f40f1826f02ea007c109899d127e26444df831d05920b0c39189871ede06e4058843d0a5e19bc0d44165803e05dc1fc82fe825b133c2658a20808707e40218089003e163c1098045050e08dc17c84ab03fa083c88a812b072a00e439181770d1e0a541a8850d10f24adc3bf80508087163c02283af008607e4022828706e60d8a021c58f008a0eb41d7801f0426010c39181f903ae08dc1b8837506e612ac0fe81770d1e0a541a886330a1a482c43c81a309823d740e98f6880870a1c0fc401f8b1e011419f801f025a083414384c308f2027c0b283af008607e402d4043808a0c9c0e78043037105960968287067e0114106801f098611e404f82a70716163c0b291c503f23afc78081351d510596022833f003e04b4143818d0d2a0a9c1c5820d098611e40b241c184e6040a0b2c09f03de37148e281f902ca3a6c76881351d65059604f81c103f23a7476e81351d6904b619f801f025a0d143b8823703fa163c022812d0946084c39181b9016205941f0834b043a088c2ed822686971e441ca834b0a56035c2aa434b819e036c0904345867e007c09687710b1e01142518213037202c448387e9100e178424a841319ee190410c846d0502078a096c58f008a1c6c096834519ee0d2c98887e90c290d2e1098723008a1c941f080b10696141407d80db04230d541af82111de10d7e22f852486ab3b1478384611ded0d2e3c8839502350d162c780450bde18ca140c1fd02ed04b62c78213008a0ebc1d28c9b00c606f428f862b08f247040ce82370956083a00fc33f0b1e011400f812d025607f411b826f05021c6c98883e485031dc41b184a2803f163c022801f071e32a200fc04504ee163c372871b038a0e2414083af1d9e011419384a7003d0a060228277038a0e2438d858f0dca0c9c25381cf050e4c448b0801f82ea0d2c171801f050209d48ca433f8b1e011419f835506be0d141d64363825a04ac10c81fd03c50d7e38d854d008a09dc10983950072071410c872303c607f409580c702350d562c78045074a0d161a2857101610d162c7804511b10cfe2c78045067e1a5446c405b90d2016a19fd17b0161016e335805b1c190ce64f98a5912ea2c8429c8b2c815f29d40578a52866f0e3c1d542bb87860efa15bc383056d064619c8191066e10444da41918bfe0aec4d540a3866e17fc19c8411136624cc3848191009a028a19cc3370bfe301a19bcbe91356102c5ea40b5884e03d40ad84c90169055e0ab8b93021a2a3a19ac50f02050cc643c80c58486031218fc9cb009a26ac2d4893c85a718747c542659cca242473c4023809a008a049c0931381080e2f389f483e3031c0d2c1e7065a0d0c01581e50f26159c0d2927306ae43620d2c1e50686069491d92290af5079e06392cb11d200c619681e5040a000c85985a30686324491d402d819a09940eb81f5064e25441dc81f102ea09e41268723025612ac29f91a7041e37bc0f3856b040600b491f8001135a1d8401841c383ea254493381c306e209020e1c32d03863cac4a881d703ea0c9c39181c305a6040c00c8def0256062c063839b0235070e17280cd003241b44a881f524ce040c18f81c31396219c7c7860d1f390c9e10681e2863f006427242d390a20b4c4c343138742161c186c86504990c2e49d83f7013d0c0640c817685ff013449f42fd89e22eda17dc34708fd061e0c381c481cf10ac0734131826204e47c942f783b2028217ac5a917590bce6048bff144e00f45b242ed8e12302a016c02d05da117c2308fc085db20847de42e985e6135a16bc1d7059b0f9c25581e28597205c4e542bd857a2fa2163ca8d17b226ec517853917e90af615e8bee858b0b14368924e858b3c043678ee2815702b40558b18857b1c245d640238046249a15dc40b17d105ae38187950f3a1d5c3aa816a832306444d58be908162e920c8c1911396100c4c94191882210145d840d58856))))) (q (q (q (ReplayFast.packedGroup 6 0xb5a013c53f0499002624a81ca800b07540bf4003804e001403c8097000600241ca81f504f2083403791ad01a203a2004c027072a001403c8097000607d42bc80088157089c0bb40978ad60e4c1078215076621848d34079800a07d404b839305ad00ce0eb8025076603e2013c005030a083a002c8230009007600f881c800b009c057801d000a07d41d7837307c218bc24a894e804f07d400e8003015e00cc1d783d506e601e405581d7004e01bc8c085790fd60624809887f101e05da019c1f5072a00cc1f240af90460074002800303ea075c0ba83af00f209e4193930723ea01bc90581bf045e03ba04bc1f50c6615c43b688d8803b00140fa81d707360e4c00e4069848a2592024c1d7004a14d42c8401d864e1eda002c1f5000a00742b5830c803b208c00281f5075d002606180b0800b025404b81f503ae0e541b9839307aa00148c08009028e077c9a44009872a000c1c981d703ea025c04a837307aa00148c087a306e20024034838d004a0a7c0f487cb05020a6430580c880130e5400183e10726075c0fa8097012a0dcc1ea80052302007490582790952055408381be800b0834923838b08262172001c1d7000602bc1ba848f01960f5404a8005041a0e2c42e4005815e123c06581fb07c2066c024925904fa09c41ba8373000a000c004816f235a05f4069801f086a03220bec02f05320322004c09503ea15c41c6887b06121af41a880d305ba0022069c30105cd032e057848f06e607d40698389071a032a069c1d7004a219499540cb815e066c0248375219621ec0fa817d091e496413880030a46173c1a881770ec6034a057c19b03ea02bc1c681ef075d02be0fa80cb033600942a5821508f602ba065c1d70195066e0fa81d70ad60e4c2a2802501970ecc84380cb050506162558278809301240fa83af000a423a0becd4d04f105be01287cb033d04b60228632825344cc0cd847e820f210c06b8308804f009c074c0c31395034e1e381288187210c1b0861f0f8502c61c289ca815f47041d740aba62602ac72481df1fdd02ae0e881d31cd1026e01482d1090e093c433408f82ae03a2040c0ab015d01ee79a820880cb26ac3338021830a026c010807b0c6618d44d5807500ca1e440ba8081019629fc02982d9070a2f7c1b28573021e404c20c406582ea18cc083808f211e18d42d18071070a032c2a5889100c90206010801f030a026c0ba8a7b135601d43c880530e46043c08c841880f706140ba89ab0b1616142098021030a026c48380b100f6034c032c40706a20d4c02d87bb00ca0a8404080c280b709b406d805a81a702c404d80d3039e03fe87e92cb0201034e010809b030a02c4483858b0b0a104c00f8277018e43f496591ad068603fc1d3832b07d21a9487086a304b60fb413940b1830a026c010879100a604643918a7f021e02c2067c0d307d5014e3c881cf0e421e0c9448a9f032a0fac09a805308320fa40934021803e061404d8073019e05d44d5812d0b160e6c92a82770236067410681cf08e61764084805f1fca402c0b783e907b20ab413d817d17d628740108b5e833b026c0c280cf02ea26ac096839b24aa09dc08d83a1003e1c8c351829b238e0fa412092b700a62fb42998a7f090a035c2af411b838a1c8c14d811a825b06144d58907003e026c3198635033a0af42a386a7025a459433e86ed08da4a92096c12d030a026c319819d1356033c0ba801f040e073c3918277016a06f422881f114f602b480780d883e306140ba8a7f0d6e1ad447a412d833a061404d89ab019e05d40f88a7f025a073c39180b5090a02b47ac419d830a026c31a863302ea007c2b7812d039e1a8c0ce80a511b104b604d81f10c6a168c5f78a2117ba04b41948a6f213a103a15ec01f06362fb20f8c01f17d9033e0c2877f02ea4b2a04ecea5019e3c4203dc07b259607c404e4185830a007c15e41638c4218747e5409b808a0af404d817514fd026e5f782c3008a2fa4510816316c2026c5c48789049326ac1248ad28137498c3a58757108a026a0b1c16309d62f520b1c2e114420fa40b18b89067a1464086931f17ba03c4144867302561b9c22a83a107790b0e0228be917da1c045f740e98d4603a4722429f83ae104c8658025002a0ecc76542978d2e1b92117c3430cbe08ba08ac115131d0a561c881c481fb03f4340866d1405080e51f8203144d099e0a482f10e9109864408b8a8297133442f40b582960d9c0228267016a073c10b8a2717f2302c325844b14dd02d614a8267016a289c5ea8bff16ca1334242829f05aa0bbc13081fd150d02d614a814b06ce099c5138bd517fe121414b82210dea2b7c5fc809101690a5e5ff8c0b04ce0a542428bd5144e052c1b389b5011a430405a874b17f21d5c13081fd150e05dc62b8296852b052c022826703ae08dc1b8832703fa0a5449d8723150e2fe414f8469052d0a7e5138bf9088e2d9214ac23703fa01140eb832704ce1aac17e8d811ac20c5c1798a868297099c143814b0916121414a820717f10a56022832717fd0a1e02281d7046e0a7c19384ab041e4c1c8e0914682970114143817704ee099c14a81cf051a098407884df144e2a1c4da8bd517fe133467d810f0e96052c3ab8b6522260a5e1f48b90852b289c1338bf9136a2f5407a832519f50a1e02282670d5607f40ba826905f9) (ReplayFast.packedGroup 6 0x101477e86c31df1010e00e8175003a241c005801f068602d402280810dd607643fd823300520cbc185805d100e0adc1e882e50c7a18ec042832723a2010c054840517d902a67778eff1df2117c617408180ca241c0408a4300ea002c00e80b5080a0ec400d8343008a03d429c8a990152293403c81e50ab231a40e08e2e8103006c03a82c68037007c00d8a43003a01140e7801f01021c8c24282d9003624fc0ba80b513be02b403a809a8037053c00e804504de137c0e7800b068602d4040872300360b0416c855921c2086c4468317039a03a403289cf12c2027c1d884cd119210147778ef9022e1d2a040c01d008a002c11980290b72201c082401b829e0074022826f09be073c13b817500160d0c05a87230036121407489cf111a0194202808d0762020429c8a9901520584526845d00f207940e68e74810301140e78723090a01d44e7401b803a01140e78175003601cc07480b5008a01942668081153e101441283f481031c8c4e7894d05de039c3918223017e1a8c08a401b803a01140e7872302ea02d404080e900ca2534266801b05de261c1f48990810303a400e80b5001601140328405011a39e477c8079025d00f640382b6803b05dc0fe804504d2007c0dc400b8016020401e8221003900f6040894e801700f4005808182ea00f2029c207085616fa01ec177018e02d4022803d053a0204077807700a6489c01084051d2a023411c89f480a701dc02281cf0f22014c3908405032a387a055c0750a71020601e829d008a073c49f89d10b861d0c4df403d816a011401e81d90442084c49d830b0156020411c80ea8103031c3c8807305b202041ae8485013619dc74b4081818e024c0408485080a20f2055c03d03b20c2c49d8221018e27044b289ab015612140778e9704622012055c221042625941188974807b036c391801f015603a44a689cf127e274405f8329007a039e1f4898681b7007c06380e709ba036a073c0e70e46121410580e915362b743ac874d086103ae03a833881d30dc414340e78e46031c26e80db090a120461040db816a011454f8f4d01b6101474b8065245e0a1c1d0802e8157031c05583e90206178c433887901de3c5a055c723018e1a8c09585f90d1e03bc79240a39ce20aec70883c11ce5018e07a89de80a3007c028806305c20b7c055821700ee073c051810304d902ae0ba83ad075e007c055826d0c42272c0ab819700b6403420c40ab8206130422690cd0db9018e0288177075e0d9c00f81fd04d2078c137827901a221640d484bd00ca023407a8cfb0ea21e6c1e480a3180e0f2c2d48c0a80a3014416f801f00c607f4134801110b1018e3c28051803e018c10b850f04d207f405592b10e3a01444e0833b185a058c169840b04c1014600f80510d1e09840ab810f0222102c1698a5d01e6275a055c0630a1e0b8a031c0e90e46039c02880ab02e6007c0d4848101463f22028c277003e0b8492a816324be03ac91391c10a06490c03187ad00a103ae4e5925524be03ac3d6820708a20a343bf834a81d73d9406d8e9881d3007c153818d071601dc8f180a303de1052073c073003e0b0439181b103fa05d4137827910b203440d48065011a120407a8b3a81a3284c0688a3e811f023c4e540d382da11da059c3070aa100ce274810f090a03d4264820105d600cc99986b3016503463848a44819b109c2408444819704c415140c3825647e407581c4816f387471081411c2902c60738290813349bc4098cd6807700ec98a8098813742ac56e4097980e1c3c5db408f95ee091c5e54049925a05c44c7403387f61f4a007c00f1e423d040998f12801f0f5c0a0813b1e1500265f4814b16f1001625a8644800702ac004800303ae01240fa83a70a8605d4002801f0b0a24ec11e8033004a0c9c3b687230c621a7c063859d012e04ac2e583e9065a0d5a002c0770012000c0fa83a706ea01242a18145011e161c00787230136088c35480fb000a0a4c0818305036218840e887ad1c4d0016170818b10961794370924d03620a2c2d08005016d026e1a0850d05be0a4c081868503161b8480580ba811f000c004804903ea05141d3837500ee09e4047812b019a114c0e18029023e172c6a6408f874e150c2c8867b220e23dc04d80cd011e01d44e080af84ba05643478fd08137114c149809a811f023c057818104c202c473c86b71d0102c60e4840b04b902be3108e3e8093002400181f5075900b603a89ca8013089c0044027869e374c013400980ee00b40579255053600248bf801f000601247ea8096815f1f3c49d8722812f03bc06c4049805a04b40fa83a1009100b603b800903ea000c01683a506e2025c8bf80c9049e08ec1ef89c112de1204284409780ee000c0fa802d074a0dc4004925522fe272c165829b019219244a882390e462ccc595812109020fca016c3a103ea075c166922f074207d41898177005a070a024c01f0b0a162c0244077841a09e201cc43301ed009e0b283048013025c0138039000600240fa87ef00ee1dfc1b9822900be125405781d7064d02be11487cf015e0bec6b640af83760c4204bc0270072000c00481f506861fbc03b877f06e61db414c805f033e11fc23b800103a60c4441489c080f30d0c1968198804f000c0fa83a5001307d41d08027001201e411485b70ada0d1c11540798a06)) (q (ReplayFast.packedGroup 6 0x143c2cb8feb10fe049c03580ba8077006401d80030082015c0ba87bb04f20bfc02c80ef00ea02da02ec13d1d15016600c82790076000c0208065003e0bfc0ba82b10ab2010a01ac01904f2007c01d80030082015c0c8803504c9015e0ba8ece8083006401d8279003e05d40c583a30736489c13482a7005e015c2ac805c8077006413c801f01c649348e2819100760e5c0c1403b8032038c0ba803b04f249348e282ff0b0e000c8c4872101620104965807500b1019e2e3887480b300640ba827906b603bc2ac81f910ea380409d8e0c8077006413c806901c649348e2801f02ea1c840018723036200ec70081f90ab2019a01dc01904f200d603a82fe8007006400186990dca00ec002858d0dc205d41a0827901c60164137821704ee00d40c883e907261a1495d82ab214201940a981c705d2039202cc01900061a64372858d0dc20e5c12c92ad07d24acc342403b88ee0e5c0c64003868205d401d8693000601b4002805880db05d401d809f0f06156412b91c10d96062a02cc01902ea00ec02c8559005e019c0c5805d04d2098c1d1829680cf01a402ec06505fe023451f823f13e900be02e806d00ce00bc43a813b026e3832036c13502663b8a02ecebd1d6e050c0a08e0100ce00be017912880b305d401d805d00d2177c0fc8059022501a6958833480bb00640ba803b0316015c119802904d24ac42878669222e0e8c1cc81f900ce0cec3d685290c0e0172033ce9f1d3204ec753405d9e0a3b0c2308ef480af1c8c2ef81f90aae07dc0878ebd1d32050475b40498bbe0194021831f03f23b52021c5df0f1e01642ab403b803200ec02181dd04f2046400f8777068249fc88280b3010e0edc03384bb035620fa01dc04d003e00ec06484f907be1e243244043809a0064134826f04f2007c25b8873008601b434690ca808700641348119096e010c1bf806503c203940a180a280870d042c686e70dca1534157810b075500ee1f484c6804300840878a8d090203bc7aa402f803209bc92a83a301c2497a010c0ef1e45007630387ac8033006401e8281041a07f424f8021003a1c8c2628a35185a2a4c49d802e803b008400c803d041a07f40ed801d000a2a5c08780ad00760644233403b800a00640fe8a97007a008451f92050eb21e9c3a681db0952010c044815b12da307c61f803b2485010e255849f07ce0a3c1b38c1f099203d4066401d800a0a0400c803d0042121424081fd152e30f460f8a3f240a4ac43ac8c3f0e9a0ca400e90c117d100f605a8c068043006400289ca8033083412789c10bfa0a0425784ad00420d041f48987048a25941968789139e08ec242857f127e25dc079846d03ca00640d98f908043093c10689c10bfa183c3108021007a01a2010c1fd018e03240778020807b07f4140820d02560d0c0f2855903b60df403f8fdb01f500ee4a886f50f7900be2d1816b17bd00860ed8f50803b07d43f0401b832209b2005ce251e4604e47aa4007800e002c3f18a92801706c4003c6a30256002c7e6800701ba06da003c6a30256002c7e680051396187c308861b1fa63f5c3f68006801704ac351800b1fa601147e8861d0d9a30f2005c3a31c8a3f440a1813f1f763dac6608042800b0114005801d068600840eb817500360cb4017871f03ca156438a9331034a0254112860b06ae1db41938359050a09c404c86a30009006e0108077003a00f400f8021127605d400d872304461a8c057801d0042002c01d876d003600f41a1801f225205d42ed8045245e1cbc10d82e512a618ec02b9089037a424c92a86a31276046a01dc01d007a002c0ba801b008a0174081803b065643843ee804901fe1e4202ec01d007a088c010893b0e4605d40228237095606c4152804900b6065c14391f50831012600f86a3003a088c010893b0e4605d412e868f1c8a010e0e88fb0807b007c00e83e9007a010c00d80c4808700741f4803d0036008449d85e3020605d40218499066603f400183d904861c8c2e8803315c9010e00e8175008a3e3c06b80dd1e2e424c71a403d80360074010893b0bc6011496a810312ca21e4433836d130d008600e817500ba00844d5801d0036007c0218965007a0fa408188790092178c4338eaf012224fa024c05d0042006c005801d007a0fa443c8103003e010c4b283430dd607641198029065e171437b85a30d0601c431e863b010a08344e081591d4e07cc7b9403d80860174010800b003a007c05a80490ff6002c00f8045007a0b92024c9651356273c4a6804909d6444c3ac874d154224fa021c05d0016007400f804280bb002c00e8343013e1e0c0f2855902ea029403f923522760892010c01d02ea002c00e801f0042010e2ac80a500620b92010c04300ba1e3c010405d844207e2021c01d02ea0174005801d008a201c00d801f00864954849807900de178c8b883e90c6a46641cd8277023501be00d800b003a010c894909300ba01144038907003e0d0c05a86eb03b21fec119832f0b720a7415b83d101420134172863d0c760afc238808500de084419d8ea3013a0fc4756404380ba002c00e8045100e010c483801b003e0d0c05a879105b24b2c1f78353110e215404081d9046616e414e82b707a202843bb81a705c902060228791120e178c8b8806504ea18c4202821d19420c5202ec01d0052010c05a804500ca) (ReplayFast.packedGroup 6 0x2f2a037c005183d01b600285dc80d700142ef406980ea002a033c005145901760028b7880b3006425d4057800a28fa028c00513b9012e127800a809309440054047800a0322022c00517d1010e00c81e280830bd45e8403f847e002a016c0051879002e022803f008627440ba894d0082273c49f800b138200b44df86fd04d500b60028019007600fc49f8047130e0c8402089cf05aa010c4e88175129a002c4e0802903b210e43e2802d22ba04240c74047807e01044e7804313a205d44a6893f0016270401d89ab099a011437a89bf09160b64014866505b6191c11986eb008e0424290869d03fe20bc2cc809f03f23254362404781ea4ccc0a482eb0e8a46ec0b44045807e010c4e88175129a00a43238041139e00ec4d5899105b20cf4086893f099a09fc4c386f5137e122c07a849702d1010e0028041029a273a01fc03f1339010601f8003133900fe0028122806704946aa400b806626fc01486f50c8e261c079800a8077006413c400f868e003a01cc00510ed00b6001821e800f000c0034023816a025a010c0050925007e00186a2803b076432d401b83b222e200bc1d90a6d00564a8801680270014911400f8c72069a006c25304aa0ddc1c886870161002e16a87e5090a043c1758266800705d400c827905fe006400182df003e09e4005800d25621244032801505c20b0400789df00ea00640018279001a4ac416f801f0016124403282c105c20054007801309961ba400d824f1449006e27481510e320ec405692050326026a009c24f1479003e266800f002602ac5c784d916c5004e27490c10e961d5c889920524d62d2a007c24f16f22a540169268801b000c00582df0256007c009800d0e46003c00ac157049e1a3a007c01900060b8413c801f05fe093c08187ad00ea389a006c019001e000c170810300160b7c0958279002607741a88353003e1bac11980290cd219742d186db00e2006c006801521fa068498890e7075615c422c822902ba0acc065401b80323c3421b808480270064005800304f20b8416f925500261bac0ec823300520cbc32e85a306a23c3421b80710109004e00c801b0026000c13c806500161c8c849922705be04ac00f8fdb03620bfc07780211d1a0234101401b8032000c00991e300161c8c00783990746424c13c922705c2040c16f812b003e0a647ed81b103f23b0c74c801d0a51004e00c800b0e46003c0018399212609e491382df0256036410880ef00f207e2007c019000609e400f819100160b8416f826f04d205d408187230256006c02886d9073603ea005c0190046004c007800305c2002c081827905be05d401d80f7007212cc25a80ed08da027c415804080770064001835302ea008c0078343001609e400f82e105be00fc956804308ee0714061916124b612d41149195213e218401d4043803200fc001835302ea008c009800f06860b84005810304f2007c16f86d70db211fc01483ab0f762094784807b008307e4335403f8032000c1a981750046004c007834305c2002c0818279003e0b7c1c58389008200fc36b847f00524b2c412806505fe05e43c7866a80831eec15890d50452012c8ca85f0807f0064001838b06a605d4011800f06860b84005810304f2007c16f801b02521d0423a839707221dec25984b501da238436e846d03d62b5c04f80468047003c1a18003003e0b7c0ba8ecf2126176c3d881ed08fe08a491284768027000c170800b003e21e412787ac801f05d400c8279003e003c011824f0595003e00c80c70006007c06482e10016040c13c82df001e3b3c1588013005e080c40a808d1bfa3a5c09f8e8a805f38947aa813f1e29004e064810307be21e478a400f8032000c00f80c905c2002c0818279006a080c40a83df011a00bc913801b0032000c13c82e10016040c00f80c9006a080c40a83df011a00bc04f82a902f60b7c007847708e6004c36b86d9096612d41a98351113201f447981fb007d00d67918f55026a3c52017ce8d1d2e04d4745400f80060aa41cc83971105002e00c800304de002c8b782b50dae0e4412a400b803210ac137820700060b84071875b01aa1b5c14a4003803209e400c803504de011401780030016088c0648175018e4ac415880e301aa0e7c27c806505fe03bc10180b7011a01740d6400b803200bc01a8175018e09bc02292b104f2003c15a80c907320e5c0c580e100ca0bfc07786cb0016080c0468066801f00d49588723003200d41378045005e032413c8175018e4ac4001806505fe03bc0d88f23001e17a410180f115ba465c67d402f8ab2010400c8279013e07e40174041803200d400182230ab209bc02292b104f2038c04f80d505120e7c5518048806b006401a86e704f2000c020924d0d4a3b348e283ab08b24762020c019006a1b943738279000601040c5817522c24c4402140418082000c0ba8ecf018203bc0074043866e062a020c01904f2156404f8041003e019402182fe8083006401a87f50dca1b9c13c801f00061bac1198175065e143c334804124aa489c93686170dfa015c2ee859908d6006413c80350dca000c0ba86e70cd20104119850f24da42a42c9405780320cbc0ec82630d2a10dc18782048083062c1c7916100770dfc1d540358032000c2c685870826010402b81750446458401a839703ba4ab4430803b0466))) (q (q (ReplayFast.packedGroup 5 0x1c1a085210a2a178c8ae81d90dd608cc19781030b46151c012825f05720afc88587ef00c202040da8071006e003c238807d01220f4c00080390662215a019c0170022006c01480070066148400c81f507460e6401f82330b4600f44ed8a8114c202d453b403d8006005c00d8073090a11bc01e403f802e0014057403d80120142019c01b009900a601482590732073a014c01b005200b410b83990ee500b600b8005003602ba014c005002200cc01485e30a42047400882db065607bc41c8ec6805300140088233042e151c1cc81c50c760fa43414023800a178c28a832f05ed008601480ae800f001c00b8003046a2a4a00dc175002300440bb401780d2006c0108017015600ec022401b8036008c01d80648037006c01d80230491006e01189510036025c591401b92a2005400d40238042005c30c80b08043012c02b4017802e289a00dc0030be6011200bc01b002e000a00dc03b2412006c01180290cc608cc3758207013e02b402a80b9004210ac04c80588043000c00280550d3e00b40108218805b000c2428bfe8047006c5fc802300f62b7a011c00302b6122c001874f0e8e03d404640098006002416a805c8037000c00b803d0006008c00a803f165d005e329803c800b1aac001c02d000a00ec0018bad0036143c5ac804100b6284c00b83210b460212020c0a1000b0014024803c800b00ec002804b00890016024801b0a1e017418c803b000a010404f806724f2168c042805680cf200c08180a31d4e120403740418036143c02e8319000a08b441980170c8e168c0af808500cd006e03c8003012a00ec03280030036010419480850b5201d2020c00317a1006e5db82ed0079001601d802d000602cc00d80490009006e01680030f9e01041318389002e1704287801b10c2029c79d882701a502d61908084816700b400187cf0082016c2878003002e17041318f3b003621841c4869501a62332020c02d000602d405b80b3012a00ec0328041010a0ca45e840418006010205bc049016b01e4016800300e902ce01680a180062eda016c04b0059023e0ba80ae810b02147ad80a08033006413740538032014a002c005011d0026002800880b700140d1400b80b6002a058c16b001502be00281ae815b02f400540ab8a72002a041c01901050046008800a8153033c00540a58ed2002a051c0050f590286381800a813b00140fb409b800a17a204cc9070015025e11c800a812b00140684091800a1fca046d1f700150156002805481174b5c0054089a5fe002a043c79100150216464800a81030014552407f803246e203ec019223101ee045800a80f3092c0054075800a) (ReplayFast.packedGroup 4 0x121400a401b802e00040088e0d0112079c33b4015802e2a4a006c00d001e040c03b86cb014a004e00b8005002209ac057400d801e040c0e784c121a60ad40b38575000a040c8cc800c801f004c007801105b6001e0ba8006801f00440ba8013001e49348a7801a801f000c00b801102ea1bd401d8723090a00740078031013a01ac00a400f80060004063800e803b00443c18119003748ec12b80068027004c37a802c8027005c00180770e4200040088175151a122c00992cb0111004e00b8003002205d4546848b00ee1c84000810121fa0222007c2d901150006002801700360044010801f24aa014c41c8005003e014c000800f0022004c85f854f0b06428a00ac6771e05004e00180170036007c0298a8d091600040098011001e0cac00e8077244e005414291e3069d005600b800300220b1433b801501360b64820400f803e00040088053001d007e0028001003e1c3400280170006007c01180010022006c119832f003a19d48e891c7007614742ba806d002a026c063804d24aa49b492f803501261214013401f8022000400f8639003600940268380804b00149a24023800a0044000801f0c72003c01193450701008e0088001001e007c00d805f241e07bc2c1400f800a45740114001803600a40268005002e00cc008801b0052)) (q (ReplayFast.packedGroup 3 0x3e00180070856002407b82288003005c0088175001a0004023809b01de00ba001c017002205d454680690006005c008848b02ea003400080631c61002e005800f001200043dd80868017003c00680010015003e00b801102ea003c00c8a8c801f00440ba80130f0644ec007401383ae010a003c009000e0042007c017002205d4006800100c602a2004c003002e003c008801b003205d40fa809905b6004c00a848500d2002402580508013012c004401b800a005c00883410ac2023a007c01102ea00441f48003002e2a34245800f00d200340008e30801f005c06f400d802205d4007800d00761b2c03480030036) (q (ReplayFast.packedGroup 1 0xe4415882b4800b00140038003002205d400487bb018e43f496581670056013c0414001814a000c003842b001a035400581dd0002003c03f8391030d) (ReplayFast.packedGroup 0 0x8800d001205d40058003000e0354002800107b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30668 : (runProg 6 (evenMask 217) (s30668,get4 s30668 0) p30668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h63 h64 h72 h76 h78 h80 h84 h88 h100 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,Z7533,(R u1 Z4 1)⟩,⟨Z1139,(R Z5123 u78 78),Z1139,Z1139⟩,⟨Z2032,(R Z5829 u103 103),Z2032,Z2032⟩,⟨(R u64 Z2842 64),Z6715,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4342,Z7840,(R u65 Z232 65)⟩,⟨Z1346,(R Z5286 u103 103),Z1346,Z1346⟩,⟨(R u12 Z2246 12),Z6024,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2995,Z6861,Z2995,Z2995⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4680,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1489 93),Z5516,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),Z6204,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3275 64),(R Z7016 u108 108),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4833 u72 72),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨(R Z2649 u36 36),(R Z6506 u108 108),(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3635,Z7244,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4030 u72 72),(R Z7581 u108 108),(R u65 Z31 65)⟩,⟨Z1193,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1193,Z1193⟩,⟨(R u100 Z2073 100),(R (R Z5851 u63 63) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u64 (R u24 Z2860 24) 64),(R Z6741 u108 108),(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4446,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1389,Z5422,Z1389,Z1389⟩,⟨(R u109 Z2314 109),Z6072,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u127 127),Z6907,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z556,(R (R Z4730 u63 63) u127 127),Z556,Z556⟩,⟨(R u29 Z1506 29),Z5556,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),Z6260,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,(R Z7061 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z933 u84 84),(R Z4870 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1860 100),(R (R Z5706 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2731,Z6550,Z2731,Z2731⟩,⟨Z3689,Z7309,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4146 u78 78),(R Z7714 u108 108),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z5190 u78 78),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2156,(R (R Z5872 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z6772 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4546,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1413,Z5457,Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z6116,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3063 64),Z6927,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4769 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1580 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),Z6366,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3427,(R Z7121 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z993 20),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1937,Z5739,Z1937,Z1937⟩,⟨Z2769,Z6606,Z2769,Z2769⟩,⟨Z3759,Z7360,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4202,(R Z7798 u108 108),(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),Z5241,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,Z5992,Z2198,Z2198⟩,⟨Z2976,Z6829,Z2976,Z2976⟩⟩,⟨⟨Z406,(R Z4624 u103 103),Z406,Z406⟩,⟨Z1452,Z5489,Z1452,Z1452⟩,⟨(R u45 Z2383 45),Z6154,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6984,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z696,(R Z4810 u72 72),Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5624 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6422 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3495,Z7177,Z3495,Z3495⟩⟩,⟨⟨(R u20 Z1009 20),(R Z5088 u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1969,Z5808,Z1969,Z1969⟩,⟨Z2785,Z6658,Z2785,Z2785⟩,⟨Z3830,(R Z7494 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3992 u72 72),Z7537,(R u65 Z19 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5137 u63 63) u78 78) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2039,(R (R (R Z5836 u63 63) u103 103) u127 127),Z2039,Z2039⟩,⟨Z2846,Z6721,Z2846,Z2846⟩⟩,⟨⟨Z247,(R (R Z4366 u63 63) u127 127),Z247,Z247⟩,⟨Z1350,Z5295,Z1350,Z1350⟩,⟨(R u12 Z2255 12),Z6036,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2999,Z6879,Z2999,Z2999⟩⟩,⟨⟨Z512,(R (R Z4691 u63 63) u127 127),Z512,Z512⟩,⟨(R u93 Z1493 93),Z5533,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2496 49),Z6212,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3279 64),Z7029,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4838 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1799 100),(R (R Z5679 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2665,Z6514,Z2665,Z2665⟩,⟨Z3642,(R Z7265 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u72 72),(R Z7612 u108 108),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),(R Z5172 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2096 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2878,Z6750,Z2878,Z2878⟩⟩,⟨⟨Z307,(R (R Z4468 u63 63) u127 127),Z307,Z307⟩,⟨Z1394,Z5426,Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z6078,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3051 u127 127),Z6911,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4754 u72 72) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),(R Z5561 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2517 113),Z6270,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,Z7084,Z3337,Z3337⟩⟩,⟨⟨Z962,(R Z4874 u72 72),Z962,Z962⟩,⟨(R u100 Z1867 100),Z5722,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2748,Z6564,Z2748,Z2748⟩,⟨Z3710,(R Z7313 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4159 u78 78) u103 103),Z7739,Z88⟩,⟨(R u24 Z1217 24),Z5216,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2161,Z5960,Z2161,Z2161⟩,⟨Z2947,Z6795,Z2947,Z2947⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4590 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u12 Z1419 12),(R Z5473 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2336 45),Z6128,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3067,Z6948,Z3067,Z3067⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4778 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1591 93),Z5587,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),Z6380,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3437,(R Z7138 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u20 Z997 20),(R Z4899 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1946,Z5748,Z1946,Z1946⟩,⟨Z2773,Z6616,Z2773,Z2773⟩,⟨Z3765,(R Z7370 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4238,Z7803,(R u65 Z127 65)⟩,⟨Z1321,(R Z5250 u103 103),Z1321,Z1321⟩,⟨Z2212,Z6000,Z2212,Z2212⟩,⟨Z2983,Z6833,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z446 65),(R Z4636 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5495,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2395 45),Z6170,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6988,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4815 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u36 36),Z5633,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2603 113),Z6430,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,Z7182,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5099 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,(R (R Z5813 u63 63) u127 127),Z1973,Z1973⟩,⟨Z2803,Z6668,Z2803,Z2803⟩,⟨Z3850,Z7513,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4015 u72 72),Z7543,(R u65 Z23 65)⟩,⟨Z1148,(R Z5146 u78 78),Z1148,Z1148⟩,⟨Z2046,Z5840,Z2046,Z2046⟩,⟨(R u24 Z2850 24),Z6726,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z267,Z4396,Z267,Z267⟩,⟨Z1356,Z5300,Z1356,Z1356⟩,⟨(R u45 Z2297 45),Z6050,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3028,Z6890,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z522 12),Z4709,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1497 93),Z5538,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z6224,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3283 64),Z7045,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1845 100),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2676 u84 84),Z6528,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3649,(R Z7272 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4047 u63 63) u72 72) u127 127),Z7695,(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5176 u78 78),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u109 Z2121 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6757 u108 108),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z320,(R (R Z4511 u63 63) u127 127),Z320,Z320⟩,⟨Z1405,Z5436,Z1405,Z1405⟩,⟨(R u109 Z2322 109),Z6086,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3055,Z6915,Z3055,Z3055⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4759 u72 72) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1531 93),Z5566,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),Z6280,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,(R Z7088 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4880 u72 72) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u45 Z1873 45),(R Z5728 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,Z6580,Z2754,Z2754⟩,⟨Z3719,Z7318,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4176 u78 78),Z7761,(R u1 Z99 1)⟩,⟨(R u24 Z1221 24),(R (R Z5221 u63 63) u127 127),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2184 u108 108),Z5968,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2965,Z6802,Z2965,Z2965⟩⟩,⟨⟨Z357,Z4594,Z357,Z357⟩,⟨(R u12 Z1425 12),Z5478,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2356 109),Z6136,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3071 64),(R Z6952 u108 108),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4800 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1638 80),(R Z5600 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2558 113),Z6406,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,Z7148,Z3455,Z3455⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1950,(R (R Z5752 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2777,(R Z6632 u108 108),Z2777,Z2777⟩,⟨Z3794,(R Z7381 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4250 u63 63) u127 127),Z7810,Z139⟩,⟨Z1335,(R (R Z5257 u63 63) u127 127),Z1335,Z1335⟩,⟨(R Z2236 u108 108),Z6008,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2987,Z6840,Z2987,Z2987⟩⟩,⟨⟨Z459,(R (R (R Z4648 u63 63) u103 103) u127 127),Z459,Z459⟩,⟨(R u29 Z1473 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),Z6184,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3158,(R Z7002 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z758 80),(R Z4820 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u100 Z1749 100),Z5644,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2613 113),Z6438,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3569,Z7207,Z3569,Z3569⟩⟩,⟨⟨Z1095,(R Z5110 u78 78),Z1095,Z1095⟩,⟨Z1983,(R Z5817 u103 103),Z1983,Z1983⟩,⟨(R (R Z2834 u103 103) u127 127),Z6680,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z3861,Z7518,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4022 u72 72),(R Z7550 u108 108),(R u65 Z27 65)⟩,⟨Z1186,(R Z5159 u78 78),Z1186,Z1186⟩,⟨(R Z2056 u36 36),Z5845,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6734,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4422,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1380,Z5310,Z1380,Z1380⟩,⟨(R u45 Z2303 45),Z6062,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3035,Z6901,Z3035,Z3035⟩⟩,⟨⟨Z550,Z4724,Z550,Z550⟩,⟨(R u29 Z1501 29),(R Z5551 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z6250,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩,⟨⟨Z928,(R Z4855 u72 72),Z928,Z928⟩,⟨(R u100 Z1851 100),Z5699,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2714 113),Z6540,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3674,Z7279,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4130 u78 78),Z7706,(R u65 Z65 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R Z5185 u78 78),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2136,(R (R Z5868 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z6766,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z324,Z4532,Z324,Z324⟩,⟨Z1409,Z5449,Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6102,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3059 64),Z6923,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4764 u72 72) u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1556 29),Z5578,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3392,Z7092,Z3392,Z3392⟩⟩,⟨⟨Z988,(R Z4885 u72 72),Z988,Z988⟩,⟨Z1924,Z5734,Z1924,Z1924⟩,⟨Z2762,Z6588,Z2762,Z2762⟩,⟨Z3738,Z7348,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4187 u63 63) u78 78) u127 127),(R Z7778 u108 108),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),Z5232,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),Z5980,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2970,(R Z6811 u108 108),Z2970,Z2970⟩⟩,⟨⟨(R u24 Z365 24),Z4615,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R Z5483 u103 103),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u109 Z2361 109),Z6146,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3087,Z6957,Z3087,Z3087⟩⟩,⟨⟨(R Z692 u16 16),(R Z4806 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5607 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6414,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3462,(R Z7156 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u20 Z1005 20),(R Z5064 u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1962,Z5799,Z1962,Z1962⟩,⟨Z2781,(R Z6644 u108 108),Z2781,Z2781⟩,⟨Z3818,Z7490,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4334,(R Z7825 u108 108),(R u1 Z195 1)⟩,⟨Z1342,Z5281,Z1342,Z1342⟩,⟨(R Z2240 u108 108),Z6016,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2991,(R Z6856 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z478,Z4668,Z478,Z478⟩,⟨(R u93 Z1485 93),Z5506,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2457 u16 16),Z6196,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3206 u128 128),(R Z7009 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4826 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u100 Z1754 100),(R (R Z5649 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2617 113),Z6496,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,Z7216,Z3613,Z3613⟩⟩,⟨⟨Z1120,(R Z5118 u78 78),Z1120,Z1120⟩,⟨Z1998,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1998,Z1998⟩,⟨(R (R Z2838 u103 103) u127 127),Z6696,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨Z3875,Z7525,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3888,Z7534,(R u1 Z6 1)⟩,⟨Z1140,(R Z5124 u78 78),Z1140,Z1140⟩,⟨Z2033,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2033,Z2033⟩,⟨Z2843,Z6717,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z233 65),Z4348,Z7844,(R u65 Z233 65)⟩,⟨Z1347,(R Z5288 u103 103),Z1347,Z1347⟩,⟨(R u12 Z2249 12),Z6030,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2996,(R Z6865 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4684,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2491 49),(R Z6206 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3276 64),(R Z7017 u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4835 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u36 36),Z5660,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2659,(R Z6508 u108 108),Z2659,Z2659⟩,⟨Z3637,Z7245,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4034 u72 72),Z7582,(R u65 Z32 65)⟩,⟨Z1194,(R (R Z5167 u78 78) u103 103),Z1194,Z1194⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5852 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2867,Z6742,Z2867,Z2867⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4462,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1390,(R Z5423 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2315 109),(R Z6073 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u127 127),Z6908,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z557,(R (R Z4731 u63 63) u127 127),Z557,Z557⟩,⟨(R u29 Z1507 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),Z6264,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,Z7064,Z3327,Z3327⟩⟩,⟨⟨Z934,(R Z4871 u72 72),Z934,Z934⟩,⟨(R u100 Z1863 100),(R (R Z5707 u63 63) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2734,Z6552,Z2734,Z2734⟩,⟨Z3690,Z7310,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4155 u78 78),(R Z7716 u108 108),(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R (R Z5191 u63 63) u78 78) u127 127),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2157,Z5954,Z2157,Z2157⟩,⟨(R u113 Z2939 113),Z6775,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4550 u63 63) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1414,Z5459,Z1414,Z1414⟩,⟨(R u45 Z2332 45),Z6118,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3064 64),Z6928,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4771 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1581 93),Z5584,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z6368,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3432,Z7125,Z3432,Z3432⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4894 u72 72),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1940,Z5741,Z1940,Z1940⟩,⟨Z2770,Z6608,Z2770,Z2770⟩,⟨Z3760,Z7362,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4206,(R Z7799 u108 108),(R u65 Z118 65)⟩,⟨Z1304,Z5244,Z1304,Z1304⟩,⟨Z2199,Z5994,Z2199,Z2199⟩,⟨Z2978,Z6830,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),(R Z4626 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5490,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2384 45),Z6156,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3102 u108 108),(R Z6985 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z724,(R Z4811 u72 72),Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5630 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6424 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5093 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1970,Z5809,Z1970,Z1970⟩,⟨Z2786,Z6660,Z2786,Z2786⟩,⟨Z3843,Z7495,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3998 u72 72),(R Z7539 u108 108),(R u65 Z20 65)⟩,⟨(R Z1145 u88 88),(R Z5141 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2040,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2040,Z2040⟩,⟨(R u24 Z2847 24),Z6723,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z261,(R (R Z4367 u63 63) u127 127),Z261,Z261⟩,⟨Z1353,Z5296,Z1353,Z1353⟩,⟨(R u12 Z2258 12),Z6038,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3009,Z6884,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4706 u63 63) u127 127),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1494 93),(R Z5534 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z6214,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3280 64),Z7037,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4842 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1800 100),(R Z5681 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2666 100),Z6516,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3644,Z7266,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4043 u72 72),Z7625,(R u1 Z41 1)⟩,⟨(R Z1198 u88 88),(R Z5173 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z5857,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2887 u128 128),Z6751,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z308,Z4470,Z308,Z308⟩,⟨Z1395,Z5427,Z1395,Z1395⟩,⟨(R u109 Z2319 109),Z6080,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,Z6912,Z3052,Z3052⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4755 u72 72) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),(R Z5562 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),Z6272,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3341,Z7085,Z3341,Z3341⟩⟩,⟨⟨Z979,(R (R (R Z4875 u63 63) u72 72) u127 127),Z979,Z979⟩,⟨(R (R u100 Z1868 100) u108 108),Z5723,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2749,Z6572,Z2749,Z2749⟩,⟨Z3715,Z7314,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4162 u78 78),(R Z7741 u108 108),(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z1218 20) 24),Z5218,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2162,Z5962,Z2162,Z2162⟩,⟨Z2958,Z6798,Z2958,Z2958⟩⟩,⟨⟨(R Z352 u103 103),(R Z4591 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5474,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u45 Z2337 45),Z6130,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3068,Z6949,Z3068,Z3068⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4781 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1593 93),(R Z5590 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z6382,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,Z7143,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z998 20),(R (R (R Z4900 u63 63) u72 72) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1947,(R (R Z5749 u63 63) u127 127),Z1947,Z1947⟩,⟨Z2774,Z6620,Z2774,Z2774⟩,⟨Z3767,Z7371,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4240,Z7804,(R u65 Z128 65)⟩,⟨Z1328,Z5252,Z1328,Z1328⟩,⟨Z2229,(R Z6002 u108 108),Z2229,Z2229⟩,⟨Z2984,Z6835,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),(R Z4643 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),Z6178,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6990,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4817 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1734 u36 36),Z5634,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,Z7186,Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,Z5814,Z1974,Z1974⟩,⟨Z2810,Z6674,Z2810,Z2810⟩,⟨Z3854,Z7514,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u72 72),Z7544,(R u65 Z24 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2050,Z5841,Z2050,Z2050⟩,⟨(R u64 Z2851 64),Z6729,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z270,Z4416,Z270,Z270⟩,⟨Z1358,(R (R Z5302 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u45 Z2298 45),Z6052,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3029,Z6892,Z3029,Z3029⟩⟩,⟨⟨Z524,(R (R Z4718 u63 63) u127 127),Z524,Z524⟩,⟨(R u93 Z1498 93),Z5539,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z6238,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3284 64),(R Z7046 u108 108),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z908,(R (R Z4851 u72 72) u103 103),Z908,Z908⟩,⟨(R u100 Z1847 100),Z5694,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2682 49),Z6534,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3651,(R Z7274 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z7698 u108 108),(R u65 Z62 65)⟩,⟨(R u24 Z1204 24),(R (R (R Z5177 u63 63) u78 78) u127 127),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2122 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6760,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z321,Z4526,Z321,Z321⟩,⟨Z1406,Z5437,Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6088,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3056,Z6918,Z3056,Z3056⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4760 u72 72) u78 78) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1533 93),Z5568,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),Z6282,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,Z7089,Z3382,Z3382⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4881 u72 72) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1905 109),(R Z5729 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2755,Z6582,Z2755,Z2755⟩,⟨Z3729,Z7344,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4182 u78 78),(R Z7769 u108 108),(R u1 Z100 1)⟩,⟨Z1254,Z5226,Z1254,Z1254⟩,⟨(R Z2185 u108 108),Z5974,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2967,Z6803,Z2967,Z2967⟩⟩,⟨⟨(R u24 Z359 24),Z4600,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z5480 u63 63) u127 127),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2357 109),Z6138,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3072,Z6953,Z3072,Z3072⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4802 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1644 80),Z5601,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2574,Z6408,Z2574,Z2574⟩,⟨Z3456,(R Z7152 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z5058 u78 78),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1953,(R Z5792 u103 103),Z1953,Z1953⟩,⟨Z2778,(R Z6634 u108 108),Z2778,Z2778⟩,⟨Z3799,Z7386,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4251 u63 63) u127 127),(R Z7819 u108 108),Z141⟩,⟨Z1336,Z5264,Z1336,Z1336⟩,⟨(R Z2237 u108 108),Z6010,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2988,Z6843,Z2988,Z2988⟩⟩,⟨⟨(R u12 Z471 12),Z4651,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1476 29),Z5503,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2435,Z6190,Z2435,Z2435⟩,⟨(R u64 Z3169 64),Z7003,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z776,(R Z4822 u72 72),Z776,Z776⟩,⟨(R u100 Z1750 100),Z5645,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2614 113),Z6440,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R Z7208 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u24 Z1107 24),(R Z5112 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1984,(R Z5819 u103 103),Z1984,Z1984⟩,⟨(R Z2835 u127 127),Z6682,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3866,Z7522,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4024 u72 72),Z7553,(R u65 Z28 65)⟩,⟨Z1187,(R Z5160 u78 78),Z1187,Z1187⟩,⟨(R u100 Z2067 100),Z5847,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u24 Z2856 24),Z6735,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4426,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1381,(R (R Z5311 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u45 Z2306 45),Z6066,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3041,Z6903,Z3041,Z3041⟩⟩,⟨⟨Z551,(R (R Z4726 u63 63) u127 127),Z551,Z551⟩,⟨(R u29 Z1503 29),Z5552,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),Z6252,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z7057,Z3319,Z3319⟩⟩,⟨⟨(R Z930 u84 84),(R Z4857 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1854 100),(R (R Z5701 u63 63) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2719 113),(R Z6544 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,Z7285,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4132 u78 78),Z7707,(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R (R Z5186 u63 63) u78 78) u127 127),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2150,Z5869,Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z6768,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z325,Z4537,Z325,Z325⟩,⟨Z1410,(R (R Z5453 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z6106,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3060,Z6924,Z3060,Z3060⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4765 u72 72) u78 78),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1564 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z6352,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3393,Z7093,Z3393,Z3393⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4886 u72 72),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1925,Z5735,Z1925,Z1925⟩,⟨Z2763,Z6592,Z2763,Z2763⟩,⟨Z3741,Z7351,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4188 u63 63) u78 78) u127 127),Z7785,(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨Z2972,Z6812,Z2972,Z2972⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4618 u63 63) u127 127),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1440,(R Z5484 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2363 109),Z6148,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3093,Z6960,Z3093,Z3093⟩⟩,⟨⟨(R Z693 u16 16),(R Z4807 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5618,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6416,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3463,Z7165,Z3463,Z3463⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z5067 u78 78),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1963,Z5800,Z1963,Z1963⟩,⟨Z2782,(R Z6648 u108 108),Z2782,Z2782⟩,⟨Z3821,Z7491,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4336,(R Z7830 u108 108),(R u65 Z221 65)⟩,⟨Z1343,Z5282,Z1343,Z1343⟩,⟨Z2241,Z6018,Z2241,Z2241⟩,⟨Z2992,Z6857,Z2992,Z2992⟩⟩,⟨⟨Z495,(R (R Z4670 u63 63) u127 127),Z495,Z495⟩,⟨(R u93 Z1486 93),(R (R Z5507 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2470 80),Z6198,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3207 u128 128),Z7011,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4829 u72 72),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1755,(R (R Z5651 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2626,Z6498,Z2626,Z2626⟩,⟨Z3620,Z7224,Z3620,Z3620⟩⟩,⟨⟨Z1127,(R Z5120 u78 78),Z1127,Z1127⟩,⟨Z1999,(R Z5824 u103 103),Z1999,Z1999⟩,⟨(R (R Z2839 u103 103) u127 127),Z6704,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z3876,Z7529,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3978 u72 72) u78 78),Z7535,(R u1 Z8 1)⟩,⟨(R Z1142 u88 88),(R Z5125 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2034,(R Z5833 u103 103),Z2034,Z2034⟩,⟨(R u24 Z2844 24),Z6718,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z239 65),Z4354,Z7846,(R u65 Z239 65)⟩,⟨Z1348,(R Z5289 u103 103),Z1348,Z1348⟩,⟨(R u12 Z2252 12),Z6032,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2997,(R Z6867 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z509 u76 76),Z4686,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1491 93),Z5526,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2492 49),(R Z6208 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3277 64),(R Z7018 u108 108),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u36 36),(R (R Z5662 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2660 100),Z6510,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3639,Z7249,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4035 u72 72),Z7584,(R u65 Z34 65)⟩,⟨(R Z1195 u88 88),(R (R Z5168 u78 78) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨Z2869,Z6744,Z2869,Z2869⟩⟩,⟨⟨Z300,(R (R Z4466 u63 63) u127 127),Z300,Z300⟩,⟨Z1391,Z5424,Z1391,Z1391⟩,⟨(R u109 Z2316 109),(R Z6074 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3049,Z6909,Z3049,Z3049⟩⟩,⟨⟨Z558,(R (R Z4732 u63 63) u127 127),Z558,Z558⟩,⟨(R u29 Z1508 29),(R Z5559 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),(R Z6266 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,Z7066,Z3333,Z3333⟩⟩,⟨⟨Z936,(R Z4872 u72 72),Z936,Z936⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5717 u103 103),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2742,Z6556,Z2742,Z2742⟩,⟨Z3691,Z7311,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4156 u78 78),Z7725,(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R (R Z5192 u63 63) u78 78) u127 127),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2158,Z5956,Z2158,Z2158⟩,⟨Z2942,Z6777,Z2942,Z2942⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4551 u63 63) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u20 Z1415 20),Z5460,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2333 45),Z6120,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3065 64),Z6930,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4772 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5585 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),(R Z6374 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3433,Z7126,Z3433,Z3433⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1943,(R (R Z5742 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2771,Z6610,Z2771,Z2771⟩,⟨Z3761,(R Z7363 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4219,(R Z7800 u108 108),(R u65 Z125 65)⟩,⟨Z1307,Z5245,Z1307,Z1307⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨Z2979,Z6831,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z440 65),(R Z4627 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5492,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2386 45),Z6160,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6986,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3501,Z7180,Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5096 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,(R (R Z5810 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2787,Z6662,Z2787,Z2787⟩,⟨Z3847,Z7497,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4013 u72 72),Z7540,(R u65 Z21 65)⟩,⟨Z1146,(R Z5144 u78 78),Z1146,Z1146⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨(R u64 Z2848 64),(R Z6724 u108 108),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z262,(R (R Z4368 u63 63) u127 127),Z262,Z262⟩,⟨Z1354,(R (R Z5297 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u12 Z2261 12),Z6046,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3020 u63 63),Z6885,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4707 u63 63) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1495 93),Z5535,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2499 49),Z6216,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3281 64),Z7039,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4844 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1801 100),(R Z5682 u103 103),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2668 100),Z6520,(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4044 u72 72),Z7689,(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),(R Z5174 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6753,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z309,Z4486,Z309,Z309⟩,⟨Z1396,(R (R Z5430 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u109 Z2320 109),Z6082,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3053 64),Z6913,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4756 u72 72) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),(R Z5563 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z6274,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3372,Z7086,Z3372,Z3372⟩⟩,⟨⟨Z980,(R (R Z4877 u72 72) u103 103),Z980,Z980⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5724 u63 63) u127 127),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2750,(R Z6576 u108 108),Z2750,Z2750⟩,⟨Z3716,Z7316,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4166 u78 78),(R Z7749 u108 108),(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5219,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2182,Z5964,Z2182,Z2182⟩,⟨Z2959,(R Z6799 u108 108),Z2959,Z2959⟩⟩,⟨⟨Z354,(R Z4592 u103 103),Z354,Z354⟩,⟨(R u12 Z1423 12),Z5475,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2338 45),Z6132,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3069 64),Z6950,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4783 u63 63) u72 72) u127 127),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1606,Z5596,Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z6386,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,(R Z7145 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z999 20),(R Z4901 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1948,Z5750,Z1948,Z1948⟩,⟨Z2775,Z6624,Z2775,Z2775⟩,⟨Z3773,Z7375,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4246,Z7805,(R u65 Z129 65)⟩,⟨Z1330,Z5254,Z1330,Z1330⟩,⟨Z2230,(R Z6004 u108 108),Z2230,Z2230⟩,⟨Z2985,Z6836,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1469 29),Z5500,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z6180,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6994 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4818 u72 72) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1735 u36 36),(R (R Z5637 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2605 113),Z6434,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,Z7202,Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5104 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,(R (R Z5815 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2817,Z6676,Z2817,Z2817⟩,⟨Z3855,(R Z7515 u108 108),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4019 u72 72) u103 103),(R Z7546 u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z1155 24),(R (R Z5157 u78 78) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2053 u36 36),(R (R Z5842 u63 63) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2852,Z6731,Z2852,Z2852⟩⟩,⟨⟨Z283,(R (R Z4418 u63 63) u127 127),Z283,Z283⟩,⟨Z1360,Z5308,Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6058,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3033,Z6893,Z3033,Z3033⟩⟩,⟨⟨Z531,(R (R Z4719 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1499 93),Z5540,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),Z6242,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R Z3286 u63 63) 64),Z7049,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩,⟨⟨Z926,(R Z4852 u72 72),Z926,Z926⟩,⟨(R u100 Z1848 100),Z5695,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3671,(R Z7275 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4122 u78 78),Z7703,(R u65 Z63 65)⟩,⟨(R u24 Z1205 24),(R (R (R Z5182 u63 63) u78 78) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2128 109),Z5866,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6761,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z322,Z4528,Z322,Z322⟩,⟨Z1407,Z5438,Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3057 64),Z6919,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4761 u72 72) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1535 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),Z6284,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3384,Z7090,Z3384,Z3384⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1906 109),(R Z5730 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2756,Z6584,Z2756,Z2756⟩,⟨Z3733,Z7345,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4183 u78 78),Z7774,(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z5229,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u108 108),Z5976,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2968,Z6807,Z2968,Z2968⟩⟩,⟨⟨Z360,Z4607,Z360,Z360⟩,⟨(R u12 Z1429 12),(R Z5481 u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2358 109),Z6140,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3080,Z6954,Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4804 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5605,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2575,Z6410,Z2575,Z2575⟩,⟨Z3458,(R Z7154 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z1003 20),(R Z5060 u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1957,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1957,Z1957⟩,⟨Z2779,(R Z6636 u108 108),Z2779,Z2779⟩,⟨Z3813,Z7390,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4314,(R Z7820 u108 108),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1337,(R Z5277 u103 103),Z1337,Z1337⟩,⟨(R Z2238 u108 108),Z6012,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2989,Z6848,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z472 12),Z4664,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1483 29),Z5504,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u64 Z2441 64),Z6192,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3183,Z7005,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z813 80),(R Z4823 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u100 Z1751 100),(R (R Z5646 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2615 113),Z6444,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3575,Z7212,Z3575,Z3575⟩⟩,⟨⟨(R u24 Z1108 24),(R (R (R Z5114 u63 63) u78 78) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1987,(R Z5820 u103 103),Z1987,Z1987⟩,⟨(R Z2836 u103 103),Z6684,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3868,Z7523,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4026 u72 72),Z7559,(R u65 Z29 65)⟩,⟨Z1190,(R Z5162 u78 78),Z1190,Z1190⟩,⟨(R u100 Z2068 100),Z5848,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6737,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4438 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,(R (R Z5312 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z6068,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,Z6904,Z3045,Z3045⟩⟩,⟨⟨Z554,(R (R Z4727 u63 63) u127 127),Z554,Z554⟩,⟨(R u29 Z1504 29),Z5554,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z6254,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z7059,Z3320,Z3320⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4858 u63 63) u72 72) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1856 100),Z5703,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2720 113),Z6546,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3679,Z7287,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4138 u78 78),Z7709,(R u65 Z67 65)⟩,⟨(R u24 Z1209 24),(R Z5188 u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2151,(R (R Z5870 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u113 Z2928 113),Z6770,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,Z4540,Z340,Z340⟩,⟨Z1411,Z5455,Z1411,Z1411⟩,⟨Z2329,Z6108,Z2329,Z2329⟩,⟨Z3061,(R Z6925 u108 108),Z3061,Z3061⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4766 u72 72) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1565 29),Z5581,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),Z6358,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3395,Z7101,Z3395,Z3395⟩⟩,⟨⟨(R u20 Z991 20),(R Z4887 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1931,Z5736,Z1931,Z1931⟩,⟨Z2764,Z6596,Z2764,Z2764⟩,⟨Z3756,Z7353,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4194,Z7789,(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),Z5235,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2191,Z5988,Z2191,Z2191⟩,⟨Z2973,Z6814,Z2973,Z2973⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4619 u63 63) u127 127),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1443,(R Z5485 u103 103),Z1443,Z1443⟩,⟨(R Z2381 u78 78),Z6150,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6964 u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4808 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5621,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6418,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,Z7174,Z3464,Z3464⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R Z5069 u78 78),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1967,(R (R Z5801 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2783,Z6654,Z2783,Z2783⟩,⟨Z3823,Z7492,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4338 u103 103),Z7833,(R u65 Z226 65)⟩,⟨Z1344,Z5283,Z1344,Z1344⟩,⟨Z2243,Z6020,Z2243,Z2243⟩,⟨Z2993,Z6858,Z2993,Z2993⟩⟩,⟨⟨Z505,(R (R Z4671 u63 63) u127 127),Z505,Z505⟩,⟨(R u93 Z1487 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2476 80),Z6200,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3208 u128 128),Z7013,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4830 u72 72) u103 103),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1756,(R (R Z5652 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2628,Z6500,Z2628,Z2628⟩,⟨Z3632,(R Z7241 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z1128,(R Z5121 u78 78),Z1128,Z1128⟩,⟨Z2001,(R Z5825 u103 103),Z2001,Z2001⟩,⟨Z2840,Z6713,Z2840,Z2840⟩,⟨Z3878,Z7531,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3990 u72 72),Z7536,(R u1 Z18 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z5126 u63 63) u78 78) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2038,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2038,Z2038⟩,⟨(R u64 Z2845 64),Z6720,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z244,Z4356,Z244,Z244⟩,⟨Z1349,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1349,Z1349⟩,⟨Z2254,Z6034,Z2254,Z2254⟩,⟨Z2998,Z6876,Z2998,Z2998⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4690 u63 63) u127 127),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),Z5527,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2493 49),Z6210,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3278 64),(R Z7020 u108 108),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1789 u36 36),Z5675,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2662 100),Z6512,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3641,Z7257,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,(R Z4036 u72 72),Z7606,Z35⟩,⟨(R Z1196 u88 88),(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z5854,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,Z6748,Z2872,Z2872⟩⟩,⟨⟨Z304,(R (R Z4467 u63 63) u127 127),Z304,Z304⟩,⟨Z1393,Z5425,Z1393,Z1393⟩,⟨(R u109 Z2317 109),(R Z6075 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3050 u127 127),(R Z6910 u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4751 u72 72) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5560 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),(R Z6268 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,Z7082,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z941 20),(R Z4873 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5718,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2743,Z6560,Z2743,Z2743⟩,⟨Z3708,Z7312,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4158 u78 78) u103 103),(R Z7734 u108 108),Z87⟩,⟨(R u24 Z1215 24),Z5213,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2159,Z5958,Z2159,Z2159⟩,⟨Z2946,Z6793,Z2946,Z2946⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4552 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u12 Z1416 12),(R (R Z5463 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2335 45),Z6126,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3066,Z6946,Z3066,Z3066⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4775 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z6378,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3434,Z7137,Z3434,Z3434⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z4898 u72 72),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1945,(R (R Z5746 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2772,Z6612,Z2772,Z2772⟩,⟨Z3763,Z7364,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4230,(R Z7801 u108 108),(R u65 Z126 65)⟩,⟨Z1316,(R (R Z5246 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2211,Z5998,Z2211,Z2211⟩,⟨Z2982,(R Z6832 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z441 65),(R Z4635 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5493 u63 63) u127 127),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2393 45),Z6164,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6987,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4813 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,(R Z7181 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5098 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z5812,Z1972,Z1972⟩,⟨Z2797,Z6664,Z2797,Z2797⟩,⟨Z3848,Z7498,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4014 u72 72),Z7542,(R u65 Z22 65)⟩,⟨(R Z1147 u88 88),(R Z5145 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2045,Z5839,Z2045,Z2045⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6725,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨Z263,Z4388,Z263,Z263⟩,⟨Z1355,Z5299,Z1355,Z1355⟩,⟨(R Z2263 u36 36),Z6048,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3023,Z6887,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4708 u63 63) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1496 93),Z5537,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2502 49),Z6220,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3282 64),Z7042,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z883,(R Z4847 u72 72),Z883,Z883⟩,⟨(R Z1817 u103 103),(R Z5685 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u100 Z2671 100),Z6524,(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3647,Z7269,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4046 u63 63) u72 72) u127 127),Z7692,(R u1 Z44 1)⟩,⟨Z1200,(R Z5175 u78 78),Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R (R Z5861 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2889 u88 88),Z6756,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z310,(R (R Z4510 u63 63) u127 127),Z310,Z310⟩,⟨Z1402,Z5434,Z1402,Z1402⟩,⟨(R u109 Z2321 109),Z6084,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3054,Z6914,Z3054,Z3054⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4757 u72 72) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2521 113),Z6278,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3373,Z7087,Z3373,Z3373⟩⟩,⟨⟨Z981,(R (R Z4879 u72 72) u103 103),Z981,Z981⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5725 u103 103),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2751,Z6578,Z2751,Z2751⟩,⟨Z3718,Z7317,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4167 u78 78),(R Z7752 u108 108),(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z1220 20) 24),Z5220,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨(R Z2183 u108 108),Z5966,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2962,Z6800,Z2962,Z2962⟩⟩,⟨⟨(R u24 Z356 24),Z4593,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u20 Z1424 20),Z5476,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2339 45),Z6134,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3070 64),Z6951,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4799 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5599,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u113 Z2557 113),Z6394,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,Z7146,Z3454,Z3454⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R (R Z4902 u63 63) u72 72) u127 127),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1949,(R (R Z5751 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2776,(R Z6630 u108 108),Z2776,Z2776⟩,⟨Z3793,(R Z7377 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4247,Z7808,(R u65 Z130 65)⟩,⟨Z1333,Z5255,Z1333,Z1333⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨Z2986,Z6837,Z2986,Z2986⟩⟩,⟨⟨Z455,(R (R (R Z4647 u63 63) u103 103) u127 127),Z455,Z455⟩,⟨(R u29 Z1472 29),Z5501,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2412 109),Z6182,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7001,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4819 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1736 u36 36),(R (R Z5642 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2612 113),Z6436,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3566,Z7206,Z3566,Z3566⟩⟩,⟨⟨Z1091,(R (R Z5107 u78 78) u103 103),Z1091,Z1091⟩,⟨Z1976,(R (R Z5816 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2820,Z6678,Z2820,Z2820⟩,⟨Z3856,Z7516,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4020 u72 72) u103 103),(R Z7548 u108 108),(R u65 Z26 65)⟩,⟨(R u24 Z1158 24),(R Z5158 u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2055 u36 36),Z5844,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u24 Z2853 24),Z6732,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z292,(R (R Z4420 u63 63) u127 127),Z292,Z292⟩,⟨Z1368,(R (R Z5309 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u45 Z2302 45),Z6060,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3034,(R Z6894 u108 108),Z3034,Z3034⟩⟩,⟨⟨Z538,(R (R Z4720 u63 63) u127 127),Z538,Z538⟩,⟨Z1500,(R (R Z5541 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z6244,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,Z7050,Z3317,Z3317⟩⟩,⟨⟨Z927,(R Z4854 u72 72),Z927,Z927⟩,⟨(R u100 Z1850 100),(R (R Z5697 u63 63) u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2713 113),Z6538,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3672,(R Z7276 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4123 u78 78),(R Z7705 u108 108),(R u65 Z64 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5184 u78 78),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2133,(R (R Z5867 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z6765,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z323,Z4530,Z323,Z323⟩,⟨Z1408,(R (R Z5442 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z6096,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3058 64),Z6921,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4763 u72 72) u78 78),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1553,(R (R Z5576 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2527 49),Z6288,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3385,Z7091,Z3385,Z3385⟩⟩,⟨⟨(R Z986 u84 84),(R Z4883 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1920 u103 103),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,Z6586,Z2757,Z2757⟩,⟨Z3735,(R Z7346 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4186 u63 63) u78 78) u127 127),(R Z7776 u108 108),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),Z5231,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨Z2969,Z6810,Z2969,Z2969⟩⟩,⟨⟨(R u24 Z363 24),Z4608,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z5482 u103 103),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2360 109),(R Z6142 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3082,Z6956,Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4805 u72 72) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R Z7155 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u20 Z1004 20),(R Z5061 u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1960,Z5797,Z1960,Z1960⟩,⟨Z2780,(R Z6640 u108 108),Z2780,Z2780⟩,⟨Z3816,Z7393,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4316,(R Z7821 u108 108),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1341,Z5279,Z1341,Z1341⟩,⟨(R Z2239 u108 108),Z6014,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2990,(R Z6849 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z475 12),Z4667,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1484 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u64 Z2452 64),Z6194,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3205 u128 128),Z7007,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u100 Z1753 100),Z5647,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2616 113),Z6494,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3589,Z7213,Z3589,Z3589⟩⟩,⟨⟨(R u24 Z1111 24),(R Z5116 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1996,(R Z5821 u103 103),Z1996,Z1996⟩,⟨(R (R Z2837 u103 103) u127 127),Z6692,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z3874,(R Z7524 u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4028 u72 72),Z7580,(R u65 Z30 65)⟩,⟨Z1192,(R Z5163 u78 78),Z1192,Z1192⟩,⟨Z2070,(R (R Z5849 u63 63) u127 127),Z2070,Z2070⟩,⟨(R u24 Z2859 24),Z6740,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4442,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1388,Z5420,Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z6070,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u127 127),Z6906,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z555,(R (R Z4728 u63 63) u127 127),Z555,Z555⟩,⟨(R u29 Z1505 29),Z5555,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z6258,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z7060,Z3325,Z3325⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4868 u72 72) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1857 100),(R (R Z5704 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2726 113),Z6548,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3684,Z7307,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u78 78),Z7710,(R u65 Z68 65)⟩,⟨(R u24 Z1211 24),(R (R (R Z5189 u63 63) u78 78) u127 127),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2152,(R (R Z5871 u63 63) u127 127),Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z6771,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,Z4544,Z343,Z343⟩,⟨Z1412,(R Z5456 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6114,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3062,Z6926,Z3062,Z3062⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1567 29),Z5582,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z6362,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3399,Z7120,Z3399,Z3399⟩⟩,⟨⟨(R u20 Z992 20),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1936,(R (R Z5737 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2768,(R Z6604 u108 108),Z2768,Z2768⟩,⟨Z3758,(R Z7355 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4196,(R Z7797 u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),Z5240,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z5990,Z2197,Z2197⟩,⟨Z2975,Z6815,Z2975,Z2975⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4620 u63 63) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1446,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1446,Z1446⟩,⟨Z2382,Z6152,Z2382,Z2382⟩,⟨(R Z3100 u128 128),Z6982,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4809 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5622,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6420,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3467,Z7175,Z3467,Z3467⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1968,(R (R Z5806 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2784,Z6656,Z2784,Z2784⟩,⟨Z3824,Z7493,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4340 u103 103),Z7835,(R u65 Z227 65)⟩,⟨Z1345,(R (R Z5284 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2245,Z6022,Z2245,Z2245⟩,⟨Z2994,Z6860,Z2994,Z2994⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4672 u63 63) u127 127),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1488 93),Z5510,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6202,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3209,Z7014,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4831 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1763,Z5658,Z1763,Z1763⟩,⟨(R u20 Z2646 20),Z6504,(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3633,Z7243,Z3633,Z3633⟩⟩,⟨⟨Z1131,(R Z5122 u78 78),Z1131,Z1131⟩,⟨Z2030,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2030,Z2030⟩,⟨Z2841,Z6714,Z2841,Z2841⟩,⟨Z3879,(R Z7532 u108 108),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30668 ok30668)
