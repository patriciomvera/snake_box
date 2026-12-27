import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s32518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864780748316999696) (lf 57349) (lf 57349)) (node (lf 53328528793617) (lf 9297978751853001097240) (lf 53328528793617) (lf 53328528793617)) (node (lf 11953940561512599404548) (lf 738675560167014408) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1135037413527748780) (lf 1153056753664835592) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13356032135) (lf 878296495940796446) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 117659824472116) (lf 11745452171) (lf 11745452171)) (node (lf 15034056848) (lf 1098963530759962638) (lf 15034056848) (lf 15034056848)) (node (lf 2072827) (lf 1062931982679539734) (lf 2072827) (lf 2072827))) (node (node (lf 96216999387275) (lf 1008911880586788928) (lf 96216999387275) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 9298023791147809767454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728715) (lf 1044925283906158628) (lf 1728715) (lf 1728715)) (node (lf 3244321) (lf 9076870031144286797860) (lf 3244321) (lf 3244321))) (node (node (lf 47830836371475) (lf 6641611572038928285712) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056381) (lf 7822230230848925761582) (lf 2056381) (lf 2056381)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549)) (lf 3391835))) (node (node (node (lf 1204363) (lf 92369177567256) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 98966650126366) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277897) (lf 1130534357481406472) (lf 13356277897) (lf 13356277897)) (node (lf 62129722695729) (lf 1044912086343614476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268778629) (lf 95668787241006) (lf 10268778629) (lf 10268778629)) (node (lf 1062944631225090188) (lf 123158187999296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470319253) (lf 1130531059751780372) (lf 134704470319253) (lf 134704470319253)) (node (lf 210014103650366) (lf 9076861016248450646038) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143082831881) (lf 123156241973344) (lf 18143082831881) (lf 18143082831881)) (node (lf 9002857884217955877012) (lf 94569274916908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353237) (lf 1062940781927301158) (lf 16980353237) (lf 16980353237)) (node (lf 3522863) (lf 1099005860212703280) (lf 3522863) (lf 3522863))) (node (node (lf 100615985488007) (lf 9298077826646756917264) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 8264961099116549947444) (lf 8389107765) (lf 8389107765)) (node (lf 7449927719) (lf 1130537662861443182) (lf 7449927719) (lf 7449927719)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 11544059948) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 1376334) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053954476615417994) (lf 137998104920076) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389566549) (lf 1098956382188863502) (lf 8389566549) (lf 8389566549))) (node (node (lf 7453250302387237781643) (lf 918841537910636588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 14227996756) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804116164807) (lf 1062934734277804054) (lf 135804116164807) (lf 135804116164807)) (node (lf 3350935) (lf 108856349163552) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 98965710602256) (lf 1543675923) (lf 1543675923)) (node (lf 16577454263) (lf 1008911880922333248) (lf 16577454263) (lf 16577454263)) (node (lf 1843297) (lf 134150821412912) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 9076861061328427384936) (lf 3506491) (lf 3506491))) (node (node (lf 1677910025) (lf 10201186328) (lf 1677910025) (lf 1677910025)) (node (lf 4228243487) (lf 963870383332311094) (lf 4228243487) (lf 4228243487)) (node (lf 7584161895) (lf 639585916024897544) (lf 7584161895) (lf 7584161895)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 1597518) (lf 4764803079) (lf 4764803079)) (node (lf 11342766245) (lf 138550008840236) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 698139315632504846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974935) (lf 1153003977911222292) (lf 974935) (lf 974935))) (node (node (lf 7527046280383705464964) (lf 819754099167117364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 1134999475678314526) (lf 62125695672337) (lf 62125695672337)) (node (lf 794709) (lf 129752774836256) (lf 794709) (lf 794709)) (node (lf 3260685) (lf 1071984262045827104) (lf 3260685) (lf 3260685))) (node (node (lf 117110136283283) (lf 783718703803252752) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953395353) (lf 810742498443296812) (lf 12953395353) (lf 12953395353)) (node (lf 1892515) (lf 1107993270875504708) (lf 1892515) (lf 1892515)) (lf 3211591)) (node (node (lf 1269899) (lf 954855490180513816) (lf 1269899) (lf 1269899)) (node (lf 1441187618913386528) (lf 123152819290190) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 68727060930605) (lf 1107960283042938888) (lf 68727060930605) (lf 68727060930605)) (lf 734170311808974864)))) (node (node (node (node (lf 548871) (lf 107212048023568) (lf 548871) (lf 548871)) (node (lf 53330676293657) (lf 864774698855563288) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295801989) (lf 85221278351368) (lf 14295801989) (lf 14295801989)) (node (lf 7584210991) (lf 8781289767206029213708) (lf 7584210991) (lf 7584210991))) (node (node (lf 9739988966106397196292) (lf 878307491057238046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 85222083526676) (lf 14295916691) (lf 14295916691)) (node (lf 1711436585663037500) (lf 140747554947094) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 96217938911371) (lf 1135012667535679552) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716799950764785684) (lf 954849988058923038) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1663131) (lf 1098968479434702884) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 140748628820006) (lf 3309861) (lf 3309861))) (node (node (lf 84022336846697872777953286) (lf 7822203192758487072784) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2056383) (lf 8264961095818015064110) (lf 2056383) (lf 2056383)) (node (lf 15638241445) (lf 1130537662458789992) (lf 15638241445) (lf 15638241445)) (lf 3375457))) (node (node (node (lf 1597587) (lf 810737553325326360) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 10603839518) (lf 99517413531813) (lf 99517413531813)) (node (lf 1908933) (lf 1130538755527983112) (lf 1908933) (lf 1908933)) (node (lf 1657386792527921200) (lf 1107962482066325516) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11342585993) (lf 100066833752118) (lf 11342585993) (lf 11342585993)) (node (lf 1433647) (lf 116561923440716) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 1130534358286712852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249042624) (lf 1153055655092715542) (lf 17249042624) (lf 17249042624))) (node (node (lf 26939175837705) (lf 756688309945827344) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638307581975) (lf 1135001675372658732) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338127) (lf 1130537658029604902) (lf 6510338127) (lf 6510338127)) (node (lf 3309873) (lf 140753326932016) (lf 3309873) (lf 3309873))) (node (node (lf 6715326495144419672198) (lf 1134986279256702992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980123837) (lf 8265060178308352278580) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 1130538762775740532) (lf 16040927463) (lf 16040927463)) (lf 3244397))) (node (node (node (lf 13221568645) (lf 13087653934) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 1376368) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249124504285601153092) (lf 1130512367516958732) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104664576213) (lf 1153012773601722382) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9887652990688889487364) (lf 1008900885470511148) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071952929991475342) (lf 138552827412566) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1108007568553951430) (lf 1130537656955863062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3514795) (lf 134148203610144) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 9664315408) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 116559507750996) (lf 135801968418967) (lf 135801968418967)) (node (lf 17248821469) (lf 17181138992) (lf 17248821469) (lf 17248821469)) (node (lf 3408193) (lf 1153056760107286632) (lf 3408193) (lf 3408193))) (node (node (lf 2214797321) (lf 10201464856) (lf 2214797321) (lf 2214797321)) (node (lf 12953575599) (lf 918839884616663104) (lf 12953575599) (lf 12953575599)) (node (lf 128108541542568) (lf 8781289765007005958152) (lf 128108541542568) (lf 128108541542568)) (lf 3441021))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (node (lf 15637749927) (lf 112161863598126) (lf 15637749927) (lf 15637749927)) (node (lf 52232104501263) (lf 747682759824424974) (lf 52232104501263) (lf 52232104501263)) (node (lf 135805995245751) (lf 140747420729364) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171471) (lf 1135006073083625524) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795126800) (lf 9297933719155262193694) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 778333) (lf 134150821412896) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 1071986461069115424) (lf 3457297) (lf 3457297))) (node (node (lf 117110136283269) (lf 92368641048592) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565331456152) (lf 8264961094718503436332) (lf 105565331456152) (lf 105565331456152)) (node (lf 1990851) (lf 1130531063107223622) (lf 1990851) (lf 1990851)) (lf 3342663)) (node (node (lf 86441664369572614550798350) (lf 7084324427007554584600) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 565315) (lf 1135023662652325972) (lf 565315) (lf 565315)) (node (lf 139104127639757) (lf 1062924286098276360) (lf 139104127639757) (lf 139104127639757)) (lf 9664225296)))) (node (node (node (node (lf 1138821) (lf 107212048302096) (lf 1138821) (lf 1138821)) (node (lf 87046201075363972919787536) (lf 83570400542744) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 891797947497889800) (lf 1630279) (lf 1630279)) (node (lf 131407344877742) (lf 738667307118886924) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1188963496839159812) (lf 963877533244899358) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 59926672416805) (lf 117659958689846) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 141304224719037) (lf 891795194289455126) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 783705509597364358) (lf 112163273179212) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573461) (lf 1134993975838097438) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321741) (lf 91269867372582) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 1153052357631524902) (lf 3227943) (lf 3227943))) (node (node (lf 118207768879251) (lf 9297969740255699828752) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 864786793483468846) (lf 2056363) (lf 2056363)) (node (lf 16443547845) (lf 1071986464089030764) (lf 16443547845) (lf 16443547845)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 954870333587488792) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 10604118046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127556637982856) (lf 1130484879725854732) (lf 127556637982856) (lf 127556637982856)) (node (lf 16443662515) (lf 1153056753933271052) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 11275624560) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060943) (lf 138552156323916) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269653250196) (lf 738675561106538518) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304157438144) (lf 1062939679260966944) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10035244966473436872712) (lf 7084234350616960499728) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11437512784544503578646) (lf 954858789789138990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778327) (lf 107762541953072) (lf 778327) (lf 778327)) (node (lf 3424565) (lf 140753863868464) (lf 3424565) (lf 3424565))) (node (node (lf 7896026205551489900678) (lf 86871619387416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564735) (lf 8265105214304626065460) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 5534653800828964536328) (lf 16577847527) (lf 16577847527)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774343) (lf 100067101294636) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124504285601103884) (lf 1130533258238197772) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104664461493) (lf 1107963581577953294) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95117487743115) (lf 819750800632234030) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416622125) (lf 774711505488019486) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553853078) (lf 137999849668640) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 1107993268392067104) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 9664593936) (lf 1220629) (lf 1220629)) (node (lf 12282405033) (lf 138549740404848) (lf 12282405033) (lf 12282405033)) (node (lf 1892581) (lf 1044942876092203076) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1153055660864077932) (lf 3547567) (lf 3547567))) (node (node (lf 10268876937) (lf 6420178589958019465240) (lf 10268876937) (lf 10268876937)) (node (lf 12819226783) (lf 8265105220901695832128) (lf 12819226783) (lf 12819226783)) (node (lf 15906726091) (lf 666607513789169672) (lf 15906726091) (lf 15906726091)) (lf 3359103))) (node (node (node (lf 10134560903) (lf 1335408) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 123156980039726) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920480632667160590) (lf 882790748645785614) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 135805928128694) (lf 1107966880112836628) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 43432789794827) (lf 1008906383028650038) (lf 43432789794827) (lf 43432789794827)) (node (lf 3691405331) (lf 7822230222052832739358) (lf 3691405331) (lf 3691405331)) (node (lf 12765570287955020955674) (lf 17181138976) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3277079) (lf 1099009158747635744) (lf 3277079) (lf 3277079))) (node (node (lf 7822230218758660702340) (lf 6420241635954756255760) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499755) (lf 1008900880974069804) (lf 499755) (lf 499755)) (node (lf 7315726437) (lf 1130534361642156102) (lf 7315726437) (lf 7315726437)) (lf 3490125)) (node (node (lf 999886538786652302) (lf 7084333434206809341976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 1130480481410842632) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 140746615554056) (lf 139104127590573) (lf 139104127590573)) (lf 107213659176976)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 1134990677303492632) (lf 1368227) (lf 1368227)) (node (lf 14430036103) (lf 1062934733338279944) (lf 14430036103) (lf 14430036103)) (node (lf 131407344877742) (lf 1071933684510359564) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84122371432581) (lf 1134993975838007326) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 112163071557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704818709) (lf 1130511268542185492) (lf 5704818709) (lf 5704818709)) (node (lf 9335178535360133824700) (lf 1153029266813255702) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1187857) (lf 10939662414) (lf 1187857) (lf 1187857)) (node (lf 16443154597) (lf 1134993975838375966) (lf 16443154597) (lf 16443154597)) (node (lf 8389369933) (lf 891803996086911014) (lf 8389369933) (lf 8389369933)) (node (lf 3359023) (lf 1098986069003108400) (lf 3359023) (lf 3359023))) (node (node (lf 118209782161559) (lf 864770300809052176) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575925) (lf 7896161322331974303790) (lf 4362575925) (lf 4362575925)) (node (lf 7449944167) (lf 1108015258624950299) (lf 7449944167) (lf 7449944167)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 10603749406) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 12080971828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 738675560435449868) (lf 5302214667) (lf 5302214667)) (node (lf 9224480056519836713138) (lf 9076473702282449567758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 917582) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839052823) (lf 1130511268676403222) (lf 5839052823) (lf 5839052823)) (node (lf 3219847) (lf 1071947978161569824) (lf 3219847) (lf 3219847))) (node (node (lf 9731956873) (lf 86871082516496) (lf 9731956873) (lf 9731956873)) (node (lf 12282388631) (lf 1135006073419169844) (lf 12282388631) (lf 12282388631)) (node (lf 778271) (lf 129752774836272) (lf 778271) (lf 778271)) (node (lf 3522871) (lf 9076861042636729712710) (lf 3522871) (lf 3522871))) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 7896125297933001785398) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 8707493781512778776584) (lf 16577781927) (lf 16577781927)) (lf 3252619))) (node (node (node (lf 1105927) (lf 13690830915) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447522) (lf 116559775957036) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758931085) (lf 1130537656284774412) (lf 13758931085) (lf 13758931085)) (node (lf 1135041812513849524) (lf 9076870019049658892302) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 112711552868493) (lf 95668451278894) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446959) (lf 92369580572702) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167513) (lf 138001863180320) (lf 5839167513) (lf 5839167513)) (node (lf 3457291) (lf 1071965570347876384) (lf 3457291) (lf 3457291))) (node (node (lf 83418980840614172431630340) (lf 7084261372214724771856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282306713) (lf 783720900679024684) (lf 12282306713) (lf 12282306713)) (node (lf 1876131) (lf 1071964473856475204) (lf 1876131) (lf 1876131)) (lf 3260741)) (node (node (lf 221203) (lf 7895918115857467949080) (lf 221203) (lf 221203)) (node (lf 1441187619047702576) (lf 1008918474234003532) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9224444023324234301610) (lf 74770012176392) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473791))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 105565196386356) (lf 3154485291) (lf 3154485291)) (node (lf 1843405) (lf 1130531059349127182) (lf 1843405) (lf 1843405)) (node (lf 974965) (lf 82466593570838) (lf 974965) (lf 974965))) (node (node (lf 43433863667727) (lf 918841539252813888) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 1810587) (lf 137999715532836) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 140753998102560) (lf 3473695) (lf 3473695))) (node (node (lf 17044108140563) (lf 774698305979777040) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564861) (lf 963864885774172204) (lf 1564861) (lf 1564861)) (node (lf 7315693637) (lf 1130538759688732742) (lf 7315693637) (lf 7315693637)) (lf 3490127)) (node (node (lf 18144022437905) (lf 810731501045317656) (lf 18144022437905) (lf 18144022437905)) (node (lf 1613893) (lf 698140414741495816) (lf 1613893) (lf 1613893)) (node (lf 1135037413930598572) (lf 1153051256106614792) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 810737552788455440))))) (node (node (node (node (node (lf 90117) (lf 878307490117713936) (lf 90117) (lf 90117)) (node (lf 53330676293663) (lf 7527136356769936703512) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953940565910645915652) (lf 1130493675550572552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 5534662810227242549260) (lf 1957999) (lf 1957999))) (node (node (lf 7305658333200028598407) (lf 783715955963707422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 123157382692916) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 1107970730014720014) (lf 5839167571) (lf 5839167571)) (node (lf 2056435) (lf 1071939182068498454) (lf 2056435) (lf 2056435))) (node (node (lf 87420906365063) (lf 105564055928896) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 8265060166213724373022) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 1062939682415673380) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 1153052357497307172) (lf 3178789) (lf 3178789))) (node (node (lf 47832446984211) (lf 7084333429808762830864) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564851) (lf 8264952088618760306734) (lf 1564851) (lf 1564851)) (node (lf 15906709733) (lf 1071984265065775208) (lf 15906709733) (lf 15906709733)) (lf 3473755))) (node (node (node (lf 1335435) (lf 92369916723224) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 100066161770526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1908935) (lf 1098963530357309448) (lf 1908935) (lf 1908935)) (node (lf 1657386792662171752) (lf 1062926485121531916) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11342520453) (lf 98967322124340) (lf 11342520453) (lf 11342520453)) (node (lf 1062952877763674252) (lf 12885819456) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510330671253) (lf 1062934734143586324) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720439936224313406) (lf 1153051257046138902) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 26939175854089) (lf 138549404860528) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 963864889532268588) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 1130533259983028262) (lf 16980353229) (lf 16980353229)) (node (lf 3178801) (lf 1108013059601662000) (lf 3178801) (lf 3178801))) (node (node (lf 118208171532423) (lf 954842291477528592) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 7527136372163099492404) (lf 8389107757) (lf 8389107757)) (node (lf 7986798663) (lf 1108016360619688046) (lf 7986798663) (lf 7986798663)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 13087637548) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 14228455508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 882790748511567884) (lf 1679437) (lf 1679437)) (node (lf 8389566517) (lf 1107963581577822222) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 94568939372588) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 138552693194836) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 1071941933532561430) (lf 135804116164759) (lf 135804116164759)) (node (lf 3416479) (lf 127550328537120) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (node (lf 12282290327) (lf 105564391473216) (lf 12282290327) (lf 12282290327)) (node (lf 6510321697) (lf 138005084799024) (lf 6510321697) (lf 6510321697)) (node (lf 3522875) (lf 1153051262549065832) (lf 3522875) (lf 3522875))) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (node (lf 516143) (lf 1008906379606097974) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 6124958618387998687240) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3375485))) (node (node (node (lf 1543626759) (lf 14228414548) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 98967723868206) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 698140415144149006) (lf 61028197556295) (lf 61028197556295)) (node (lf 974903) (lf 1062930883167911956) (lf 974903) (lf 974903))) (node (node (lf 918828891648401546) (lf 98966985883700) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62126769446929) (lf 7527046288075924013086) (lf 62126769446929) (lf 62126769446929)) (node (lf 696345) (lf 138004547862560) (lf 696345) (lf 696345)) (node (lf 3293453) (lf 1099005860212703264) (lf 3293453) (lf 3293453))) (node (node (lf 99516071190661) (lf 810740301567524880) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565331554472) (lf 9297969755648862617644) (lf 105565331554472) (lf 105565331554472)) (node (lf 1990891) (lf 1130538759554515012) (lf 1990891) (lf 1990891)) (lf 3227975)) (node (node (lf 1302559) (lf 1008898685709058072) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 1135030259721961550) (lf 17248559295) (lf 17248559295)) (node (lf 62129722466349) (lf 140746615422984) (lf 62129722466349) (lf 62129722466349)) (lf 684626312694005776)))) (node (node (node (node (lf 155659) (lf 963877532305375248) (lf 155659) (lf 155659)) (node (lf 53330676293649) (lf 9298023787849274884120) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369543813) (lf 137997836484616) (lf 15369543813) (lf 15369543813)) (node (lf 62129856700463) (lf 666609712812425228) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1188959098322862084) (lf 918841536971112478) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 16309215443) (lf 137998641659924) (lf 16309215443) (lf 16309215443)) (node (lf 1711436585662906428) (lf 1153011674626949142) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 96217938911367) (lf 1135014321366990912) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170917) (lf 963857187447881758) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956932425629850) (lf 1107975678689460260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326245) (lf 8560181054193896308774) (lf 3326245) (lf 3326245))) (node (node (lf 84023517438318590189256710) (lf 783705507516235792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466539) (lf 864786791201767470) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 1108013062084804712) (lf 16443613413) (lf 16443613413)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 819744752580083736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 116558836432926) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613961) (lf 140747891343368) (lf 1613961) (lf 1613961)) (node (lf 7986913395) (lf 9003074034455920082956) (lf 7986913395) (lf 7986913395))) (node (node (lf 11342651529) (lf 107214598897718) (lf 11342651529) (lf 11342651529)) (node (lf 26941189349415) (lf 117661435084876) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269653364884) (lf 1130537656821645332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304157438144) (lf 1153056754604359702) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 26940249612301) (lf 6346364587667236257808) (lf 26940249612301) (lf 26940249612301)) (node (lf 65425170161703) (lf 864786797241565230) (lf 65425170161703) (lf 65425170161703)) (node (lf 794719) (lf 1107976778201088038) (lf 794719) (lf 794719)) (node (lf 3326257) (lf 1108016358136594480) (lf 3326257) (lf 3326257))) (node (node (lf 7895918115861830975622) (lf 9298113855443775946768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 918833287546896436) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 140754334679156) (lf 16577798375) (lf 16577798375)) (lf 3309933))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 16912810108) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249052438445024641036) (lf 1044920335097200652) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104664576181) (lf 891790796242944014) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887797105876965343236) (lf 94568939651116) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260750) (lf 15033303136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 90170355646496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3547567) (lf 135247849455648) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 116557896908816) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 1135023665605214292) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589668572) (lf 17181925424) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473729) (lf 9076870070726705397868) (lf 3473729) (lf 3473729))) (node (node (lf 84122774184073) (lf 138548666662936) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 963875879145553984) (lf 12953575583) (lf 12953575583)) (node (lf 7449976939) (lf 9002650693891923230728) (lf 7449976939) (lf 7449976939)) (lf 3473789))) (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402121) (lf 11677581358) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197523471) (lf 1130494775464869902) (lf 61028197523471) (lf 61028197523471)) (node (lf 135805189939383) (lf 1153011674492731412) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 25840603766799) (lf 100066497511478) (lf 25840603766799) (lf 25840603766799)) (node (lf 11216124835161333678096) (lf 7895990176750040891422) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 761931) (lf 138005084799008) (lf 761931) (lf 761931)) (node (lf 3490065) (lf 1099008059235991584) (lf 3490065) (lf 3490065))) (node (node (lf 810731505810817156) (lf 963862688898400272) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565197238424) (lf 918828887218683948) (lf 105565197238424) (lf 105565197238424)) (node (lf 1990819) (lf 1062958374113345606) (lf 1990819) (lf 1990819)) (lf 3375437)) (node (node (lf 86441664369572064459407374) (lf 774702704026288152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 1008923971792142422) (lf 581699) (lf 581699)) (node (lf 139104127639725) (lf 1071931485487235080) (lf 139104127639725) (lf 139104127639725)) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 1134996725959720976) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 1134990677303214104) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 1130512367248523272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407344877742) (lf 76969035431948) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9731907719) (lf 86868935335966) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416781) (lf 123157516910646) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933445) (lf 85222083657748) (lf 5704933445) (lf 5704933445)) (node (lf 141304224653533) (lf 1071939182068629526) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 783713206245908618) (lf 1135019267223158860) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685058213) (lf 9298113863140357341214) (lf 12685058213) (lf 12685058213)) (node (lf 8389402717) (lf 137999849750566) (lf 8389402717) (lf 8389402717)) (node (lf 3309863) (lf 9076897053841562697766) (lf 3309863) (lf 3309863))) (node (node (lf 87421443301511) (lf 819734302253563920) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056347) (lf 963865983540903982) (lf 2056347) (lf 2056347)) (node (lf 16443547813) (lf 1130534364192292972) (lf 16443547813) (lf 16443547813)) (lf 3162467))) (node (node (node (lf 2483101701) (lf 963877532842246168) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 138549069316126) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 698140415009931276) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 675618011578810382) (lf 16577880275) (lf 16577880275))) (node (node (lf 80396297311661228071944203) (lf 138549740724348) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 25841409253391) (lf 14227767374) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 747682760361295894) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1107975676205760544) (lf 3162371) (lf 3162371))) (node (node (lf 10035244966473436856328) (lf 684626313432203280) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 11437512780695877238806) (lf 1008901985317683246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054815) (lf 108862053597232) (lf 6376054815) (lf 6376054815)) (node (lf 3359031) (lf 140753998102576) (lf 3359031) (lf 3359031))) (node (node (lf 7896026205551422750854) (lf 11275534360) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 1135006070466281524) (lf 4362592311) (lf 4362592311)) (node (lf 16040911047) (lf 630578716770140168) (lf 16040911047) (lf 16040911047)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 105564659515436) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980293) (lf 1071941932861472780) (lf 13758980293) (lf 13758980293)) (node (lf 139104664330421) (lf 140747018207246) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112709673787531) (lf 864786796906020910) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189365777) (lf 783718704742776862) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798001593970114710) (lf 10402267168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 140750642249760) (lf 3227913) (lf 3227913))) (node (node (lf 29138736029715) (lf 138548129792016) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282405017) (lf 6641611587432091074604) (lf 12282405017) (lf 12282405017)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 9076897093423981297774) (lf 3178821) (lf 3178821))) (node (node (lf 84122707067016) (lf 7084261376612771282968) (lf 84122707067016) (lf 84122707067016)) (node (lf 864796144030826654) (lf 963875880890449984) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906726059) (lf 675614713043927048) (lf 15906726059) (lf 15906726059)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 917571) (lf 11208302727) (lf 11208302727)) (node (lf 15637749897) (lf 11677859886) (lf 15637749897) (lf 15637749897)) (node (lf 12322920488879339945998) (lf 1130511268139532302) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1112522164304265398) (lf 140747420860436) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 43433863536651) (lf 107214598438966) (lf 43433863536651) (lf 43433863536651)) (node (lf 7717969971) (lf 8264952079822667284510) (lf 7717969971) (lf 7717969971)) (node (lf 1827037) (lf 17181925408) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 1108016358136594464) (lf 3359007) (lf 3359007))) (node (node (lf 954862087049461892) (lf 6641602564839673528336) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516147) (lf 94565516820524) (lf 516147) (lf 516147)) (node (lf 7852597349) (lf 1098987171132375110) (lf 7852597349) (lf 7852597349)) (lf 3359055)) (node (node (lf 999903581552459926) (lf 783709903281045528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 698136016694919176) (lf 1630403) (lf 1630403)) (node (lf 130307497500845) (lf 1153030365385375752) (lf 130307497500845) (lf 130307497500845)) (lf 774708755769425936)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 11275583518) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 1130533257969762312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856946281) (lf 1098955282677235724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92918464454789) (lf 1135014319085289502) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739076749) (lf 12885540928) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852433429) (lf 891797948303196180) (lf 7852433429) (lf 7852433429)) (node (lf 210014640652382) (lf 9002902903167637831702) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 9346855575561) (lf 13087146062) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443154581) (lf 783720904437121068) (lf 16443154581) (lf 16443154581)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045)) (node (lf 3408175) (lf 1071965570347876400) (lf 3408175) (lf 3408175))) (node (node (lf 100615985488019) (lf 918813494055895056) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 963865985285799982) (lf 4362575917) (lf 4362575917)) (node (lf 7047274567) (lf 1108015261108060268) (lf 7047274567) (lf 7047274567)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 13087522846) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 12215189558) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 747682759690207244) (lf 15772262603) (lf 15772262603)) (node (lf 2007157) (lf 747675606019473422) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 819749701120606252) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 16912449614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7986667543) (lf 891797948437413910) (lf 7986667543) (lf 7986667543)) (node (lf 3227907) (lf 1098969576328445984) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 11275468816) (lf 9731940489) (lf 9731940489)) (node (lf 16577388723) (lf 963870387090407478) (lf 16577388723) (lf 16577388723)) (node (lf 15101321431) (lf 138004547862576) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 9076870049835984470086) (lf 3359035) (lf 3359035))) (node (node (lf 1677910037) (lf 100065759117336) (lf 1677910037) (lf 1677910037)) (node (lf 4228309039) (lf 8265060179407863906358) (lf 4228309039) (lf 4228309039)) (node (lf 15503777959) (lf 8781280757807751200776) (lf 15503777959) (lf 15503777959)) (lf 3424633))) (node (node (node (lf 1006706695) (lf 13691805772) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 117659287601196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611405) (lf 1107970729880502284) (lf 15906611405) (lf 15906611405)) (node (lf 1103514964915290292) (lf 1153052356020912142) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 112711552835717) (lf 107214061568046) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688721) (lf 963862689837924382) (lf 62125695688721) (lf 62125695688721)) (node (lf 794711) (lf 108862053597216) (lf 794711) (lf 794711)) (node (lf 3178765) (lf 1098987168514752544) (lf 3178765) (lf 3178765))) (node (node (lf 10182981059645284720644) (lf 7822131135164449013776) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12953493673) (lf 7084360466799689891884) (lf 12953493673) (lf 12953493673)) (node (lf 1925351) (lf 1130534361507938372) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 221195) (lf 711652311524687896) (lf 221195) (lf 221195)) (node (lf 1441187619047702560) (lf 9298167931624653324364) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1941613) (lf 1062924286098145288) (lf 1941613) (lf 1941613)) (lf 3506559))) (node (node (node (lf 13355835527) (lf 92369916772382) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 112162266251316) (lf 11745468587) (lf 11745468587)) (node (lf 1679505) (lf 1062934733740933134) (lf 1679505) (lf 1679505)) (node (lf 974953) (lf 882787994900365334) (lf 974953) (lf 974953))) (node (node (lf 81604190059559036492267526) (lf 105564055650368) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 864777995108745246) (lf 12282388627) (lf 12282388627)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 3490079) (lf 1098968476816900132) (lf 3490079) (lf 3490079))) (node (node (lf 30238650343447) (lf 8264916043329066860560) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 1008900882047959084) (lf 1548467) (lf 1548467)) (node (lf 7315693605) (lf 140750777180230) (lf 7315693605) (lf 7315693605)) (lf 3539279)) (node (node (lf 35736342749209) (lf 7896017195049270280216) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042086981) (lf 1130485978969063432) (lf 55531042086981) (lf 55531042086981)) (node (lf 1067481769849749676) (lf 9003083039456151584776) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 878300893047848976))))) (node (node (node (node (node (lf 155653) (lf 918841536031588368) (lf 155653) (lf 155653)) (node (lf 35736342700049) (lf 864774696573861912) (lf 35736342700049) (lf 35736342700049)) (node (lf 97926681115943859833552900) (lf 747682759421771784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584211047) (lf 639588115048153100) (lf 7584211047) (lf 7584211047))) (node (node (lf 1122313) (lf 878301993499017246) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 12080513076) (lf 15771984011) (lf 15771984011)) (node (lf 14430150867) (lf 140747891392526) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 1098960780235374614) (lf 2056427) (lf 2056427))) (node (node (lf 96216999387271) (lf 105560633008192) (lf 96216999387271) (lf 96216999387271)) (node (lf 29140480991253) (lf 918821192918990878) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728667) (lf 1130533259848810532) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 1153055656032239652) (lf 3195173) (lf 3195173))) (node (node (lf 30238650327047) (lf 7527055287578597376016) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564843) (lf 7084369475098456277038) (lf 1564843) (lf 1564843)) (node (lf 16443580645) (lf 1130534363923857512) (lf 16443580645) (lf 16443580645)) (lf 3490139))) (node (node (node (lf 1597579) (lf 92369177829400) (lf 1597579) (lf 1597579)) (node (lf 10773348927598900822020) (lf 105563719991326) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630345) (lf 1130537656016338952) (lf 1630345) (lf 1630345)) (node (lf 1657386792662171696) (lf 1071933684510490636) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 92919001391241) (lf 107214464679988) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709974640019669132) (lf 138551351017536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704470204565) (lf 1130533258775068692) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224555201) (lf 1153052356557783062) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 26940249612303) (lf 138551552344176) (lf 26940249612303) (lf 26940249612303)) (node (lf 30239992635415) (lf 1008900885806055468) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1071947981182058534) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 140753058463792) (lf 3211569) (lf 3211569))) (node (node (lf 118209782210711) (lf 1008885487811280912) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 864790089736650804) (lf 12953559221) (lf 12953559221)) (node (lf 7986798631) (lf 1130538762373087342) (lf 7986798631) (lf 7986798631)) (lf 3457387))) (node (node (node (lf 10000343173) (lf 11678277678) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 14362673238) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 1130511268005314572) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852564533) (lf 140747018076174) (lf 7852564533) (lf 7852564533))) (node (node (lf 42334217707533) (lf 107213927071788) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780147877691534) (lf 123159664394326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804653068487) (lf 1130534358420930582) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 129749620228128) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 16577388711) (lf 1008918477992099916) (lf 16577388711) (lf 16577388711)) (node (lf 1585320401457348640) (lf 135250333057072) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3350935) (lf 1153052362060709992) (lf 3350935) (lf 3350935))) (node (node (lf 2214797333) (lf 117657945423896) (lf 2214797333) (lf 2214797333)) (node (lf 516127) (lf 7896125303430559924288) (lf 516127) (lf 516127)) (node (lf 15638257833) (lf 7305550239107557474312) (lf 15638257833) (lf 15638257833)) (lf 3391869))) (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 100067235512366) (lf 128104447402149) (lf 128104447402149)) (node (lf 43435743043599) (lf 85221680873486) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 1098959680723746836) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891447050372) (lf 963869287243235380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 8264916051025648255006) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794649) (lf 130852286480416) (lf 794649) (lf 794649)) (node (lf 3162383) (lf 1108013059601661984) (lf 3162383) (lf 3162383))) (node (node (lf 117108257235077) (lf 819747500822282256) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565331554456) (lf 819749695416352812) (lf 105565331554456) (lf 105565331554456)) (node (lf 1925315) (lf 140750642962500) (lf 1925315) (lf 1925315)) (lf 3260743)) (node (node (lf 18144022421519) (lf 92369178198040) (lf 18144022421519) (lf 18144022421519)) (node (lf 17248559293) (lf 138546787516494) (lf 17248559293) (lf 17248559293)) (node (lf 68726792233005) (lf 1153011673687425032) (lf 68726792233005) (lf 68726792233005)) (lf 9663963152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89619862257680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808763408) (lf 954846689524039704) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111747289221) (lf 882790748243132424) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449731119) (lf 675616912067182604) (lf 7449731119) (lf 7449731119))) (node (node (lf 1188963496369373188) (lf 89620801503262) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538393350181) (lf 12214452278) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 738675560972320788) (lf 14430134419) (lf 14430134419)) (node (lf 1711436585126035516) (lf 9076545764274534137878) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 6420178585566483398790) (lf 112163272900684) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443154611) (lf 1008893184392675358) (lf 16443154611) (lf 16443154611)) (node (lf 1810525) (lf 1130538757407031332) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 9076689888258703278118) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 9297942718657935556624) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056371) (lf 7896071250339426730030) (lf 2056371) (lf 2056371)) (node (lf 15906676933) (lf 1130538761970434152) (lf 15906676933) (lf 15906676933)) (lf 3490145))) (node (node (node (lf 1089541) (lf 878301993096364056) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 117658348077086) (lf 125905692598437) (lf 125905692598437)) (node (lf 15637979273) (lf 698136016963354636) (lf 15637979273) (lf 15637979273)) (node (lf 16577896691) (lf 9076861010750892507148) (lf 16577896691) (lf 16577896691))) (node (node (lf 6198790635083801870468) (lf 13087604814) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189316623) (lf 123158993305676) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098995421161226388) (lf 85222217744406) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304157438144) (lf 90163174998048) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 26940249612297) (lf 6641512492847125954576) (lf 26940249612297) (lf 26940249612297)) (node (lf 65424633159703) (lf 918829992770109486) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 1130538757541249062) (lf 6510338079) (lf 6510338079)) (node (lf 3375413) (lf 140753461166128) (lf 3375413) (lf 3375413))) (node (node (lf 7896026205551489900690) (lf 1008885488885170192) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 15638257863) (lf 140753998405750) (lf 15638257863) (lf 15638257863)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 95669054717996) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249124496039062568972) (lf 1130531059214909452) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 134706483601589) (lf 1071934784022118414) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 81000834017446539126980612) (lf 107213927350316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 138553498501216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 137999715434528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 17180262432) (lf 3383707) (lf 3383707))) (node (node (lf 14161436819) (lf 117657408552976) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1008923975550238806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 891820488761327684) (lf 843877) (lf 843877)) (node (lf 3506497) (lf 1153052362329145452) (lf 3506497) (lf 3506497))) (node (node (lf 10268893333) (lf 756691609017630744) (lf 10268893333) (lf 10268893333)) (node (lf 12819292335) (lf 1008911876090347584) (lf 12819292335) (lf 12819292335)) (node (lf 13355938164705535279146) (lf 9076437670186895654920) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506557))) (node (node (node (lf 4765048839) (lf 15033172035) (lf 4765048839) (lf 4765048839)) (node (lf 11342749833) (lf 116559910174766) (lf 11342749833) (lf 11342749833)) (node (lf 12322920488879339946054) (lf 85221681004558) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 135805928259798) (lf 1071938082557001748) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 43432789811215) (lf 963870386754863158) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 778267) (lf 135247849324571) (lf 778267) (lf 778267)) (node (lf 3277077) (lf 1108015258624950304) (lf 3277077) (lf 3277077))) (node (node (lf 954846693886673028) (lf 92368641327120) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516157) (lf 8265060173910305767468) (lf 516157) (lf 516157)) (node (lf 8929278100447367282850) (lf 1130533262130511942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391821)) (node (node (lf 105014031999119) (lf 7895981166252251250712) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 1135030259722092640) (lf 614467) (lf 614467)) (node (lf 130307900154029) (lf 1098953083654111240) (lf 130307900154029) (lf 130307900154029)) (lf 878288798419763216)))) (node (node (node (node (lf 1335429) (lf 1135014318145765392) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 7896161310237346398232) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 1044920334828765192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040935598) (lf 891789696731185164) (lf 16040935598) (lf 16040935598))) (node (node (lf 10268778631) (lf 107212987826206) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 12214730806) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820741) (lf 137998641790996) (lf 6241820741) (lf 6241820741)) (node (lf 9445872513900345000124) (lf 1107967979624464406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 783713206245908614) (lf 1135019269370642508) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16443220149) (lf 1008893185466564638) (lf 16443220149) (lf 16443220149)) (node (lf 6241820749) (lf 882796796832153638) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 1153055656166457382) (lf 3326247) (lf 3326247))) (node (node (lf 100615985504407) (lf 9297978747454954586128) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224227824150015983770) (lf 1008901980485697582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15369543845) (lf 1099008061853302892) (lf 15369543845) (lf 15369543845)) (lf 3195235))) (node (node (node (lf 4630585349) (lf 1134996726496591896) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 11544100908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 85221546655756) (lf 5302231115) (lf 5302231115)) (node (lf 16577880243) (lf 675618012652552206) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 14362001486) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839151175) (lf 85222217875478) (lf 5839151175) (lf 5839151175)) (node (lf 3187075) (lf 140748494503968) (lf 3187075) (lf 3187075))) (node (node (lf 79724190736521) (lf 7822104113566684741648) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544503480342) (lf 95668786823214) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778319) (lf 127553751547952) (lf 778319) (lf 778319)) (node (lf 3408183) (lf 9076861041537218084932) (lf 3408183) (lf 3408183))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 864791189248278582) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 7305541231908302716936) (lf 16040911015) (lf 16040911015)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871693) (lf 1130534357749841932) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135041812513980628) (lf 9076689875064563744782) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 95117487743109) (lf 95668451000366) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688749) (lf 864783498035593246) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510272597) (lf 16844718112) (lf 6510272597) (lf 6510272597)) (node (lf 3293449) (lf 1044943972181000224) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 756691608480759824) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953510057) (lf 7527055302971760164908) (lf 12953510057) (lf 12953510057)) (node (lf 1990885) (lf 1062957274601717828) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 1153056760509939822) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 711652309242986520) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1008911877164236864) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 8781325793804024987656) (lf 16040943819) (lf 16040943819)) (lf 3408255))) (node (node (node (lf 13355786375) (lf 1597552) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 138550143057966) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12322920488879339913230) (lf 891797947900542990) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 135805122822326) (lf 9076861015148939018260) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 43432789794823) (lf 1135007172595253302) (lf 43432789794823) (lf 43432789794823)) (node (lf 12282405043) (lf 9297969747952281223198) (lf 12282405043) (lf 12282405043)) (node (lf 1810643) (lf 747687708499165220) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 140753461166112) (lf 3408159) (lf 3408159))) (node (node (lf 954862087250813060) (lf 7084324422609508073488) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 417835) (lf 1135001672419491884) (lf 417835) (lf 417835)) (node (lf 7047258181) (lf 1130537660177088582) (lf 7047258181) (lf 7047258181)) (lf 3408207)) (node (node (lf 999903581552459918) (lf 7895990173451506008088) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 698139315229851656) (lf 1663171) (lf 1663171)) (node (lf 139104127393965) (lf 8781695088973470040072) (lf 139104127393965) (lf 139104127393965)) (lf 878296495001272336)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 94568603549726) (lf 1466531) (lf 1466531)) (node (lf 1630405) (lf 1071931485487063048) (lf 1630405) (lf 1630405)) (node (lf 62129856946225) (lf 1107962482066194444) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731907717) (lf 94569275613228) (lf 9731907717) (lf 9731907717)) (node (lf 846771849111306380) (lf 116561118134336) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135043605) (lf 1130512368053829652) (lf 64327135043605) (lf 64327135043605)) (node (lf 210014640652350) (lf 1153030366324899862) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143082831885) (lf 138551552344142) (lf 18143082831885) (lf 18143082831885)) (node (lf 103915996881045) (lf 864785697729937452) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 1044926383417786406) (lf 16980386013) (lf 16980386013)) (node (lf 3457327) (lf 1107994367903711280) (lf 3457327) (lf 3457327))) (node (node (lf 118208171532435) (lf 8265060158517142978576) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 1008901981559586862) (lf 8389140541) (lf 8389140541)) (node (lf 7047274535) (lf 1130538762238869612) (lf 7047274535) (lf 7047274535)) (lf 3228009))) (node (node (node (lf 2483200005) (lf 1376419) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199943) (lf 12886278208) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758980235) (lf 1130494775330652172) (lf 13758980235) (lf 13758980235)) (node (lf 7852679253) (lf 78068547059726) (lf 7852679253) (lf 7852679253))) (node (node (lf 13624270987) (lf 864785697394393132) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 117661971955796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 47834326425623) (lf 1044920335768289302) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 1107976775717404704) (lf 3260675) (lf 3260675))) (node (node (lf 79724123619464) (lf 94567664025616) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819292327) (lf 1008906383364194358) (lf 12819292327) (lf 12819292327)) (node (lf 15101321375) (lf 130849266073627) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 1153052359779008582) (lf 3391803) (lf 3391803))) (node (node (lf 18143619768329) (lf 105563317338136) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309023) (lf 1008906378532208694) (lf 4228309023) (lf 4228309023)) (node (lf 9076870068535266164902) (lf 9002641686692668473352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251))) (node (node (node (lf 1543577607) (lf 1335374) (lf 1543577607) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 123156845821996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906480269) (lf 1130538755796418572) (lf 15906480269) (lf 15906480269)) (node (lf 1135041811574325428) (lf 1153056754067488782) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 774698310208405636) (lf 1135002774548742190) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605713) (lf 1008898686111711262) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510272537) (lf 127553751547936) (lf 6510272537) (lf 6510272537)) (node (lf 3195149) (lf 1107994367903711264) (lf 3195149) (lf 3195149))) (node (node (lf 99516071190675) (lf 8264852992934283558928) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953493657) (lf 7527082324569524437036) (lf 12953493657) (lf 12953493657)) (node (lf 1990887) (lf 1098986071620747332) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 1302683) (lf 783718704340123672) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779502624) (lf 1008923970718318670) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 62129722712141) (lf 1071931485487104008) (lf 62129722712141) (lf 62129722712141)) (lf 3539327))) (node (node (node (lf 11208417415) (lf 107213659291678) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 12080234548) (lf 11611234443) (lf 11611234443)) (node (lf 15101173905) (lf 1071941932995690510) (lf 15101173905) (lf 15101173905)) (node (lf 958569) (lf 891795194289324054) (lf 958569) (lf 958569))) (node (node (lf 81605370723237347941498886) (lf 105558351306816) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308953267) (lf 8265006123018195828766) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415)) (node (lf 3522847) (lf 140748494602276) (lf 3522847) (lf 3522847))) (node (node (lf 47830836387863) (lf 774698308261478416) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 9298167914032467279916) (lf 1548459) (lf 1548459)) (node (lf 7852564549) (lf 140754334302278) (lf 7852564549) (lf 7852564549)) (lf 3211609)) (node (node (lf 53328528793625) (lf 7084369463003828371480) (lf 53328528793625) (lf 53328528793625)) (node (lf 46734412128261) (lf 85221278220296) (lf 46734412128261) (lf 46734412128261)) (node (lf 1135037413930401964) (lf 9076870015751124008968) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 819744752043212816))))) (node (node (node (node (node (lf 90119) (lf 79170072240144) (lf 90119) (lf 90119)) (node (lf 53328528744465) (lf 7822284261949826400280) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295867589) (lf 1130494775062216712) (lf 14295867589) (lf 14295867589)) (node (lf 7584211023) (lf 7305550241306580729868) (lf 7584211023) (lf 7584211023))) (node (node (lf 9739988966106397196292) (lf 864780749256523806) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 138550545711156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309199059) (lf 698140415546802196) (lf 16309199059) (lf 16309199059)) (node (lf 2072701) (lf 1107967979624333334) (lf 2072701) (lf 2072701))) (node (node (lf 96217938927759) (lf 107215269527616) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 9298077834343338311710) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 1071946881670430756) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 1107976775717486630) (lf 3227941) (lf 3227941))) (node (node (lf 47832447049751) (lf 783705505234534416) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 7896026214343152943150) (lf 1564827) (lf 1564827)) (node (lf 15638241477) (lf 1099005862830047336) (lf 15638241477) (lf 15638241477)) (lf 3318163))) (node (node (node (lf 1335443) (lf 774708756306296856) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 112160789856286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637995657) (lf 1107970729612066824) (lf 15637995657) (lf 15637995657)) (node (lf 1657386792662138928) (lf 1098955282677366796) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10268844169) (lf 100066832859171) (lf 10268844169) (lf 10268844169)) (node (lf 1062952877763625100) (lf 13690847308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653364932) (lf 1071941933398343700) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249042656) (lf 9076897045045469675542) (lf 17249042656) (lf 17249042656))) (node (node (lf 18143082815497) (lf 83572547584016) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424633258007) (lf 94569275195436) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338135) (lf 1098969578946330662) (lf 6510338135) (lf 6510338135)) (node (lf 3244337) (lf 1108015258624950320) (lf 3244337) (lf 3244337))) (node (node (lf 118209782145159) (lf 79172354031632) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 140753461534830) (lf 6912794663) (lf 6912794663)) (lf 3195245))) (node (node (node (lf 11074084997) (lf 11677491246) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 15033761888) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 891797947766325260) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852433461) (lf 747675606690611214) (lf 7852433461) (lf 7852433461))) (node (node (lf 42334217674757) (lf 963864889196724268) (lf 42334217674757) (lf 42334217674757)) (node (lf 1071961176664260774) (lf 14362214486) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116066455) (lf 1098963531296833558) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 130849266073632) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 112159850332176) (lf 14161191059) (lf 14161191059)) (node (lf 16577388695) (lf 1135019267558703180) (lf 16577388695) (lf 16577388695)) (node (lf 17248821471) (lf 138005219033136) (lf 17248821471) (lf 17248821471)) (node (lf 3375425) (lf 1153055660595642472) (lf 3375425) (lf 3375425))) (node (node (lf 1677893641) (lf 123155503644696) (lf 1677893641) (lf 1677893641)) (node (lf 12953575607) (lf 8265060184905422045248) (lf 12953575607) (lf 12953575607)) (node (lf 15638241449) (lf 8559928836122088685576) (lf 15638241449) (lf 15638241449)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 14362001475) (lf 4764852231) (lf 4764852231)) (node (lf 11342766217) (lf 105564793733166) (lf 11342766217) (lf 11342766217)) (node (lf 61029271330887) (lf 738675560569667598) (lf 61029271330887) (lf 61029271330887)) (node (lf 7986667575) (lf 1107966880112705556) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891648401540) (lf 98966986162228) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124835161333678124) (lf 774706004842872862) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1549291054145634328) (lf 138004682096672) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3244303) (lf 140753058463776) (lf 3244303) (lf 3244303))) (node (node (lf 117110136316053) (lf 864783497096069136) (lf 117110136316053) (lf 117110136316053)) (node (lf 100067639099544) (lf 7896026213243641315372) (lf 100067639099544) (lf 100067639099544)) (node (lf 1925283) (lf 1044943975603830854) (lf 1925283) (lf 1925283)) (lf 3293511)) (node (node (lf 86441664369572614550798358) (lf 6420241640352802766872) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140750441922748) (lf 9298122900026426048596) (lf 140750441922748) (lf 140750441922748)) (node (lf 110016382146554406048989228) (lf 1044909887320358920) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 79172353941520) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884619280) (lf 963853888912998424) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172895966150788) (lf 1130511267736879112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040935654) (lf 1153003977374351372) (lf 16040935654) (lf 16040935654))) (node (node (lf 1188963496839159814) (lf 107212987547678) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929188018558074372242) (lf 747682760227078164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141304224719085) (lf 1153012774138593302) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 711647915559436422) (lf 112161125695564) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573477) (lf 86868935426078) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321749) (lf 140748495478820) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 9076861025044543668262) (lf 3211559) (lf 3211559))) (node (node (lf 87421443301523) (lf 7822230214356251344912) (lf 87421443301523) (lf 87421443301523)) (node (lf 1400987) (lf 8265006131814288850990) (lf 1400987) (lf 1400987)) (node (lf 15906676901) (lf 140753058881640) (lf 15906676901) (lf 15906676901)) (lf 3514795))) (node (node (node (lf 872488965) (lf 954852741401444376) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 123155906297886) (lf 99517413499013) (lf 99517413499013)) (node (lf 1908873) (lf 698139315498287116) (lf 1908873) (lf 1908873)) (node (lf 16443662547) (lf 1153052355886694412) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 117660831776854) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 13691125836) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002017000365523092) (lf 137998775877654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248813248) (lf 891802890870751264) (lf 17248813248) (lf 17248813248))) (node (node (lf 10035244966473436872716) (lf 6715299469142098378768) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 11437512784544503578662) (lf 95668786544686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054863) (lf 140748629696550) (lf 6376054863) (lf 6376054863)) (node (lf 3391797) (lf 1108019656671526960) (lf 3391797) (lf 3391797))) (node (node (lf 7896026202252887867526) (lf 1134986279256981520) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091053) (lf 1008905279020580916) (lf 16980091053) (lf 16980091053)) (node (lf 15638257831) (lf 5239505895649074839560) (lf 15638257831) (lf 15638257831)) (lf 3375473))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 98967589650476) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124504285601153036) (lf 1062934733606715404) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104664461525) (lf 1098956382188994574) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9887797121270329483268) (lf 1135001675037114412) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 16912449648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108003719927611542) (lf 91269867290656) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 891820483057057824) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953510069) (lf 117659019378774) (lf 12953510069) (lf 12953510069)) (node (lf 106994141370981130044981282) (lf 1130512371275055172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 9076897092324469669996) (lf 3522881) (lf 3522881))) (node (node (lf 10268893321) (lf 6346391613663047041048) (lf 10268893321) (lf 10268893321)) (node (lf 12819292319) (lf 105560633098304) (lf 12819292319) (lf 12819292319)) (node (lf 16040960235) (lf 5534689829625983565832) (lf 16040960235) (lf 16040960235)) (lf 3539325))) (node (node (node (lf 9597689991) (lf 15033983072) (lf 9597689991) (lf 9597689991)) (node (lf 15637749925) (lf 117659421818926) (lf 15637749925) (lf 15637749925)) (node (lf 12322848423038629232654) (lf 137998239137806) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 135805928259766) (lf 1098959680723877908) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 43433863553039) (lf 963877534855512118) (lf 43433863553039) (lf 43433863553039)) (node (lf 3691421747) (lf 783713204097630238) (lf 3691421747) (lf 3691421747)) (node (lf 614427) (lf 135250333057056) (lf 614427) (lf 614427)) (node (lf 3162391) (lf 140753326932000) (lf 3162391) (lf 3162391))) (node (node (lf 954862087250813074) (lf 1134999474738790416) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 499763) (lf 918828889500385324) (lf 499763) (lf 499763)) (node (lf 1876069) (lf 1071965573368102982) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 855771350710796430) (lf 9297933715856727310360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 698134917183275016) (lf 680003) (lf 680003)) (node (lf 139104127590605) (lf 1107960283043069960) (lf 139104127590605) (lf 139104127590605)) (lf 92369916657680)))) (node (node (node (node (lf 1597573) (lf 10200834072) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 1008889886931681304) (lf 1351843) (lf 1351843)) (node (lf 15503909063) (lf 1130531058946473992) (lf 15503909063) (lf 15503909063)) (node (lf 16040902830) (lf 1062926485121400844) (lf 16040902830) (lf 16040902830))) (node (node (lf 11342520455) (lf 1134996726899245086) (lf 11342520455) (lf 11342520455)) (node (lf 90673421238059478307651596) (lf 138550679928886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7852433477) (lf 882790749048438804) (lf 7852433477) (lf 7852433477)) (node (lf 9445872513899808129212) (lf 140747555078166) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 783713206178758790) (lf 117660831105102) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148056213) (lf 9298167906335885885470) (lf 12148056213) (lf 12148056213)) (node (lf 8389369941) (lf 1130511269750145062) (lf 8389369941) (lf 8389369941)) (node (lf 3375405) (lf 1071964470836232240) (lf 3375405) (lf 3375405))) (node (node (lf 118208171548823) (lf 8265006115321614434320) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 95665028448302) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 1130537662727225452) (lf 1892455) (lf 1892455)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 10940039198) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 11678318638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7181279307) (lf 137998104789004) (lf 7181279307) (lf 7181279307)) (node (lf 16309182643) (lf 7305586271203111387150) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 878297596391964716) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 15033172046) (lf 34637770711055) (lf 34637770711055)) (node (lf 7986667591) (lf 882790749182656534) (lf 7986667591) (lf 7986667591)) (node (lf 3195139) (lf 91262686642208) (lf 3195139) (lf 3195139))) (node (node (lf 9731956877) (lf 684626315713904656) (lf 9731956877) (lf 9731956877)) (node (lf 12282388647) (lf 954862088324022324) (lf 12282388647) (lf 12282388647)) (node (lf 6375989279) (lf 138004279394352) (lf 6375989279) (lf 6375989279)) (node (lf 3424567) (lf 9076870048736472842308) (lf 3424567) (lf 3424567))) (node (node (lf 18143619768341) (lf 95667712540696) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592287) (lf 7896071254737473241142) (lf 4362592287) (lf 4362592287)) (node (lf 16577781959) (lf 8559919828922833928200) (lf 16577781959) (lf 16577781959)) (lf 3506545))) (node (node (node (lf 7231862348606289805445) (lf 13691543628) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 11543363628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906480325) (lf 1098963530625744908) (lf 15906480325) (lf 15906480325)) (node (lf 1135041812513980596) (lf 9076861011850404134926) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 112709673787525) (lf 107214061289518) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622097) (lf 918826693564137502) (lf 35737416622097) (lf 35737416622097)) (node (lf 712789) (lf 107762541953056) (lf 712789) (lf 712789)) (node (lf 3326217) (lf 1062958370958917664) (lf 3326217) (lf 3326217))) (node (node (lf 10182981059645284720658) (lf 6420178585559972954128) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 12953510041) (lf 8264925065921484406828) (lf 12953510041) (lf 12953510041)) (node (lf 1876163) (lf 1130533261996294212) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 1153056760912593012) (lf 3227973) (lf 3227973))) (node (node (lf 253979) (lf 7822131139562495524888) (lf 253979) (lf 253979)) (node (lf 11806208975238779502624) (lf 1135019264605536332) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15772246187) (lf 1153003977105915912) (lf 15772246187) (lf 15772246187)) (lf 3441023))) (node (node (node (lf 10134610055) (lf 16912769148) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 1044920335231418382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913385) (lf 738672804677025814) (lf 7986913385) (lf 7986913385))) (node (node (lf 43433863536647) (lf 918839882200670272) (lf 43433863536647) (lf 43433863536647)) (node (lf 12148170899) (lf 8264961087021922041886) (lf 12148170899) (lf 12148170899)) (node (lf 2056413) (lf 90170355744804) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 1108019656671526944) (lf 3440927) (lf 3440927))) (node (node (lf 1237015) (lf 7527046280379342618640) (lf 1237015) (lf 1237015)) (node (lf 11584834534455200006170) (lf 8265105209906579554348) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7047258149) (lf 1107994370387132486) (lf 7047258149) (lf 7047258149)) (lf 3457359)) (node (node (lf 8191210140077751713934) (lf 783709905562746904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 1130484879457419272) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598604) (lf 9076861008551869251592) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 878297594512916496)))) (node (node (node (node (lf 1597575) (lf 878288798956634136) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 95668115193886) (lf 1351717) (lf 1351717)) (node (lf 15637995717) (lf 1071941932593037320) (lf 15637995717) (lf 15637995717)) (node (lf 62129856913457) (lf 9002749775282748817420) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 92919001325701) (lf 107213927809068) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763674276) (lf 117660629778496) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 117112149942421) (lf 1044920335634071572) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014640521278) (lf 1153049058022850582) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 26939175854093) (lf 117660831318102) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 918828893258481708) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 1130531060959739942) (lf 14832804045) (lf 14832804045)) (node (lf 3506479) (lf 1071984262045827120) (lf 3506479) (lf 3506479))) (node (node (lf 118209782145171) (lf 918813496337596432) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 9298167915131978907694) (lf 4094074925) (lf 4094074925)) (node (lf 7449927751) (lf 1099009161364930670) (lf 7449927751) (lf 7449927751)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 1597608) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 13691584588) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772246155) (lf 85221546786828) (lf 15772246155) (lf 15772246155)) (node (lf 7852679221) (lf 1071934784021987342) (lf 7852679221) (lf 7852679221))) (node (node (lf 13624500363) (lf 918828892922937388) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 123159530176596) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 1130531059885998102) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 140748628738080) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 95667175669776) (lf 1204243) (lf 1204243)) (node (lf 12819292311) (lf 100066833334326) (lf 12819292311) (lf 12819292311)) (node (lf 14967038111) (lf 130852286480432) (lf 14967038111) (lf 14967038111)) (node (lf 3473723) (lf 9076897071433748742214) (lf 3473723) (lf 3473723))) (node (node (lf 2214797335) (lf 112160387203096) (lf 2214797335) (lf 2214797335)) (node (lf 516151) (lf 8265105215404137693238) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 9076428662987640897544) (lf 1908841) (lf 1908841)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 639043) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 11543642156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 140747891376140) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 675621310113693716) (lf 2023543) (lf 2023543))) (node (node (lf 918813498284261508) (lf 1135014320159031342) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62126769446957) (lf 92369580851230) (lf 62126769446957) (lf 62126769446957)) (node (lf 712729) (lf 138004279394336) (lf 712729) (lf 712729)) (node (lf 3244301) (lf 140750776483872) (lf 3244301) (lf 3244301))) (node (node (lf 117108257235091) (lf 774711504548495376) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148088985) (lf 8264952087519248678956) (lf 12148088985) (lf 12148088985)) (node (lf 1892547) (lf 1130537660042870852) (lf 1892547) (lf 1892547)) (lf 3162439)) (node (node (lf 1269907) (lf 92369177919512) (lf 1269907) (lf 1269907)) (node (lf 1441187619047604256) (lf 117655261069390) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 68727060930637) (lf 1098953083653980168) (lf 68727060930637) (lf 68727060930637)) (lf 684626310546522128))) (node (node (node (lf 13355901063) (lf 774708756708950046) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 116560312827956) (lf 15772000427) (lf 15772000427)) (node (lf 1843345) (lf 1130534357884059662) (lf 1843345) (lf 1843345)) (node (lf 206716105818216) (lf 1044917583901622294) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 87420906365067) (lf 107215269249088) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308920467) (lf 864777997390446622) (lf 16308920467) (lf 16308920467)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971)) (node (lf 3178785) (lf 9076861023945032040484) (lf 3178785) (lf 3178785))) (node (node (lf 47832447000599) (lf 9297933711458680799248) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 6715425586424339398702) (lf 1548443) (lf 1548443)) (node (lf 7852564517) (lf 1062977065811017832) (lf 7852564517) (lf 7852564517)) (lf 3359067)) (node (node (lf 35736342749201) (lf 819738700300075032) (lf 35736342749201) (lf 35736342749201)) (node (lf 11953868503918561476612) (lf 137997836353544) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9298226494919463764140) (lf 1153052355618258952) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 878301992559493136))))))
set_option maxRecDepth 524288 in
private def p32518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c36a50bd80c607940c547ad842a1eb2388c215055a090c07d871121771ee437350b98026003c0d450b7842a090c831808c8f5b167403482448de31eb437850b583ae14ac1e2869f1ed2079a7ebc0811fad2d6e0cb865d8a7e13320d8c1b1174e0e8c5ad41b1873a0e641cd8b62835b06c400d81ac8cb3050c0b546018cba155432c45fd8c02154c2fe50b38b2a08e2858c49f0a151b0e30382e10d8542be2e78610a15b02d406e50ab8c5a195a854c62d0b22195a0fac37f06f214f40fa50a786820cec1ca425f879e0f4412f50a58eda1f1c3ba50a389c2270a3d0c7450f414286188816a8447084c01c82950445427e3168fbaa13b02d408640e1816a038284dc143016a00aa33ac6810d5519c6338855d0ce942662fa86a69f3707747cd850aa12f086484ac5b904bd424e30689f6a1230f247f7508f8c1640b2846c3e70796421e81490868e871f741bb87510e85422e19890898fae1cde3de8736a10f271c0fc8a2ea10b154430850838cde19b41a584caa04f409c105820713794206840820503fe26c2840c9bd03f2289283fc0b501bd41f60f080dea0f7121c31c5079816a043a83bc21b04fa00aa82cc06120b141d61ad836102d541ce1548612a0e3169c209c3eb082541be2d9860ea0db0fac0368414a0d70bd41ca506986fe0e3c14e5067843216d42b64f0b80be01847855065842a06f41968087048a418e7c886ce93230aa430a498fa0c62644320898ea0c7190c32389aaa0c3022c382c70520bf1f0436847278f721c9a82ec5c30486416e7c887988e471efc391505987d6104c82bc08b0ebf1d7c3df86cea0ab006c010810ea0a709ec16250518ada1a0c319850aa09f16a42e4504d84263f4c11347bb876a0f62362c6c50f7510061f48400a0971efc3af50498426088a823c1e512a941161628612a087092430941b7a0862fe40db8bf4a087070c0de8c86a0831a0c317850aa07f194c34a503d828605b281dc1f307a2185281cc4350a22112a073c1970a7e07da071c0e30022039a7cac3cf1f2940de0eb83bd02f6079a81ac1d7078203e40f45019876a4062819c64f0c9215b234dc6610d3540c61d185e50d1940be2a283dd08a31e343c7874c83e707740f9444d889a13ac228502d8a32177c7bb502b939207e45185029840e08044d85027938e081455046978a461a5a0bac6810d2a1a5c316858b0ad905be0b7801302e91ae610b80470b260c6413682368d6f003435c86b6883701fc20d50258a8a1a84811cf670f11106e1f984c70b6e106a810c219068609a412e4e7980c2049c0948e791d813b0e2bb82229cf304a4093805d1cf204a4093805f00b20fcc75b85bb1d85407e2c285c8a03b18b41a38672a0370bf41ca5019873a0f7280bc143035d3b0e211841b1d86131c33d8ecaa02b0fc410b80550055404e242850aa02309ec14e500f98fe31f4285500da0161e6a3adc7870eb5402e3e08704a01318b4339470b80a20c7c0b846c18d821c2a060c1e10181401e05e810ea00b16cc2dd82c69feb08ac01546f39fea1bca801c6030595400636386f89f1314ac30384750d421dde7c487769fff173c3074ffd8b7209727fdc21904bd3fe60a481a89fef050c0d44ff58fa61e227f9c15f02ca00aa7f8c5630cad3fbe13d82ca9fdb147c2544feb8b6e3fa61f9841a9fcf3f542a24fe587e616ec20d4fe3843216ec12f4fe18eae1b7e3dc86de9fbf0ea41f347738fa61dca376c7ad0dd91ea63dc87a89fbb18b432a4fdb8d021a5a7ecc7c10ea93f5e2dd825c8013002400085790bce10043d487b90ead1b1e36387769fab3dcc3c54fd38eb61e1c3844fd1874e3eaa3bec7550f821df27e7c27b1f3d3f363aa87c10f353f2e0ee81e1021d3f2632183a10d153f1e3e886249f8b09ec16345f384f617cc116829e9f8715443374fc18aba158c3074fbf8aa2154c3074fbd8a6a3e027ddc5b10cdd3ee63038fb31f6f189c3e8c7d10fa61eba3d9c6c70f653ed67b387c29f6714d4303869a9f630d347d7c38b059d3eb610d821d07293ea67d483da9f5709ec1514fa99eba1a827b0c6071ec13e9e34083af0bea1a627d2c3b31f2d3e8e36683da825f1b1c374812e8dd71b341ec46c98d921baa7d0c45d053d3e7e11483ab05393e7608581f49f37052c0f9472f8f8e1cba7ccc3f507ee142a7bac40d005518a67ba86288f630e741db82df0bc21ec27b2c2f50f8b09ec1d583948f63190c1ec86890d9b3dcc3a446c38746178431287af0f621b3436187730f8a1a342748f649f2f0bbc1984f9583ba06540f94f938e063e463df870c9f1b03e47c64f8f8d3e185e7ae83de8c2b18542ad86169f1b182c71f411581da3daa089c113003204523a7c7dd07b21b2e365874e8e431b2c3904f8b8c12198c34e47938c0e14d4331869a8d6b1ad43c9854e9f131ed43ec4f878d420af43ec871d8f6a1c727c2c6091f0714e43504f818c0e1a827bfc60b04f2189438cc2bd0f5e1f4c38c4f7d828600aa7bdc1dd03e93de624284aa9eef18943468f758f623dce3e387c49ee3075c17183b707ba07a47b7c7471edb1f4c3794f6b8a6e075c30383c50d4207a47b4c7db0df71e3c37d4f678fa61f427b2c4eb08e53d8e1d5829e9ec30ee429a86a11ebf0f747aec7d10fa61d1a1f0c5290a890f7e1f0836d07bd3d6e0eb852d076e079a7acc3b307bd) (ReplayFast.packedGroup 6 0x45de793811f1dda45d60f28938a2e716bc2c4917184ba096c11b8f65046945be2ca8236a2db165411a516b80e2073c056513f8082100c1128491227d45a633e8f4e860b1b44367900b1f2208948248243048a0e7c182827907761af439a8330a2cf017c89751658b4e01b410a83eb1f22412c8b190dd082a02bc0c186b2a2c7169c0368f9121e743cc1215161858616d47fd4f7185863dc2896c06b2259440e033910d0562440a8afc2830ad94576252840ea2b7156c2fb515987960f9a7f0c5a9215d03362bc80b100760a4c0668fe10801455e27d84a8a2ab3efc82751538b5245462c185c8a29f0c6c253514d8a3612a23c6c5cf0f1905860b0814ea29715f420150cf848a433c20a514982fe105286cc5750f6903f686c80fca28f07bc1e783d104ad3abe1e581ee9cef39dc7575137893242da894c5ab21bd43f617d814ea1e3153420050d9a1761aea869d0d30829435616f8f60a18714f40f84e77897239da67fccfd19fe142a7d8c3cd1f6142de8328575007e1e6c7ec8402a143019489450838b3a090a832c5750b853dfe7bf9070a0bb3f0489b5041879e40fe29e8f7a9f3b16a47ff4f7f8ed21c541214f718b6a096a761c06d21b11f4e7cc90408f8f16e484147c180ba41923dfc2d51efd1d9603587648e23019438847bd80be42da3dcc1ff1ee11ed62ce905c84bf077412f47a58b3e43523d1c05b22511e5e30e90fc8f1f017c86d478d87e2430a3c3c06d21e112fe1f584be8f0b0514850478384263b0a3c0c681207d1a6e298869a83d3075c0f442278426089a110c21304410896109822487ff0fa41ff440587d210120f5c1d703d5079e0eb81e684830854120441587d61052121c21504851d461e88f9c8e731d4439c46fd8ea21bf239ec78f0e791de63c7878c8ee31e3c3bc47458f1e1dc2395c7450e551b5e3a286d68d7f1e1c35f47678f0e1d9a371c7870dc517363da85cc81671ed4059476f8f6a1dba374c7b50dd11cc63de87308eff1f1c3bf46d98f8e1b6235ec7c70d791db63e3876c8e7f1f4c39f47338fa61cca380c7b90e011b763e086dc8d671efc35945cd8f4a17323bfc7a30b99153e3cb854e89e31e0c278473f8efe13c239ec78509e11b663c084f086ef1cfc1bb46bd8e7a0dda059c6d90165003635e800c8d771aec00646b38d66003235fc6bf00194326347858b21914436033910ca1bb01b486e50b3842e42ca83dc68320f5088e2bd8222a0e301b483840e783ba039a34bc6810d2d40d629b9034829f077c0a746398d0618e2143c21b050d096e10c825a84b3086412c444187ea11027adc2031eb508e610b8238846f085c11b4233842e08ca11ac2170469095e10c8256881f0fc420745d98d0a176234ac6810d290c0610e8300891f0fdc2474231842e08c20f8c1dd03e107de0ee81f683df07740f746998d021a621a5c07d0695408603e90209fc702047f14fa78a463e9a8a2c6631285434624284c8854f050c86842a185420df4153474189e20ddc3a08784a08f04948235143807e43028a0c5cf0bed3d961e68f648e831e3c3a0513f860605c289ec07304ce439a89dc1e513991c563a28714a27313d42644337866e0e5289bc5b10cd9417610a82af0c3e417282dd05b0b85409605e81109ffb14ac812434b84320d2c7fe425f8432097c0f750e78432439a860c3e90aea4302896c3eb225940262dc834520114106820850b0296123a89ac0811fc942c60a3850a8947128c858440387d2100a122c2150489435610a910d05724352899c5b1215d44c608d808aa12b01f410c834b2129438e2c590e2a2570864895512f8062071c046512d89721052865c21521953f5e10c83451fad44ae1a18fd6a253167486d512780f63fa2892c5750b32187c2e151238252022a874c62d0b2243a2873c5b921cd44862e8850aa23f173c34785f68f431b5c3d085c2a23b1e8436b511b8eaa0232262d063010d130626284c0a233147c25547a78f821e9a372c7bf0dc943f61498579088e43f288bc70d05d1445601081168e47085439151138526111c06651118016062239dc7d30e760dda0acc1410376126401f8158a1b7085486d510f8b060242886c59f08d6104a885c62d0cdd4426221907e896308647eb44ad895a13d42584763874e0a72373c6e70ec5441e2c2904e8dcf1ee437380faa20b104c881c0fd21761d8a880c58521ff16ac2e4472384860bac386c7230e191bbe3df86eea1fb172c2f350fb863605ba87cc0b50232044287bc55f0ac200aa87ac339072943ce1548110a1e30fac19684bf21ba433e86787668983130428550ef80c2168a876c631072943ae34786a88f2b1f043ca854e84bb086412e50e9894a0c6c32d40918b9e17ea047c08f00020242873c34504b943961f480350805405e0e69016a18f431c2fb50e38c5a1a3c32a505f85060e523aad05f0ea9438601a84d0a1bf18b433650dd842a169c12250218b5e408286dc2ad048543661f582150b4e091420a8323096619ca86bc2a9022d43563b390cf0485168e1f585a3096e1052869cfd90ec1434618d8170a19f1e1c38950cd8b623eec2b18618a1970abc12150c98bf2431e2b1865489a30fa42be84970805133e26784fb09a1431624284cca18718b42c8856ca183126420150bf865a1eb23b2c3eb082a062c3788764897f168c25f84148dab)) (q (ReplayFast.packedGroup 6 0x46cc367904b225a3a8403e841509661b94368900b07d6062c2da826106863bfc7fd821300661e0c8d882a9051238b40278459015e04fc00580fb03c606ca057c6b7015e03928d9c00d1bee022c01982611dfd46c62bb87e2a35b165402a840ea34f166c019919b8aee45f28c9c03501193d2e2b185530cb5062e7a591931e82062c716919b1dfe3c9c8d2c5770b32187c3ef87e2a26300bc02d9130a347050c18b8170a337466c3678f911e9600346fb91a31e1e017c8658f26a34746948cd86d50f3e3d2c8c98f410b3241942e18f350ade15cc02a8f4f0632098411b519f84c244aa8cdc18b1c5a00346fb919b1cf206360c6808ea33700346fb818b1c5a00bc8b2808aa2fb1e84045418b9e96464c7a08599001a37dc0c58eff0aee0634793861f0b861e7c36a919b011d3f962218400831b00348be8df68317467c0068df70316395c02d818d2212022a0c6d1a31e723d2c8c98f410b321b543cf8f270c3e41948d6418b831a39d40268217233e468c79c83f323263d040068df7016a01ec015813f026e41e40f191af1fca02343678f910dde469c259819d03163a827f2c00d1bee017402f8ea11e1e06747f251af801a45dc6fb418da35e395c09b800d1bee01348d18f3907e6085c8d78e5700f602d401581431d4201748cf91a101161b3c3778f91027e464c7a090790222469c0f182a90966420c0c68f0f0646098425851a780f604447f482a90b76469a8d0c00d1bee468477651af809a467c793800d1bee016c7a591931e82166430f82b10246022c36986d50e4e1e7c17490650b860a2479a857321660c7c7a751ad883a3cd28d1cf4b23263d042cc800d1bee468c08c91ad20b2467e016919ea35b11ac09b8e56a3473d2c8c98f410b32468c027804b1e6a39d489b91a5a3263d048d28f4aa34f420c78751a3801a37dc7a591931e8216648d18e5708d6467c8849058a34700346fb91a3006a46b28d1cf4b001a37dc03091931e82166477691a30826119c2318415018636648d38e75038602343688fd9235246b679a91ab88b241fa8d3ceed234602d48d351a98aea46528d3c00d1bee01847a591931e8216640e4912d011a3a8436786d500ee050c3cf91631e1e08640158f2707e2187c8328f34a34b187c79351a3801a37dc03087690dae467c04591a1825a3c9a8cfd1931e8200346fb8033006a00c477f8f351cea165422c840f233b12948b45193801a37dc7939193233704b477651998b0210048248443051203828c9d193232f10a479a51939e96108c79c859f001a37dc0308f271b3200d482c808b08c6119c36886cf1fb2402c7c8904b2196105478791931dfe16043f191958806100428a8483089e1dbc27851938b5e09948c8c5890b9145ce1329172a1971684865518f801a37dc016803300623bfc73a918d84de16248c5c317046d46262d0878ea30f1604200517b8b4200bc08d917aa30b45f40465183887617628c0c4231e7145fe24c8188a2fb0724776517b857245e60459063048545de0e18eeca2cb049c7765147801a37dc0dc83171ce944462dd825aa2130484776504780b6411a879c00d1bee42ee0de8eeca13b16bc2e45047a21a1d7c0444d9d80de04d405a91628fc700e414790488e23164c11b442d82ce3de20c8c191029d0a9e2c48234801b1c4477f8047001a02a4053842d027204ec2178e571c5a3d0405882a7046a164c8b442a79e6a38b401d87111dfe011c006811905121f8c11b85931e9e134415387568fc73bb479a87111dfe1ae418b8f4f1cea12b424e81c5138510b62168f410e223bfc33e86b91e9d1f7e805879b0b851c4621587108e2b018c37286ef222203ea388cf350082160400681191e4e04e409d8e571c5a02c414790490d831c1c153c6df019101ae3ae86c10449003600684251e7201ac153842f1e811bc624c8402854f3bfc1538f27005a012402280431e6a39d471686e789321aee1478188854f073c2cd8f2722d6099c787806d0cfa3d3c35d8427092212641538e74884f01042bb818908061d4c7ec8f910f36090c16a85c280d70034023826d22d500de85e8eec801b00dc0068ea10972395c0318f27085e3d042cd84150ed21c5403590db1e1d01ae7508e5700e6099c8a39046801b003471680431d4201bc21380ad036a01ac7878069084a3ce425c85a7082a1da438a81d11cea05043b281e3213a0aa4121406b806e01bc2138f711e96003471680431d4236746cd806b0972167c20a87610ece3f643cf86e71e8210b48b98f351dfe1604020910908011b9e7a58f270c3e419435dc42b1e69109e0068e2d1d421aec01b8069016a01bc25c85a7082a1da438a90f2831316048248fd30805003601b8ea1001a062420884b9099e25aa0c4c4271e4d003600681891cad109e0958eec831301bc7508f2704ce3c3c13682731dfe3d0401c828f0f061c0c8b28037884a3ce2006cea11e4e02c408f917703c6003401b8189084e1aee1338f0e884f3c9c38885a70b3a3ce42138f40831301140e880ac806f018c793807500e63ce478784b90b4e0ab43738414801b078c793811f01623a8473a8141037600dc00680ab22f1003603187df0fc6003435d86f1217606240c580fb064612e415482ad1e723f8c78751799e4e047c0748095228e07bc78783d1055a24fa8bbd1771d41411e79390471dd9) (ReplayFast.packedGroup 6 0x346fb8d991d4239e402f8f0f2237458416181a5022d39e600691851bed36660068df700ba1efe0e0808c8e833d040c5800b00f600346fb8033043e02bc7938129236209d438491610daa0d0c045805d1d4106360468e79011d02be793800d1bee062c005818d1e1e017c0578eff00661efc04586d120161d046cc8e2d0fc646c42c0913b1e8136666cc800b0e8201ec05a8f4f826e04426ccc00d1bee062c005818d1e1e017c0578eff00661efc04586cf1f221b448058fd90e820aa484182431e4e3d042a687e3083e41247168f35051202d48b884011cea110c02580e48f7f062c0058741001a37dc0578eff00660634787805f0232108c20e8f411e6a43cc73a87bf0552420c793870f02523f648058e2d009646623dfc00b0e82046403d800d1bee044405a91651c591d0679c818b0016063478785a7001a37dc0578eff0066017c07487411e82468482c808b234e1b44367900b1f221e0c86e908307761efa3a0c18b00163d3c0068df7015e3bfc0c68f0f1b3210a479a91a1092b169c019805f20b2022c36886cf1fb2402c7c8904b0802100c824822521ba090c20a8435090612541cf82ef077609e429787409e9f02bc77f85771e82062c2b7904e815f02bc73a813f1e9e277433e8f408e2b446c26840af815e3ce40c585b30e2a3cd48a591911e81452e0068df70316002c0c68f0f00be43ce018912f0eaa430238ac0af1e7201542ca841f046e3d0433e83191e9d02be0c580af0e2a3d02867c49d22951ef62598323219d02be0578e75027e45a2057c0af0316002c0c68f0f0b4e00343de8df6a1773e444c882428f7b00c44c887bc815f00346fb80af062e45dc73a40af836a43cc75080af0ecb46bc73a40af8eca085c0058051028602bc11b82310aae00ac83b80b505451d960068df7001601dc75090bb001a37dc005807b1e72062c0c68f0f0b4e01dc75087651ee2023a8c6cfd900be085401a85750d6e100c2008439228f145423986c709e11d960c5800b031a3c3c03d8f390b4e00346fb805f00ee3a8472b871304860aa408c811303c6451c00284b90ec9451e0068df7217b169c02f808d1ee31b3c825912c9caf1d9c896418d80f23dc2005c00d1bee395c02d818d1e6a00d485e808b0d9e3e440058f0f231a451a8c7c303044946360058f0f0b4e167479c84231e810ade2b1865a856715dc019859d00b61b44367900b1f221e0c11287a321060914177839f05660adc39d8717052d442622c91ac831b00346fb8e5722124634006818d1bed46360058f0f001a37dc72b86cf1f2210a47a087a31e4d45c601886f0a28f436c79350bda17a395a89fc1230ddd44ee20f8f34a17b00348848df68ddf1e3c160c6ef0e25002e0068df71cae016c0c58f270246002c7a0918f204209a43188ea11e9e0b0473a81b913ca1c5477f49e58afe0c1c043870504490b060058f4113ba0b0477f49dd80a24632160c00b1e82463c0068df71cae3c9c091805b20c20b02377c6d501150b060c5800b1e8218c47a7857f20423a848c7800d1bee412485d800b1e8209a43778f270316279416a89dd0582002c7a090211d4209a43778e571dda07bc89d4a178b0244fa412c53f1ef51bbe0058f41232e06d40068df71cae3c9c091805b006a1bbc7a780870da23f6426847158b12413a377c18b00163d04318c58504d2413a0a0c265046d00de3188300801700346fb8e571e4e048c0c585b5001600dc0da808f0d9e3bb40a0825b04ba0aa419187150ddd208602581728e2b079438a46ef84223a8218ec59500aa45c20a0c00d1bee3c9c72b8123006e06d404786cf2096020403e8f391d4203ce2cd912c806f002c0c585b5042200346fb8e5700b63c9c09180371cea00c404586d10016062c75081b90282208441286b713be03c407989cd13ba0b040f740378016062c2da8037042301f41a1825c815f014418e8658806f002c0068df71cae3c9c091805b1d421bbc50b8037005a00cc01a8eff22de3cd201bc00d1bee395c02d8f2702463a843778a17015e3bfc1088037003605aa057c00d1bee395c02d8f270246022c3688fd900163a843778a171e9e15cc02882370b2a3cd42018491015e05c250bcf4f0ae60c0c50b86d12016451c11290bca28f00346fb8033217b0c5c77f4a17801a37dc045808f0066451c77f46ef8636395c793800b027e3bfc10880af0b7e00340b88037094a02042184211801a37dc0258e2d23621c2436a9130827f01442c9831f046d02be00d80379d42002c0068df7031616d472b8eed04be06f489d400b801a37dc7938e570246062c2da805b015e3ce404091b31e6a00d404586d10d9e3f6480586ef1fd212cc86084d11cea3d3c0058211027e050c75081c1006d08462ba800d1bee00d420184910e163bfc8d8913f009638b2005d1b31e6a15d40c585b5015e3ce4040800d1bee00d472b805b1e4e048c04586d11fb2100c7f484b3218239d436786e50dde002c27081b5001a37dc02d812301161b4c38086d1201609840e68eff1d423bb43c181e505be0842005c18b0b6a00346fb805b09c6138450b81cd06b23a847768ffb217a0794154800b01f5285e49b847f142d46ce057841d1e7102be2cd800d1bee3c9c72b812300b646cc36886cf1fb2412c20a80af1e6a00d42ba84d7080502be0068df70b36395c02d8f270246))) (q (q (ReplayFast.packedGroup 6 0x9c60ef81e1189e09c401582171a060a3c1bf838f05462102933c421083e09d2138c37f071e0a8c9328d21189e180c0f081dd07e20fcc6aa8d6b0076169c03682711a060a3c2c0904924d61c0a138cd2107e635ac03685a707e2355401d855703c2077411a823924ce35fc1388c190252022c367926b9f22436c86bc24321ae31ea933cd2107e635ac03685a707e2355401d838f03aa0e1c2ba926724d61d6c3b384030802104c20a8515088a120c29786d90eea11cc07482ad058a2122935c06d0b4e07840ee87132142090c63d82a924d304e4086526787e235541f98d6b1a4201b401d8c1902520c5c18c808b194636543688fd9219d49960ef81e1043216d401592638aca183a135c3f11aaa1604147803b07e635ac44f826b24b63062930c7f507e635ac3c1889f0e1202a436a8c1924bf0184045525d8fbe1e0a92dc0611cf149662ab92590526210a92ccc3924af098411a48b783be078445b88b5005549561488c38a4a704647e550b783c2077c80a8c4300a230bc85b849d18ae164c1308232a4a307840ee808f031604640878c2c8f0314841d68780863b16ec040831ca46b082c91a4233863208ca927c24904963fa2926c3f707e6132a925c58d0b16129a924c6850baa142a923c21b04320b12922c209124d068e0ce81a30055490e24284a8a4830a0416546518a22113a325c64b0ca215b291bc27901de48da91fc3cf0a7e06940f9523d8aba154432d4195879e06540f7523b8a7e065c0f852398a7e065c0f9523785a60f0c3068f86a46b0804512523387961aba903c5d108810b361e2920685930b341c282c8a463176c7ed51e58a664792917c5db23f148b62f0922b85be47e2914c60d0579489e7ae869ea3a70bbc07691d2a44b0bbc8e952138a3a484a911c3c9058d09662dc8258a443144c7e4521f87523f6a90ec3a90d4a0f9a905c539078a199c905521b80f2095a7c1c3c51f053e161e08f84a43303e4390c2bd0e4211ca90bc6a50d2a3f6c90ac58b056f0adc2fd52138d4a3f6a908c5190d19483e18d86568e87198c17787430d3d18ce319848ea41b0d0c03e8ff6a38b0b548e24e758c6a39d2905c18724131a8c903cf6903d5400e07490028e3f1c7c15e520580fa095a38fc6fb0e3d480e28d8f0ea40316c4308429784f20b5414b50318a3240c28ffc3d91eba3ef2227c435089d47f616f91fb8bc647e61dc91f78c0e14d47e351f58d7e153a8f9c3b907b147c61dc91cd8a6247328f7c66123db0ee434f51eb9ece47a62958f34a3cf14cc7b391e5878a4732068c0d501a1478e7b38f818a6e0f147c051e18c121a82068c0d100551bae375868aa3bf14e479a4f2787b21d1c7b38f26a3bb177c1ec91db8d9a1a328ecc6071f8d1f463e88622a3af0bbc39851d584760cba398c3a10e61474e1de8533030e19940f583310e6e1bda8e8c489029d473e09d82a2a39b198434f47c9853a163c11b473186121cc43e4868aa3970e9c7be51c9890a132a844d089065d471e21a8472a38b18247e344398aaa10e28e1c0d90545470628b8fc8a37f0c6c3004fc79f8e1a828ded00108e546ee29e8f94a3730ea47be4eff87a23bfa8dbc3c50d3e46d67b481e8a3671ddc23651af8a6a468621a9184a33b1834350513ba27611b28ccc7d5232f3dcc7e45109a2122ae28c2c6a10eee11ca8c0c0bf22ef175c22051698a2e1904345513b8eee1a8a88ac6631ea944263068a728e8b1d143ed4f7d87920f9a7a7c3c905953d06333869e9e7314d479ac3bf1e4f198c34f4f0f8a76152a77fc107207d3a8608382ca9c5b16bc12c47218e421dea6fbc5e5159d3666052813c8ecb1d143e6475f8882142a3a0c29d04fe17da21cc5630bed0dde02882308653091c16243258b1208ca146c75f08290a2e2c087e28317016c09180868167084c1f586d10d9e402c7c8904b209243742098415051a0a2c194832503060ddc35b8439016502be03b8f7c80171d04214800a801b169c121400b9e4e00346fb8f35006a002c7a08f39015e01e403b8f0f1d42169c7b88d98815f00346fb87651e6a00d40578eff0b0239e40c58e2c9cf31f8c094906083173cd47a08f39001a37dc01a87650016062c05a8e79026e1b3c8b1811105863c3a057c74104de02ba7a0c4230e811d963a0800d1bee01848c04741801a37dc3a08eff0eca017402f80611d423c3c8cf8f388ecb3c9c3b28f39001a37dc7a086d5083a3cd401a808b227604a47164f419e8202bc3a08eff04c23c3c3899083055218540c54e75828a0c023b2c7411dfe3d040068df70eca00d4018802f1e6a39d4716919d22111d967a0859b1cf21b3c825912d0ec93bb603c91608ecb3bb40058f410b3639e4367904b082a12cc7508f911e9e3c3c86e832321060aa488a81e30da61c043b291691e4d445603b9115036545a60068df7025a136c1074f4f8e823bfc13080ae8ecb12cc3a08eff015e3d3c8b48ea104c23c3c86e8323202e1d928b4c0af02fe43741308f0e9e9f002c03c80771e1e3a840bf90dc8e8302bc005800d043e1d0403c82748e833d043a08f391e9e38b40068df700c23c9c8b2c033025241848d84f4f801a087c057800b031602d413a82c31e9d1d0610f80af0016062c00685b300f63fa43a08e2d016a09d48b082c322360cf408b914b8a7e07ca89dc00b016a01ec0c585b31fd2) (ReplayFast.packedGroup 6 0x1ca43f18117058621246a886dd1a291ca60948293019a1eac6a882a90c420ba489886d50e511f8e1498c7118ee111c3108b6e8f5704a402d80cd1aa21eac156908320c644c23d5c05b1aa234542b8825b1cf2098467d46dd80be167493a46318e121b540c6427184e215ec3f187090daa002410f802d03c207742118e792262018402f8c750dba3462138c21f04e21eac137802d19ea017c0948631085233ec2bc84010eaa022a3d5c129052600241bf838f0546257c883837f09f21a645948b270bbe11ec58f47a783c2077436ec2c3022d18c6223842919f509c613480090b52464413840cd888e0332138d0e71a1618c433c8d0881371eac3ad840080130e3c1c3827105960aa410f837f054607840ee80090dba00b404d861d0f4e2fbc02480471886495461c857905d2412480587248f4f187414982e90e4a1e9c805879704462d565aa8055009230025aacc0d008e33ea04dc50909f2314c60f8293009211846ac8447163e026c4bb4009871e0e1c13882c70552087c016800924aa2d542bd90490e0e1c9c88982e90c4218746c18c530846496c6b75113871e0e1c92982ca80130e3c1c38271058e0b2c10f837f054614240ef84f903c2077480a846100121b7608c810e801301440f081df202a0aa4016800922261b7292cc3432171444e30e81e103be405404586d10da63f6439392588dbb314c6ac8293088e098458f400983c2077c80a80070012023c36886d31fb21b74393926118a6444c6ac52618c3a49661748293216f310c617857922e1002602e81e103be40540ee81b5216e22dc30e85cb186632dc1498447001142de02e80611ade467c6614b55805a495461c8d070252187417487250e521e9c36a879719f6014c646818d11b7077c0ee81b5037232c445bc343035109c610f837f071e0a8c138925511b618745aa9259216e30040949261116e33d2930c27116aa42dc92c8c0102520dfc1c782a3043e236c30e9255005a49849348ffb04d200b460081291a020d0c658805d011616642b8861d0f4149a62cb85bb0b5e33f468080610ae245f2930c1e103ba2c6c158811718cd42de92c8b5506fe0e3c151821f04e2236c30e925503c2077411187070e4e42dc930811717e5498692c827116aa04a492a81e103ba045c1bf838f054604f449e525996aa0dfc1c782a3043e09c446d9255005a30e45f7857b20921c0c7c8925924c230ec933c05f2195498630e8c390af600b4824900b0f3649841348c4aa4cb108c62352618b32170a92cc37f071e0a8c0f081dd24fa2c6a5aac37f071e0a8c10f827111b649545aa9259185a0ac4526525983c207749344b5589f2142410f804908c20dfc1c782a304e2236c30e925503c207745aa82230e0e1ea43938797216e49a463850b78562047c1744b55809207840ee8cfb088e2d5458f82b10136043463348dba4aa341c629802d04461c2436a88db0092014c60f8ca70a1213fc27c850503c2077485b818b223b045c80750b78386339246dcc530a1213e423088491ab109c61bf838f054614240ef84f903c2405423082711ab22204629484385262952138c4f90a1207840ef901508c2087c028804706fe0e3c151861d1086236c6218bef185e15e41388c3b04b6165c2d790b71895236e149861d164d210e30e804703c2077c80a884305262204606812904c2345445bc2af0b42017c174870d048522061498849888e2952421c61d00a2011c0f081df202a310c5f78c2f0af209c461d82651896166485b4271855e168402f82430e1e09ae7ec9170843f0dfc1c782a303be0e1c0f0827104d6085c10f901524ca49dc015926d10860a4c92c8c5318760b1c30e82af11b5210e1f9838f070e313c6c88d551ad6210c1638d21055e2122421c59f0076098c1328c191afe04a4030808b0c3e4474832426b84e20dfc1c782a303be0e1c0f0926724e609ac163821900564954421426ba4aa077c0f081dd116e49fc4408d911a060abc15880391a4231ec10c810d00560464930826b1afd220645b81e103ba045c0ef81e124f6086401583f1110149fe45b81e103ba314c93ec2b1022e30b292ad27d24aa313a939d26704e20dfc1c782a30a12077c1c384f903c211841f8802b04320b1c937927b116e49f49398c4ea4fb0a3c1498d02a4f749ec15882ad1a4949ee28484ff09f2141463482af201d49be0f081dd022d499e138837f071e0a8c28481df070e13e40f081dd1a7230fc69f8cf724de0a5423083f1005608641638d11116e0ae443fc11718d909c61bf838f054614240ef84f903c207741388d39187e49dc67b829524de11841f8802b043221fc688889d24ce088c69987030b4e01b47c882430552045c46180f918d949be67b829503be078493784471a620fc40158219085610a413a889ca4ef30fc69c850903be13e40f08217202a00ac2308d31088e216a939cc3b185a30e41568291116d49960ef81e124e509c6138926503be07849368291052630e410b802b05260fcc62381e103be0a4461c9015188630ec93b927980da169c9358bef006a49d293bc5650abe0e3c1c39044a4eb07840ee81171f960aa408c9178a4e708d410b8557005549b61bf838f054649b2938c3b707b549be0ef81e1117e2304015488183ba2314460888101f231c42238c2ca4db077c0f08841108600aa935c1391f95)) (q (ReplayFast.packedGroup 6 0x1b543cf91250d9e3e443688fd90aea1c9402f8831a0e6090a3abc06108291b8e27f850503c23fa43718d2b099a368c62d911b2262320a371c41b1ffe314c3718cc2831b00d42ba83f92286100c268849110fe04a40c6808b036a1d5c02f8d2721f6323a3abc87f0252022c030818d038206d40ef81e1043220c413088491936015c3ab484983ba212243fcc2f18ae0c6c0b781b5039a023402e8c3290630774094818d011606d40e0806110622126906816f0636331a418cc9b2256321a3f7c31f02e51d5e1f9802a8e4b00d487084010806110c24887251ffe367a392c58b0dbe368c88f8dac8dbf162c31690e31b4e34bc146c5cf20cd032e6bb8d7b21c635ca034c0cb1a6a30fc0ef81e10dbe1c943ab8d45051a32d403487ef015620f401583f310d212e469947ef819634d43928cd3187e1b7c3ab8d45051a32d40ef81e11812017441787ef005520be1f883f3086101a661f80cb1a6a1b7c39287571a8a0a3465a81df09fe14140f0924d099600ac10c8d1100d2334c21287ef819634d410c8d110b3a085c67b8c3f0072302413a812724ea04f43f7428d836a077c0ee81cf068e302466981b3005e049c25984c71a66166c030828d01111d5e33d8d348dbf032c69a81df03ba1d5c0d483470dbd1d5e65a87250eae077c27c850503c234c43d08c93095212640dd8831105e00aa3d0c1df09f214140b6914f02d51d5e65a80cb1a6a1c940ef81e107e200ac33d8d45103206ec64990e90cfa3502392c0cb1a6a001c1c7837f09f2141433d8d450cfa35046a4858b0c5a1a3c871865702d20c64254829d081a17f2371c1c103191b7e33d8d448dbb156c2fd46db8aea15dc698805519ed0ade347838f06fe4324300822f0539032e61f81e103be032c15b802b07e234c401d83f31a6615942b48221000e160c1c7837f0db60a7467b85fb0b02110c20087531f22412c2178c0921de35142e482691d86344236dc26f0b910ade61f821719ee00e41bf838f053a159c00385830bf6110c10b8cf70852108c6988d330b020adc3a98400856f0864688806d0b4e077c0ee8f91209644b420a8cb5096606cc19190dc8443077c0f090f682a7156c2ff40cb819610bc60440cb819616a40038583002a005c2e7856d085234c40168c3f084634cc0a9821f80c21b443678fd9209643842d18d410c5a3512065c4291a6210bc604802d000e160c61f838f06fe032c028829d19ee16040a986d11fb2402c8708401080608946a0844309220c0c15b4153831a072466940cb885234c42178c091a7e30fc1c7838709f2141464980570952126452182651a220b1c06584231a65032e03681e103ba45ec43f4007843e002469c8c3f000e34c40248c0900a6324c0e3805519ee00b4064c6310445001e0048c3f1a72087c2bc844701920a5467b8047181200b420087570eba1b7c36b8153000e049c66940078112001c065415380a2324c0238c090386334a064c4f90a120fe42308009187e34e4223837f071e0a8c52a4009843e0dfc1c782a30012313c1108d550dba306402392550f421c946b580471a061604109804519460fa401680b1023e019c49e80c901321b6c37189b50d661c240a982268f43002436e842518311c969358c7a8dbb002410f82211aaa313c01687a11a06014465187251afe212436e88811b211b7693782c30dba3482440c61f0b3244da424c009043e08846aa802d189e1e8468180510e4a35fc6518c7b0fbf016c87947259aaa1e84681858919461c943678f910fbe108c6b587e31a42210e132909c8fc707840ee85a70f1e435a3efc06100be01746b58d21198216b413282108f4304a414587090daa1e846bf842324be35aa3d0c28b0e121b5409491310116469463d805f1b2249bc1618d208443313c02a925504411ca602e81b9010d1c960e3818c8443012460c812900aa340c0298ca3005a102c20482710da21b3c805904b209208848d8857f060635fc6ca841f1ad643bc32d862d1b3509c60e3808e8013087c1bf838f0546142427c800904e21c94024846111022d5421784251aa235342bd87288e4b087c00482710a1213e43d083f9088e118439247a196aa30342bd8429083a305460887298c42166c3ef82228e4b087c004837f071e0a8c4218271805a2fbc0248047008a310c92a8c39185e09c42178c4a84e31e0c066c7090eb64302004c21f005a03340048c4704e2312c2b8872924aa30e439287090daa10749288c4309c60622394c02d03be078480a8051188630bc86081c70eba1b5c9284271819a4994004c0cd0012087c1388c2d005a048c030808b0da23f648058729187215ec392472983be078480a8051216d1c9692a9049187109c69298061005a49bc15482c3187630d42d3824324f21c4c62186d500a6021c0e18c2e819b002410f802d06fe0e3c151812904e21c9403080cd0d8231dc93782c31a3a169c93a46c180c218842b8859b22f903360948293005a02c439480cd1aa2015468086c10445033609480cc8e5318842b8859b0f4244c2392c02d0e5204a41498d670c421f8c368870f0e4a0ba4154884900a6326c9378c752142062c68c81b90b6a3fec1a18cba9093142427c84611a9a111c5b747e38ae214240ef84ff09f214140f08fd92016088c67f90151a9a1eae22384008e530a4c28484f903c207742d9841d08c2) (q (ReplayFast.packedGroup 6 0xec37340cd8196001c215809d04ce27840518221015610bc034838f070e07746118b3108f20b1484390af0199308e003837f019610ac04e835b0a0a13e405580a30f4212a41c7829d13c20884217806903ba17f490b90871ffe03324f0c0cb0856027405480a303be07844f087e700552786065842b013a02a43f544c580821604611828a819b337461a8ccb234a339204ec83d019601a46408047019a131461c812b013a24ea262c0cb19020dfc1c78047053a28d40228069098a0a3c61744c5819a0dfc1c780cb1902011c14e804500d235940508c4309f2141425481c509322782066c0cb1902011401684c500d2363c61a8cd7191203348d84d8f808e332a640c1df03c220fc01544c59b1e32046258069071e0dfc10b8015053a340414784c49b1f320462580cb00d20e3c0ef837f03c220fc0158047053a34046b2c28f146934be1578a36990310bc0654c239fa610025ccc50909fe13e42828c47051e33fa4bacccf055e339244fccf5055a319a3fbccf521423402377c38f070e3592262c1df03c2227444f802a893b30ac3478c2285d714241c784ff070e13e428281e103ba0b1c88e42b780be131486540cb819601a4697849d1896360c60a802f02520bac15b86ef1a3a017c160c2c121951bbe1f9812903be078410c802b00a601446a88d0105161c2436a808f0392337215bc2eb0196127415b8c148d7704f44b042b7993e13e4282841d095201a4625841d1aa2126435d8d01038e04a4017808f0da23f648678d8703c2077c1f982170056001c15b8d8e8d7700bc35d42eb819612740348c4b1a5e0e3c1c38d670dde0aa41658d831ace167c60a8061025200bc66e90591f9611fc04586d30e4e181c17546ef819612746978d8300d2312c0f081dd10fe045c63b449d9a5e01a4003838f06fe0e1c2c1849d053a1bbc5f78c1f0fee108c60885c904ca0b1c43f926f17e51fde60f81e103be40541c783870b5e16b42d58221180a0b1c02882af17ea309c6088c0d09fe13e428284c90952126425b8b988ddf01a44ba8c81071e34bc1c382cb03c2077c1bf849d053a40544cc850909fe13e42828ff10b2e16bc2d6927b1b3e1fdc3778b35165e3fee303900e9fe301a44ba838f1a5e0e1c16587f704b649ec51b4d9f9876349468c887f18d11fde697897500d232041c78387059607840ef837f093a0a7410b822b04ca00ac93d813d0fed3596163926e933300bc01a8c4292eb0dfc1c7849d053a001c2c18d2f12e9260e2d78d9e92eb07841c7838703ba045c42182c6893b34bc214849d1aca11ec5988ff092e325c44c1897505aa26624c1c2d105b225f24b8c9711306262a7f8c06919020e3c1c382cb127e49ec7bac5af1e1709a412d4dad9fe217e26d3c3e123c61e226b2c007085212742c18d2f00d20e3c0ef838709f214140f085fb0aca159c2ad802b1aca1724253826904de0b1c02b926f190249ec6d3835b06c205ba6d3d26f00d229cc09e897113070b7c4c14d65800e160c2fd855b1a5e0e3c1c38d6524de367c1634da39872341c67e81290b3e41626cfc2690b91359609e84ff000e17f434784f90a961202377c05b0ddd12760348d2f000e12745f74b3188f63f2a24ecc0d183e160c1c7838709f214146b28843180a0b1c157826f046627746118bf5095e12745984d65983e367c6008d65051e13fc282826921ce08446138bf9099a12ec5914d9f98020a3c60f838f070e301416382af1499359660085970b5e16b46028c11055e01b41458f93048534be6978d649af700cc0178c389acb001c0658069189630540178129182a3ffc2cb85b30b6a3c2c68e808b0d9e49d46b0cf910f1e31da6a4c06120ae43ba697cf9d000d34ae13285c8888b120c222914685d707741758a3104062b2a693c18d1885343e6a68cc719f5342e61c8c47198f01848d34c81824604a46164b6f80da1ed243fc0b1023e212623591028e4b16c47ff406780ce44120c6c5cf0b1a115c2fd40cb80d2001c1c781df06fe0784065818d17de30342c69015053a30048d28c1f0b9e19f46118c2b0d1e17e2371c4310dbf16cc7ff463180a619620c6c069000e0e3c0ef837f03c219f433d818d202a0a7436f863118ae34248b291a500be016c6cf8d2719020d148b046df98b6342c8b291a500be016c6d18d2b0f4e320a318c1e103be40541f8863121c6317c6879165234a017c36f463183c2077c80a84a50dc6317c6878725005e18c48d846e38d1e1b8a392c1df03ba06d40e081c7190e0d1c0d446e38b1a0fc40ef81e10bf217f42b38f74831b13e42828d5d1aca06346b040cb800e0fe433e867b019613e42828c231856309c0c6c58b21c618b4347920f0951032e00380690cf619f401a8725031a1d4c7ec8f9120961e6c89280cb20ca21fc371884900c21d5c26f808c909321246b94b5596aa16d42d88d2a96ab368c2dc8d248dc71b8c2d985b71b4521fe02f824305b6022a065c069000e1c940c68fd90f36449401a867b0cfa0fe427c85050b2e166c2ce80cb094e1b8c424c4ff0a0a35dc68c862d0f8d032e00386e301951c9601a867b0cfa15d436886d51fb21e7c201912509ae21242cb859b0b3a00d42ba84030922032c1f9872490931b543cf9125006a15d43688fd90806124443f86cf20961d5c42480ca90ff368c6d390e31b3d21262d985cf07e6) (ReplayFast.packedGroup 6 0x2cbc6d1828f05aa0a9a6aacd3318da34d469f859912db11ac82c418d9af641a40348059013a001c2e7818d12da34d4698808b0aea1b447ec84010c26110c2a8809092db021404e86bb20d20274042813d12be0b544b64d398b42432c12182b918d934861c3806900f60e3c04082c500fe016404e800719c210746908d3f1a2231b48bd8c3e9a43348463e8c7718d243646384d21837a1b3c36a8f910f3e34243d191891b05342668e8d25224a34520dec08f226206f2681cfe70d1933862e78cc18b66184a651c5b51ffd31ee6cf8d10989f1a9c23c85f6846b013411a4bef97de04745fe4c198b1a014c2528457081d1296252867d1a112cc60fe8ab6837b30d40de8c328fdf16d485747e38242049c61647ad839602b23aac483013908d62c7829b046912f642a820310dd12560ee883b03fe2152241c45d20f911a609a806888cb003c0218068860b4204493400986fe13e42fe85fb0b161a52003c007183210946b5842f1afe166c0ef81dd00121d4c825912d0cf633046cd8071068e073c0d44009800e30641828d550012340c2c0804103be100c3788491194601140e8816c800f0c146aa80091a06160402084650da23f6420184910d9e412c80580071ad6021421890e121de36546cd85850c5a463c32d446588ca04640038d6b00c20c146aa80091a0601040454465800e35ac03083051aaa0024681804109fe14142328cc1099607040468085000e0c142188d6b1aaa1b443678fd9209643848778d952252366a232c085000e0c142188d6b00c235540048d030b0201040ea8465092a022c8308d210da20a2403e8fd9217601a2232d01518f601dc7e541838eaa44ba003c3051aaa00246818041000e060c04681c919c1060e0c18ca30012340c1828d550b0201040ef86d11fb2402c201822509220c0c0b988211fe1001e0c18ca307e6016402f8d2120e6012c00341838012340c2118d7f060a35542c08041038e1bc4879875d00b2016c36b8c7b24a6023a004c009001e01340034009801235fc4ee80091afe10bc60c84231ad601841828d55006a328c0c18265225e34e469086cf21ae3e443f14183801235fc0c18589063208da0c1c0091afe10bc60c84231ad601841828d551b2a43843ae86d713ba44bc6514009a1c6002435c8c1880130c146aa8575042e077c0f08035001235ac1f9802b00b201fc8798cc11946070404686d11fb2100c87084910fde3652004c0610b360c146aa80350aea075459880c30306046c89890590da21b3c36a846908ca11ac7ec8f9120961e7c6c8840308021d5c2e185150966120c39f87af097a3484312800900fa330482e84bf001512f63c786248307030c18280610b36355401a83e903aa31ec6278119011641640348d390da21b3c36a807700f23e44825879f198234843ab91250f5a12f429781832319313e03083051aaa00d462786cf216e022a627c06103ba3e447e5811300f20aa41218d20966301841828d55006a07840ee8c4f21ce31ec09b80df1662110c03c8401022634843a990dd85524372873c3051aaa07548049015824634e2804c061006a022c82c86d10d9e11a42328fd9209646543ab4305871e077c1bf81e1085210742158d7f1ad630642cd8305189e1164860804f01ca046409b8c7b19c234e414f81c9202a023c3678f91209642848968d2100fa3302182c42b1832402465181c7060a340c0f081df202a00bc20e8d6b00c210a46bf859b011a1b3c7c8904b225a330403b807d18f634848508d38a0130c146818055085235fc0ef867d1b2a12943f743058856306401783051946014c2158c19005e10a46bf900921c719f46ca5009860a328c0ef84a5063605ca182c42b183210a46bf8577083a35ac030859b03aa44bc367867d0cf6412c6ca8d9b0eae44b425983052012348286ecf910485435e02c85a70196330403b913f18f51f062d287c0a183013c22c907ca17b0e3c1bf81e101be038c026829ea17710a46aa803501c6110c8c350b7824e3382839c1df03c20864040802aa0c316040209057a0c241227f8c00f000d3f4e29c81e89caf495414a8cf69b1f15c42e14d659ade342e66180cb1a4932067b783da988702048884c23813a24ea373c53923be3da481b42a79a16312a110cad101f22c82066c6e7054e09bc0348c09019a2fcc03c822100b2027460c8bef0526308c03d8c11180a169c600822321761c0a153c069001e30240668bf300f21b9c1bf838f04420a8c02c8c1917de0a4c03d8c11180a169c03b8bf903ba2b441538c0104461c0c7c8904b21ba061c20a4c23980a302460f861d13c1088603480cd17e601ec6088079180a169c03b8bf9181201646118c1f0442432a611cf9d0dcd2786157911721951b9e03480cd17e601e46028c0917de1b9c1578c1f0552305403b8bf900f60e3c1bf89e105463064149862114bd278660885cf0f0e184c2d88c268dcf2fcc03c8c0500f630442d3807717f2016412182219cae1c4a066c069019a01f45fc80e9013a077409e917517f903360748c09071e0e1c60282c5055a027409e893e8197070485e409d813a01a40658c3f024e0474604806f18d9032e096812b024a2fbc0378c2c813b01a46698c35023e04a4632806f17f901a6065842b013a09b44f080cb0856027405580a300d207743d080cd210230d466b8ccb1912))))) (q (q (q (ReplayFast.packedGroup 6 0x118c22e82ea88c70134025804f001e030c28484ff09f2141414480d508c63f64805878319fe33ec153812d1995118e23181df03ba1b443b0808b011a048c09681b519b6166c20a84b31f9606ac63081b918c5118e0f081dd00c2017c02d8d1918ea0b0c08642eb809a012c02780c303ba038c08c82eb0da2022c047806100be01740da8d1924b232ea175c00720160bac64b8cfb0aee08942fd83070b163572175cfd9000e0a9c64d90cf1ae6162c2fd42a783aa01842cd808b20b21b3c825878d0829002600381e11a66018415382c101161b447ec900b05d61174072804f00961b6c6988c930806433c2488d4121920022175c00705120a6c3c18cf68583078417542a780c2001c0f08119054e00b401a80df08be34c2153c119000e120c08c859b01860754027804d0db634c467b82a701c60a243c187030e12412c3ad8413082a100421a852f23510a9e22e800681f7020c00380fb02320a9c6998d3f00c2120c016859b0186001c0ea804f009a34c467b845d01c60a243c187030e12412c3ad82c0854f0464003850909fe13e42828123054e118c807848308cf003c7e544638b36001c30f846308ba41f4071802d009e01341448cfb0aee4972231c59b00c2030c0ea8035224a1e6c3cc8fd920960b06209841508ce118c8d442a7800e35bc22e84832182038c016804d1a9a0a2467e9125201a1e0a07dc08303be077407d8219054e1aec35b8d6f0b32187c16091250f3e1b54045808f00b201740da88b719750b0600381df03c235341f8804f00560b0402c919a8d6f030c00381d503c201842cd905901161b4436786d51fb2402c825879f082a1b943d1878d1ab21adc22f878310930a24072478d8a5e15d43c684008f4714bc06181d5009e01346ac8d070aea461c3c6c43523291b96003861f08d6449466386b3009e013468746b388ba0784359813701bd1aee10c800703be07840168003006a00cc35b861f05822124359807900560fc468780cb8536032a160c50909fe13e428281e119fe0b046a646b783c235641608d068d67078463882c118cd0a9e07d8083000e07841538d5505d700b417542a780f206f609b8fca81f7020c1c78387058e03ec02f81bd1a6634fc3d282a718d90bae01a80331a6233dc160c45f05360392153c1dd026e044a128c05f001e00b493a41bd81f6017c04180c303aa06f4128800f005a01340458d0705660baa128c1bd00be030c00381d503c2117424180e5026e0a6c63e8d0700660acc04541bd80be001c0f0861f2196278438982890daa022c01680ca81f7020c00381e11a223464692861f198e33d4079c29b009a032e22e80e4810701a404e80591a42020c03c807701e606f40658c3b1a3232cc017859b1ee2022a065c069010601e40798d21037a01dc0658999005e00c461f8c4701f6314c6178b6f0ae643a462b40cb80d201dc02c809d01161b3c7c8908304a20abc69980cb19690946034807900ee35920dec06900b2027469a8c4b1a3a360c01782c081e7020c00385cf00d201dc03c8d2100b202740de80f3188e346465d802f01161b3c7c89083217e0aa49008d7681e7027403480591a42020c03c8077000e173c0de80f30e4a03ea079c02f01161b3c7c8904b01e632cc4c89082837b359c6258d1d197a00bc2d387870116362c36790dd240103ee6198c3b0f0e316a041cd2101f6020c6b38c751a66311c00391310d9e3e448508d1900d20164007809d1946311c63a8d6f22f6367c30f82b1000e163c89886d30e4e0ba41449256810734840348059013a020c2cd825100fa06f4017808b20b21b3c82582a7225a318a153c06900fa001c23580f31946330a0dec59b185a30cc7b881bc84a3166c0348059000e0e3c1c382c504a200bc61f8c2d18761e8c3d2871318a61d9c2e78415240212dc62d4251870e0e3c162806900b20274003850909fe13e4282808b0d9e3e441288c6d18d2432c8078d492266320a128c06900b2027404586cf20963e441c3838f058a001c88682511a7e173c9008d491a89094685086151b3d084e2ba8400810701a402c809d1a6a312c63b802f01161b3c7c88083197a01f468e818d8b4e1e3a041cd3518ee312c0348d21010a05dc041887f1b0616d40c0cfff000d03ee690806900b202741c7838703ba41a46bd808b0da21b3c805904b04a20fac0c682a9058a094c165807d049203ec69a8d01189631dc65e82131cf20a3c05886b70a9a2b440c0841481f70fac04e806900b235ec04586cf0dca412c834859b082a0a9c6338c39196202c407d8181030e229c35942a7813a01a402c808b0d9e412c2cd841507d61b943688213054e31b461f8cb501621adc0c080fa854f15dc2cd800703aa459461690091a4d09466b38d3317321e0c67e418d80d20634042827504a2027402c8d7b1a42022c367904b054e1aec6bf8cc71aaa459430f8c528d7742bc00342a780d2021413a825100fa027402c8d7b000e022c367904b0da2402c00e8d351a02312c63b8cbd051639e443f84bf1aa215fc6c18d8b04431e346c3418d813a34846bd818d1aaa142427f808520d201a402c84f90a0a022c367904b1ad61aec1108d7f19fd088604e806900b235ec04586d120163554110860b05aa1e0c6c14221a0d201a402c809d03ba0a9c8b2828f044231da6bfcc67221a341a6b5cd7b1642) (ReplayFast.packedGroup 6 0x87c03c8d1921963e746b7421f89fe060427c85090a0a001c00480f3085235340de8c4703aa032c04e806900b2022c368900b051633fc3678f910b0608846b78d39108634620dec00703c21174241813701ca046463a829b00b633f4019808b0da23f640f09061037a461a0c0c007001203cc0c080cb806600d40f084291332032c67d418180c203cc004800703c2087c0c0842908ba120c09b80e502320a2414d808b0d9e412c6bf906118e244346ac427184ca08d20c0c0090b52060210fc00700123e7410f42218b52173c1c78387208a454c2d485cf208601a210fc061013a022c367904b1f2201a40ea80070012160c110821f0b5e01f4138854d0b3e314c73c8d2b1afd09c6030808b0d9e412c82c841504e212e4661427188d612e4631422180c2027404586cf20963e44034807900ee088420a8271219612e4659427180d201e403b8d0a8443167c2d38d24843f104463d927b0019075600380f303aa34cc03080090b0607842148d31043e117424180e502320a2414d86da843f00d4699806109fe1414034809d01163524367821f1a8a3e4482585ab1d861724688824d00fa132c33941d583aa01ec636838707e603cc839838f058a344402f80090b5a001c1388c3f22f60882138c1d500fe32d40e0838707e603cc839838f00f60b14688805f001216b400382c1011a1b3c7c88d39044342bc69f41d587e603cc8398d1100be0024034841f0dca34c20dec443109103ce0de81d501e634ca0eac00f037a001c004806103aa3e746888d3f0dde1e9463641d58b5e09a48a841bd801e00241c7838703aa16bc11081bd05963c2a0dec00f037a01a2128c2031361088600481d50b5e06020eac1d501e6001c0048f9d001e34640168d250dde167c634812312d90756079800f0012001c11d805f1f3a1bbc93d81d50d9e3e4486582430b4e35ba0eac00f00d2012c016808b011a071c15340fb8b4e3dfa079c4230011020e4a08155124d002604180091a6a03ec6a8803501e634741108d6703aa0acc2d3805f011609446b086ce83ab00240798d1d00be020c69a80fb1aa200d4003846303aa022c68086d10b1e0a6c11c8fd9062e0c6464f90cf1b0d088600480f31a3a017c0418d3501f6354401a800703c20884007807b08c6075463b808b1a021b44367829b1fb23e4407290db088643c2110c3f30012020c0ef81e104423404135c217009a00aa110c08301e6002468e8d3500be03ec6a8803504e2022c3688fd90b02075402586f1193d03ce00480831a6a03ec6a881dd01e60fcc83980810096013464f8d010b0209c4110805d197a49640da808f04d61b42138c11902463f2c63b42218012020c69a80fb1aa203cc1f99073009a34042c0804b0442327a079c00703c2359c13880f31a0109c603080fb1aa207540258c9f04e20ace0968cdc84e316040308221806a022c3688fd90de1075607d8d510b0200d400381e108c6022c83086d105123f647f280e481f7001c0ef81e107e2013c22f80e520fa0a2414d81191a0200cc07d8d1d043241cc0158d6700b201e403e808b18ee32f436886cf2016412c824910d097e15fc6c18d8b16aa088207dc0330232017c04586d10d9e402c7c890490a9a1e3c09b8c768013020c003800903aa00b401a80330062107407d41d58012020c003827103aa0acc39481d5000e11741f990730f4e013c025804d18e234c464b8cfb00b6048c04581c70da2279480586b31ab90ace041800904e207541f982b320e6013c025804d1a62356430f82eb0232048c7e58c708567020c004827103aa107468a81bd00be34c46388123011634c493d86b683ab001c22e80c303aa07840078059010201ec072907d0536046420e8cfb011634541598c7084e300240418007071e0e1c0f083f904e21294007805900f60b1422e8ce10906039408c82890536022c8308cf7113e1ada252c2710012020c00384a50e530e3c1c38ce1037a0b12252c2710aea0fe400483f301061294688805f0dca012c8798c928dcb001c22e81df03c2120c01580e50232085c14486dba0c233da252c1bd24f6129402d86b70d77048c04546b78d9e1b547c8879f21063422252cc69094a017c3da427180120fcc041808120e6012c13881190d76048c35b8fcb18c11aee08c80811f9631b40908cd28d6f1adc04081231102129235bc3f320e6013402580810f4e0a9c08c800708ba038c14487df22fe319a153cc9302463182138c08300120fcc839804d009616ec2ba8007054e09c464991251ffe329a138c2710da23f648a146b38f06162c1448090894b142427f84f90a0a06f480742a7801e07743cd879f1fb2402c36a84030116023c02e81b5054e496464342a7854e236a175c1dd19f6325c2bb8d590b32170c3cf86d5011e1ca40da9259196d0a9e0aa822481f733ec64b858f05360c5c11c40098106001c07d85cf00120a9c0168035006600c400381e108ba039414d8cfb191a1634252840e854f001c17582a708c7046424142a785d6030c00381e108c6018404586d11fb2402c22e80e50d6e0a243c182a70d651ade030808b0d9e3e44368900b1fb2001c2e780c309f214140f080e505120a6c3c182a70fee33ec10c85b507e2163420785f7183240cc2554463800e078422e8483026e039463a82890536016c67e808b0e0a1e0a175c0070b9e)) (q (ReplayFast.packedGroup 6 0xad439d4d6780de02b26b2c53f03ed35861e180ef24510af61e186090579357629f81a503ed35662db866e8e3f182c38f4d558b7219ba6a8c50309ee12a26a6c6630665351617183de9a831abc3c04d3f8d5e3f6a69cd23f158934d629a9184991b34cc6468aa0861f0e2c187829e9a670d6c5234d318d020eac46b829f09f20c6434c4d2b87763e2a693c40f235a013c14e4d258abe498a600c78d0cc6300267bc5ab19ee19ba690c6610f1934763038ef4977f19845df4c0195ee2f0c5de8c011ed532ee1e28cba9a33397479981231c0134560f980771ef534463e18d0f9ece1292685ceb71c7a0ae47634d098d4e0f9a683c0430159340603881a899ff198c3c64cfd87160a72642cf670d3930ae6428c2b0236317a633c533078a12940c38c6699f70f0c8e64cf78aaa172267ac60d17c1331e3318ef8997b0f0465e4cc380e206ba65dc27b058a3f14074860319763f4a65ec6090d9232ee7b48f82996f05ec1984cb58a7240da659c3b307b519d633a8cf29963038c5568a5d018a384a653c65f097d326e1cd8a5c991b32341718aca992f3ef455b4c8d8d5e3b3215ac2b50d39321e29a8b94990708a4150412f92da03b40974c7d9f3205d263dc119090125ae329896a98ef14d48ce4c75809e12a2638c06f00ee074a636c3b712d931a61ce8c39876e0f743a38f6d1871056e43f87dc82af12c4267400582b600140ab4c679ed2079a631c3d101cd318679c8ab698b70ee47d14c579f06400c7e94adb8d0a09fc1ca46c98a722b6a098c6c9026104be09786f8856b0dd415a832e98a70f040f44c2d9ee61a323e2c1df05ee1f12453c10b18591d968188765114d312e117907e988f18ec3454c3b9ef602d450b4c3992da2ada619cf6f07b9229e28c85e5114d30be1c5837d071e3022616c1090055309e0f98f9b035d30662f08b6c982b0bdc015471fa06a0f0438f46c98d921d32608c2c717f20b2a606c281059d30267d6915f07293016176838b065e08ec1674c01977a03b457b4bf980f209725ccc22904e92d5617c839495b703ac0f448d78756235a568cc81206d285e0f98f7b00ee04424f2c04f081d278601081ae933301cc12b428781760a1a4b6c0ed0a6e07a24b5c4070959236e6788f6491af0a7c185c30b072922de16b9018914f0314227489f890e129a440c27f230521fe36583da90931b2c1ee4843879e0e52418c187105f14cc0f346298bbe18a43fbc5df24211fbe13d829e8fc70f0c8e247df8b3a363a064c0390191062602081888f4f0f0c8f0409383f2024a016c57f00591e9629a92368f47082c922478d8a7246da378c03f0de1019603290da897f14e425f44a5877e12923abc041230d08ce2c982328eab00fc86741418b1205023a8c3cb207d1ca60ee87508473163c11c414586220512135c59104d51bbe02a916c8dcb0ea490946db80aa42ca35bc3cb24711ace28885448b4714f42a5454d8a56476225fc3c50d3d12962988f40893b14c41dc86611f1d0f5e1cd82dd07ad12561c28379053d120e299817d03cd11a616c87ba86530f341944465873a45a2231c5f50d2d08e6026829b04710e1e2c5828c866b00d42ba859b066a023436886cf1fb2412c20184d70ead0cd62cd80350aea138c26f90d308050cce19a8373066505160a2803685d7017c84142719fb2402c50b426b80a6457210fc0410b02100a0dec1df03c209aa066c58b218d024e0fe894e80b31f8c61a811b18c900b61838224801b416c1214009837a002404980cd000e0e3c1c3845d001a0b141388c1500b230441f99073083a00b4025804d181a087c5fa8c0101c61264144818880b300240498271037a0e1c006924700b20334208841f03be0784417802a84e3001c0de838f070e003416585cf058a002404980cd08ba160c1388429221e17dc6008c0d051201040c484970939003602c800d1eea003410c80590012024c0de8bf31812033460a82eb183e0ac430f859908c630441f99073083a012c606913717e9118e0ef81e1082211ac46b802b083f013c21842eb801a1fbc003400d80b2002404981bd17e630240038c05055a0194175800d18210bae60280cd181210743948c0d183e43642118c1480b3024c00480cd000e003c5fe81e108ba039414d801f037a2fcc604838f070e07741758059182241cc03f8423058a2fe413a81e515a501660048093037a2fcc1c784ff070e14140ee841100b20b1403e824917f2132c25c81e515b501660038009012630240de8bf305d6016420f807d180a00363d2800d183e1c4c2e787672402168c613441f882213fc28281dd17f2132c25c81e515d50bae15482b1055a307c3f78c04837b002404980cd000e06f40078137090506f60048093019a077483c8009012604dc06640f380de11a2049c0f308ca001c04981bc81e7119400380f3037b06f403440f388ca001c27f850500ea01cc04b809500de01c426580f3070e0e3c16281dd12c224a44aa896b02fa32d465982ad18c50b0624a87ea856703642fb42a782f632b207dc06d01f5088603687a4843f00240668575000e1174016804b009a03545fa8c010bfa1274867830700d507562d3806d1f2220c20dec13b090506060208581209103ce08c875481970abc42240098012108c003800901e6032c214818103aa35340de8069013a016404586cf1f22) (ReplayFast.packedGroup 6 0x118e1d78462a1f7098414e50f1845630027d4c60305fd3b0e1d783949ae7147c20384609a4b163c2fb4d198042006c0884cf389d2465a663c5530cad3186025816a9803036c14e4ba18c6e1234180410b8216291a480c3af0bea40547d3410b98022e84630810b191a28bc2f98901150524867ae91de920328bc1e28aa1073235cc1ed45f3848e0f3465d42ff848e0f347e2419b87723ea2085cc0102160ebc1bd8ba107a2318413d8c8d0d5a098c17f822b04c23f14162810910de17cc0cd834d247e417217fcba11802098c630810b075e1ab41bd83d1191a240408482ff054224847e285cf1a4a183c2d485b104ea17cc1a680a3033524866008ba118c2042c1d786ad07a2323412385f292031ab41e8827b1fde0ca41628fc115263eec1338d188be717cc54942ff98c22e84600810b06f60ebc35682ff15260f4464685f386ca331c91c867085ff042413183d10232091c7e28d25247e41741a6819b01b61202131c3d10ac2159c3078ec2821730045d0810b1f56098c2fa8c7a84c730045d0827b02163eac1e8892118022e8463086af04f6042c14e822b042e33cc43783d103ba229c17f8263220a3f12131c22d042e04648788480821730040858c610d5e118c63d410b98c21aac5d083d103ba300413d890121f6042c3f789210fde21bc0ee83d10d56240413d8c7b152617cc06d85ed114e0bfc878856d1f8a16c4663410b98022e8463086ab03ba0f4448090fb04f6042c7f782c504c63f047dd8a931a33198c68c410b980208ac5d08c6102321aac0ee83d1120243ec437827b0216229c7e282ff220b3eec63086ab198e2a4a87dc3d1048e3f147df8cf30456036c8a087ee99e709ec67983d104f6091c19482fb1f8a34944534d4b85c63d82490cfef058a173c125860e8217042c08483d103ba09ec116822b01be00ac17f90f092033eb4480892105c6352a679c3d103ba33cc1ca50f184f6092c161856d0bda460a17fc68305fe0e5286ec5610ace183a86cc0210026037a6c8c02101bd31865d08c01191a0f246308a83145e0d541e28cbb1526364411d82ef211212fa867cf6d1ece315a630cc0117420f2413d8c8d06c22a0c4e38355152636441df82ef18c22b3456590e7158a433c5568ab70a6a1e4c30384350fae461439b80e921b9433e29f83a703ba0f2413d8681072a0d547d38037029207ca630c3bf0742190c8398c609b3f14c429a8bdc9a731a9c8e54cb18732436a643c5311b3d2e865d08a71078628bc36486fb0fb643ea5d0d0f11a7232345508c8717062e8416b8cb0990f433c1cc90d91712198c65987471ece321c8f650d987320b5c1ee87471ece2a4c86c84ed056b0bbc15a4d3994e243c41e18aa1191a2a0c16b839907ba1d1c7b38cfb1a71440e16b8ecca1f731dc55b50f787421fda878ca4721e2323454150f187960d841aa90cf14e2271c6c88a9305de2adc30685350d461f5c39b833102ee05fc8a58ac499eb33d45ce90e98c0e2e5267ac60919e9439e0bf90d2a1c70f2c1d383e6856b198c15a50b3a1661d1a86dc3b907b530e63a38f67239909de3318276980329746468c0115062a841cf82dd21b630e451750db98022a8416e8c8d15060e7c55083b907ba1d1c7b38ab70a6a47b46c891cd1a7132c67c78bae980330046468119148e2a0c565839f05c20d5486d8cb084ef0efc17781d70a7212fc3c687430fae03a413b873721bb475416250db8a462a4c1df8d9115960ea41b089c7156e1e4c8fb90730bb618ec34c45ad8b5a15b286ccd9123d935761e78d5ca19f0f0c1df8b88980330045664c69848e3ec2600d0cf148e30045508a5d145e0b746344c0186aa3002867cacd219e32345418a5d15420b741ef87470e923d9c7b98fc909d22a841dc8f35239a34e454950cf959a433c52350d7809642b2869c3bf0cce422c25250cf991a2a0c1b08355219e29726d6c58b1b59433e1d189c71b222a4c55b83bf0c8641cc79c50c785f60e52860c27b1f5642ee14f804d216f162411b50b39eda3f4a841c5850b92157432b4c57878a315a839c2ef0faa1f5c3978737061206ec1985069808a05aa418c3bd106141862a88656a0bf0524180505b80aa45ba822c5850cad410e009801b01594056151829f20270134388500f884a132a806c023002a037a5dfc663177d35ce6c88d730e8d40261dc8fbc9f1f0ecc33185351f1d400e007816c9f170b2c163807920f130065178f8b17c203b46004fff8a720f140f34ff1875a194c29086989fa70f147e94fb98cc63ee2206c40d02d23fb27f3c55d0b913f962af85b1181a00aa5ecc5e517b135960748d649f17045455b4f7f877214d41ed8f5d1e693dd630180e905913dc62428f41880e3fb2785c0ed0f193b0e10d8219058d39767c183c50a7246d26d1c58f0bf1367e33386a29b371a1482f473b890a147c20384a6864f3d9c19386031f050c9e1de81d71eda3d9c7e9832701d21cec13b82ca83433554164419b8342066c0154d959b1e01f41624327877e14e425f832703cd2d563418b549b23198c5494d8f85960b142da825c9b17147c8094d87801e04426c1c62d1f8619526bfc39b07b9210e17a88428e3f09e438f4d7b878a25b26bbc04502d9120e3ed86fb090535ce7b384be847f0ee41ee423d847e08f48fa4d6f80ee06a26b5c7d51a550ad61dd8f670e66))) (q (q (ReplayFast.packedGroup 6 0x1a0c1f985aca4bf1a14283839309fa13dc6b18d4f07e632d292dc68520dd496633088eea4af132c3385129a2da44a44a7525384a2271c51781fb154149463338796a49b1a14341821707e216542b652479b2644946ab45738aea15cc6af523588f246b27c9c5a700ca3e4c0c04fe587523f928f1c2912091414628d9050935f177c681499fa3c626bc2f2899ea3c7178c2f089a0801b167400651b78c123ff28c1c3b70a5a40ba38fc0f90e3d4586296851322c145a60769166a24714f41e581f2a02700d42bc8402880b1604202470585221c12386c31920250b9e38682e6a24300bc89150b58066022a836c05f01151e5e2d3906c8137111c01d809b0f2d089e0208226a16745a48f650238a5a151481184bea09b14ec8e450038a3e129a202d04d0809273600d9002925327344ef811512512ca62f18b28a0a3129c27d854a9fcb1a9434a4f798a363de26bfd24b0bee1a148904c0985de439a32ed0b307bd193616f8d7e8b730e7416f85e123b635fa176c2ed128a0ee48db864d0b72176c2fa8951127a0b7c2a689488b730bb44a2850f129646dc32685411fe225041cc894912a225141dc8fbd0d5e1f7423186cb127a150e16f83d885db143c4a5896b090a0bb432f86631286150c49c81a50cb9150e4b589511292181c176865f09d213ac7c087d90d8e11b42089235099d0bb64a882ed1f662522176c7db0df61f64363850f129625ac24291b70c9a254428683a90bde1a043f387eb09d213ac4a4860708da11cc2038f41082203a425386490a86139449386b702ca057c49c82ed216a40d40bb893f099e132c1e484ff181216ac2dc8fe5012a10c24b5c4db1299193e2a086ae8bd317a48c145ef8bde193c34c472d87320f6a176c50f1296121432689491e821394493815f236e25ac2868407094e00dc31d894102a20bb48f1872d248e41444a2524786aa24ea922c541246f1abc23152358fb61bec1e281e30a5605dc0f3916d012648a61b0893a92d7059c4b5433580c20cd20f5c3bd03d5367e2958d9e98ef0f0c63b52178a36168a016c03d0059260e2c28982a4270e3c00485db06fe0a8a059c06d0165109e2ce84268e870efc3a14d038a26340a5c2c3bf1709484650d920f83fa26ca8c3c3a30d1538168c38850985b0e746164dd98032003c072419189c228aa0aec15d032112f625e883a98a703ac6294dc18032003c06e4db38b7615b24f2cdd91b6637040948e048bb3117c4f2434b86961322142c2850bb148361d68698a2d345a43ed51f58a5647b28f0c52b077240ba8efc14702d9469e10b91a698970eac14f8c4b054547661dc8ffca38b02ec1ca51b78a26254a8dac38b05ea3042049c541012505862448160a35312240d9464d8a22251a17cc2f90c99210e0ee88428ad30fdc2b4855f0cde1322391c2af0e45469e10d829e847f0e7411f50658bb600227e6d0651f9a084a0c8c48d032146968d28a5305ae29328d2c2dd05a6299a84ad0951275468610389b28e471684391519d86b61aaa8cdc5110a1e2aa2049d0870126150484389388127024c49351958cc62a42187c3ab061d42561008a1a85ef425426440d781ae00aa0b0c2f702c1064617b819082a715440a9519189b62a7a8c7c3b707b941ee289851115611936326907aa31b28f4105893aa31328f41018a1aa30f080c41b51858a26143c561517f9532080c513425184a245fc5128251841209428bfc1fd137927962c689e49b67048c08f8db2a2fb0e6c1ce8a60862713941894a15818a289a189c4db09c22852185c313061545ee18b81d2a2eb15043d190271289053e17b815d029d45be0cb84caa2db48d44a28203127130567d68c1507293ae615882ad1d7145a63bc854493af139427089d695ab255456a82d715a53e8e232839d1f45459e29683b722c3151437981e8940f13942708a06826304c41ef49e18032278262bcf671eda09ec1e68c56a2bf006c007817283d714cc0c381eaa2bb0ee43a791cca29f32dc17786bd0e691c6e3d38fb50fed0aee304853903ae0bbc1df82d50d7a09e43ea86f50e361a8c0f3832d0575452e7da868ca20b18ec882514785de1af28a0c2eb20c6459a89fc5930cad1c1604687052091444e1aa835b0601392e25c8e4a9937444c6b743498692326a6ecce131bb2046c71e4043808641fa6c3c0111b0d44de008800f021d44ce8218cc2a227008400d810ca20f0c041ca4c9b829218d631a830098f714d407791068217444c085846318f5042e0858acb05c6325e1dc8c9b192d44c62908fda82172a8488e810aa11b075c517410b8216444c1d4908ca2272b34565911307720e741718c9787b21d1c7b38c96a25703a40ca5113a2262a82894caa103fe28ba88fc5350c0e4682889c10b222644748435113a1c6444a88ec361148d446e0c390d2a227291c889835b1505444e1818acb159a29742f082e10c86444a643c3bf190d1b261e186c8a00340048e351178a7e4312889cf311b5a3ca2886c5e12219444615c8f08a0a30e6418444ed873a1a3215acf67056a13b479a4cb58b6e414237bccb50dee443e39b910e8d7b09e41cf86bca21f198c65b510d8c861a2265bc2ef196d441e30691c6a20b05441844483878a120c8e64c198c2a16f25edcf730fed2f667df914096f72dec5ed8b7d0bc62fb25bdcb7b0bbe30625bdcbd916f5) (ReplayFast.packedGroup 6 0x1c3461280011fb21e6c8924001805e134433b800118521ed47eb8c0682b315c404d861b0c06176c0178681006a44943cd879d0f3e3f6439386d5042608cc3868159046a04b433e8cea846700bc1c88381054608cc62c875518620c5c1bb423592de17944b4860d05d105661c88389023204dc836808b0596016c6218c6a82a700ec2b880471a9e026c624802f0e1a0aaa01dc047007635b4340815908f21a9c6be403b805e1a14341821707e615cc0a98d531b0208d42c78c4d044215b469b803b1a3e165c2d98d85055e05c4118c425182d05c6094805f22f1054e342906f02a6011c10b8d570b1e18f492f415387e61a14283839309fa13dc10b815302e2491c892858f196a369460c85e682e30fcc3428507072613f427b82171a76163c65a867b1a8d054e3cd8fd90aea10940b8858f02b2054c2218035080105c601791430cfa30f20acc6850d023492067c03b0f55011e32a81590b4a140c27b84a702b2033c208802f0862011c0b8867d0b361a0465591430ea6412c6d586a7225a11fc8b58cc882b3033c20884f70a06354c32a84a71b1210c424b857d082213f4340850302e2328437887530eb2412c3768231099632fc25c81590c862f9a118c047005e0e4427e83890dc2073c8b58d1f027204ec3cb847f1ef608c466f84b3035a0d3c9294171805e0ffc18b81710b1e2e641bb46e180e645ac1a181391b1e26620b8c047062e074482181708cab164c32a43ff80a2462a09fc91f0c0e245a067c13f0cf21b8409f865f0b12195487787611fb2357c06789dd093232aa067c03520260ffc62a8443019d04fe3708589005e19543de8035027e43fc6a3800b1b5208d48708c5d213a1d740948d2d0dae41b23dec4110d0613f42818d630b561f1c3de8d16827f162401790ff0bb6140c27b85890caa129c370802f1a8e36a424b85c90b522d2430e813e98ab365c33c800a827f00bc6ad8d931b4a00d42bc90ef0ec23f6426886f11b4204fc6544c45902a177c4024c3d994a04fc6cb46e1885e1b825ccc3910702473a370c589005e1b8461285c90b5619e461446e18b12195601786830d0204fc6a88654819f1a1434085f6800b337c09381c3019e001437686e08f0f421c049894e8ecf409c8ba894e846300bc1c88381046208dc2c782a28c7b19dc60c8d5e8bcf19dc6d045ad8b96186c2f34573842e16242d642399fb24382110c6850d060fcc6d941538d0a1a046d185f70536110c5f8803b042500be130826d044208e4603802f1a2e054c19a8d1a886f01448d1415387e61a14283839309fa13dc10b867b1a5a32d42c98436805f08e4110802f1a3613f41f882170b2a13dc3428507072632d46968c190cee34a2017c239044209b46038153005e00c461e8c9108b209ac21bc67d1a51054e11c8d1304da301c0a9812d19a1054e11c82211a2609b4603924d04de1a0c34086c11a46115c33e81531a522e6489f42418d06356211cc26d0472088460c867d184908e660c822104823e443cc863d0f1e168438986d500be448434286810ae608e433b8c59188a365a11cc22104823e443cc843700be18f43c787b50b421c4c36a91210ece1e5c259878718e619c42d88351248e08e462a4c738d0a1a040058c5d188b0a6c6d147878d0a183c3de8da48c7b088460c8c790442090438986d51f221e6460c805f2242168433e8c590f0e08e46cb443784821c4c36a870f1fb2088421b8c190ae6017c2d280350806138c8c945a58cfa357a21bc6830d02169420e82ab8cfa35d2120c6830d02169411082410f1e0aac3cf86d50c7a00d421b906d025a33aa31ec05f044209043c7879f0daa44843cc904b219642842ce824506460bac1548d5b18e6311405a863d217e32e403b8c7f1a9e1e5c8b184b30232405c0458031193131fe3428cc08c7b356c34292011ac510de33e8220855715cc02f90cb0b3a091419182eb055216842e1863d0cee31fc01a83e905d60b6c155805f21961674122821520da1b4436a8fd9042610dc8724c7f8d06358c7dd8d5a8c7b18546d044378c7a153c21b877f1ad531e633e8d4298331a0c34085a484830884120878f8d061a0433e85a51a851e1e2ca86850d020c641148d9718b2117c2ff45a5863244fa120c2210b3a428402f90cb04821e643cf86d5224216944c882ea8b4b412c63f8c55083a04dc05a8d7122c644b403b8cc48483017c865924d0b2a0884137826d0d0a1a0c34085a1048216c46c984570bfe19f45cc913f1b41090692685a50b6609022d2d24d083a16f22d0c6210fbd090692682eb05523062110c26f04da085c69b8c171a3e08842d083f100aa49342cb85b30b6235a46c68787197e1694389878f18f2426c12045a58ece43ba2d0c26f04da305c6a980350442347c69b82410e261b5487c424180be1a141208d8d0b4a090c12282a90c3216cc6b492510ed21b5c87c42418d0a1a0c2d88fbb0c320c8c1548240844309bc1368c171a3e017c69b8d8521961c4c36a82211aa600d487c42219a3e017c69b8d8521961c4c36a9121189a01343b385a1042e0fc420e8d6920e211ac8968c79197e088484dc077005e00c4626909b194143e6930906c8443347c02f8d3707220e241638d85219608843898c790daa01dc890808b21f23132930c12d19bd0b3629c82cc8f7b169c03686830cda1ef433745ad8d0a)) (q (ReplayFast.packedGroup 6 0x207600b886e9017041c1e88fee804b3db47b38f5b004a47b2404c3d11d41201646690091189200e29f85068fff0ee41f991ed0cbe133c0bb8f5b111e3ef444a47bd81d21ef23fdc6a721c51fd629587a68fe30f0c8db47ed9ca6444479647eb87923f1215cc2b91ca11f8e7a98f13055e3cba15ccf0705723caa3deceb91a151ede29585448f5b207400b84e510dd1eae488860712191e763d587f48e4f005c437879d0e4d1eae07688c48f3b0d8441f478f802e21bc26d88688ee317843f14761a3d223ca3acc5e30fc51c9e272881c8ddf0f0c30680ef1a69179e1c885e68dd70f1c90e46e181da348236ec2010d91141e08385068d9b452c7c1462b86fa0d0c1624629876e1932313c00919a6188466e460585c218922f3c001053d16961b687f68ae700041c88381053d15961ce87f68abf144c1ce91828aaf465c3c5451f8a5214b444744af8a3e12ba24dc51110b5125e331800a88273ed47c143f58d9a49c2113c3b9044d0dde320811a844f0e6461c90da82171abc085411b873a1baa014c53f22dd00960bb865f099d007e1f88e16802f11fc3f58029085e21d4113868108f20ddc28e8017004a046c2a5853d01be009400f810f0aca157c3078413023b04746dd81211c110476093811d1b91046e113868108f20ddc00f862b02363f2c615411b8aca157c30786810a3a007c1fa83f7004a142c29e810f0826377470c811b1c7d104e303886086ef007c00b837720fa01621f8c3f1024e04b471143f19bd204ac6dc40599f9601645f78bf2844f089c43a4231818a385a113c5650abe183c01485bf08f2089c48e8915085e11fc29a8607102a0fc4209823109361bba209cc1f18420dda1f8cef51bfe08c609681210c4e471c3b887b6844f15942ab84790bee157c30780290b7e125c118890d085e11fc2ef8809000e089c1bb8df9025a3ca2113c5df07e60fc40008c1b1b2635b46ab8d05025a018430284130b0218a43b083a10746402c1134231804a00a42b2855f0c1e11e42ab85f7092e179c2d2801f08fe043c21786070dc2151c11886dd0ae6001c7cc46e19e9a37fc72d81211889179e00b80250a92181c7a6842f08fe37fc62280df024e38ba2d2c53d03ba15942ab84790bee157c30783f507ee152c28582310ae700041c886071b260a7c37042c18a761322014c47f005215942ab8479058217dc43a857311f2242c2ef800711fe15942af860f0c0e3d346c983768ae711e42d282e30772179c48a891d086a181c8fc8d350ae603a4077903f07a2237a2f3c861073a0b8c303902d10b516964018805102a20241ce87f70f8613467b39008858311fc01483f507ee1a0428e82c1120e204448d84d1112a07742d244d1803e00940f181ff01da043c63284d08583218430385650abe183c28e868108fe00a400f83f507ee009437782c10a160ddc29e810f1cb6179c40188ff01da2222377cef519ca0dda376c3c523ed15ce492891508fe15cc62246e18dc224442f288cc8dc3177c2f088c08dbb009400f810f07ea0fdc6228573111624340768ffa8ae7177c48e889b0ad310d430383c501da34d2118c37f07020dda014c3f30052007c00b83f1086211fc37080ad06b60d542b982310a7615a22b9c01f004a448c36e810f0ce21bb441988ef1122202c48b857303f203b471946ed8dba1c9c377882d110a49640be86ec8e4f1fb43ff87fb0e0b0bbc88d46ef8cca1bb40bf8187103d1bb674a8e87024a38e2370c36106ba0d5c0e791230dba21f445588ad115e1fc48e988a48dbb0fcc1fb86b58a76132a33bc3bd0ded19561e588248c7b0f24829462b802e009406f45e78fd607fc41d45cb852206022d7c2c30221169629e850a8afb0f4491c457382f605fc448440580821012283c3d11ef5126e2b2855f0935125e23c849710b5126e307860719cd125e343849708f215942ab85f70936177c43a44d18aca157c307847f07e6007c1fa83f7004a0ddc2858edf1dea14f4235810f1c89126e7778ce306ed125e2b28557002e0fc40128cd708fe11e406f885b0bee30d4223800686ef0fd41fb85470a92142a1a2c2d920310cf61e881f2866f0e941f343178af61c12174c33d066d0aae2a886dc848b055452142399f22412c8a48244846b01840199056846715dc2e14231839e330a110c3a30bc2144c34641538b161a3c85540cf8af2033a04dc09b1cfa12ec76e409b897212dc74340818af6478a017c5cf210a17da002c51d1fc90006017800120b60c64017800120b61bbc144859507fe13dc28184ab246a10ac21491ad0886116400286810cfa011e3538daa800b0c0c6508d89182e313424d8031000900ee6b684b7001500060238001007602041188d68810315cc2178c128077000401d8047005e02046a78d6907d215e42c489dd183232746ba87550ea617242cb85a90b5616bc6b88d791a36172c31582150d69020600085731a6e496c6c28d53183202046c48d1f00be432c11c870e8003000404d815282b301c43d641538d0a054c212906f1841054e60c80470555026e04d80850b7e10c204dc0011832496c33e8da0801b017c00640018f1e054c21281530b3200ec30d8571042e000460785c30f323e4404d8d170442164c2d2409b855e0baa040c02f09fa140c2dd84b10102467c1a284cd1fd100060a9803b0ae200bc04d815917e2) (q (ReplayFast.packedGroup 6 0x34ac3518331065e180c0c287230571204e2b58047078e158433781fd0c320f2400e802307960434075881305b60b4c46548138cc6394230cc04707920d8445041fd808e07f4149c3c9108907f602383c703fa0a4c30c8813004a23aa409c027078e00741e581a90ad6158433783b1102620a4331817b1d0d204e0eb82ef0d7a1bdc413461986c20a4c02383c71152011c1d888a303ae225a0fec29303ae011c1e483c707960ec40fe88b3102615ac2b0866f0ace156400e8023000a1a9432d92030c32045c45f88eb11da183407c86611cb122fe0eb82ef0d7a230c44e88c6916715642b588e911c20014352865b2406238c472889d8c1a03e490541fd9096075c02383c7076207f41b088a9112f0bbc35e889c9027233c8a388f483fb075c409914703f90a4e29c8047078e0ec43ea829311c2198c351860d11c50a4e02383c708fe1f5429c81d7052647a4426429391920a4c47841fd919207f4413481391e207f441547438c061fb415882af1c91070e0e180470c760de41f186950a42212c3238862852709e41cf87428387011c47983cb078e0f240e186431095070e474889711ea23741cf81d70a7209e43a1404783861a041c08d09008e0a4c2ac81c30d02159c2fc881308f222ca409c5590ad61a0432b8d971a76239c170847f1025011e14985590ad6070c34086570ace233c47980470bf2232c6cb85df08f222fa023c2930ab215ac0e186810cae23cc023429386b620f20e1c1c3002a008c00e821b043a0ea41ca806901ca11ec49241c38ab215ac4bb81c31082243c1d28657002a085c011829310ee17844734913885612b2149c29302760372487c1c30436007410e839500d204ec49248b39166248c2f18912916717942f0890e852722cc14a82931df522ce70f82911c4d070e4bb8999133e0e940e188b30ab215ac10b8657113a20d679882911e09070e2ac8015004e15ac10b836120ea195c4bf88f3106a070c73582911ce5070e5ae82911d6a070c6f24b5d9d9a070c6f8497f842e3cc44bf8f04933f0f9c4ccc977043608741f28395107a26640ee8015003a009c1b0835520ea06a40db88189333085c6658cd312ff0a44420497780123eb41f2897692fb041c1624977874a15642b58657109625bc2b385590bf23d424b7c64310ed249600a801d00460374034491f843608741d391a720ca0e52473c8e70c86248a409c8130c861fe248ec5f5075e469a48dce0510d5245e0e281c9037e373a48ac5670ab2086c10b900d0bee0a92488c53d003a008c86181f307a2044247dc903110e045447d490d823223fc41b490b85ba0b8c46549079082031442b48ff90a207fc3f348f98522384a479c8b90c86233a41ac8290c8620d2459c8a30c8622ca147c8ef1d620a3c76248ef852a0a4c75648df906e03b442e48cd879a0b3a216c653085923164cf897712fa177c4bf48c18012176c72b48af85960a3416248ad8032003c06f48ab87964872453cc8103cd22961db82d71866314a44dc3d1207d17a614185e883df0f4408381ee912b0f4400b489187324572447c2d10f751bce6bd86f307c1222e89185ff0ea122261ce91db07b906f613d81bc910b09ec7f781bd858a3eac0de829c8c6312ac31884a690fb14f439448758c1a46ba00bc53d207e005c0f9486f8142025401545af80f216ba2ffc0b50096005a1c3c3870b9e19242ff46bb80b61aea40fc1b9103d062e8509063031521a629d90d081c304dc0704591809e176420785910d3102be2e880b90881005e00b80ae90c3005c60a485b802e229a42ac017185d0a3600b828c870f005c1c341a3802e068a41fc0171fe5192e00b864a81a3005c068483b802e41da419c01720cd20b600b903282eb005c0ba456d802e15b2015c0170055060e0c19170903f00cc02e808c903b000466642718286072c0228270902b13f4281824124ad204634184f70d02140c32b86010b2212a2402c80510222d742ef8b60902317942f08baa900b2eb45b185e317651ffe34286810b0617da3d6c05f21690fce1f98a5c8f57000467c479d8b3608ca3c7c6210af20104148925c8ec300046038c031842306c157861d05222d62393c0330f81163e2c7860d0c0e2e6a2c7cb930c122f7a28fc485094d0fde00b82a3053e02d47fa40d787ee2972069c01701a6035a122c245147106f600b858f0519019e00b81bd00d1000e033800320b112f68bf8aac893729742f18aca87ef28741018a5287e728740fe89b4827f0dbc1ed402598ee3da481a4017903e0ee400b886f07ee147c3ff85130a22009437d87db23ea1a843b084db027d009600b886f0ffe1e3c40f8f5b0936144c39386af07720fdc28f83f3097a1d1c7b3802523ea1a8425d813e8f1f0fdc41d449b802e126c43744bd897a3f4c40f83b908f62054231879d0c9a1e3c40847618e4e005c357881f077221bc1fb851f097a1eb41f9865f099e05dc0cc881d1eb6009437d87470fb61a843b087ab0c52181c4028463123920761fb866311091ffe00b886f103e0fdc28f84bd0a8a1e247b68f670ffe207c00b886f07ee147c25e85450f123d9c8fa8f6d103a3d6c25d8868903b0fdc3308890902b12f440a8d7b12391e3e40f83b9097a0f5a1fbc81d0f5a0fcc1fb84db005221a225ec7ad0e4e0fcc1fb8017097a00a43c74825820e065240fc72710a9) (ReplayFast.packedGroup 6 0x21c22b3c11b10a10f4e3408ec2856f086486e87ea856721042b3856104320a4c30787ea85270a4c428410f821e046a149c01d0235075617790d2825f183477a4117a1ba3bd410b805906f2086c08b8047053a04348d3845d1229045e02c86a8821b159c2ac821b042e0a7415991a681970e6c4204059803a016408782b708fe48ca00ec01d0dda21442b38561021e061430888450dee21c416c8ec6803b159c2b082190c1e007416480e910e221747b5883680471ef41e9401d803a008c08b85670ac2183c3514059821a3b3410c8ebf021e159c2b08059030a18440658ef480b304342b38561003a008c02c8613022e1a8a02cc10d00b20f34149410d80b21bb4087810d030a1ee2086c8510ace15843098871108a2174043c2d90c163cb202cc10f00b2159c2b0856b010e04bc15b8185079e19bc3088f331e5a075408688b083ab04bc0878059010e0adc0c285670ac21844796856b079e19bc79982191e12085c77e80a51be200cc3e08e9703da075215bc6ed03ea043a097c83d00b2043c3768087014a0d64097818503eb11fc48d412f8432085c13a85610ace15ac10b8613025e108c33781d51e0637fc7aa8f3d006635220eac2190e860ada097c5670ac2184c00e856b0046045c0f6866f03aa07d415b82d9025d0ade46c860711a9075610c82171e063c446ff8ea50e4e3d52043c1b50ace158410c82171d7e3ad476687e1014a09d46f1805f0066021c15b86cf1dea07542118ede8fc3159c2b0855911621724773861f0c1e3bd23dcc851106e07ec40c46ed8dda0f8c3408731923e011a376c3a907ce46e41e3856b0ac219bc2b386110dee4454426412f8c1a2462087c0590fcd037e16c86171f090166087805902321a0410d821d0e62037c3f1812f03ba0f441ca839710a221c47b0885c825f1fcc3f08871106e14b409786ed0ff2237c3dc46ed8186086c10b86ed120d1fe63f9839b123a2102097c119021e016439880df0fe620dc1db812f10b91fce08788508fc7016408787310ace158430886f70d5e3bd23f0c05910d51cc6435820b10a11c8e1e4891e87a738ec71f82af1c790ae617191f6821b198c30488d081bf005401187e101be04320fac9030c12234a087c7230e6101660fa872302321a0400a821b003a08741e9810f078e0ea41ab839506aa02b402c410f803a008c08c810f21ba0ae410c821b11991f8610d82170e620434376c3af05390f4e86e801d004604640fa810f0e461a0410c821b043a1bb403482c90e620f4c761810c8e63086c10b83a9053a011a376d0dd003a008c08c81f5021e086410d86ed059e0f24486883710e2217446f8f6a8ddb07d439887e10dca176c43887e30dda21723f1c883111a0f0c8fb47e1921a23ea398d0dd003a008c08c810f07aa0ae648686a283eb1c8c08c89110a3a14f42a586a50572159c2ac821b003a085c0118263022207d434c829d08f217ea15cd0dd03ba046434085610432086c2b5821d042e1a3c34882a5072a04341e883cf03da19bc42688450cc60ae2391c119002a008c06e80df923a037a37bc8450c1221c2351c871108a20dc7c6885c8ce747ac3a346199ece47d22fcc1a5222d143683291a688274374163411b8236206420984df10c9104e1ea84130a1a1aa4901450d8236206427188628827046c40c84e510d5046e43b85f9109a0e7408d8865082632cc68787468827046c43284d710c6104c2fc884d10ca19942b0856b0ce60f542ac801d004e18640d98837030e14340b38657109625bc753461987aa1aa490b450d803a009c0f188ff0366070e05381d2823717e4426887707660e741ea811b02ee065c41b850d10d6070c2748619114d070e43b839d0bf221341d9811b02ee065c41b850d10d607341ea81c30c3311fc47f41c390ee0ecc1ce8cb303861d247bc8f73188d14361ea8e050a5a229a08dc8770a1a21ac289811a8a1b21dc2ac856b0236145c28c850d10c6215c32b81671ee1046e08d835f1079046e2fc884d10ee0ecc1ce83d510960d8c4b782ef1f92046c39887cf02a21b2c65981d3014a23fc3f3883705ae48e41e888448bf30d6441e450d8a76143428b88632392107428f43f58a26080c1ce83f51f91104e26d886a851f0a3c70b88ef11f23842196cfd31eea3e0a149c819106e1b9c42641fd8e8e3d9c63b885c8387218c7d18876830b086410d83d112f90436086890b0fe60b7c406410d9002240c17088bc808f15ac02383c70ac219bc0c2810d07920f2c1d88219003a009c1ad835d0352070c43d85391142208c331817b1d1a0ab41579208838721ec411866302f63a520c2c047078e2132086c047078e0f240fe88d1117606140868687038615642b5865707c60e8c10c82171e623c5441a82af08261a220fec10d0d0e070c02383c9078e159c2b085590ad6184433786570ace156434385f903fa22d446c85e1092d07f610c86630fc5061602383cb106d043602383cb106e011c149818503fa009c02383c7003a0f2c0d483c9004604341d885610ad619bc19688bb0ffa20ac16980eb03f238f2196c2190c3203ac19682d31172209c0fc86f6865b391c728832d1c6918660eb87f90fe61f84331914e830b011c1e3884d0ad6011c1e385610cde075c29c81fd0c320f2400e8023079604341d883d50432204c3fc87f30cc60bbc35e87d50e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f641098443043215d487086f11dee399c2c5805d023204a42408e1d016a41e4025889502210176016879b1fb2000c768803f1dca15d43788e670102378401a879f0daa1aec721900b00723af410c808f0bfe38740b8828b1d65016e061813c805b00fc77280031da2449477980391d7a02046f080890016022c02d805d1c8600b4743408b807e3b9433e8ef700723af40408de100063b448798e6701163acc2c98170811700d4148831709c60622044c03f00060204371403980063b440408de1007e3b942ba805f0f6a3bcc0448edd0072168436f800a807302046f080031da200fc77280391d66085c02f87990f3e3e4436a90a123261ee472185ff1c3902260408de1007e3b9400183351da1020601f8ee50102166c05940819d9600fc77280810c3e1884779800b1df2173c33e8ef70b161a3c62740818102000c768803f1dca15d42e180031da200fc77285750f363f6420184910f32412c2128edd0cfa1bc48968ef71cce3a1c0e5827102861c2c759408180063b440208eb30d723bdc01f867d1dc9015634780cc807f060401f8ebd01020154759858904de3b2c933904f1de5020601f8ebd01161c4c36a870f1fb200fc75e80031da227741378e670eaa3bdc3868e1d0f723b2a01ec077007a326a02ac0e1007f09a402a803f085e37846778ecb0252048c70e8e43009a01e43a1403f819210bc6f080031da20204733803f08463b7403080890da23f643aa8ef70b0a4272064c42f1bc2020473381b920423a1a040c9dd00ab3acc0c080031da201048108e8700ba01543ae86d70f7d01560018ed11306438477b40038316000c2148ee48007000c02a800308b2115c70e800b01023acc06481b5038208e47434081831a020475e418d8006167411986d10d9e402c825818d080e107422c84571dba3874005912d04463a1c21b8eb28117022c759423980a6101c81e42339d961ee470e8459031b000c02ac26b00a905c613083fe81c3022c75e400380063b2a01ec11103da4712001c4291dca000c01e8eb30d72015633e8ef6800737842148ee5031a3af402f8e67006200f475980031c86015477980e10016188411987de81c316542148ee508ae173c2fb867d1df21a3c77b40558b3a017c02a82af0f6a05c42b88e1d0016117c14d80e084671e7c36a912e831b10a4772803d1d66020602a867d1dee0984388403d8006390c2148ee51cce00f42158081001606343cd900b23621e0c70e8289009e117c070418d9bc200e475e8ee5031a3b74030879d22ca187c70e8ef3016a04dc2d7418d80723af477282390b760b0c85740819bc200e475e8ee5007a1884040870920161b543cd8233103e16647438ef3005b0d0c77640038316000c75980391d7a10a47728e67007a016c35d9165031a1b4436a8e1d0016402c3cf858d08be17643c1802d05123bdc1c382399de6166430f8232831b000c7598e67007a063404040039cce000c018818a8007000c0c5c42b1bc1000e2148ee51cce048c0c581b91d0e000c75e90a10e261b548364003868609848cf807d04ae097476e82a90b2e16d4001846b1de5062e677818b1d7a08e476e8261063908e60c58ebd02461b04823800b19463bca045cecb0073022c6f080390167109476e408b816608e4768858100be00e476e859d0f1e022c3da800b0552338477942398072107476e40b381663b92045c05f0b3a0bac7c8808a831b1c2436a86ba816700e42118edc807302cc01c8181885e378201cc0b30b4e01b401981811c3a00e409481710af61eb4154800b1fc23bca0c0c033016610a4768858103021b3c38187530d7641243ab8e430512110c3f341818b4e01b47c890cb0486264477940b380da3b942bb81811bc200e405941819dca15dc5b78ced030246c438187091f22412c3ad90a120e21e5c215852f1da21314222821e83033b94059ce1d0aee169c0368ced03023784019808b1f2206341758e43055204dc05a811100ee3a1c11c80b30119022e01985770d9e1c0c3cc808b20920b842e141818aee169c3f987030ea61e642e1862100163be42158ed10082060410f82250512124432390c91ded1fce7c88d9d2142390a3d6c7ad20c6499a3f3c13701c517fe0e381c11cce17fc74347e386ae19c2388c3190e211c5601a87148fc3004c00781ae8f83077c068921284a70f3413d82c504a61a041d787c101a2077c86347c1875e1a041e6827b2426406c44247bd8a5647ba2d6c5710b591c7e16a871e8f73017c890431d80020c723a1c00122e517be06188c082b301140ac451f8a36147a21bc1cd086d11ce29185ee88ab0e1423940af88aa02ba2f6c5ed110108f60008d0c842b085411e47279a2a309a390c68118f91bb61c18c048c730e0c8da46138406459a308c39f221900e601c8e7886170004185450d877a32da239c39110a90bf617e863888270804524811514810ade1db83d68567144c5254263891212a210ec3b509d213ac23987210ef60dc4424411b875e17d48e1401d9082016410e801d1082098c086811b056e211208dc11b1089098e10c821b06f2104c422411b84c6046a10ec841056608744284059875e143402c421d85b221c208dc8ff0236221a02cc21b043a01641e942b3874e1bb4308401d90820acc149801d0c251a8e3a18e5b055a3c42309c3a7108a184608687e705b6) (ReplayFast.packedGroup 6 0x15b62d78a6e847f2a7c0f5856d129a1a841dc8ab5145a14d407681ff047e07a2350c39d23760ee45488ab50d171d3c79c45af8b5e2aaa11fcf6f047d15b63458ac5153e2534105823f041615b2345cac503d60d741ab8a8100d62a422ddcfb52381153e2dd854e8aaf155c1f0457b8af62bac0778b0a8c97192c56346659556031452d464b958a1fc453743ef81d2226a118c371003907ae56489c503d608c44a68a5b0c961d1c7b383ee8c970b7410283de87df17dc56341eb846207ac4a6820507dd17fe7b385f7a0122ad21f7c39d156a291429a83ef03363ea454845d985c62b1a0f5c23114de253410288b70e8e3d9c63b8ab4805b07ac016421583d608522a7c1eb0a9d170e0f587948b7707ac35f45af87d62ad22d1c0e902ee430a118c9c504622a7a2b5c3c9074e09ec87a42318ad608c423c856a84632b1c4a68aab0bbe168c51681f90b5e2aac4a68a5b0bfa038c11845af997a29bc1e4827b219e1f0c3fb83a1150216961ad8a448b471d440748ab50b43181c29a84350b3b471c129877506da2f6a2cbc6090b2b177c16d902d0c4a0dc41b687188b2710a4253458d83823a222c0c5df0a32113c3b5876f1ece1f2c2d28fbc8af703ac0768b9288a3114405845718a2208622b6c5130e9a1de41f08ab484330b7410c456b8ace2b121f5c3eb18f5159e27289c4819b0e8c0664517879234221bbc51706ed158690d825700fa3aba2accf67194d150e1e8889b03e6063c0c2452f8a6e182c07c9001206913c62958435206a03e430691bc89d30ee416c8f5f0f4d131613d82ff0652180c07491c6868b0ee41cd8c7705a23d7a0fec1fd068911de16c83b5205d11c630691d888bf18748ec44578c0e4762228c451043911263c884458d9632c2070c2d901c110de1e080f922c1103e3a383da87ef044c72243ef873a3cd47ae8cb287db433c3a343e98d4a472a1c1c1fd047d0cd6074923a853717447ed4293821a1cea119c6790d1507ae19a829b03d6136c433887309d20fdc35b8839078a0a4a0f5c85f09b6219c29481eb0a8a1e243b983e901d23d9c1fb83ef07da31dc39f884703ae318c41c41eb8466214c10582030fd220e40f5840e846714a41fb83830466075c21b438387ee1f541ab8382886f20e435b840f89b6219a1ffc39919650fde272881a87d71b1c3ec8c768657143439b832a85270fac1f682930d421f64363846d10bd07ae0f5886d0a560fac1f682091006206c423923b01d2217c3068c770eee11da1f4c3eb07da0e1e294846e870747a4427434b820603fc015433583d621b2195c7d7097d0a6e14d8852863b1474352854a862f14ec86243078ca63e9a175cc2d0fa901661918058853721cc1dc829b10bd0b0e16c839d211d0ab6198833306de0ab41ec41eb90e6217c0f583b905350abe204924280b319c402c429b9f7a1ddc29a83eb07da181c23641eb83d611e414d851d10a61a940f585a310710a6e1f483eb07da0a6c48488f711fa0abc482429b90be216414d83e907d60fb444c8893055f14642ef86070a6a1124852846c85370a6c303887285370fa41f583ed0ea221e443980e90a32177c23890a50891094e3038d3483d707ac23f8807101e14e41f583ed1f02181c8d941eb8a72094c28e83eb07da0a6c42f846f0ef61bf47e981f903fe214c3528f0f03d50a6e076885e8527181c42f4291873a49c2145c2e30a32177c44442719eda1d1c938425390f214e423c847f04a6146442c425383ae0fbc1f684f10d8e217c1f583ed08da11bc0768607101d07ae433881b03d60d5c42742438a7e472211cc23901de03ac5874239972e03b457741f7830a07da10dc21b09d61bba119c3ed07de1b62116c51d0d3105b60258d9102d9087e1cd854280d7144c8cc91e880830104035421d87720e741ed421b878618347fe42198736478210bc051216d084e1c18fae83fb1d343bc852b0a2615120fac107059104ee80486070fa1010e09d8042826b04d468341cb8b1617440654015802a094a0d1c0150f81063600a886e802f005400b418b802a222a0c4c01507ed034e00a80d2830b005442d4181802a1c820bac0150345045e00a883e821f005432540d1802a0342086c015105903f600a8174819700542b6402b802a00aa035c21f0b0201aa023d0ed0d2900761e18f86802b005406580470512007466a87310e461bdc08b40cb802a0a4a02cc6650005005600a80cb00b2011c42840cb802a032c4288047074e085c10d829f01fa117480640cb802a214402383a7021900561ea8567021e0f5400a81f500b22104065810f030a21141688185108a07f41ec40278cc23caa00ac015008e060200ac83d0772214402c8289076215842ac8219002a009c2b5873106b60d5483a8657003a19bc64a8d430f56344c6a38307065623820c0c3b910a105c6337800281fb086c10b8763008d03362f080cc81c3182c07c821d0c25033e81b8f6f1eb103362898f76819309e415e40b38956103a058c51307c1022e33180028113198400140818d623bba031c3d107a500fe11687ee807312c41a5402d80c602c407e40039d9602046f080031da200d4016879f0daa1aec721803f1dca1e6c7ec82130886402c01c80cf0b963874759813700bb013483f4039801600e475e80811bc2000c7688035005a1e7c36a86bb1c8601e401f8ee50f36)) (q (ReplayFast.packedGroup 6 0x114254407580e201d48e44405821a105c2e2843085fb19a40654299891619a417e4145874e14fc32a8d1503e606746c3883b031103ee7208ec90246377a04bc02907c60d6c1b08541080a12142408f41012e044c6c3853f0cb207ca04bc54100520e9c1b08405090a05d42408f410e760f8c1ad83550caa051404b8267084a3fdc267909f01f60a6416d8a6b022a287a14cc9c914622a5433b8a84828b12147a0873b028a101c4f2845d01b615cc32c87a102d60e5456d801b0532186435382750b8a04320d4d0b9115a06a2202c4450226111401483e306b60d541d3854103ba14fc2408a17187609f405e840505460a7422d80010a151116014836102ea195422287310a1e11ba222c9d70a5a15143c48f6d088903ee6858eb71d8e3b0471e846b01f501767e8805d053d1dbe85d82a28ec70e542028635099906a66c881a88e9f08ac808474184f60e9c3e48fd08e33195401446d78aa2456a358c5050809193e3a082a08c333f8c84b84ce89eb0f241d390910c7a13d47e08fbf1b3620ca27ac3c904f6363c848801b0dad10162818ba107290c1e1d08aa4845f400c18f8fec8053193c014822f0f021014219422f860e251430c864f060e00a40ba85410866118c8c2822f0eee289433a8cf10f123d947b386f30e9d08be21983070c3200a4503827b0756057427a822f18011866327830702ea10cc231918515461fc453344f58a7e065c0fb442d8a4210b2228c76f0ec501fe24284c900fe4312183c451005210cc1838405888612142488029060605d414485410d621cec2038ed3080a3d0418f8eb488df086c5364451886602c40ba85410d5e118c8c283e10f221b2c10e8457159d11263318a64888b138451586dd14d910ce2a0848085370b5c53940b189c22aca014c029016225120c0c529086a11ba058c0b1030200a40ba84490a520bb42a2418180522522058c941005305d401481811536289405886f30a82144491b8a9883031114294853f03ba0a6c242802902ea150405886810a42142c2199237153214442a287891ece1dcc8f48181151111160148a9a853700a4121c4e1153906066ae81a501d21efc121402982ea00a40c08399053632c43a38f6d18da352c518429b87321504514852d07ea49c455d874d0ef21f042a241818a8229f451091690a261444543923714f500a629f81dd02ea150438c845109ea12142228681075e1484285879d00522d6c2db86af05360602222c4850a521e740148b5b082216dc32f87b51aba03a430c84eb08de11143bd47b58cbe442c39d907b0c3318641f044f582ea1c6422887b50a821abc3ce84f508c6466c5ad83e10cbe186630c87888f6b46143da44518e3214fc0ee817508a22a1c34084e114fe1214290850b08660ee410d8a6307a22a14129879d01d2039a3dfc411070d1c660ba854114fa1efc55d87190f83144491b8aa68e3305d438c8a7c8f7f144c7e484450f9d02c653c8aa501622a6a3dccf6f0e591ed622483e0816348847ea80b08f5b1cb453e47ab8a262a9239fc2d7146d13d61d784f509161a5439f8fda80c709ec031479f879a0d923ced23f06c91e6e29590b28f3310242184797873a254a041c08312951e561db872c8f1f0a8c150805110751e0e05e84408eef0f842a2852d09c22c220cfc1a7033e00aa12ec3010aba09723b7c4e1134600944c4476b8c0e471a3b3c3b910fe1e423b1c4e112b50d3627084e512690bd617a834c8ebb42dc82d84308eaf0f0c5c241f787a207da3aac021091a1d7a3a7d1e917691d0e3c886cb0e591cfe2f8865a8e6313942708a0c8e470bec1e947218822133a38cc4490f6d1c4e22085630ab619ba388c3851a2a20ea385c53f07a23dec0f9819d030905d62a0817522521e1c1b090948e0701ac4a146fd86c2286a37bc3c101f221d2360c83b072908c603d802a82eb48fc29f81dd04620f4439492391ef607cc084819d02ea15043b383a704f61bc410389bb13821bdc1b3830b0d823d8a37bc3a704f6062411586c18bb60a7406180db137e1444360844e8de3139449346c1a3d61daa118d23f0a7e1b0411886b7079607cc1ad81770dee081c4db89bb0de226e237bc93f12862504378c2ef07761bbe331908b23d108c6118820b22ea48ec07492390762065c29f8aa30416138454e91c908223e2454d4231a2ea48ec074923f127e25144a191e90a561f7436589510c120b6411884688d83463435b91a11275192e2b383ef239615042b381eb08c61bdc325461786aa29122fbc3550b5f2404240456783d60fbc3528ac50b5e159a1f7c94d0bee0fbc3608a9e8bb319c48ca8e3087df17642fb894d0c2e46ec3778a91156a0ecc23c8ac7155610d41f5825307de29ba377cbcb08f22f4c8dd8bb7178a10d41df82530dde03a444d8b8c8c2f2a7c10289c48bef2b1c54f894d05c6185c2fb45d9929a1bf45e885d9129a1bf45f58bd105c632345d883990de11bf64a686fd04162a7a37ecac703d6253454f82e30e061bf452d4703a46e1bdc22b8ab48dfb0e6c7b08ab48def144455546f19ec22f72371c5f10bd6032a11fc663176d07ae0f585af047d1b5e7e083008dab198c5e046c183fe28b235fcb2305c22d3a35dc663167517661058ac4847f08fc4a685d9153d08fe11f8ac88d4322b483c457b8af6163c726423f83d608fc2d7c3611489) (ReplayFast.packedGroup 6 0x16844e0408b8116272a297c9bf1392272c3da852f136e26c41e186090ea2201e4e080e9235d14be4e587b5136e14bc4e047b59dfe26c4045c27b0792177c00483a71976433c3e190f713720d3c5aa89bb1aaa022a327c64f07161ed2400c5c108291ff64e489cb137a26fc28c839d18b6153a276c51309d91fe6140802a8fe746944b8428d85b2297a130c10707960e9c13d90910c7a103c7e08fbf051a09843f7440f820e36540f742338ce2022210ec39d0772087420787491ece3dcc11991f48ce719cc65947ed89ca03244df46f79fde03441d78fc1037910ce21a83bf04a5102e20580a30b8e10c21f9c39b073225ca064c43307e614fc28380c887e713944d886f704a21bdc04987ed0dee0324272854113921fcc1f989c90bc60f144e084350c0e0f0469a80c301d2483c054c0a902791fce4e083c5086a3e0430387d71a6a1cdc07481e50c7a005411d8d4d13751fb637b825101921bdc27289cb0a821a9c7be83a5137201ac4dd8355241d1bde27286f70f123d9c4e48f8113811fa64dd87e786aa26ca3efcae70bca2c62196c3b90c99055e7b38f6d1ffe0cb40bb81568fa30f3483547cf9286031452847cb82020414015402d818e00b23dfca310eb3177c51947458c52294237bc52d0d6511c636d8274888b369c52042ad8c160b5406640c9855a032421f43c19f021d14328414585aa09e41e084350c164862064c14508e21bdc3df84e50a56051432a80e90d82032401489b50eb22722064c1450caa03a41e5853f03e6067468a83a9069628443fa87d90e3a03244f590e301a21cc420484448def139437b47bf89ca1efc32a80e90d8227023dfc52b1392272c38d83a124220d6c4dc46f793621bdc4e047b78bc637da3d0c3c3228d11c623882ac8f3b13944da477b818a28723b5c4e513811bce37984408e33177c2f189ee89ff177c2f18ae888e313fc272847089ff051432a923f01d2139427f46f38bae0e52157c521055d13fe28884ff0f121eda27fcf670ee613fc294876b21261efa238c5110de61c6423887890eaf14a435947199ece1bcc63b84708de727444f98da713ed1bbe10086f28d830f0c43a46a3877e1bba070c20301c1033e0fd80ce81930b5406446938736435202cc4b300b119de0ff8c6c8c9700a4325413580de04d2334c27b065118d608c86768c3309ec1e49213074e19a22fbc203230517b62b988d68b3307fc452455f8406157a2bbc0e90039153e2ef84ec89a70e640cd43fd8a2229a21fdc511144d09fe1fe83fb0a9d09f613e827f088105160a282ad89ca26fa0a2c511055a051453584e508e31fc45084145828a0ab4202843f89ca26da209d00914e51016288847085cf182c2f182e6860f47a47ae839b111d0ab60a282090a82494c4e089bf136e14fc91f89bb076a198c43a8c7701d21f5c3ee81f10e6e1b2c0bb82ac85ef1b2c2344145828a48fc2728a0313e2281437b89d285cf0b54312414589ca14ac3ab8541140627c44fe8a050c1a47a421a8d350dee1f6450380e913a61b1c242853f08da3dec0f8841106f2051426490cd0d5e2824351854d0bb6177c8988a0a8563269c3048986850b18245e741b1933617944bc4097887e0a1203ad17d060e06c2014c02900ea472c014809706ae025c03a80290a821e740148075012e0d7435b83610f420f241d390910c7a3efc7e0828d037a42f41584097805201d42a082e7069e025a173c02900ea09ec2a082e70bee1a9a173c02900ea150404bc09709a610ca158c3c904f60e9c7e8857321b2441a091c0090c32484a04bc02900ea0f241d3877b086501d609180971275012603a8049015905d628887f0824700a41d3812305ce05d211ac6350d8105d6014812306aa025c0ba828905da1c642098fe304ce09841348de31d6a3b9c76f8577046905167f182f6824710cc014840507c6044c014835b06c214fc0f9819d1b0e051415885f50c02048a228c3cb0289101620282670b3110162198029012e05d42a086550c2a17b43538fa708a2101c20245998052025c0ba865505da104e30a80230825048e04b81750e76020c0b781228827262c4ab83f79b4e261a091c98f1cc902e6340829d053e02e4349850a812f00a404b91cb02450b9e8ac8112824700a404b812321c6104a158c73b1ee20c6c0b542738d461fb2091c615012e05d477a8ecd00520e9c1f383cb07aa0a241fb82b10246378c13982671dce3afc30f859905ce01923e4d0a924851f06137829e8f7f14a48e347b58b160c8227fd1e913fd025e2a08029012e13fc219879d86ba09ec3538361120113fe014809704f6150421984ff069e0d5448086a689ff10cc01480970a8242647e880db0e16134e84c8fd104f60f247c580db074e0a7c3538fc11f7e3e9c6988fbb046e196c13084850c7a415483c879d00f601dc1e984ff09a51e8689b907f0e811e761e4827b074e0d9c1808fc10fd63e2c87d405d84f60e9c02e478f8d2617ac3af477b84f6077438590f101b619a41b3477780ee3fe233bc009013a18662ed90bc88d7191c58940ef81de2b6204bc09700520e9c30c81131a32361c0ee853f079630ec23587110cd30c2c14e46198052195404b84128903181c4f9446f817a481a235c6b7247e0d9a22ec5551f85104e2098a1a88b716dc88544458a42121492184a702861a3c3c740498092))) (q (q (ReplayFast.packedGroup 6 0x3e540ca85250aed00be5568aa102761ab4013844d005e11a45f68b150a3215f441282bd17d62f0c5bd82eb094911a623482bd162e14642a7848b0f850af613d82bc88d317f45bd84690a32153c3e18f6720123ca416f8b7088d32df416f91f917c500be565813b0d5a11a428c85df0a9e1f0c7b39009172a0b641ba802f1e5111a62408b9e889b04ec5658acd0a32177c1ce86cd0c0e2ada09dcaa10276291a09fc01501d2447c55b413b804e04fc2268acb08d204ec517835907722a4c33184bf0fae1cdc55b8607235e07947d2835f150511362268aca88d32b2c234849a89a703a488f449b87721abc2408aed0c2a2e5430391af01d2065491d8b890ce24452240c61506e911a61dc8a710d322ada09fc02708d2120409f813b145d122e7b39009161904fe29c8359152604fc1af860309a62a0a240cacb0d5e3b3416f8a5c88d31abc7668469173a18540978be088d30b6430a8d1d1729055e2ac8156889b126c52e922b156d103e58a8b9d004a2f821bac60905b23cb2194d23d203d0af60f7882507a2041c0c78193081e03446cc422b96be2e0c0a28bae827707bc1e88107031e064c37b403f8d96087a013c03f138e009c36f89bf027608ac18282bd03c61ed44e442bd8ea203a491f8a13143210cc500422b937e1c8c09d83051396249c4d885df078a27048fb812b0b0104ee4df89c90276272c0f585a1136247943ea8f730fee08ac1ad89b2827726fc45587230d4a04ec8e586150dd60af209dc0050dca162c45586a507520aac2fd85630cda3df409d43058a760c7215ec6710902122c7aa422b874226e209dc615139212047aa8661065208ac4ec8145141d043e0748d3480cb3d9c3f4404d9a2240c2013c9bf138e00fc02680270dbe24c45048065140a0fac303853513e2226c07491af238e0efc36389fd0fb248fc34d83ee804f00fc4e3804d004e2724032813b021e0f444db410f8772043c30389c08277019416c83b50c1203dc08783cf125e0fac4ff410f900e40fa07bcd2b0fba1b2c3ec871d0fae1cdc331846906e20dbc15e85a30661009e4e4804d138e00fc0328eff03c60c144db8615004e046430482d9021e270410789bb02761f6421a8fb90dfe14d407b86c70b82412c20a846c804f12cc33889b705b2182401343059dfe0f3c81f80e9027726dc4e083b50c1246ba032c305139226f403289bf073a1fdc3e18f67021f40244e04065937a272c4df810f136e09ec4d8881713820edc29b84352012181c69a87d50fae1f643ee80e903ca1db439b86c70d96005423689bb0cc60cc41998fa506ea0dbc179823b0b4e26e41ec82c500ca26cc38782291f3e125406185db089a04ec3bf85750b85043e1da8609136217ac4e0404d938e17c44e489bf08fe26f4026889b01d20ee488f89c0809b0134495810f13cd013602685e30c2a1654071852f0c1238922f8c9bf007e1b7c2f88723a05624da2f8c5f113d2274c49882e10bc60f148fb8a048be301342f8804d03fe24ac2f191f912651b7e23f89c68d3318242f5c4350bd5183e7c282f787320bda2f8c9db13a6273c8fd89d48bd703e469a41458a6e051217bc2f70fb9122e4dd866713890616338818500050ca633089ec845719844fa41858cc227120adc51b095504fe29c83b70cc61e348f680e90fae1f7416487370d9608ec09f832e821f0fac4f5408b924232c2023c15b23d900fe4e3808b007e272402386a5021d011e35291b8807f00fc4e48047137905267e08fbb0005011e02389c0809b0b7c171892a808f1a4c4da403f937e00fc23f89b713820fac493403f9392022c023847f0a3a151c01f85f1009a42748278fc507a224a2026c27b075e1a042e281230292226c1e8810907a601343c786370dc505261d781490bd6183c137826920221a841644149875e09bc3f7403f88fe00fc13d83af0d02048c3cf403f8a8e11fc13d83af0d02048c01f889b0e520f4408483d303e605240c481850f1e028c115863704ea092c371403f88fe09ec1d786990d1e00fc3508f9f06ca0bfc0d0c7250173000c33c867b1dc500fe1d786990bd6048c01f854704f61a04194872303421b7c164824b249e032c3c2848b01721e3a391c1a91f3e0d920d0c1a10ace19c404d41a18996133c2458fbb03411a6613d87ef1f5608a4350872284cb0ebc34c8ff12029013613d87ef1f56013413287d0861f0c3c80a47d1a0fe0b122f8c3af0be2161434c403f875e17c401f479f86d61f441b4478584520bfc1b2472386520d9234ac27b079a1c8a023c047021f18542408ef4808f022c1d7851d0d2a011c23f810f055209ac214842b1cd21e147738de304aa450475f410f8a3a011c13d8cf1075e1a54340810f247a1f443c2c54b0a7a14ec1f78671035a000c25d8e88821f1474023855d04f633c41d78fdb0d2a162c3c083650a960f3427d853d07a622bc25491370f09011e13d8cf1075e3f6c2f586950d021b8c087879f008d16564f891f913e50c9e30a86091e59022e4e389bf0ffa27244e5808b0bfa0c9c2ef8594864f26d41d190310f863d9c19389b70fd331dc4e0432787923bfc4d883270fd116560718e170a5f249c06289b4811726fc4e489cb0a5e203404589b70c12249c2ca89b101d21d42406c08b0a5e2032240c609090120364db8cbd124d022e4e5808b0f6b26c42d0c75101d2) (ReplayFast.packedGroup 6 0x18dc180423f82ba08fc272892c847f092411f836b14f909264dc8207128108fe124892c82bb033424084ed06ba150435783530c2a0574338823f1eaa0a163068284847f198411f434b85aa0d2a276c481019a0d74276434d98ee0d32277c42d153913b62768029232113b64a28a5309bb1e9454d4481819a11a41ad84e5136511a627289bc881f13740f5436b840e086a1a6c7f5157104fe67d864a819b033453180cd06d604fc53e834d06eb136c540413f88f604fa1b5c0cd09ca26e21a6d23b14f603a4360434b8a5618242f18fc6819b04fc066843f02ba0d0e26d8a6e819b033409f416389ca058a187c4e5214503361ea85410d5e03341a9815d0ce21854187832b8c2a19c48ca858f1ea90c3e3308f550c1a182455c41f789b6138455e40cd87aa150406686af0f0207dc3f68312860f198436a41f7819a0f542a086af075a0ed423186970bb60a3427281f685f71fb40b1c4db1389033606684e50a56272c1ce8162819b033406c84e51396272429587a70faa3dcc27685db190626ca066c28d019a45f41468209076a0f743a38f6718ee1daa173c3e1157503364e589b5138203344e4428d85a20a320fbc9c10a9a27220b1c9c90e3626fa0aec15d02c605740cb809903a504fe09f81f71302082c1dc82e707ae0aec5a942e7827e07dc1ea87471ece1ef48fa91e909c20fbc32f8b7f0bf22e020fbc13f127e04fc10582bb087e293410582dd14d63e3c1a98a64827f04fc4a0813f03ed092610d89f883ef082c10d8a7c827f07dc09f824907aa0b5e01482b484930b5c4a4824912790b5e1ea85411a820d3215dc4db0c95093629185f508d107de09f81f7049a0f5421682b589b60fba126c20b043602c20fbc13f07aa15046a082d7041609340fb827d8f221b2c1ef424d8a1e13944e141f784160f84398413f827e07dc126893d04e700a426d81ea849b25241ea9175049309e416885290c1a0c1c00e912b128507de4a982ed043907d6289821c827f0f542a086ab0416440a066c60b01990356009800f036502a66ed81c71cc5024672f81c11ba100be23d8091075e1a04054802f03ba04fc13d8809020e0f440318b55037a0b143e280d501a216d4124807d0dc607dc18784f3241904fe09f86af14e218545508375159500be017813f9a6602a2017ca2f005e04fc0da92530b29068e2d880ca827f02a40488145069e04fa0a2c681002a3d9408281a2827f00bc0da925303ea28ba054c091015204fc13d81dd1012041c03181ef1f82005482f413f950604fc12680a9012200bc5498aad05de0efc331814506562c347de911f0fae03a439b91d50c7904fe0548aad01222b2c51783c5027d02a65418273049a00bc13e80a90caa03a45498aad159629c455b83bb223d09f601782731526302456240a981522b2a139c5750499097e007816a849b093401781b506ca024401781b5075e0054080810503460dac34a80d10e9e00aa126caa1049a2a0a127c27d0a1509361cc824d159629c416c87bb0e8e3d9c6958a92849b00bc0da86af056a0aec5ea8b8f178e2bf41e18bcd0c2a447c074836b04e60d0c126824f04bd0aee3578acb090229c215ac02f154214e40f181fb081e156406f819b07322e0a14bc31b03a509962a88fbf182108ae1e28698842b1484132402f805e447436f402f812248dc017415da47605741a541f594e2009455b41db8baa20ca072cdd901ca045c63a41d985f6057c8e8409181222b2a0a2cc0917d6200c1958b148123291c04883610a9d031e8aa902103e90246523854f06b611ec04840a98ab20762048c9c7018e02445af80a916d230243318b7710060cac57240a98a9e02441aa8b248123031c0a28107100607bc04883670fc2278407280a88123031c0a281ef1006153c1aa8343068e07d47df8091168a178c00586611699051615d89c70aee2a0c0a281d9945e0f147c18a93221e1f5a0a2c60716622c32063c145164a051406381d9028a0d9a0ecd23f1666367c3d387d90f662d141738ab6828b153c0638559138e0d540a28b5f16da2d5c5b88b6918120f0c5bb91af01d219520a2c54f06aa156430a8a7105aa34f45498d2b0faa1f643d087b317520b9c5d740c7938e153c0a28ae515e62bb458183c315ba18242f18279073e0d5457b82ef1a56198c15a87d50fae1f6483987170f421cdc31f8645052e13bc0ec81db065e031c2e68214828b291c4e3854f06aa08ac2ac81448a1b41cc34f422b96be2d5c5b48d2b0cc61f5c39b850c828b271c2a78355028a3e0c33187d70e6e14341158ba8828b2e245de8145177516861e281870cce422c64342bb8a9e34cc15d449b85aa3b1a15dc2bb0a9e126c40185750a5d126e15d854f079615dc549852f0ab2198c1df853f0d3a07cc3eb81770e6e3e5c54142bb94ba0aec2d0849b06ba0d7c5a0452f8ce22efc00142bb8b42126c15d8afd06c22b7215dc5a10576153c1e4836106ae2a0c1cf827716790aee2978a8315260aec538452f8b420d5c29745a1945e15dc4e385958dce2a4a2bbc54f0aeb0d5452345598c1243a22a7c49b154114be24d8b8f0e3e2f32292c3b303f62b4224dcacb09362972252c6530e75126e16f8c9689171f7436591f288d30eb469f444d877247fa12ac5e91f62095414941e783ce3db43a3864c864f00ac08b82ae85d70b6435683268277)) (q (ReplayFast.packedGroup 6 0x136c04083ef2476039414984850a7e065c265807b02221cec21e80b51b5a35ca072c4850a7e065c26583d101ce01ec08480e48527121429f8197099643142db81dd0d02362c21d829283b314fc0cb90c5090a132c0ee86810a4213041a58d5d03b201ec05e8326869714fc0cb90c503ba121426585210d0213042db866f0ac6110405e923a85f70bec5d18ba50eca2e9a17dc20b05ba08641c185111759070e55282fb043104ee4a8893d12921a4c4a2410394a22a5454486931519039608b8f40813311ec00e80ff0206136c072809903860d5c09d41c397722d9c5c383c306962f0204cc82501322eda072c47b003a03fc26d810307aa2a440ca882501d2296c55a80e514dd040e23d801d01fe136c1df8081070e296c5558a6f06962b1a07fd23b020603fc08b81c2870f200c0f78a81069b05dc06341c3832e070a1a2c361147d031e17786a2813307bc0c7819301320d8406343359352263436089a085630ac4306860713150ad63038624851b08cc4a6401d89c20a3400e8a59129607dc35b8a9d07720f5c3a3874d1ece1dcc3bc91f50cbe0ad40cb83d101ce2acc07483e109d60b463908386851b13841688a6d14b200745598345051a2a72168c4e1003a15f44128a8f00b22af215aca6d0f4a2aca13cc94514a61374533401d89c200745548335247615f40748a6d0d822aca09dc195247e03a45e28b8d0d822f2a072c2790c1a1b0409d82d115310076072801d12960ad435b833589b62af200ec28d00390c563818952803b039426a83ef0afa007217dcaa50416254a072c0e5051b1adc0fb40e581ca00745598ac114b22a745368c7705be0e6c245401d8a560a345298a9b1546299c13c860705aa135400e8335153d0a3606683b904421f7436582fb02bb0a340ae42fb87320f62110c34d082629aa072c09903de041c0c9818f01a604f2040c22105f603948ba808085f711ec07282cb89ca0bea121d00915190396121847b04860c0c16580cd0a0e13f427984fb020e02641e8923903ba07dc0b384ab061a0c541ca828101ca04f2189c3b905cf3ef451442cb8102088427642b584162a72121c22101020c0c8b680cd07a248e415a422186ba058c181835d055a0884385840d0fd908861ae854d0101061e0c3894281030c0c15682210102090c50e839b00820d4c3398a22848708841658040844301041a982e7076e08842f48243062617c43a387491eda3dcc20385a30a2616e44188ac6862708842f542438082090c1ae83128be3193452445eb89b6296a173c22100820d748c842218bd201041218167085a08841db8a3505ce144c2dc8a4885cf0edc2f8874d0ef20b9c7b8907a84430104121835d085a1eac242816714a62a9411087cd0ef201041ae85ea8443461c81882210c7644645e445f18c9a2b3a2f5c52d0f5615122f4c35f0081168e54b82211529090e2d180810322090c1db804109c22b0432687471ece47a41a98a8e8b9b369c54d44a59b4e2522121c04106ba090a20fcda715750b2e040835d14490a0e16e8a3484a31dec50a8ae2810301040408251013307bc0c9818f104a041c1e88099014a0a0a128c041010207bc0c9818f104a0f4491c835f018f07bc08383d1027a0a0c0638455083d0206020835301020f440209239045f08cc1f7418585be259a040c35d0083020418182ad008215040c28145069e1aac1a7867511b5010618182ad01021504020822f069e19d40918f64845f0204165864a810308bc12884e50bfa15044e489bf0e3212940404251845e1fb412884a5869e061611784e50fda0612203cac910622a5a117c47b00830c3c2488303094a1e0426d81eb090a101c769822f008116d616581ea894b150418785b5069e17341878541094a1a9a2e6c2cb0acd170e80291268b830b7459342cb896608ca141c7f91b1d02b614182ca80e701cc05645b59a821aaa2d9c5c50b8e032a22ad13508aa0b22020c0411d6916c635d800288ab0b147e08fbf0b6611520dec10707a2077413d83ab101603645aa81bc881b0c3c242840c8b4b144c4e543138a823502156c4db019109462a086af0559032606485a504a10ab63c0831281930944156844306ba03222cac42d0b29168e2708a588b2b138455442ad84a20d741564577804a2ae2156c251019a0ab42a6c35b24210ab61568481004a1daa156c481019a15dc156847b144d0ab6014854d14620ab450e4577819a148a156ca33055a28a22acc0b5005513be2898a32886f009454d4251819a10dc12884ed86be462221bc437158e12042768437153e038455a4437890213b427784370ab207d60fa8ace8ab30b64070855f157510de2408aa5086e2a6a277c4ed09de156427284e1139210b456045758a1e2b022acc48101c202c4216876a89df139427084ef137913b60668a2d019a12042768a25146228a451985290a2611de1ce84768a9f14ac4d744ed819a13b42a6c42d0321148e27289b089db1fb425289d689030dd4531443f8ece15121bac43f06ba033424083750a2608745334481943e080c533437586ea0d0a126c54104990dd653a843f085a1384536415d949a0b7c53940cd82ba03345318a6706b628da11fc55d20c105760ae8481047e1adc1ba423f82ba08fc3f684e509b627ea11fc47b047d12060ae80cd14f108fe11f815d019a29e41b08a3886d7) (q (ReplayFast.packedGroup 6 0xcd2070c3ab01b217d47d5836a802b01d406b801501c214b4359878b1ee61594288841e81c3005403a80d701c22a1c2898a7d07c21e44365829082770e74289852d0706117c68140e1802a01d406b80e106d503fe0fe8aba81c301d400e827b03b203647cf82b30a5a115c55d839d087d005603a80d701c200540ba8480802b01d406b852d01c21acc3c48f670a22184c074801d002a03fc8f48a7681ff01d4288835f0889038600e80ff14f604ec24080e1154d04ee00e81451516319c2ca8aaa81ff0ebc06c85f51f5612040708a7d1906290206bc01d01ae28c451080ff01920dd4293813b09de11dc519413b81fe0dd416c80c90a4e007409d8a2704fa1aca09dc0d90bea320c50d40ff803a03fc519839d0276153c513413b84f603647cf8a1a81ff007413d811b07f6026622b8a28810f0e748ee4075810e026451283c503ae11ec8bf8aa30a56144400e807515361f543ec84350c0e447c115876d0d8e11b436c80e914ce104413d80a5018640e41e083f90926176c2ef8a9d154a029c21883af0f820852052c0a7027902660438203077211ec8bf8a31003a15045149009223e1f54074876d1ee6159451983af2312029409e80c30ca2176c35791310321021e0f1847b036a04640438a99041a1c04369801d057a299c5518a9b0c1614a421a8511036a046430a8c770d821f643ed80e90d8e48ec2368a9f096a1cf4053808f1839021e23d801d057a035c2958087157229cc55784350442183436087d70fb203a439b86c7032a48ec2368a95158e12e425b8fa4810f007415e847b010e026409d85648133007415e838701ad021e00e82bd077218542a080990d5e136c04380ff06562ad42698194810f007415e83b903ee02c491d80e9010e0fce88f8a6a849b14ac1264091922e024210cc39904310ade0ff82b680c70774031436b86060ab2064c303019105360a6836a86eb0c0c1ba43dd8d021e3a17dc1df0ea904ee3e18f670441026600e85410276026417d84bd15322abc15e838794d20bde3fa801d057a0bdc53442fb803a0954552820314660af4175ca75159e2a942a082ea84ab491400e424d8f123d9c11087a714cd026606b80988277007418180d722fe093455282031465035e15e80cc803b136c17d838701ae04ec00e83dd04aa408c331835716c9095606b852d027600741ee8da7004a2de45ac82550a890f762888a54870f04ec17d8a5701ae04ec00e8a55086a0204527835714be29440f482d183ca031a12ac78906c20d5c0ab401d8276295c09d847b127a095452f801d022a287212ac13b003a287423d82d08403121c32b419986c2292a09dc38705f60074100895104aa2ae426d80ed1af62b1c3c68f6d0cc61e2454a8199027508061c380d705f608041ee811506950f7617684a484030804914438788f6035c1c383d786c229221c3c2fb01ae029c1a285e300b60d2e1b08a4080b70f1488f83c101d2016a17dc0d706c2007450d42e79f6a1fd2168c20112790a4e303894884f31f3c5454255946208044a84253828606ca10cc3b307b104ee1e280ed12da0f843c686f909d6197c36382d08207479c3a340d78206007406b916d0275035e06b8103003a289423d8aa3153203a41e2911f153507a61e282528207040c06b82e7040614b407483b703d23db43c48747010208643ab87ac843302043968a7a8207035c074801d010211ec8b682190a5a0edc0f48f6d0e8e040c1cd92708433007423d916d04f1040e3968a4e81af040c00e80d7043225145128a9b15321444377421981ae040c00e916d0102086412a8293154e15c452b42938cee1bbc7b685110e8e32c453d425581020fcc4a489470ece1d5a10cc939143a0fec10c4103803a035c8b68103027704ec5128aa30363045454d4103803a035c0d8916d027609e4149813b0a560b741cd82b70abe16643a38f6d1ece3d6c33b8177157629ac8fa8f830cbe12ec30183ef04aa19cc0814279946228a43498a1c836300748b6813b036209e4149ca5f022a295a13cc2dd073617dc28785751a962aca10ec43714cd076683d821d1561070e29681c30a89039e149848081af035c0ec80e71546060423d8a98830314442e640d78a82007406b80e703b22a8c23d917f1536178c1e080c3030107660ec80e788f60bec173827901022a1455780e7066b1d5c55c432787ea2b3a17dc2e704f211ec296808105f6295452780e70d650bee29686290e9a1de43598693154d0b9e00e8a3104f20ee400e8a1d05be0204510839907ba1d1c7b382e68527089c537427984060074518854101ae28a401fc3b91f7a00fc3ee41d9803a28920e1c3b70e85039e3c886cb07fe039a0d8c01d032106066cc918881cf0edc07383590e8a2a52073c5f11469026604c8a7881cb05cc0ef90b08133080c510407595362a8c7c08a24803b026426d80e5003a1adc071894d0ace19941ab85d8803b007426d809907de14fc0cb90c501ca039c03a818120f6197c29580810a8a1e6c3c58f7314a60bec91081c2830301d426d809907de082c2be827880eb039400e84db01320fbc073907b010201d429f8197218a197c24284cb082214ac91d80e9247215f41d883350d3e1f543ec8f730d8e1a340d884750c1a06044c240e7803a136c04c83ef03b2039607280990796136c35b85671fbe07aa072c01d0132) (ReplayFast.packedGroup 6 0x5453840f7802a2a82066c0cd021e03dc0978ac9025e04ec2ff87c28277005456290f708fa2aaa097c3990772198444891cd0faa1f5c7b986c50236005423f8acc8237190c34486210cfd03de00a8a83019a043c54083b9239a1f547b98a87073a1fdc07b410f88fe042e00a8aca8203005454140f788fa29ea06bcc570e8d034634784a6819b005423f802e803b007415b40c7818e2bc43208af4818f190c23540a59bbe3b8c8a08eba813337b4727812101f5024e0498b4b0c862cda049c6410c8e2ce2040c12d024a372a035c5bb097d019629e854280830b6407b4029802a042a00ec7471eda19da00ac04100d6080c1048015003a136c4d889c5100626dc01480650e8d00a6020806b0412005410189b1003a136c4e28803136e02644dc923f1376086416c89c8803b005402087a300d50056020806b0416005400e802912d501ae05280c701ae1a1c020806b049209cc040406b8082024c18180cd0082024c34384db00d60342066c041040e1a1c066923f081d034608089ba819b0c544a040c7802a029434382730039029605280c7154a010410381991395031e02080a5040e046406380cd20520f2c0208163005248fc29f8081137607cc1a68248819b04642a0801d06c2033413d835d0b5d033600e81190052033423184db0acd033600e81190052136c2b640c7814a0464020917505ae0072058c2850199029605280d724521bc2052c0d712890266068836a8083026409d80408133026427284db016226e204cc0990276139408d409989ca043c00a8099014a031c3ce839f02ae1f9c0a2410f8276043c26d864b025e1e741cf84e5028b058c18789bb05de47a40a287d4821f136c09d815707521a041878521025e11cc0b18485021e07740d2853f0a16431421d866b05f9043e09d815706aa139449389c9021e26c2097c4e5025e27120abc15702760d920abc157002a11a427280a50132031c00a879d13821a4c4e4415789b602c432583ef247e1e741cf846909ca0ee449389b104e225b44e041559ece3ef455941458e5e04f67b891050e75043e08a89de81933dcc2b240a589ca032405289b70163007400a864a814b03244db80a50966032405840cd9722181c5c540c989ca032410d89c10192033400e81190c96029605286b706ae08ca064c0a5019a04ec49380c909b60f0c27589c5139204f432a8609021d032606489c8819b0294066814502aa14ac1cc89c10c1a066a0aac0a5019a005400e82270c9505164de813b803a005415d40a589ca029409d8015136102962728145014a04ea0a2c0250276139409ec015138104ee26d864b02760074291413b827a29cc09d8115027a29aa09fc647061104f609d86dd0df61f6c65e821b027a04fc00e413d89ca284209dc13b13160bb41fb413b89b600944d3864b004a182430a849b12f104be3f680290039046e2d289cb0aae270207cc94901f224fa080d23f03d503fe330919481cf0b6c1708b1a81c313cc27d905b042e12a206cc1551539035e23d809881a302640de808081931fc44db40c781b217d41d78faa8163039c53340a5802a26da04cc0150595016e0cb81d280b3198435d4015802a0d5c02d8a9500b22b3c035835d1509016e02d8059002a0d5c04c80a514ca2a5c1739220814b026403580590332005204cc01506c201d61ae8a3880b7150400e8015074e145c02cc01d002a0d5c04c805b152a198c02c83bf23d2000c56387d70fb61adc39b86fb14623f4c07080e905de0cbc11d863d14e64334011405b813200541ab805b00ea031c28881750892408a03ac01500b611ec04c834502ea0d0c35b8a1e80b7026400e801506ae09ec1e4807500b6046c29683c5219e32ec3c4823b0d662a2c33191e905de422204cc01507ae02c400a80a501320d5c06380c904560d2a064c3c514ca0b441f940c7802a11ec1a240b1814a120400a847b01320d5c058822b055a29f2058c48114f62a9c545889d0191029600a809900b6007413d811b06c20d5c05880a5147d02c613d83c906c2472c1ae83570a4208542ed868f00120f4c27a814d0202041408b84aa814b02942708a8e814b0f1406381e5223e02c202dc01d04f6046c1b0835d14f613840538a7f042a176c02d8a7c8133007400a807508f60d1437e801d002a1adc1b0834314821b040748eaf014a064c0c780d080eb0d5c13086fc802b005404c8a25154601d406b821d003a09ec08d81811531035e3d585cc8133005400e82bd14ce2a8c03a81750fea2a643ed82550ef22a6c3d583e0802b005404c80d714620c9c04c80d71462005403a801d075e070c2888aaf01b217d47d58a73076e2ae43dc903481af035c04c801d057a29cc03a85410d5a2ae430a812e81af026403a8255155e007415e8a73080a2ae204cc075002a026406b80ff0a5a04ea06bc075002a02640e18399003a04f4288852d0a8248dc06b413d803a09ec08d85110a5a2a9c09dc3990c0e066a07fc13b1575035e2748a68813301d404c80d70a260bac06b851100ea005404c8255144e0bdc1fe40d780ea026406b845701fe29aa06bc0d700ea0264295824d0d65035e03a845704aa2a9a04cc01d04f60af404c83fb023613ba04cc01d057a026200ac01500ea035c0fa80e1950a00740708aaf027a12042788ab8827b00740a2835f152a319c56381570f12))))) (q (q (q (ReplayFast.packedGroup 6 0xefc177814904921adc0cc82070a6a1a7c3ea87dd0e5e1ce40858331027a05dc6b2413d83320bbc1df823b223e41cc0e18647027a06f20a4c371021608ec3eb87d90e6e1c740a4810f05b635840cc423b8f2606620a4c22102020e7c06682ef077e08a4197823b02921faa127c1a504420834097810104520f1404582ef097e1e3407b87d701d61cdc087832f079209dc11d839f197603320fec1fd1509033e29c80ce849b40d40cc424581ee04bc0cc839d0d1508a6331812e843b06643d280cc841302fc1ca41db875e09ec01b814d06c63e9c1ee8188820f041c10440c18502490406082c51f7e3f040ed421ba13a1faa10cc5c308a9085e14780cc81a71edc069420f94622b1c9128a948417190c3238ac2840708fc86f406b95be2d240358b5083fb190c3238be883ef1a1c69c41f5859a3e020f7c1ef03ea2ca45a341f58bc2177c58f41ef955e2c9c2f28b50832300540c841d9821a014a0ebc6631511036606c8a7880a7147c0298f788397198c54741c1a272152a0ddc86906924722062c0c5019906e624c8216820f0054014821a809b0eac150864f0539005600a804d033240243ea8f730aca070200ac01501ed01360178098802b00bc04c81070c2a005402681bb005e1a9c796835505aa07da083c107009b06e40dd8803042a04bc02681c188f6070a0ddc0cd005e1fea0dcc6870d4e438c0cc80cd021e14d43b841b79bba07047414091922e02440e381bb1ba506561c7824e808f0ee4023415d8d4a001432484850a76147490f86810a16072c335841710d1041e0f78107079600bc353862b07cd04de353833680830ed402041358da61c0410740f38c423cb206dc4c30e26142a066c0f303ae036c50e853d026a294c18e8a610742448c0bb80cd136a190c26f8a5b247e29441df86631f2e41cc34f8cf30e6904d607980db143a075c1dc839914be04d477f815d07b21d1c7b38fbd14ad04d652f80f3019a26d41cc893d040a352c52b40cd81b6287406686b714a615f452681d7237629441df804114bd033652d80f301b628740eb91bb14a20bbc181853d21a605dc89181f314a60f440668891234a24f2079c135026e1aa452b813514a60ee40eb80db143a297c3038195113603a48d780f2832b293409a8a530772293c0eb80db143a14f434083ad14be010452883cf247e210c12682871ef504de52b819514c2075c06d8a1d026e24f423e8a551dfe293409a8a530586297a0cac0db143a075c09b893d1dfe04d45298a4f0a3a0eb47ed8a5f02ba48bc52b4137826a294c0eb80db143a14f452b8535026e08144da91bb242e294452c866323da1f547b9846514c214742a5413783ae04d45298a5714be352c171839722fa47e428e9230826b293c09a8a5b09be0d744da413583ae036c50e847914aa48fc528875101d2297c2198a56820b146c2a540db83ae036c49e8a5f14ae15a4079c47914a9036e23f81d681a729542f08ab0813b13fc57185e1160d01a63ef8b0480cf297c3db8aae8063231437282190406178c10e400d81d207740f081df04c200242ed800d00ce119c015807900de00c404e921300d223143728787041608747b5819480d30d6c90980090bb6142427c8461085211c2018c261001a019c23381df03c200ac6e080090bb60e3c1bf829f045205ac456807900de01ec00485db071e0dfc14f826f08b2110c0ee803108f21e1a018cc8917fa333c66b8cdb0c4e337401885a71f99019e006826103be07743e5810501e601a41aa804b01a635bc0338026801b04dc0064067836e32245fe81b91959003600485db04c20e3c1bf81f50246484c14f81350e1a019c03b8079001a0d3c23c81d8801b484c06d80090bb60e3c1bf829f03be141415490c120b608dc0b584af0ade003412289b2801b00246478c93193e00345fa41f59f96370461141d983ba1e1c0fe81f5054e0762130c261026f041409b806884c30d8400485db03be07841c7837f08ce00ac03d8261053e42b404e895f24aa17bc61f426186c20d740ef81e1031a1d7212dc37b19f901ce1338072842f450c3be821684ab12e476a424d8d020eb442183cf0a7a077428e85630ab6174c2eb866d241a3fc428587d3091e0bd400d835104b5005600a8cf4805f00540174027802a009a124c0150a5d090e00a908c84430054646421d802a26b210dc015132d086600a899c842f00542734215802a2b12107c015041d083600a8a2e841700544ae4209802a2f52103c015138d080e00a897a83fb00544f141f7802a2cca0fac01515b9076600a8b3c83af005452e41c3802a2ab20dec015157d069600a894e833700545234199802a2ada0cac0151349064600a8b1683030054549853b03022a240c8831d152d06465468015152611e400a818115122a4c0c88a230ea203a40ca89430d8629440ee8687090a14ec28d8a8b1afe165c02e8a64832b00545498eff08fa299454583c3223d064600a8a9308fe250c0c88a8b0ad22a320c8c01508f22a4a0c0c015152606440c089bb05c608141ef87471ece090a0c0c015152606040c8c47f12850606546801505c62a4c0c08a9709a21f0c2b28479151506062168a7707321132006c621001905d600a84df004d058e2c68de282af1a0c34280ca828b28d40628a3e8277046413c412f802a2a4a04cc015159902060408098821f) (ReplayFast.packedGroup 6 0x8c01483c9243a0d7408c81cd034605943008ddf01f604a486b8e1a82cb07341b0802300520f2490e835d02be05940c8853b062e117440a90ab19d2015c07d41a380520f2490e863b02a6064429d851f083a47220c8c1190b69054e1b08029243a0d740494029837a00a20a7c7e306ae0d842d8414d954607fc5184139809e46aa050c0a11531045e51481ff15350376140827b01b9041e1af802280af146c24291c90462142a009c01300ae041c084caa305b6299a083c2e3053503be08c873f0579039e0738b3505a62c9a02bc057224605dc08c88ab0d6e07ac1ae91bb00260d8451b82db150a075459f40138026015e08582e3037a041a009c3d12472015c1b091bb0026053204fc51b022e102425482010959004e02b835f07a248e4077827b0432019408c836107de027c09680650026226c08483d1247221f48dd853d03ba19c409c851d00c6076c2a541398d5237cc25b8e0081df0f4491c91bb01de19c40018661027102e605c82e105c62c7205cc5c11685015e06383d1247201948dd805701de008c1ae8479029d015e1e8921d06ba0194009889b021214f40f9923910fa46ec08c8479031a053c071805702a63fa411f80b880af0d741928429039a015a0a9d21d0f32180405cc6710171053e13d83a70436086413284310f32349a0a6c119045d03be23c80ee8273046409c40ef8afa0464077813987de0d8435f40ef80ca046407180131136042429e812b025a063407780c7063a17f40f78db881df04b4095811901c6226c08480650026063429e83d103e60d7c07786db04de10c46db841b0cf636fa077c12d02560464071889b02120194009818d0a7a0f440f984b3039a015c20e84291b6a09d46db84b7049619f46df901d1b79031e51e82e3149102fe025847f21b205ca05dc0ab004502de23c8026814f044c08880772245028651381ff128d02560178191021501d631681a280d70bbc2d040238336008c0e881cf224601d40778095060a0cac193865f00d502560e7819b00460d5c0e8835d014e03bc03a91230fc604e421280c7029e0f8c1f2851b014e254405f8095014211e42158aaf229a098c6a8814d031a0e5405b883b01760a040628239049d053e082842b09f6453209cc0a712a20d740e7912306ae04e435280050dca11e490a91cb0472083a09cc1eb03fa180417e842505a903be03a819b0046073c8918357143628ec1de85390e0a198c34f8a450faa0c1423c8f73149643dc51f407580ea008a063c51b0ace0b0a058c63b1ef2024a011c0a7014204e40cd81cf03a206d4011853b08f2031c0f9806520760ec407782bd01623b1a077d0c301d20214077873f026103be86180e912a20ab418440c7865e286a011c0a70272008c13b80028047066c01191bb0ce1008e21280230ce102fe0f081df03190276071809c8047029c1f7832f0272066c0e78353085602fc01181050a96147406340238682073c09c80a7227a0cbc0e884fb029e41740c68023022602ec16340bf86820d4c0e78139085e029c1f78255227a0254197819b03a2151c2a4905d017e244c13186b902a6063473b802320f203bc25c8e831c1a39ec1118e8081df3b3c70a8ed704463b62011cc0d004502fe1a980a707de0cbc09c81cf017e031e063860101dd02fe1a0833b227a029c1f7832f027202fc31990550592008e56a80231c7902fe34080a70272073c0e8814f031a078428580bd017e0b3c1e9802305d903be1248e848047008c0778960865f029c09c893b149206c409c80a7065e24ec52482e3076e0fbc29983df0e8e3db47b3882f097647b2145caa715720a2c55d432f8272073c1978425099e197c7858a40865f029c49d41398272029c18740878a32021a187c30f14350cae28d842b24850c9e21284ce862b2a7451581ff12950c3e187893a829f053c87e8362861f07fc51e42fd897212dc7534139839e066c09c853d03e60f4423c82fd12750c2629e81f307a240ec158842b084a10bc7368e931e2e3c6c78f84b903710bf651f8a3707d6290215ecb4312ce0b6c59541398272430a12ac2551cfd04f608c813c832b0e440ca40318bb600c20dbc2bd036d036606c89bc837714ec0dd42f7852a4672159c52105650bd623f801484bf006c12f42ed8fe6392c71a42eb8ace0fbc90f81ea85cf07fc3df8a2685af12e425b8e9485ab3cfc74d84cf09760fbc00281ea85a33a4425d8f1c859b09ec1d383c907290a6e14d8aa2859711e402142c58de6142a077c2c501de2b4a162c0eb01da2cba0e0c53b038108ee3038968813b17f41288e1700d3027403441aba10208ec4a2407180e2330c82081aa8587152c2159156828f051c0a5826183a6098215ec1c9037e375215dca730aee28c2159c649113d0ab616c8b2d223e2cba14ac02f05290a9e330894c85433bfc14fc01502150a560d28029051f0d6c0cd428780520692118c0bd04610a161df850c84fb43646304279890a35fa13bc66107dd09ce1398f470cf63d5a139c67d0cf23d22138c5e30c09099e4a080c514f5094612889388447111c11142618122009a127ce070972380a124c4b91db508ee0fd8938815b11042ea80ac8447088c14a87070f5216b2110c1bd0f0d086e1d390c122a6160c10d41bd86c2066a09ec12f034a00a4127813d0349052635b8248827b0f2c11081010452)) (q (ReplayFast.packedGroup 6 0x13dc2a580310856005c23c802708fe0004340838d0066410c01d83211aa2015401085e7005d00ee18d84a71aed00ce1ad86a88063005400b850309fa13dc2a58479004e11fc000868507221a0c340803b029e00c401981bf06362fec612867d182e16cc21487ff22aa408435484a7244605b4605829d0ec100ce00a8479004e005c0e480318076053c1818bff063633ac40e857f00660894384875b21c23364214867d19bd005e00a83930a0613f427b8479004e11fc00083910d0200c400b803b029e09f40b78d7f054a01a45ff8c3702523352034c1c9026d00ee0e281c717fd005e00a803108f2009c23f80010722109421580171aa200ec14e80150a0613f427b854b08f21094013847f07124364165903f00d2159c038812509b228aa034c4c909960d1c0d4403b8d0217f4017802199c607146524017802a009c27e84f70a9600041c8839307121a04281827d02de41a40228d7f0042050c08582a5002e159c092825100d23142018c01509fa0e4c28184f70a9611fc23c800107221a043548149084a10ac09e815104fa05bc8348d7f094e050c08582a50406159c018803a82a31a044088d51131e32aa0a4c02709ee140c0a48811029e12ac041414f991607245fb4149804e00041c8839309fa13dc340850304fa05bc6bf82a5118a306c0e48ce2827b05446a88082826f1a0401785fd183504be3408601012601646d440d7854e035a092c17d03f232ba08dc0150a76015a087c6d722a1026e26f8566803f026c05b8125003d042e24686b482030d5c35440fb829a254205cc0b9019a06144a840f7876e079a073c0c5154d03760d5802681af00c42fe800a80cf019c16240d3a012181c7db40b785ae0b4204cc951128e177c4a94095812a2f5c2f18b74812b17842ef8b6a80df2abc5f285e516e5019e104850a807319c402c8002805f019c06980cc804b0e6c0664015816e00541ac819a802b025401c9253016e0254106819900de00bc04c8015019a00e407b80250522035c08740b7807203dc037802f0132025410683b7048a00e407b806f005e02641ce812f0332025410685370a4a081c0cd835f020200e407b806f005e02641ce812f033208a479c87d50fae3dcc362811b0215025614f806f80720a1a00ac199007203dc00a8101052a0264916810a802b042c01c8287007203dc017801501321ec4106403980de069405b820d01ce043c0cd835b0202087406e81a501ce04bc0de90e3040e302410a803908a242640e1406f816e037404a81bd040e0a3c03740b781ba04bc05b82ef051e040205bc53903c6037409780e7021e0eec1148f350fae1cdc19880b7037a081a073c0e701f61f0c7b380dd025e3ce40cc40e787920374097810b01320a54080822905de0efc07381991f7a1f5c0cd873706c20cc4103817702fe07cc29f821481cf039c04c802f044103ee07d81f7019903ee34383c90216184409b810081cf037409780e7034a04f408782a101f504f606e812f051e0404177813d019a0eec0a48243041a1af437a824c82930a3c06e80e7034a00bc04c806f0292081a09ec0e7034a00bc04c80dd037a081c09e90e300de0bdc0cd413d81ba04bc07dc1bd040e1b9c10640e7827a03761aa819a8103020407d40b7825e05ec1064079816e081a037c229033204bc08086430a6a0e84142403983320fac087402982963402011c51b0f923de200fc01f097612dc71b401f9caa12e471c401b803e0d8401c812b024a04b400d80231b5d006e08c8029007204b4092812b003e006c1b0807b17e60d7423c80e309ea095c30a8dc31a5e372200fc06f18e20d8401c812b0026046483c801e80df0464009806f00f241e41b080390256007e01180290026046423c8113226e0f2490e835d0e8217f40f7801e80f300e40958125025a00a408c807900f62fcc6d78dc7009611e407190d906ba05cc0b2867b1b9901ee1b0802280f310bc014803906c201bc0958125025a04646d7804b084611e46e280e321b220ec67b91551e9e37346e48679096e372c2c7835d060a420a037c039025604940968029023201bc00dc01b003206346d78479115901be1b08039025604b40148013023201bc03b807b06ba457c03c8db11b6a12e482687e30d7636fa03cc079001e42b445683a702261fac06e8fbf046e3e8201cc361007200a40738305032200a4182801302320d7401186010126073a073c0e70112053a0c8c02901ce06444348485062e146c0e6841d0951039e01c82590052039c338845d219a33dc18281a302ca3f74009811906ba024c01181cf822603ea0b2c671060a14ec28d848502ca15cc23c8d7e834725d43138b3482cb19c490183e30ce214ec182845d074e0d748558f7900a607340af91c9083208d20a9cf792352056a052d05502e500e601483c9243a0d7415483610046054c1d3827b0436064429d86b102ca18040d181d30072024c0528e6483470e9c13d83c90d620d840e6915f099a363c73a8815001a0b320b2c153074e09ec01483c906ba48741b081910d62008c08c81cf039a068c0b241cf84f6074c8a68d9520b604e414e415380520f2490e835d039e054c0e8823f221607542428869083a45320eac029243a06420e8cf790321054e0e78361004600a41e4921d06ba18040a980130232377c07d812918e241e470d41cf86c2) (ReplayFast.packedGroup 6 0x38c2fe80a501ad0306049836100e2016401886710c2a02e479540ad81260024038843106c20d5c03487e3015a0f2430a80b900b23d52056c09306ae1f8c0a783e706fa0e9c10c80e30bfa18540798951060e2abc00d80c51c5102062b18cc68013024c004807109f606940f5836106ae1f8c10580690852051c056848f095a020449d40ad8aaa3f9a004c3570011027e06080ac812b044c30a809f13c900261b080088103006c330801f800637bc09381211c52394400bc04b20fd00260348095003e015404a801f010217242ad835d0aba02c401d820b00e2000400b80088103025400f80b10416154c2c380710002015401d8069094e0d74004c0090a161e0c04040098246002200fc07106ba0d842148069003e16142c4858302a203841f3810f06fa099471640e1800a455404983c9092a038200fc36100d210a404980710b92427408783cb003e0aac071813703d602940e0410f86c245540348429012601c41ae814f07ce082c087837d074e054416380e181c606dc052c01b0401025604987e280df0254037409f81720472049c09f0386024c085804d090a108c2148017004218b40c2409380e2027c217835d06c2046403480e10652070c35b80930102050483f81ef0149046604f836106ba0ca421781c30d6e44dc040c093010224ea052c1451c55027e03d80a503860d7404f8357003604f408c81531bd904660e1835d013e0d5c00d813d02be01a431a81190002049c20e81670c02020409c8e2682cf04940858485025e06ec1f283e300cd057e76481538c0242a4242841d004104f631d80690c6a0d5c1ae809f038604f41f283e302ae0004092816d02be128c0e691810ec504f60978156813f027c052c3610441027e038813d06ae054c0e981c308620d7404f91bf0d6e0294040415388620d5c1ae813d013e070c0ab413d86ae0d84218835d038612cc0e684c703ce088400d8601036a04f40498e6f03723c6209ecf210cf23c8a083ca41147628fc52480ed086502e688486070c1229aa026c35d00e208b41f782290cc20d4c338806906be041c02680e3017238a46f7812712a203344a2803f129101361af816700d208bc116822904620d4c33882f9009a04f43548ff10ca61b8c2568409083a10a40328615240a16f2026c1b302a643643298319009908c60c9830e845f02ec130422d821606f421686a884530fbc1a98232844b0fbc0d281ea81af02c406b41b7854e06da000c3810001088e0388938844301c449d4145828a24ea052d137014905f65cb82f5130d05ee0be817a832306b40c881ae843b050c028802a83e707c40f983d11b0d08360fc902b0eb2289a0e0c1c109be0544013820b86ba420a0e0c4d7129506de158898f1ea503868a886d7247a001200fd1cb074e0f9c1c281b70ede3f842c183c706ce38b40388141051233dc8a884290846157436b81c1034a001427d865b03a203840e6801f05620a9c4a68e591e6e3c041068f2b1f263cea00fc01b003e15ea0dbc3a707ce0f1c8e5807102820d74013915519ee10bc21181c1035a06dc158801f0b1d055e1058a7f0c822a1a0a0c21d02820e9c03883c9001a09ec7c581570442454c860422184f60f248a985ec82af003403883c9028209ec7c585a90b8e055c16690551f82444a0a0c3a7043a01c47e8827b226e0a7430c81411f3a1faa10ec0710225086e29a913a82f727140bd8a9082ff12148ef40cb8532032a079c17f01e63d3430f8f2882ff3d0c079c17f0c3603ca0bfcf450c3a3c9207ec03301f905ee0bf817b145905f60bf817d14450026004836103dd034602a803b01a235fa10ac2d912c1083e0ff8a66841b3a3425c8f0c8413081c30380fa840f045c4a441fd8472254204cc099029a07f4050420183de051471141fd8bbe0b9c5524097a492025a0efc12503bd07de1dc8b1905722c420fac58b1fb9079e24281d083bf042c13c41db83ea252204fc19b08b6061200ac09f00290766826801483ab1ad400a40bf817e00520e8d14d0029015e02b801482a7054c00a40a7814e0052011c0230029056e0ad80148383070400a41cf83b20052029c053002906ee0dd8014838f22ac00a415d82ba00520e1c305002904160828014837b3c3c00a406580ca0052020c041002906ae1f48014834b0c7400a41a3845a00520cdc3170029066643480148317062c00a419190fa00520c6c89b0029061628f801482db3de400a4165a2460052002c005002905468288014829f487400a41498ea2005209ed217002904de3728014825f480c00a4129a3760052092c53b0029042e28d8014820314f400a40b18d4a0052038c47f002901a623c801480bf152c00a40558a92005201dc547002900ce28e801480430b0400a4001802a13f427b854b0002008427e850308461a0c34285b30d021aa427b810106ba33dc00b84c9025d008600a868109fa13dc2a586a908fe00840198085086204041b0893b00363354090812718de04e46204033802a1a0427e84f70a961aa423f8681020202ec1b08c0b0063006c49d4021802a13f427b854b0d02109420e81010042090460b867b1851008600a86810d5206d427e850302020d741b082410962008425984cd039a20440588cab1abe06e46c4402180b204bc6b18d8d047a34b46a3849100be109a00bd0450b25000600a84fd0a06))) (q (q (ReplayFast.packedGroup 6 0x5f202bc057019301c41af893a80af01c402b822100d2038c4a889410192250c30785f3127d032603880570116250202bc07104420ee406489390252015c14640c980e20404034894712a20f6c041c7490192254a016c071022601a4013895107aa03743f289390dce037c4a1893f127601c4034802712a2037c29c89470be60d4406680e302de020c16f91fd01ee382c32e81790059044e0898071247e046626b894c822701c4087c06912a2251c08783b9031a134c4a4410f80e225444a18041127d041e0388951131a01044ca4103a3fa2522080c0710f2d03ce038895281df06d41b24015841a009a007c00f002903ae1df8f2681cb042c31840e181760a5a06dc0330b210366085924a81af02ec0e940d580122a6205ec3c500e20ee44ac408d83f61b9a03fc5350c0e15a41f591c7144a0234533407b8c0e177c2c0811f23ee0db4816406d95361dd43638f730fb2181c7de806d06da1fdc552406d8d0201c43b987af04e2033436387d90eea1cbc7d98fbd1f020fac34d865f03ae0db41b98a2514ce0fbc09485f903ba2a747b28a7901b204fa02cc16d030a102420e865900d900fe20e806c807700d4085808109421d7a01cc4e31586138c521835509c62b0455485df0606055c52180390c023bac36b8439039605c201ccaa90606055c28c8355151e07148eb4035806a049401c8617024a00d40808044807301ec01ac071006a040401c812507de24e45128a3105c6224450d835f144100e603880390c2a0404089803f056203e401d8e5a807f01c401c86150202044c02c807f01d6182471f807100fe01643048101007e081a03fc039041e016401c811514d501660388039024a0fbc08080fb03fa3f4c37d87db00b247c45c8405980e2049408080fb007207f47e986fb0fb633ec1f7403980e204941f7803900b225144a88c6700fe1d1c19680cd128617cc49d407f80e204948f383ee80b301c402c807f05c600e408a812507de319c01a8a8d0206463c1cc835314f901fe01c81b100b32ae40388039024a1b841f7403980e204041038209007200fe0ff80ed078a46bc0348a98807301c40928035020203ec1f7803f03b600e41ac830e807f01c40748125006a040410380fb128a0fbc02c804d12821c1401f830f128619a4066403580e201a4013812509be0fba015c163037e00d200cc10b009a04942428001069e035406b80e10a1601a4015801901b601fa015c1431fee00ac05e814881c301a403880e081af01c4092812f090a079c0b680d700d203861ad86351275035e00083a50216142c22983e3061a019a06ac1690812079a060c487093e19b42d5843080b700040cd81d90b6e12140928161074a042c20c8069083a09840c2816922160c4401583c703c2019a02bc071024a1a040ee81970afa48ec02d81f31a32015a05fcf9d0341026e038894a808b0114030800902f501160388009035a018404d8044816f0f4408081dd059e084c1be839100cd02ce803850a815b01c48a2404980e2042c2428048814b03bc0388951042a0af2049c04f0ab1016e038812500661a040cb80ab00b648ec0f9833d06be03948af9024811b03a40c64073886a11b2036c17f03a901ae08081f280c3002403c404580d200d60228e6100c2375c01a8e9f08563a6405d802722861d4c82584251d3a166c26f867b082a3aac036913d1d1d01160308dd70176009c022806b1d16109474e842b1d3200d474f807109c601cc7478e9700da109a035c0611bae01ac35c8ea880d700d433e8e9e80c3021413080351d3e0214052843104d619f47544035885e375c2148e99006a108c74e806100d63a942cf80930b8a02b4059808d1d521b3c82590ef082a3aac25990de8127375c04984231d3a01c4013800901663aa48808eab099e12dc1f740b388463a7403084290e2a3a62035ce971bae02b42148e99006a108c74e80610e2a023475486d10d9e3f64805904b21de3aac0358ea30af2172c0c1840108063a2c730844709220c7c05f8e0e815b024c6eb40a580e2375c034841d014a3a6475580b30066042c7448261039202b47078127128e111c751808f0da23f6487081f51d5102ce0de80a51d5616dc33e90df1d5102b60388069014a3aac33e8ea9115a43647f5831b025e2082052c4230cf63a7a049c1c91d1101ae2e7806a80fb12240e8400587de00140f5405980e2002402c407b8012137c03c400d801a09ec1d382cd05d2444c5fc400b805e002a03ac1271c4101ae2c5807480b3135c18a4039830e24e2018c0e3028a384a00dc3af0199002603d806900e201f4004803106c2024c1ab80390ce201ac0d2893b00360164083801f1e0e39c47918def15be2b5c57091410242165a03ec36101260d5c05280390ce20524038893b003601646f78139024e38a2018c357012619c41ae806b034a0024000803103ba05940a483cb0326063c1b0856117f2097415f823f072a0f94139403186ba0d840358093226a01c4112835700d219c40568055016601f401880b680fb01f412940b380d606941ab80a50126074c06a807d042206cc2a8823f029602ca056c00900d60694082860104e501ae049807100760d741b083570ce2040402c806b00363cca035c951129a25544b28963047601aa052c357001210c40498361015a02c4038867101820f2410c827b00d2) (ReplayFast.packedGroup 6 0x2a343319227024103ae06680eb04f60d4c1e68a7d07da1e52075cab900ff0294535406f80de01fc050c1e3022101fe54d80fb0e8e3d9c7b6808d073614e40758fff1fa602848f68f83151a05dc0748a6b0cbe180c6348a4080df00240378ab309c62702037c06900120a24013808f00de02c404180e709061b9c62f8ab502ba2a32037c28917ca01bc2fe80411d8901c607b806480db01b40844037806e018a036c03f021d011e873866706de011a003c07f000d01260368006806b00d4024400580e2001200fc00700e2007a018c071006102560038071012901ae038806a824701c41044015802a001a090cd45000d039e0738006823f0a2c003411d80e209f208cc035201d045e0388138822b01c418741138506001a063c0c7000d004e0098006814f01c405341098212001a088c117000d043e14d800680cf00d4033410d80e20baa04ec0710139041e0a68006818b0314003410580e2099a00ec01d000d040e01a8104820304ec00340fb856e001a07cc0711acd0176038805c81ef18d400340f580e206a2079c07121b103c60388d1881df00d438840ed80e2361a071c0710acd037e03883ee81bb01c40f540db87d6001a06cc035034900f6038803c81a701c40ac40cb87e2001a064cd7b000d030e4f28006817b01c464d40b780e244ca05ac131000d02ce01a8d14815b045400340a5997a001a050c6c9000d026e01a8726813301c401a8c3a812f00d47cd409380e241fa047c1f9000d023616e8006811703b4003408380e2038a03dc133000d01d6093800680e701c40884065806a142a02fc12d000d0166095800680af0484003404f83fe001a025c205000d01061708006807f0b8c0034033806a017a016c071006a3f2c059401780e2001c050809901f6081c2b4801703ee2bec5808aff15f2005e00386070a6a10d403d859c801f001c03a8de6800f01c44a48071005a14e40348947002e14644a885df000e002401384df086a181c7c0822b03d21b343ec80f507461b1c3d9800f08d900b6038893900e2001c03489510012009c26f894d09c6251c0a4923f01d2252c0c084331291005e0388007002e02c44a9401780d2001c004802709c600d403881051295001e03880071289003e03889510c0e001c31182b510020b943958768800f01c400b807100d2003c013800709be2532003c035090a001c20b84c90cd600b2003c12f07aa1aa4016923f006a00b434084850216003c1ea812f0066142c0f0803f21d6001a01fc16d00a606140cf803e800f01c4034894712a2001c2f18123019900ce01a807102160f54007806901ba04bc0168681090a25444a3850900663fc402c8691021a175c92480970082069c0cf82af0096087415280cd0bc60a4c7744041806a429c8624033890a174406c90eb019500b6038802d03022542016c323009e00b4032808b006619bc3718496806700d4038832307aa01041f78057005a01a400784850116023401980730d020774285855b0882004404181e7030a194c32c4083806a01c419183d500820fbc016805700e601a40078027090a00cc34081dd0a16156c3c1808b082e13247dd87c7016e0ac42d5842b01de020c3298086811b00d424290c51ab2132a045c03500e20f5402083ef005a015c032807300d2003c0138485075e077401981950ac615740e7864902da1a0417d816b16aa0f441588fc1056610a42158083010f19f477881c91bf5020e77081c91be901ce0388069001e009c046893880cb033403889510766087c032874680af01c400b402d80d2003c013802d09c6026a016c0710766254402b80cd05be00b44a94057806a01c403483d500820fbc02b81dd03be121408583b312a203cc01682d90ae6142c49f827b07a23dec385878318960204029405780e20f54034800f12a2251c08080dd010632ca00bc0171295013e0388069128e25442ef80170bb6013c02b8ff11295015e01a8071002e0f544d586a90209013e191800f07aa0d92020c069001e05d2016c07100d225440438946802f003c248802c801f01c40078129021d003e038895100d2251c00781030199003e038800f06b224ea007c07107aa010400b80bd001e250c056804f12823f3c187404f80e225440348947127212fc3eb87371f4a079488f8948808301c449c8017127603242f989410116250a00bc07112a201a44a38939127e08ac4a4400f80e20f5402b800f0fca0edc0f1806901c6030c4a889470d42081c21a8537041240240f487d50fae1f6407c81e501e203d43b687370d8e01cc00b8941009a0d4c18a8943015a14541998331089e112c2d382f305e2177413f401780e224ec3348943015a3e92007c071127200d403880690176003c0f8801704c1003e03883d5008204a41b180bb00d2436445680e3032e03fc338804f03da41fc04980b5011e09ec10c8431081609a41638f9d1f8206241d786a9208a003c4c78f56811f00d4038804f03da30ea027c129032e19c402b80ff017606d40c680710c2a0ac46fe8135011d0106038822306be01a407183ab009a0d4c05d807107aa026c02080a50afa0462020c3b906ee013c02040659ece40244a4404f80d2036c0278065020d010603883b900d2251c4a880410b7e10c44b2823b082225a4331843504350106038895101a6264c03883d512a2010426b83ef0afa)) (q (ReplayFast.packedGroup 6 0x35c02b8075031e011c7288e29009a045c0498083095a00dc0764003800e004433880028027001c008867101be19840078f32802300140948008801f00140098008801b0774004c009000a00343318a2306b2286a002c00500f100360028009000e00340078069004e041c51383b9007e010400b8a2902461f6406d91fd0a6a447c8fb86c7143e033400d811500ae176c26281a3015637bc84f8dea801f001c0048a24801b00240038a250012003400786071451003e0048a30801b00240068121146100361dc8c850e8d002e007805f00b236da003c061000b001c0058011036a0034002809100d203d40d680d901ee000400c8015018602f43bb82cc802b002407b8005036a005406584e303be28aa00cc009000e002c00881b5001a0014048806901ea0364012809c801b01a400380d9003200e400683a5074e020c024400d8002001c06c800b000a024400e800d0042009402580a88043001c0a481dd002206d4151805d071600f2006c007003a0f2c1f38055000205240ee80d9000a002c0488011036a17f421c86d717b211bc04b800d007a0e2c12d830b0601003600687ea803b000400383cb0292077406c80110106026407982cd00ba10e436b8bd90602444c31c4019800e05240ee80d9000a002c048810b006600041f280190042056c00e80648043042c00383cb002206d4280848501350066000810b000e0f2c05981dd002206d400c87e1013627848bb8860802301a40088021000e042c0008033074e03dc26f806701c50086008810b000e0f1c0058005029e00cc04883e500020d1c03480f7010617f4033802501120432008c0070022071c91f804280230024031400b80120084005801100c60014003801900b500860da816f002201a40008485021601c400881b502de0004242810b04be002c003800500d2047401680950792027a008c0290041002e0038021016200140da81dd0292059403b8143004605bc32c80690022000401d807300a603940c880e30ad600ac330800a8057106c0604023800e05940da8143029201dc011800702ca052403b818b004206d400c8069207a004402880730c32001c05885fd042e00962fe8005005e032a005c5fd0015008e1a781ae804300840da810302dd00860818021036a273400383a5069e45647fb402180d200ac002c023004210ac0c284df000900860da804500da00d40108025000e013c1a78d8280db00941ad800680470024011806389c628aa012c1b5008a001c0108025006a1214051842b03a2196408c404580420114101804f81b2001a022c00700420d3c3384025a47a0092010c04f000e008c0108045069e0364300404f8042042c019802989be038a010c021084a0662010c04f064e008c0da8029084a0082027c007009e0d3c300404f800e04dc2c58425004218bc1a7865a804b18047a583a9016203f2011c00702ca009418181b5009e028c32c8022809f001c0b280d3004a0c0c011c1c700d200e4011804389be0372012c069000e0094021835b000e05940da8035069e02da021ca39004a001c0b281b5014610ac32c81e700fa0d546614025804a001c051835b004a001c0a48043009229fc1368007074e45640b2829d01de067426c80e28093001c0e386010bfa013a012c0070292010c0e381b501f200942fe80490c02013e402810502ae38aa025c007038e00ba024c007069e052407484e3008f2b045548a8f08662aca012c011000e052451c8619014d008e0f380230842066200ec0810f05001e024807f00d2007406f800700960094113849d0a622a14063804706a22a52012c069003a037c0378006803b012408180690092013c0da800700960074042803501460094031870b00d9018e05a80e91aba0f7c3a387331ece0ee403d8ab9151a198c695869d14d6180c376806280f740247c78a94804b0334012808d07be02d43a580e90dd2357403d81011efe039a00ec069000e012c00e80cd011a0f7c3a38f67010e03140739009155d021e066808d0106012c709401d809e48fc025868103ba0124085848500ca01a40da836906ca3fc432980bf01a202bc2148fcf01720072027c009009e2892033c4850216021c0cd833f0672019a043c3410676019a037c04b00dd01fe35481028007000c33080de80df00fc24e404980d201bc003ca9915462a6c024800680df012c2718ac1077204840aa8746809f00240258a3102421d1c7b3804180120c4c518401d810e3b82004c01d001201bc020808b078a447c03c806901a900760048041009e02b2004c06f0082022c0f189c900122a8c083801d019a292415d8cff0be62a52037c07f00de0284551406f8082023c03f80c91eda1d1c0458cff152a397430181e3057601bc17f8a488143023c020807f011633fc54a8355149101fe04780ad008101be1ef879502260d445424041814201bc0208ab880df00244e04041814201fc020807f00de023c34380cd0bc23b1403485fc8083023c0208b210dce0d545b2407f80fe270400480a181422a6c03783b70d0e029203fc06f0d0e023c03f8a9b076e0296034811e80ff023c55c807f0792023c3738cbb151a091c520406f957601bc067800913822ae4066808f014a06ac53540cf81d6028455c80cd00fe2a6c55c80a1007e033c54685f3148103ae0508a9b157227041db853901d6) (q (ReplayFast.packedGroup 3 0x2002c00d0003000400480190016001a000c00100d2003c0028030801b00040088cf68007004c2678002800b002c00e8015001a0a72000c00106be0012006c001000a0064009917a80130004002801301c1000600d8017001200040b9400b8012002c03480928003005c00580010026000c0068009023500561c28014803b0de400a401b8026035c0024009802601ac00440198176001200bc00b01e2000c002857d00110056001800524720022009c003000a065c004400b8006001491d8008800f003c005867d1c4e01d46f64003800e004400180ff00261aa433880df001e00140348011001202ec00f8def09ae) (ReplayFast.packedGroup 0 0x2001400140018846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32518 : (runProg 6 (evenMask 217) (s32518,get4 s32518 0) p32518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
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
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h44 h60 h63 h64 h78 h80 h88 h92 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z786,Z5000,Z786,Z786⟩,⟨(R Z1735 u36 36),Z5974,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2786 u120 120),(R Z6883 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z4196,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6158,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7302 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z329,Z4534,Z329,Z329⟩,⟨Z1304,Z5266,Z1304,Z1304⟩,⟨(R u109 Z2322 109),Z6378,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3471,Z7562,Z3471,Z3471⟩⟩,⟨⟨Z525,Z4813,Z525,Z525⟩,⟨(R u93 Z1488 93),Z5514,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4057 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z904 u20 20),(R (R Z5060 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u100 Z1848 100),Z6016,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2853,(R Z6976 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u100 Z182 100),(R Z4258 u20 20),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1144 u88 88),(R (R Z5143 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2172,Z6212,Z2172,Z2172⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7390,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z358,(R Z4694 u120 120),Z358,Z358⟩,⟨Z1358,(R (R Z5319 u20 20) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2361 109),Z6430,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3543,(R Z7675 u88 88),Z3543,Z3543⟩⟩,⟨⟨Z555,Z4874,Z555,Z555⟩,⟨(R u29 Z1507 29),Z5593,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2588 49),Z6692,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4130 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z957 u20 20),(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1920 u103 103),(R Z6056 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2958 60),(R Z7079 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z244,Z4336,Z244,Z244⟩,⟨Z1192,(R (R (R Z5174 u14 14) u78 78) u120 120),Z1192,Z1192⟩,⟨Z2229,Z6274,Z2229,Z2229⟩,⟨Z3328,(R (R Z7425 u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4755 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1393 92),(R Z5368 u20 20),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2435,(R Z6482 u88 88),Z2435,Z2435⟩,⟨Z3595,Z7835,Z3595,Z3595⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1567 29),(R Z5694 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 Z2633 60),(R Z6733 u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1017 92),(R (R Z5100 u14 14) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1975,Z6102,Z1975,Z1975⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7187 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z296,Z4422,Z296,Z296⟩,⟨Z1217,(R Z5206 u20 20),Z1217,Z1217⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6330 u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3376,(R Z7475 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z495,(R Z4785 u20 20),Z495,Z495⟩,⟨(R u92 Z1456 92),(R Z5439 u120 120),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u113 Z2514 113),Z6562,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4945 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5828 u103 103) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2749,(R Z6791 u80 80),Z2749,Z2749⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4020 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z796,(R Z5008 u120 120),Z796,Z796⟩,⟨(R u100 Z1753 100),(R Z5982 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2796 63),Z6897,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z163 u36 36),Z4212,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1095,(R (R Z5127 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u109 Z2116 109),(R Z6174 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7306 u64 64) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z340,Z4547,Z340,Z340⟩,⟨(R Z1330 u28 28),(R Z5285 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2326 109),Z6390,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,(R (R Z7577 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z533,Z4819,Z533,Z533⟩,⟨(R u93 Z1492 93),Z5527,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2552 113),Z6664,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4070,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,(R (R (R Z5065 u14 14) u78 78) u103 103),Z920,Z920⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6024,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6980 u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4266 u20 20),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1148,(R (R Z5158 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z2184 u108 108),Z6220,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7396 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z365,(R Z4735 u20 20),Z365,Z365⟩,⟨Z1377,(R Z5325 u20 20),Z1377,Z1377⟩,⟨(R u45 Z2384 45),Z6440,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3550,(R (R Z7681 u64 64) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z559,(R Z4881 u103 103),Z559,Z559⟩,⟨(R u93 Z1530 93),Z5620,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2602 113),Z6704,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4136 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,(R (R (R (R Z5084 u14 14) u20 20) u78 78) u120 120),Z968,Z968⟩,⟨(R Z1945 u40 40),Z6068,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2978,(R Z7106 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z268 u14 14),Z4350,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1197 u88 88),(R (R Z5181 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2236 u108 108),Z6284,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3337,(R (R Z7431 u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R Z5399 u20 20) u120 120),Z1402,Z1402⟩,⟨(R u104 Z2475 104),(R (R Z6490 u64 64) u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3615,(R Z7842 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4917 u14 14) u78 78) u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1581 93),(R Z5721 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6744,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4168 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 Z1024 92),(R (R Z5106 u14 14) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1995,Z6118,Z1995,Z1995⟩,⟨Z3041,(R (R Z7201 u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z300,Z4462,Z300,Z300⟩,⟨(R Z1224 u20 20),Z5220,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u45 Z2297 45),(R Z6338 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3395,(R Z7479 u80 80),Z3395,Z3395⟩⟩,⟨⟨Z505,(R (R Z4791 u20 20) u103 103),Z505,Z505⟩,⟨(R (R u92 Z1464 92) u124 124),Z5449,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u113 Z2518 113),Z6580,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3651⟩,⟨⟨Z748,Z4955,Z748,Z748⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5848 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,(R Z6824 u88 88),Z2768,Z2768⟩,(R (R Z3979 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4036 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z802,(R (R Z5032 u103 103) u120 120),Z802,Z802⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6932 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4232,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1108,(R (R Z5132 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨Z3197,(R Z7334 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z349 u103 103),(R Z4608 u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1343,(R Z5290 u103 103),Z1343,Z1343⟩,⟨(R u45 Z2331 45),(R Z6402 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3501,(R Z7629 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z542,Z4836,Z542,Z542⟩,⟨(R u93 Z1497 93),(R Z5538 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2556 113),Z6674,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4096,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,(R (R (R Z5069 u14 14) u78 78) u120 120),Z930,Z930⟩,⟨(R (R u100 Z1868 100) u108 108),Z6036,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2928 113),(R Z7036 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4298 u20 20) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1158,(R (R Z5163 u14 14) u78 78),Z1158,Z1158⟩,⟨(R Z2188 u108 108),Z6238,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7406 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z378 u40 40),Z4740,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1383 u28 28),(R Z5333 u20 20),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6454 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3566,(R (R Z7686 u64 64) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z563,(R (R Z4904 u14 14) u78 78),Z563,Z563⟩,⟨Z1553,Z5638,Z1553,Z1553⟩,⟨(R u113 Z2612 113),Z6715,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4146 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,(R (R Z5090 u14 14) u78 78),Z972,Z972⟩,⟨(R Z1950 u40 40),Z6084,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2990,(R Z7116 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z276,Z4374,Z276,Z276⟩,⟨Z1203,(R Z5193 u20 20),Z1203,Z1203⟩,⟨(R Z2240 u108 108),(R Z6300 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,(R Z7451 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z459,(R (R (R Z4764 u14 14) u78 78) u120 120),Z459,Z459⟩,⟨(R u92 Z1441 92),(R (R Z5413 u20 20) u120 120),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u113 Z2506 113),Z6546,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R Z7847 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u92 Z605 92),Z4923,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u93 Z1593 93),Z5738,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2713 113),(R Z6749 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4174 u14 14) u78 78) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R (R Z5110 u14 14) u78 78),Z1031,Z1031⟩,⟨(R Z2000 u40 40),Z6130,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7236 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z315,Z4494,Z315,Z315⟩,⟨(R u29 Z1266 29),Z5240,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6346 u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3427,(R Z7483 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z509,Z4799,Z509,Z509⟩,⟨(R u29 Z1470 29),(R Z5483 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2523 49),Z6588,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3677⟩,⟨⟨(R Z772 u80 80),Z4968,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5956,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2778,(R (R Z6828 u64 64) u88 88),Z2778,Z2778⟩,(R Z3988 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4050 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5052 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1800 100),Z6010,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6942 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z178,Z4247,Z178,Z178⟩,⟨Z1127,(R (R Z5139 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u44 Z2151 44),Z6196,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3209,(R Z7361 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z353,(R (R Z4634 u103 103) u120 120),Z353,Z353⟩,⟨(R u92 Z1348 92),(R Z5308 u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2337 45),Z6414,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3536,(R Z7649 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z548,(R Z4855 u120 120),Z548,Z548⟩,⟨(R u29 Z1501 29),Z5566,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2576 49),Z6681,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4123 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R (R (R Z5075 u14 14) u20 20) u78 78),Z934,Z934⟩,⟨(R u45 Z1886 45),Z6046,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2942,Z7066,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z1167,Z1167⟩,⟨(R u44 Z2198 44),Z6256,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3320,(R Z7419 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4751 u14 14) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 Z1389 92),(R Z5350 u20 20),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6474 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3579,Z7789,Z3579,Z3579⟩⟩,⟨⟨Z567,(R (R Z4908 u14 14) u78 78),Z567,Z567⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5674,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2616 113),Z6726,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3854⟩⟩,⟨⟨⟨Z88,(R (R Z4155 u14 14) u78 78),Z88,Z88⟩,⟨Z984,(R (R Z5095 u14 14) u78 78),Z984,Z984⟩,⟨(R u104 Z1963 104),Z6092,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2995 u124 124),Z7168,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z289,(R Z4406 u120 120),Z289,Z289⟩,⟨Z1210,(R (R Z5200 u20 20) u103 103),Z1210,Z1210⟩,⟨(R u44 Z2246 44),(R Z6312 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3366,(R Z7457 u80 80),Z3366,Z3366⟩⟩,⟨⟨Z483,Z4773,Z483,Z483⟩,⟨(R u92 Z1447 92),(R Z5427 u120 120),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u113 Z2510 113),Z6554,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3637⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4931,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5807 u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2731,(R (R Z6781 u80 80) u88 88),Z2731,Z2731⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4183 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z5116 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6148,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z7295 u80 80) u88 88),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z320,Z4520,Z320,Z320⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2317 109),(R Z6356 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,(R (R Z7488 u64 64) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z513,(R Z4805 u103 103),Z513,Z513⟩,⟨(R u93 Z1484 93),(R Z5495 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2528 49),Z6596,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3686⟩,⟨⟨Z782,(R Z4983 u103 103),Z782,Z782⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨(R Z2782 u120 120),(R Z6877 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4008,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,Z5003,Z787,Z787⟩,⟨(R Z1736 u36 36),Z5976,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2787,Z6885,Z2787,Z2787⟩⟩,⟨⟨Z139,Z4198,Z139,Z139⟩,⟨(R u93 Z1083 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),Z6162,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7303 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z331,(R Z4538 u120 120),Z331,Z331⟩,⟨Z1307,Z5280,Z1307,Z1307⟩,⟨(R u109 Z2323 109),Z6382,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,(R Z7563 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z528,Z4815,Z528,Z528⟩,⟨(R u93 Z1489 93),Z5516,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2549 113),Z6658,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4058 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),(R (R Z5061 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6018,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6977 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4262 u20 20),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1145 u88 88),(R (R (R Z5144 u14 14) u78 78) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2180,Z6214,Z2180,Z2180⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7391 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z359,(R Z4714 u120 120),Z359,Z359⟩,⟨Z1360,(R Z5321 u20 20),Z1360,Z1360⟩,⟨(R u109 Z2363 109),Z6432,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3545,(R Z7676 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z556,(R Z4876 u103 103),Z556,Z556⟩,⟨(R u29 Z1509 29),Z5599,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2589 49),Z6694,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4132 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),(R (R (R Z5081 u14 14) u20 20) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1924,Z6062,Z1924,Z1924⟩,⟨(R u60 Z2959 60),(R Z7080 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z247,(R Z4338 u103 103),Z247,Z247⟩,⟨Z1193,(R (R Z5176 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2231,Z6278,Z2231,Z2231⟩,⟨Z3331,(R (R Z7428 u80 80) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4756 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1394 92),(R (R Z5369 u20 20) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u44 Z2448 44),(R Z6484 u88 88),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3596,(R Z7836 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z576,(R (R Z4914 u14 14) u78 78),Z576,Z576⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5698 u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6735,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4162 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,(R (R Z5102 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1989,Z6106,Z1989,Z1989⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7197 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4438 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1221,Z5213,Z1221,Z1221⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6332 u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3378,(R Z7476 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z499,(R Z4786 u20 20),Z499,Z499⟩,⟨(R (R u92 Z1461 92) u124 124),Z5441,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u113 Z2515 113),Z6564,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩,⟨⟨Z724,(R Z4947 u20 20),Z724,Z724⟩,⟨(R u92 Z1639 92),(R Z5830 u103 103),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2750,(R (R Z6792 u64 64) u80 80),Z2750,Z2750⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4028,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z797,Z5010,Z797,Z797⟩,⟨(R u100 Z1754 100),(R Z5984 u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2797,(R Z6902 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4220,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1096,(R (R Z5129 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u109 Z2121 109),(R Z6176 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7319 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z343,Z4548,Z343,Z343⟩,⟨(R u92 Z1335 92),(R Z5286 u103 103),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2328 109),Z6394,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3496,Z7599,Z3496,Z3496⟩⟩,⟨⟨Z534,(R Z4822 u120 120),Z534,Z534⟩,⟨(R u93 Z1493 93),(R Z5534 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),Z6666,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4074,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,(R (R Z5066 u14 14) u78 78),Z921,Z921⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6026 u64 64),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2895 49),Z7028,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4268 u20 20),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1149,(R (R Z5159 u14 14) u78 78),Z1149,Z1149⟩,⟨(R Z2185 u108 108),Z6224,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7397 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z367,Z4736,Z367,Z367⟩,⟨Z1378,(R Z5329 u20 20),Z1378,Z1378⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6442,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3551,(R Z7683 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z560,Z4887,Z560,Z560⟩,⟨(R u93 Z1531 93),(R Z5621 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),(R Z6708 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4138 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R (R Z5086 u14 14) u20 20) u78 78),Z969,Z969⟩,⟨(R Z1946 u40 40),Z6078,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2979,(R Z7109 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z269 u14 14),(R Z4354 u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1198 u88 88),(R (R (R Z5183 u14 14) u78 78) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6294 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3339,(R (R Z7432 u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4761 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R Z5401 u20 20),Z1406,Z1406⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6492 u64 64) u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3617,Z7844,Z3617,Z3617⟩⟩,⟨⟨Z593,(R (R Z4919 u14 14) u78 78),Z593,Z593⟩,⟨(R u93 Z1582 93),(R Z5726 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2682 49),Z6745,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4170 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1025,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1025,Z1025⟩,⟨Z1996,Z6120,Z1996,Z1996⟩,⟨Z3045,(R Z7214 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z308,(R Z4482 u103 103),Z308,Z308⟩,⟨(R Z1226 u20 20),Z5229,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u45 Z2299 45),(R Z6340 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3397,(R Z7480 u80 80),Z3397,Z3397⟩⟩,⟨⟨(R Z506 u78 78),(R Z4793 u20 20),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u92 Z1465 92) u124 124),(R Z5473 u103 103),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u113 Z2519 113),Z6582,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3671⟩,⟨⟨Z750,(R Z4958 u103 103),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5853 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2769,(R Z6825 u88 88),Z2769,Z2769⟩,(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5034 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u36 36),Z5996,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6934 u80 80) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4239 u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1111,(R (R Z5133 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u44 Z2138 44),(R Z6186 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3198,(R Z7339 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z350 u103 103),Z4614,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u92 Z1344 92),Z5296,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2332 45),(R Z6404 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3505,Z7630,Z3505,Z3505⟩⟩,⟨⟨Z543,(R Z4841 u103 103),Z543,Z543⟩,⟨(R u93 Z1498 93),(R Z5560 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2557 113),Z6676,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,(R (R Z5071 u14 14) u78 78),Z931,Z931⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u113 Z2933 113),(R Z7053 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z218,(R Z4306 u20 20),Z218,Z218⟩,⟨Z1160,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1160,Z1160⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨Z3317,(R Z7409 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z379 u40 40),(R Z4743 u103 103),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1384 u28 28),(R Z5335 u20 20),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2395 45),(R Z6458 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3572,(R (R Z7687 u64 64) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z564,(R (R (R Z4905 u14 14) u20 20) u78 78),Z564,Z564⟩,⟨(R u29 Z1554 29),(R Z5648 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2613 113),(R Z6716 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4147 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,(R (R Z5091 u14 14) u78 78),Z979,Z979⟩,⟨(R u104 Z1951 104),Z6086,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2991,(R (R Z7117 u64 64) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z277,Z4378,Z277,Z277⟩,⟨Z1204,(R Z5194 u20 20),Z1204,Z1204⟩,⟨Z2241,(R (R Z6302 u80 80) u88 88),Z2241,Z2241⟩,⟨Z3353,(R (R Z7452 u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z462,(R (R Z4766 u14 14) u78 78),Z462,Z462⟩,⟨(R u92 Z1442 92),Z5418,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,Z7849,Z3632,Z3632⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4926,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1604 u127 127),(R Z5739 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2714 113),(R Z6764 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4175 u14 14) u78 78) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1035 92),(R (R (R Z5111 u14 14) u78 78) u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z2001 u40 40),Z6132,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3049 u124 124),(R (R Z7237 u64 64) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z316,(R Z4500 u120 120),Z316,Z316⟩,⟨(R u29 Z1267 29),Z5242,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2313 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,(R Z7484 u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z510 u78 78),Z4800,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1473 29),(R (R Z5484 u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2524 49),Z6590,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3680⟩,⟨⟨(R Z773 u80 80),(R Z4971 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5958,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2779,(R Z6855 u64 64),Z2779,Z2779⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4051 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5057 u14 14) u20 20) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),Z6012,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2841,(R Z6943 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z179,Z4248,Z179,Z179⟩,⟨Z1140,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1140,Z1140⟩,⟨(R u44 Z2152 44),Z6198,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7367,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z354,(R (R Z4636 u103 103) u120 120),Z354,Z354⟩,⟨(R u92 Z1349 92),(R Z5313 u20 20),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2356 109),Z6416,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3538,(R Z7656 u88 88),Z3538,Z3538⟩⟩,⟨⟨Z550,(R Z4868 u103 103),Z550,Z550⟩,⟨(R u29 Z1502 29),(R Z5573 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2578 49),Z6682,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4124 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R (R Z5076 u14 14) u20 20) u78 78),Z936,Z936⟩,⟨(R u109 Z1905 109),Z6050,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2946,(R Z7069 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z232 65),Z4322,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1170,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1170,Z1170⟩,⟨(R u44 Z2199 44),Z6258,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3321,(R Z7420 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4752 u14 14) u20 20) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u92 Z1390 92),(R Z5357 u20 20),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2409 109),(R Z6476 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7792,Z3589,Z3589⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4909 u14 14) u78 78),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1564 29),Z5675,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2617 113),Z6727,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4156 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,(R (R Z5096 u14 14) u78 78),Z985,Z985⟩,⟨(R u104 Z1964 104),Z6094,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R Z2996 u124 124),(R Z7169 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z292,(R Z4408 u120 120),Z292,Z292⟩,⟨Z1211,(R Z5202 u20 20),Z1211,Z1211⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6314 u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3372,(R Z7458 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z485 u14 14),Z4777,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u92 Z1450 92),Z5432,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u113 Z2511 113),Z6556,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4933 u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5809,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2734,(R Z6788 u80 80),Z2734,Z2734⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4190 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6150,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7297 u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z321,(R Z4522 u103 103),Z321,Z321⟩,⟨(R u93 Z1292 93),(R Z5260 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3465,(R Z7509 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z518,Z4808,Z518,Z518⟩,⟨(R u93 Z1485 93),(R Z5499 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2529 49),(R Z6598 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3688⟩,⟨⟨Z783,Z4985,Z783,Z783⟩,⟨Z1729,Z5968,Z1729,Z1729⟩,⟨(R Z2783 u120 120),Z6878,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4016,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,(R Z5004 u103 103),Z794,Z794⟩,⟨Z1737,Z5978,Z1737,Z1737⟩,⟨(R u63 Z2792 63),(R Z6886 u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z141,Z4208,Z141,Z141⟩,⟨(R u93 Z1088 93),(R (R (R Z5123 u14 14) u78 78) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2110 109),(R Z6166 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7304 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z332,(R Z4539 u120 120),Z332,Z332⟩,⟨Z1315,(R Z5281 u120 120),Z1315,Z1315⟩,⟨(R u109 Z2324 109),Z6384,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R Z7565 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z529,Z4817,Z529,Z529⟩,⟨(R u93 Z1490 93),Z5521,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2550 113),Z6660,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4059 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),(R (R Z5062 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6020,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6978 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z184,(R Z4264 u20 20),Z184,Z184⟩,⟨Z1146,(R (R Z5146 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2182,Z6216,Z2182,Z2182⟩,⟨Z3306,(R Z7394 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z361,(R Z4716 u120 120),Z361,Z361⟩,⟨Z1374,(R Z5322 u20 20),Z1374,Z1374⟩,⟨Z2382,Z6434,Z2382,Z2382⟩,⟨Z3546,(R (R Z7677 u64 64) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z557,(R Z4878 u103 103),Z557,Z557⟩,⟨(R u93 Z1527 93),(R Z5600 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2590 49),Z6696,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4134 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),(R (R (R Z5082 u14 14) u20 20) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1931,Z6064,Z1931,Z1931⟩,⟨(R u60 Z2961 60),(R (R Z7081 u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z263,(R Z4340 u103 103),Z263,Z263⟩,⟨(R Z1195 u88 88),(R (R Z5178 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2232,Z6280,Z2232,Z2232⟩,⟨Z3333,(R (R Z7429 u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4757 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1395 92),(R Z5385 u20 20),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6486 u88 88),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3613,(R Z7839 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4915 u14 14) u78 78),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5719,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u100 Z2664 100),Z6739,(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4166 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,(R (R Z5103 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1990,(R Z6110 u80 80),Z1990,Z1990⟩,⟨(R u60 Z3009 60),(R Z7199 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z298 u78 78),Z4446,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1222 u20 20),Z5217,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z6334 u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3382,(R Z7477 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z500,(R Z4787 u20 20),Z500,Z500⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5446 u103 103),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u113 Z2516 113),(R Z6566 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3647⟩,⟨⟨Z729,(R (R Z4948 u20 20) u120 120),Z729,Z729⟩,⟨(R u92 Z1645 92),(R (R Z5833 u103 103) u120 120),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2754,(R Z6805 u64 64),Z2754,Z2754⟩,(R (R Z3977 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4034 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z798 u14 14),(R Z5029 u103 103),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨Z1756,Z5990,Z1756,Z1756⟩,⟨(R u63 Z2807 63),(R Z6917 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4222 u103 103),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1106,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1106,Z1106⟩,⟨(R u109 Z2122 109),Z6178,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7330,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z347,(R Z4592 u103 103),Z347,Z347⟩,⟨(R u92 Z1337 92),(R Z5287 u103 103),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2329,Z6396,Z2329,Z2329⟩,⟨Z3498,Z7603,Z3498,Z3498⟩⟩,⟨⟨Z538,Z4824,Z538,Z538⟩,⟨(R u93 Z1495 93),Z5536,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2554 113),Z6668,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,⟨Z922,(R (R Z5067 u14 14) u78 78),Z922,Z922⟩,⟨(R u100 Z1860 100),Z6030,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2921 113),Z7029,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z188,(R (R Z4284 u20 20) u103 103),Z188,Z188⟩,⟨Z1154,(R (R Z5160 u14 14) u78 78),Z1154,Z1154⟩,⟨(R Z2186 u108 108),(R Z6234 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7399 u80 80) u88 88),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z370,Z4738,Z370,Z370⟩,⟨Z1380,(R Z5331 u20 20),Z1380,Z1380⟩,⟨(R u45 Z2386 45),Z6444,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3563,(R (R Z7684 u64 64) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z561,(R Z4894 u120 120),Z561,Z561⟩,⟨(R u93 Z1533 93),Z5623,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2604 113),(R Z6710 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4142 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R (R Z5088 u14 14) u78 78),Z970,Z970⟩,⟨(R Z1947 u40 40),Z6080,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2982,(R Z7114 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z270,(R Z4356 u120 120),Z270,Z270⟩,⟨(R Z1199 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2238 u108 108),(R Z6296 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3341,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4762 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z5403 u20 20),Z1412,Z1412⟩,⟨(R u49 Z2490 49),Z6534,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3618,(R Z7845 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u92 Z594 92),(R Z4921 u20 20),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1590 93),(R Z5727 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2705 u61 61),Z6746,(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4171 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1029 92),(R (R Z5108 u14 14) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1998 u40 40),(R Z6122 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7234 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z309,Z4490,Z309,Z309⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨(R u45 Z2305 45),(R Z6341 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3417,(R Z7481 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4795 u20 20) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1468 29),Z5476,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2521 113),Z6584,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3672⟩,⟨⟨Z767,Z4960,Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5864 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2770,(R Z6826 u88 88),Z2770,Z2770⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5036,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1789 u36 36),Z6006,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6937 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4240 u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1114,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1114,Z1114⟩,⟨(R u44 Z2147 44),(R Z6188 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3207,(R Z7341 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z351 u103 103),Z4616,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u92 Z1346 92),(R Z5303 u120 120),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2334 45),Z6410,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3506,(R Z7631 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z544,Z4847,Z544,Z544⟩,⟨(R u93 Z1499 93),(R Z5561 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2558 113),Z6678,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R (R (R Z5073 u14 14) u20 20) u78 78),Z932,Z932⟩,⟨(R u45 Z1873 45),(R Z6042 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2934 113),(R Z7056 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1161,Z1161⟩,⟨(R u44 Z2191 44),(R Z6246 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3318,(R (R Z7410 u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z380,Z4744,Z380,Z380⟩,⟨(R Z1385 u28 28),(R (R Z5336 u20 20) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6470 u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3574,Z7761,Z3574,Z3574⟩⟩,⟨⟨Z565,(R (R Z4906 u14 14) u78 78),Z565,Z565⟩,⟨(R u29 Z1555 29),(R Z5655 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2614 113),Z6722,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4148 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R (R Z5093 u14 14) u78 78),Z980,Z980⟩,⟨Z1960,Z6088,Z1960,Z1960⟩,⟨(R Z2993 u124 124),Z7143,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z285,(R Z4390 u103 103),Z285,Z285⟩,⟨Z1205,(R Z5197 u20 20),Z1205,Z1205⟩,⟨(R u44 Z2243 44),(R (R Z6304 u80 80) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3357,(R Z7455 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z475,(R Z4768 u20 20),Z475,Z475⟩,⟨(R u92 Z1444 92),Z5422,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u113 Z2508 113),Z6550,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R Z7851 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z618,(R Z4929 u103 103),Z618,Z618⟩,⟨Z1606,(R Z5743 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2719 113),Z6775,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4176 u14 14) u78 78) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u88 88),(R (R Z5113 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2002 u40 40),Z6134,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7285,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z318,Z4506,Z318,Z318⟩,⟨(R u93 Z1281 93),Z5245,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2314 109),Z6350,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,(R (R Z7485 u64 64) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z511 u78 78),Z4802,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 Z1477 29),(R Z5486 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2525 49),Z6592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3682⟩,⟨⟨(R Z774 u80 80),Z4973,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5962,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2780,Z6870,Z2780,Z2780⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4052 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5058 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6013,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2844,(R Z6944 u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u100 Z180 100),(R Z4254 u20 20),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1142 u88 88),(R (R Z5141 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2156,Z6200,Z2156,Z2156⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7369 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z355,(R Z4644 u103 103),Z355,Z355⟩,⟨Z1350,(R Z5316 u20 20),Z1350,Z1350⟩,⟨(R u109 Z2358 109),Z6426,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3540,(R Z7658 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z551,Z4871,Z551,Z551⟩,⟨(R u29 Z1504 29),(R Z5577 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2579 49),Z6684,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4126 u14 14) u20 20) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z953,(R (R (R Z5077 u14 14) u20 20) u78 78),Z953,Z953⟩,⟨(R u109 Z1906 109),Z6052,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2949 60),(R (R Z7070 u80 80) u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,(R (R Z5172 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2204,Z6270,Z2204,Z2204⟩,⟨Z3323,(R Z7421 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4753 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u92 Z1391 92),(R Z5358 u20 20),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2412 109),(R Z6477 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3591,(R Z7793 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z570,(R (R Z4910 u14 14) u78 78),Z570,Z570⟩,⟨(R u29 Z1565 29),(R Z5682 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2626,Z6728,Z2626,Z2626⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z986,(R (R Z5097 u14 14) u78 78),Z986,Z986⟩,⟨(R u104 Z1966 104),Z6096,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2998 u124 124),(R Z7172 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z4414,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1215,(R Z5203 u20 20),Z1215,Z1215⟩,⟨(R u44 Z2249 44),(R Z6326 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3373,(R Z7459 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z488,Z4779,Z488,Z488⟩,⟨(R u92 Z1451 92),Z5434,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u113 Z2512 113),Z6558,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4938 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1630 u64 64),(R Z5823 u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2737,(R Z6789 u80 80),Z2737,Z2737⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4192 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z2071 104),Z6154,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7298 u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z323,(R Z4523 u103 103),Z323,Z323⟩,⟨(R u93 Z1293 93),Z5263,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3467,(R (R Z7511 u64 64) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z519,(R Z4809 u120 120),Z519,Z519⟩,⟨(R u93 Z1486 93),Z5501,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3726⟩,⟨⟨Z784,Z4991,Z784,Z784⟩,⟨Z1730,(R Z5970 u80 80),Z1730,Z1730⟩,⟨(R Z2784 u120 120),Z6879,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4019 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z795,Z5005,Z795,Z795⟩,⟨(R u100 Z1749 100),Z5980,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u63 Z2795 63),Z6892,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z162 u20 20),Z4210,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1091,(R (R Z5125 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u109 Z2115 109),Z6170,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3158,(R Z7305 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z334,(R Z4540 u120 120),Z334,Z334⟩,⟨Z1327,Z5283,Z1327,Z1327⟩,⟨(R u109 Z2325 109),Z6386,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,(R Z7576 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z531,(R Z4818 u103 103),Z531,Z531⟩,⟨(R u93 Z1491 93),Z5526,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2551 113),Z6662,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R Z5064 u14 14) u78 78),Z908,Z908⟩,⟨(R u100 Z1854 100),Z6022,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6979 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4265 u20 20),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1147 u88 88),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2183 u108 108),Z6218,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7395,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z364,(R (R Z4733 u14 14) u78 78),Z364,Z364⟩,⟨Z1376,(R (R Z5323 u20 20) u120 120),Z1376,Z1376⟩,⟨(R u45 Z2383 45),Z6438,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3547,(R Z7680 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z558,(R (R Z4879 u103 103) u120 120),Z558,Z558⟩,⟨(R u93 Z1528 93),Z5606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2591 49),(R Z6698 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4135 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,(R (R (R Z5083 u14 14) u20 20) u78 78),Z967,Z967⟩,⟨Z1943,Z6066,Z1943,Z1943⟩,⟨(R u60 Z2962 60),(R Z7095 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z266,Z4346,Z266,Z266⟩,⟨(R Z1196 u88 88),(R (R (R Z5179 u14 14) u78 78) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2235,Z6282,Z2235,Z2235⟩,⟨Z3335,(R (R Z7430 u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4759 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 Z1396 92),(R Z5388 u20 20),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u104 Z2469 104),(R Z6488 u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3614,(R Z7841 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4916 u14 14) u78 78),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1580 93),Z5720,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u100 Z2670 100),Z6742,(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4167 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 Z1023 92),(R (R Z5104 u14 14) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1994,Z6114,Z1994,Z1994⟩,⟨(R u63 Z3018 63),(R Z7200 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4454 u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1223 u20 20),(R Z5218 u120 120),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6336 u80 80),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3385,(R (R Z7478 u64 64) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z501,(R Z4788 u20 20),Z501,Z501⟩,⟨(R (R u92 Z1463 92) u124 124),Z5448,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u113 Z2517 113),Z6578,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3649⟩,⟨⟨Z747,Z4952,Z747,Z747⟩,⟨(R (R Z1656 u80 80) u88 88),Z5841,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2757,(R Z6823 u88 88),Z2757,Z2757⟩,(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4035 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z799 u14 14),(R Z5030 u103 103),(R Z799 u14 14),(R Z799 u14 14)⟩,⟨Z1763,Z5992,Z1763,Z1763⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6931 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z4224 u103 103),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1107,(R (R Z5131 u14 14) u78 78),Z1107,Z1107⟩,⟨Z2133,Z6182,Z2133,Z2133⟩,⟨Z3195,(R Z7331 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z348 u103 103),(R Z4606 u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1342,(R (R Z5288 u103 103) u120 120),Z1342,Z1342⟩,⟨(R u45 Z2330 45),(R Z6398 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3500,Z7625,Z3500,Z3500⟩⟩,⟨⟨Z539,Z4831,Z539,Z539⟩,⟨(R u93 Z1496 93),Z5537,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2555 113),(R Z6670 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R Z5068 u14 14) u78 78),Z926,Z926⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6034,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2927 113),(R Z7033 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z194,(R Z4292 u20 20),Z194,Z194⟩,⟨Z1155,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1155,Z1155⟩,⟨Z2187,(R Z6236 u80 80),Z2187,Z2187⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7402 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4739,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1382 u28 28),(R (R Z5332 u20 20) u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2393 45),(R Z6446 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3564,(R Z7685 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z562,(R Z4899 u120 120),Z562,Z562⟩,⟨(R u93 Z1535 93),(R Z5627 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2605 113),Z6713,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4143 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R (R Z5089 u14 14) u78 78),Z971,Z971⟩,⟨(R Z1948 u40 40),Z6082,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2989,(R Z7115 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z273 u14 14),Z4362,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1200,(R (R (R Z5188 u14 14) u78 78) u120 120),Z1200,Z1200⟩,⟨(R Z2239 u108 108),(R Z6298 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,(R Z7444 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z455,(R (R Z4763 u14 14) u78 78),Z455,Z455⟩,⟨(R u92 Z1440 92),(R (R Z5404 u20 20) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u49 Z2505 49),Z6536,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,Z7846,Z3619,Z3619⟩⟩,⟨⟨(R u92 Z599 92),Z4922,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1591 93),(R (R Z5728 u103 103) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2708 113),Z6748,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4172 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1030 92),(R (R Z5109 u14 14) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1999 u40 40),(R Z6124 u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7235 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z310,Z4492,Z310,Z310⟩,⟨(R u29 Z1255 29),(R Z5231 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2310 45),(R Z6342 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3422,(R (R Z7482 u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z508 u78 78),(R Z4797 u20 20),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1469 29),(R Z5477 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2522,Z6586,Z2522,Z2522⟩,Z3675⟩,⟨⟨(R Z771 u80 80),Z4964,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5954,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2777,(R Z6827 u88 88),Z2777,Z2777⟩,(R Z3986 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4049 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5047 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1799 100),Z6008,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6941 u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u100 Z177 100),Z4246,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1119,(R (R Z5136 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u44 Z2150 44),Z6194,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3208,(R (R Z7342 u64 64) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z352 u103 103),(R Z4628 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u92 Z1347 92),Z5305,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2335 45),Z6412,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3527,(R Z7648 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z545,Z4854,Z545,Z545⟩,⟨Z1500,(R (R Z5562 u103 103) u120 120),Z1500,Z1500⟩,⟨Z2575,Z6680,Z2575,Z2575⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4122 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,(R (R (R Z5074 u14 14) u20 20) u78 78),Z933,Z933⟩,⟨(R u45 Z1879 45),(R Z6044 u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2939 113),Z7059,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4316,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1165,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1165,Z1165⟩,⟨(R u44 Z2197 44),Z6254,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3319,(R (R Z7411 u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u104 Z383 104),(R Z4747 u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 Z1388 92),(R Z5345 u20 20),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2397 45),(R Z6472 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3575,Z7764,Z3575,Z3575⟩⟩,⟨⟨Z566,(R (R Z4907 u14 14) u78 78),Z566,Z566⟩,⟨(R u29 Z1556 29),Z5657,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2615 113),Z6725,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3831⟩⟩,⟨⟨⟨Z87,(R (R Z4154 u14 14) u78 78),Z87,Z87⟩,⟨Z983,(R (R (R Z5094 u14 14) u78 78) u103 103),Z983,Z983⟩,⟨(R u104 Z1962 104),Z6090,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2994 u124 124),Z7165,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z286,(R Z4392 u103 103),Z286,Z286⟩,⟨Z1209,(R Z5199 u20 20),Z1209,Z1209⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6310 u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3359,(R Z7456 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z482 u14 14),Z4770,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u92 Z1445 92),Z5426,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R Z7852 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4930,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1627 u28 28),(R Z5794 u103 103),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2726 113),(R Z6778 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4182 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R (R Z5115 u14 14) u78 78),Z1042,Z1042⟩,⟨Z2003,Z6146,Z2003,Z2003⟩,⟨(R u60 Z3054 60),(R Z7293 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z319,Z4519,Z319,Z319⟩,⟨(R u93 Z1286 93),Z5253,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2316 109),(R Z6354 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,(R Z7486 u80 80),Z3463,Z3463⟩⟩,⟨⟨Z512,Z4804,Z512,Z512⟩,⟨(R (R u29 Z1483 29) u61 61),Z5494,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2526 49),Z6594,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩,⟨⟨Z776,(R Z4975 u120 120),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5964,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2781 u120 120),Z6876,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4056,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R (R Z5059 u14 14) u78 78),Z883,Z883⟩,⟨(R u100 Z1847 100),Z6014,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2847,Z6956,Z2847,Z2847⟩⟩,⟨⟨Z181,(R Z4256 u20 20),Z181,Z181⟩,⟨(R Z1143 u88 88),(R (R Z5142 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2171,Z6210,Z2171,Z2171⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7387 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z356,(R Z4680 u120 120),Z356,Z356⟩,⟨Z1353,(R Z5318 u20 20),Z1353,Z1353⟩,⟨(R u109 Z2360 109),Z6428,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3542,(R Z7674 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z554,(R Z4872 u120 120),Z554,Z554⟩,⟨(R u29 Z1505 29),Z5579,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2587 49),Z6690,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4128 u14 14) u20 20) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z954,(R (R (R Z5079 u14 14) u20 20) u78 78),Z954,Z954⟩,⟨(R u109 Z1917 109),(R Z6054 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2950 60),(R Z7078 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4334,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1186,(R (R Z5173 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2209,Z6272,Z2209,Z2209⟩,⟨Z3325,(R (R Z7422 u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z406,(R (R Z4754 u14 14) u78 78),Z406,Z406⟩,⟨(R u92 Z1392 92),(R (R Z5359 u20 20) u120 120),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2421 109),(R Z6478 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3594,Z7794,Z3594,Z3594⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4912 u14 14) u78 78),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5693,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2628,Z6729,Z2628,Z2628⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,(R (R (R Z5098 u14 14) u78 78) u120 120),Z988,Z988⟩,⟨Z1969,(R Z6098 u64 64),Z1969,Z1969⟩,⟨Z2999,(R Z7173 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z295 u78 78),Z4416,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1216,(R (R Z5204 u20 20) u120 120),Z1216,Z1216⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z6328 u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3375,(R (R Z7460 u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z489,(R Z4784 u20 20),Z489,Z489⟩,⟨(R u92 Z1453 92),Z5438,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u113 Z2513 113),Z6560,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4944 u20 20) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5824 u103 103) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2748,(R Z6790 u80 80),Z2748,Z2748⟩,Z3973⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4194,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),(R (R Z5120 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6156,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7301 u80 80),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z328,(R Z4524 u103 103),Z328,Z328⟩,⟨(R u93 Z1299 93),(R Z5264 u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3469,Z7559,Z3469,Z3469⟩⟩,⟨⟨Z522,Z4811,Z522,Z522⟩,⟨(R u93 Z1487 93),Z5509,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2531 49),Z6654,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩,⟨⟨Z785,(R Z4994 u103 103),Z785,Z785⟩,⟨(R Z1734 u36 36),(R Z5972 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2785,(R Z6880 u64 64),Z2785,Z2785⟩,Z4004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32518 ok32518)
