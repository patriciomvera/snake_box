import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 85770362929180) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 116561118134336) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1130538759688732742) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 100060793061406) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 123159664394326) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 130853695766536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525670533) (lf 107214061027368) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007677) (lf 1135007169977434152) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 1130538755796418572) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 8559964871516177481748) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15033958556) (lf 1135012670153392192) (lf 15033958556) (lf 15033958556)) (node (lf 1581247) (lf 819750794927980590) (lf 1581247) (lf 1581247)) (node (lf 15101272273) (lf 114360350629926) (lf 15101272273) (lf 15101272273)) (node (lf 3416479) (lf 972886382975057990) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 11142112669538808283150) (lf 8855355975473992138780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 954873080621727816) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 1130537661385048152) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093893) (lf 1335363) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 1080976068271767582) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 16846028827) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 130855843250184) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 13087260712) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 131948912164904) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 138000521658388) (lf 1728667) (lf 1728667)) (node (lf 13798732086116386390070) (lf 6789149499130388987926) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 125906229436549) (lf 13690830915) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 954858786970566702) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 16846028976) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 1071971072872398904) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 138548935098396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121509793800333) (lf 8855401037858544992332) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930667) (lf 96766552817672) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 43433863667727) (lf 4496621598) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 16107044894) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 138001057775624) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 936849886958518284) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5973155849) (lf 107213927465004) (lf 5973155849) (lf 5973155849)) (node (lf 8389107741) (lf 1032232) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 882790749182656534) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 8560036937906308562980) (lf 2072701) (lf 2072701))) (node (node (lf 819750800901554310) (lf 14228414548) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630151012359) (lf 12080234548) (lf 56630151012359) (lf 56630151012359)) (node (lf 7852630117) (lf 972878684984377400) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 1044953874765250648) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 918828887084204062) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 1135024762163740750) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057823949) (lf 747687700647411720) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 123156241842206) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 11677319208) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 138005084798984) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880243) (lf 1071953477867782158) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606860) (lf 98961281540148) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 963864884029276204) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 891802896575283236) (lf 8523604047) (lf 8523604047)) (node (lf 16980385985) (lf 828759099599945766) (lf 16980385985) (lf 16980385985))) (node (node (lf 3154485291) (lf 16107724912) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 12214452278) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 972885277557686299) (lf 1892455) (lf 1892455)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 10469310492) (lf 103915728511117) (lf 103915728511117)) (node (lf 972891882211819716) (lf 138551351017536) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1908841) (lf 138004280246376) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 918839882200645662) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762089264516544363790356) (lf 138552827412566) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438291535) (lf 1071957873766367240) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954848892909928580) (lf 112161125400616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1007679) (lf 109956397858856) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 1130504671069667342) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513980628) (lf 936849887495389204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 352291) (lf 109964249645128) (lf 352291) (lf 352291)) (node (lf 12953526449) (lf 819750798149206062) (lf 12953526449) (lf 12953526449)) (node (lf 843877) (lf 1130531060959739942) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 1062968271127281752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 97318524510375) (lf 963856087936253980) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285601153092) (lf 9298239987019668127816) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131957033582792) (lf 1130537662458789992) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 918820095354028164) (lf 900827138327379996) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 117653516173342) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 137998238859272) (lf 1761367) (lf 1761367)) (node (lf 202317723697256) (lf 936830095748923404) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 117659959222418) (lf 864785697394393132) (lf 117659959222418) (lf 117659959222418)) (node (lf 2056363) (lf 14227767336) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1130511268542185492) (lf 1810525) (lf 1810525)) (node (lf 135805928259798) (lf 972874286602321942) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1026919682161262724) (lf 116561319460942) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 963865986225324078) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 138004279984232) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 9076770962947600744504) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 98959536488478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 123158993305676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 675621309442588680) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11678113930) (lf 95668450738206) (lf 11678113930) (lf 11678113930)) (node (lf 135801968418967) (lf 810742494416699432) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 138001997414408) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175145169) (lf 936830095883141134) (lf 16175145169) (lf 16175145169))) (node (node (lf 1261056277933637640) (lf 95668451000366) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 16980123837) (lf 98967589650476) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1130531059885998102) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050138345532) (lf 1044931881579905060) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322024707295297670) (lf 1135023667417153620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 123157382692916) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 1062950677531951160) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 1108015264664830060) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2751537159) (lf 3195253) (lf 2751537159) (lf 2751537159)) (node (lf 16308953267) (lf 11543085086) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 16107044942) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057627309) (lf 972867685371379720) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946329107) (lf 286750) (lf 1946329107) (lf 1946329107)) (node (lf 4362543157) (lf 954862082686615592) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 1130485979237498892) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415221) (lf 8781478919489890746382) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12684861581) (lf 1080962874132160564) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 8855392013067104190508) (lf 8523341871) (lf 8523341871)) (node (lf 15034212566) (lf 1130522264732368932) (lf 15034212566) (lf 15034212566)) (node (lf 16913268928) (lf 1107982276497424422) (lf 16913268928) (lf 16913268928))) (node (node (lf 11611234443) (lf 16912449603) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 117659958689846) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 1130533261996294212) (lf 7047274535) (lf 7047274535)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 7895990175650529263644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874766045380) (lf 963880277192065096) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13282160193960349040712) (lf 138005085552756) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3020136461) (lf 3383707) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025301) (lf 1080973869248479262) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 15033417824) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192090799) (lf 972885277557686280) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 123158389325864) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 13422362664) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130522263255973902) (lf 2056413) (lf 2056413)) (node (lf 9298262528114529304756) (lf 1044949472692207636) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1400995) (lf 13423370312) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 954858784151945262) (lf 565315) (lf 565315)) (node (lf 827427) (lf 1130537658029604902) (lf 827427) (lf 827427)) (node (lf 3440913) (lf 1108015262517346412) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 116558702215196) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 963882476215320652) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 1099009161364930670) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707908) (lf 1080971123422527516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 8456355870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 137998775795720) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194345) (lf 936838891842076684) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825393685) (lf 107213927071788) (lf 3825393685) (lf 3825393685)) (node (lf 4362575917) (lf 14362001448) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 1130531059751780372) (lf 6510321693) (lf 6510321693)) (node (lf 135805122822326) (lf 7969822184643240591382) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 88858040197222780681601030) (lf 639043) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 11677974574) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 138004682637422) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 972891881875374148) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607917) (lf 112155286634526) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028197523471) (lf 138552156323916) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623630630988) (lf 972858889278226440) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 149534520999944) (lf 107215269134366) (lf 149534520999944) (lf 149534520999944)) (node (lf 7010591510958326464662) (lf 954857684640038952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 138003205521416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8892402629997261095088) (lf 6789140487533087719438) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 253979) (lf 11678277678) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 7896026213243641315372) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1107970730551590934) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 936856485638996004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31338833174537) (lf 15033720928) (lf 31338833174537) (lf 31338833174537)) (node (lf 963880284776317062) (lf 105565330604086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 1130537659237564472) (lf 15638241477) (lf 15638241477)) (lf 3424565))) (node (node (node (lf 4899282953) (lf 3211639) (lf 4899282953) (lf 4899282953)) (node (lf 31339638464533) (lf 963865983540641822) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 138546921832526) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 114360349671432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704491029) (lf 138549404860446) (lf 5704491029) (lf 5704491029)) (node (lf 105565532897460) (lf 1135006070465789992) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 1130504670935449612) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329169461) (lf 8781623034677966864398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777399830) (lf 100066497511478) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 1130534359360454692) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 1044949473900167206) (lf 3162371) (lf 3162371))) (node (node (lf 15771984011) (lf 1597566) (lf 15771984011) (lf 15771984011)) (node (lf 12101532535098123517960) (lf 1008906380545622070) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986798631) (lf 1130538759554515012) (lf 7986798631) (lf 7986798631)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 7527172387765978988572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 109959619133512) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960348811304) (lf 1062968269717995608) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 95118293049483) (lf 3506559) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 112155421147166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1135039055949430896) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913796782) (lf 1044943972181000200) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3691241495) (lf 1335336) (lf 3691241495) (lf 3691241495)) (node (lf 1564851) (lf 1008918473160097832) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130485979774369812) (lf 2056415) (lf 2056415)) (node (lf 69826975260727) (lf 6789140491931134230550) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414891845003001860) (lf 954875276826345539) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 1135002771931119662) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 138001864065092) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 9076689898154307928120) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 963856090620674076) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 1135019264605536332) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 96766418583560) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 1135014318951071772) (lf 5301723143) (lf 5301723143)) (node (lf 105015777091751) (lf 14362001438) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 137999849668616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175194289) (lf 828759097855115276) (lf 16175194289) (lf 16175194289))) (node (node (lf 5973155863) (lf 13087637548) (lf 5973155863) (lf 5973155863)) (node (lf 4094074909) (lf 16107044904) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 1130537656821645332) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 792724804888477732) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952352403462) (lf 10939777102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 105565196386356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 138005219508342) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 972891882009591878) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 131954281685166) (lf 327710) (lf 131954281685166) (lf 131954281685166)) (node (lf 12322920488879339913230) (lf 1135023662652096590) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057873069) (lf 828744798566531080) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 10939383838) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 900815587817930792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 138004547862536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896691) (lf 828759097989333006) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 95668451393582) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 7822338316140471222316) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 96768030367780) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 1062963872275464228) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57728185999397) (lf 123153758814275) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1130512371275055172) (lf 15906676901) (lf 15906676901)) (lf 3359035))) (node (node (node (lf 80396297311661228071944203) (lf 3342711) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93089501971846011145191444) (lf 918833285130780702) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309182611) (lf 1080980467258097748) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 108863462883336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 13087260702) (lf 99516339626131) (lf 99516339626131)) (node (lf 12886417588) (lf 963870381587218472) (lf 12886417588) (lf 12886417588)) (node (lf 119311374647496) (lf 972862741059141644) (lf 119311374647496) (lf 119311374647496)) (node (lf 13724936101521842143284) (lf 7231799298206673846292) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1835164) (lf 954870336271843392) (lf 1835164) (lf 1835164)) (node (lf 175926223028284) (lf 11543756844) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321425) (lf 828753601303609382) (lf 15101321425) (lf 15101321425)) (node (lf 3227907) (lf 1062950678941237304) (lf 3227907) (lf 3227907))) (node (node (lf 11068532865973856059404) (lf 918820090991067164) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013063) (lf 1135007170112225334) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257863) (lf 1130531063107223622) (lf 15638257863) (lf 15638257863)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 286725) (lf 286725)) (node (lf 130303739125925) (lf 810733698323644444) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 117660629778496) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 118761215713368) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 1008906378532012062) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 131955757547606) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856700463) (lf 114361557778440) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136348821) (lf 105564055535656) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 100064014286888) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1130494775464869902) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 936838892378947604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1335331) (lf 105564056043584) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 7896026214343152943150) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101272273) (lf 138002669289510) (lf 15101272273) (lf 15101272273)) (node (lf 3449251) (lf 1107994371796418630) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 11142328842320922066958) (lf 112160655638556) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551710789) (lf 117661166649416) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957033582820) (lf 1130538760896692312) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112711552835717) (lf 89620666892316) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772796967) (lf 13690830878) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 138003205521435) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 135253889826824) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145159) (lf 783720904101576748) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 639016) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 828747553519894548) (lf 2056395) (lf 2056395)) (node (lf 13798700558169410289718) (lf 828759098526203926) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 810742502000967812) (lf 13691805772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943860034904130) (lf 8855401021365870575662) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 118759068229720) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 1107999869891428408) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 10470015004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 117661435084876) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 828740400519954440) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95667109314694) (lf 13086556190) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669463) (lf 16912449566) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 107762541953032) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175177937) (lf 972891878117277708) (lf 16175177937) (lf 16175177937))) (node (node (lf 1261038683465875464) (lf 900827139535339566) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559221) (lf 7895990184446622285868) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 1130511268676403222) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 828759099465728036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1035927981531652258) (lf 14227767363) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1130522266074546232) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 1062968273274765400) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 94563234840606) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 117656200593486) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057823917) (lf 96768029392904) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161207443) (lf 123158389325854) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 95665967710248) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 135250333057032) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 1107982274886811662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312397) (lf 954862087988478004) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 11543363628) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 1130512369127571492) (lf 6375989279) (lf 6375989279)) (node (lf 16175079617) (lf 114361021808678) (lf 16175079617) (lf 16175079617))) (node (node (lf 7181017131) (lf 1135039060579942512) (lf 7181017131) (lf 7181017131)) (node (lf 48933166964745) (lf 1135007169977630774) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 972885282054144068) (lf 7449944167) (lf 7449944167)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 7379472334386467536924) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747652) (lf 12885934144) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129454227529) (lf 129756331991148) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1946263563) (lf 3506557) (lf 1946263563) (lf 1946263563)) (node (lf 134702859493557) (lf 12885426206) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632852) (lf 14362329174) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438094895) (lf 1107986671322202120) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087519248530) (lf 112163272884264) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 417835) (lf 954873077803057192) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1130512367651176462) (lf 1827037) (lf 1827037)) (node (lf 1135041812513980596) (lf 7969822183543728963604) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 1581241) (lf 109962840309806) (lf 1581241) (lf 1581241)) (node (lf 876645) (lf 1130533259983028262) (lf 876645) (lf 876645)) (node (lf 3383707) (lf 1071975470382039128) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510351) (lf 10469621788) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124496039062568972) (lf 138551887888456) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131957033566408) (lf 1130538761970434152) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 918828891447050372) (lf 918841536836894748) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633258007) (lf 123151745400862) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254343) (lf 85222083428360) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 936831195260567564) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870385950048390) (lf 900827139401121836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 1135023662652096552) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 1130512368053829652) (lf 6510321749) (lf 6510321749)) (node (lf 135805928259766) (lf 1107982275423682582) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 8412526040113556504708) (lf 131954482479182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 123156980039726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 129754184507500) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 936857587298123844) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783085) (lf 100059182333982) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 1008918475173527628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 96766955520008) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11678113926) (lf 107214061027358) (lf 11678113926) (lf 11678113926)) (node (lf 105015642742935) (lf 900814488306286632) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 13959913480) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175145137) (lf 9002677718788222386190) (lf 16175145137) (lf 16175145137))) (node (node (lf 1261056277933621256) (lf 107214061289518) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12685058221) (lf 9297969755648862617644) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1130533258909286422) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 936849888569131044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338833174565) (lf 14362632278) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007083520135) (lf 131953475846196) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 1130533261190987832) (lf 6778560549) (lf 6778560549)) (lf 3457327))) (node (node (node (lf 73733) (lf 3277173) (lf 73733) (lf 73733)) (node (lf 16308920467) (lf 1135001672419213342) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 131949851967566) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 1044925280483049480) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704425491) (lf 1335326) (lf 5704425491) (lf 5704425491)) (node (lf 3825639465) (lf 963869282075574312) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 1130494775330652172) (lf 6510288969) (lf 6510288969)) (node (lf 64329148440629) (lf 8781532962685419290638) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8117414155484147122316) (lf 12080930868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 117659287601196) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1044925283906158628) (lf 1843297) (lf 1843297)) (node (lf 138554573062336) (lf 7969822193439333613606) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 15772000427) (lf 16913031292) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 963870384271835190) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 1071964473856475204) (lf 7986864231) (lf 7986864231)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 8855256896282189807644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1080973869248528456) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 138005219770486) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5167620109) (lf 3408255) (lf 5167620109) (lf 5167620109)) (node (lf 134702322458773) (lf 13422362654) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 1135030259856408672) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058031) (lf 1044942872669356040) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080563219) (lf 131948911853603) (lf 2080563219) (lf 2080563219)) (node (lf 1548459) (lf 1135017065582231592) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1130531059349127182) (lf 1810587) (lf 1810587)) (node (lf 1135041811574325428) (lf 1062963871201722388) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 963865983540903982) (lf 581699) (lf 581699)) (node (lf 942183) (lf 101166882185272) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 936856486981173304) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221927) (lf 8265105201110486532124) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 1008918473160114252) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 1130537662861443182) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1080980466318344222) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907527) (lf 90170355646472) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507192074449) (lf 792724803277864972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972877333) (lf 954857689941966892) (lf 5972877333) (lf 5972877333)) (node (lf 4362575901) (lf 117656200593448) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1130533258775068692) (lf 6241820749) (lf 6241820749)) (node (lf 1112522164304265398) (lf 8560117995003019984918) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88859811120685952419553314) (lf 1597518) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172896167502018) (lf 1135002772065714222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 134152231018612) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 1044949475913433156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 2617434119) (lf 2617434119)) (node (lf 105564995961004) (lf 5234819102) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879339946054) (lf 13691240524) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110016824881924623630630956) (lf 1071938082556772360) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 18253725708) (lf 109964249595934) (lf 18253725708) (lf 18253725708)) (node (lf 9076653869361651925158) (lf 963864884028997672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 127553751547912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1990771) (lf 936838891976294414) (lf 1990771) (lf 1990771))) (node (node (lf 221195) (lf 13087653934) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 819749698637578284) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 1130538756467507222) (lf 6510338135) (lf 6510338135)) (node (lf 69826975227999) (lf 936857585150640164) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 57728185999399) (lf 15033172035) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035937878814244998) (lf 900819986267308086) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 1130538758749208632) (lf 15638241445) (lf 15638241445)) (lf 3473717))) (node (node (node (lf 4899282953) (lf 3252619) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864357) (lf 1008901980485435422) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 972868784883023880) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704687637) (lf 138546787147806) (lf 5704687637) (lf 5704687637)) (node (lf 105565532897460) (lf 98964502642728) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622493385) (lf 1130512367516958732) (lf 123709622493385) (lf 123709622493385)) (node (lf 13724936101522781798484) (lf 6051207677487115059220) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10551960982613777399822) (lf 954870335600754742) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 131952938975276) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 1130537657895387172) (lf 193520556818524) (lf 193520556818524)) (node (lf 3187075) (lf 114361558761528) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 138549404876924) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 131953610063926) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 114362498113606) (lf 6912794663) (lf 6912794663)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 109961632350236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 8855392028460266979400) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960214593576) (lf 1130533263338471512) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112710479093899) (lf 3539327) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002839869819446395028) (lf 954875276826345502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 16912466044) (lf 134704470204565) (lf 134704470204565)) (node (lf 131957436268718) (lf 118761215164424) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5838725143) (lf 548904) (lf 5838725143) (lf 5838725143)) (node (lf 1564843) (lf 13690830888) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130493676355878932) (lf 1826971) (lf 1826971)) (node (lf 69826975162455) (lf 936838892513165334) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 99517413499013) (lf 954875284275494988) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 95665967972398) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 108863463579718) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 972891881070067768) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 131951865233436) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 116561923440716) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 114358604627976) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154370575) (lf 89620667678748) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091735) (lf 1135024762163740702) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 11812429832) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507191877809) (lf 114361021595660) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825377289) (lf 1135001675037114412) (lf 3825377289) (lf 3825377289)) (node (lf 8389107765) (lf 1135039055815114792) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 96767426347030) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 6789149506826970382372) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 13087260750) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 109963242962996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 1044949476047650886) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685164) (lf 8456044574) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709085556937) (lf 116556688949326) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639757) (lf 114359275798536) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 5235040286) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 918829986595848232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 130852286480392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 114361021612046) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 107214061682734) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 112161729380396) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 138000521789476) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544365527102) (lf 1071971071530221604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112224777) (lf 123158389571680) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964805) (lf 9298077847537477845046) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 114362363183131) (lf 16443547845) (lf 16443547845)) (lf 3391803))) (node (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 12080021534) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 138552693194836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 13960085512) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 94560953106467) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 1008906378532012072) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 1130522263121756172) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664576213) (lf 7305586274501646270484) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15033958556) (lf 12886237248) (lf 15033958556) (lf 15033958556)) (node (lf 175926223028280) (lf 1135001672554086444) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101321425) (lf 1130504672680280102) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 1107986675215024184) (lf 3293443) (lf 3293443))) (node (node (lf 11068532865973856010252) (lf 963856087935860764) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 109964048269376) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1130533262130511942) (lf 15638257831) (lf 15638257831)) (lf 3162439))))) (node (node (node (node (node (lf 548871) (lf 3457353) (lf 548871) (lf 548871)) (node (lf 97318390243469) (lf 900805692213231644) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668971721) (lf 123158187999296) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 138003206504536) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573477) (lf 1080963973643681822) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 9298239994716249522262) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438324303) (lf 972878680487821320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283269) (lf 109955994943523) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 12885426216) (lf 516139) (lf 516139)) (node (lf 778323) (lf 96767426281486) (lf 778323) (lf 778323)) (node (lf 139104664330421) (lf 828759098391986196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 303139) (lf 918844280247222307) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 8264961095818015064110) (lf 1581245) (lf 1581245)) (node (lf 1843417) (lf 1130522264866586662) (lf 1843417) (lf 1843417)) (node (lf 3482023) (lf 118761215885400) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 9298077833243826683932) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468997) (lf 123158724870216) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992019110461640) (lf 1130533264412213352) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552966797) (lf 810737553593761820) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 1135019264605519902) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 138005084799003) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 202317723713644) (lf 1044953867785797640) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 100065692762246) (lf 878297596391964716) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056371) (lf 8456355880) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1130504671472320532) (lf 1663131) (lf 1663131)) (node (lf 135805995245751) (lf 891809493309505558) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026919682631049378) (lf 1135019269370642508) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 117659421818926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 138003206242392) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 8560262128882793775160) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651726) (lf 1134992876461064220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132676) (lf 9298122895628379537484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478765) (lf 114358738862088) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597698182) (lf 94568939094046) (lf 9597698182) (lf 9597698182)) (node (lf 100617327796375) (lf 1032222) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 138001863180296) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177905) (lf 1062963870664851468) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261056275651919880) (lf 918829992434565166) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559213) (lf 95669054717996) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 138002669158422) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347548) (lf 114361021792292) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1035923583015338118) (lf 14228676692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 8855401024664405458996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1044936279022436408) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 1071975472529522776) (lf 3391789) (lf 3391789)))) (node (node (node (lf 891803995751956615) (lf 3457393) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16308936883) (lf 954857684640038942) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 15033172046) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104396091597) (lf 828752495148040200) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 131952334995486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 819754091852234792) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 138005219033096) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 936849887092736014) (lf 2007157) (lf 2007157))) (node (node (lf 12684861589) (lf 954870335466537012) (lf 12684861589) (lf 12684861589)) (node (lf 8523341879) (lf 1135001672419491884) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 114360216412196) (lf 8523603999) (lf 8523603999)) (node (lf 16913400032) (lf 1044931881714122790) (lf 16913400032) (lf 16913400032))) (node (node (lf 90068884478223274941366282) (lf 131949851967523) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 100064014483510) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1130522266879852612) (lf 7986815079) (lf 7986815079)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 94568469331996) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296258756) (lf 7822338331533634011208) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 57731139051561) (lf 138004548681836) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5167489035) (lf 3539325) (lf 5167489035) (lf 5167489035)) (node (lf 101716973625493) (lf 109956397858846) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 131956428636256) (lf 134704470319301) (lf 134704470319301)) (node (lf 110621361578709332567834670) (lf 891820483057057800) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087049461892) (lf 10939383848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558540946620442) (lf 963880277192015912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 114359612325902) (lf 1810643) (lf 1810643)) (node (lf 1135041812513849524) (lf 8781478922788425629716) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1351843) (lf 13422362659) (lf 1351843) (lf 1351843)) (node (lf 1581233) (lf 7896125293534955274286) (lf 1581233) (lf 1581233)) (node (lf 942181) (lf 1071947981182058534) (lf 942181) (lf 942181)) (node (lf 3391755) (lf 1098997068146311256) (lf 3391755) (lf 3391755)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221931) (lf 1134992876326469660) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249124504285601153036) (lf 13422805064) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1925227) (lf 1130534364192292972) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707914) (lf 107212853329948) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 639006) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 137998641561608) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194349) (lf 6125057699778824273932) (lf 16175194349) (lf 16175194349))) (node (node (lf 117659959222406) (lf 918828892922937388) (lf 117659959222406) (lf 117659959222406)) (node (lf 9224227824150015983770) (lf 1008923970718318632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 138002669142036) (lf 6510321741) (lf 6510321741)) (node (lf 135805928128694) (lf 7305739397988488773654) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1368103) (lf 639011) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 131953073193006) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 138004548419692) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 7969885260326791331908) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 132503030849709) (lf 105557411561502) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854107422429315212) (lf 131955086458956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429645) (lf 828743699054886920) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95667109314694) (lf 98960543219742) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505322663) (lf 918828887084204072) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 16846028808) (lf 135804653068439) (lf 135804653068439)) (node (lf 132506789224625) (lf 792716007318929422) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 954870335063883822) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 7527091331768779194412) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1130534358420930582) (lf 16980353229) (lf 16980353229)) (node (lf 16980549869) (lf 7969822192339821985828) (lf 16980549869) (lf 16980549869))) (node (node (lf 22542605918217) (lf 14362001475) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 138550545711156) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 1071957876786708536) (lf 15906709733) (lf 15906709733)) (lf 3375413))) (node (node (node (lf 335881) (lf 3309941) (lf 335881) (lf 335881)) (node (lf 8929043885775664726162) (lf 918829986595848222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 16912449614) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104127590573) (lf 96768163627016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004465171) (lf 548894) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543145) (lf 1008905279020367912) (lf 4362543145) (lf 4362543145)) (node (lf 123709622509781) (lf 96767426265100) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329300565) (lf 972891878251495438) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551816850382935736334) (lf 13087703092) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 9298122878036193493036) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1130531060825522212) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16107962560) (lf 8560118003799113007142) (lf 16107962560) (lf 16107962560))) (node (node (lf 11745452171) (lf 1335422) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 8855446061760190873654) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 1130534361507938372) (lf 7449927751) (lf 7449927751)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 819740902544556060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 13422411848) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 1044953871208480856) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167751181) (lf 3441023) (lf 5167751181) (lf 5167751181)) (node (lf 6936804533563976614036) (lf 1135017065582231582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 138554572243056) (lf 134704738771093) (lf 134704738771093)) (node (lf 131957436268774) (lf 114362497417224) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5838659603) (lf 131948912074792) (lf 5838659603) (lf 5838659603)) (node (lf 1548443) (lf 109959619084328) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1130537656418992142) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 1071971070456479764) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 109964250038344) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 1008901980485697582) (lf 614467) (lf 614467)) (node (lf 942147) (lf 138001058758712) (lf 942147) (lf 942147)) (node (lf 3490065) (lf 936857586492817464) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 8855401011470265925660) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 1080976068271784012) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 1108016360619688046) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080497675) (lf 10469531676) (lf 2080497675) (lf 2080497675)) (node (lf 101717107957911) (lf 14227767326) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 137999715434504) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074417) (lf 7231871351402665394188) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825393673) (lf 954870334929666092) (lf 3825393673) (lf 3825393673)) (node (lf 8389140541) (lf 15033172008) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1071941933398343700) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 9076626829067826954262) (lf 2056315) (lf 2056315))) (node (node (lf 88859811084653856798556166) (lf 138546787237955) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 7896026217641687826484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 138005085290612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 1062963874422947908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 4764917767) (lf 4764917767)) (node (lf 1080969475564880044) (lf 123151745089566) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12322848423038629232654) (lf 1080980466318344270) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110016382146554406048989228) (lf 738672804676943880) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 18253725704) (lf 112161125400606) (lf 18253725704) (lf 18253725704)) (node (lf 9076653869361651925142) (lf 11543085096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 138004279394312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 8560027918612425900046) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 1135002774548742190) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 7822320301741961707564) (lf 16980091037) (lf 16980091037)) (node (lf 6510338127) (lf 747687708499165220) (lf 6510338127) (lf 6510338127)) (node (lf 69826975227967) (lf 972891879727890468) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 57727112241161) (lf 15033983072) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 7896107283534492270646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 891820483057057819) (lf 16443613413) (lf 16443613413)) (lf 3506485))) (node (node (node (lf 1138699) (lf 3277175) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 11677319198) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 123159530176596) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 1044926379994693640) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004465157) (lf 138551552344094) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416630964) (lf 900819985864507432) (lf 12416630964) (lf 12416630964)) (node (lf 1008925627905638600) (lf 114359612309516) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13724936101522781667380) (lf 792716007721582612) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15101075613) (lf 12215148598) (lf 15101075613) (lf 15101075613)) (node (lf 1441187619047702584) (lf 1080958477025542188) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818520) (lf 96768164585510) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195139) (lf 972878686393663544) (lf 3195139) (lf 3195139))) (node (node (lf 59926403915789) (lf 138551552360572) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 138550679928886) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 138002669551686) (lf 16040927463) (lf 16040927463)) (lf 3260741)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 116561655005256) (lf 15772246155) (lf 15772246155)) (node (lf 132506789404873) (lf 1071975468972752984) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835723) (lf 112161125400643) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 963882476215304222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 137998641618964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 131957436235950) (lf 127557308317704) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5838921751) (lf 138549404860456) (lf 5838921751) (lf 5838921751)) (node (lf 1564827) (lf 117653516173352) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1130494775867523092) (lf 1728715) (lf 1728715)) (node (lf 69826975162423) (lf 7969732112650693017622) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 125906229502117) (lf 1008918477656555596) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 116559910174766) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 138001998282822) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 1044949475108126776) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 9298239962830412316700) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 9298113888429124780108) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 738668406630367240) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301854223) (lf 107212853723164) (lf 5301854223) (lf 5301854223)) (node (lf 135802505339063) (lf 117656200593438) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 16845766664) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177961) (lf 972874285931233292) (lf 16175177961) (lf 16175177961))) (node (node (lf 5972860937) (lf 1135014320024813612) (lf 5972860937) (lf 5972860937)) (node (lf 4094009373) (lf 131949851967528) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 138000521674774) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 936839992964333604) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 1080980466318344259) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 7822338320538517733428) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 1062963874557165638) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 819749693805658142) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1080981565829988430) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127639725) (lf 972859988789870600) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 13086867486) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 95662746484776) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 138004682096648) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 972874286065451022) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164980977407000588) (lf 900818886352986164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 9298077842039919706156) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 828752501791981604) (lf 8523604055) (lf 8523604055)) (node (lf 16980517089) (lf 1098992669294493732) (lf 16980517089) (lf 16980517089))) (node (node (lf 57728185999369) (lf 16107462768) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 963870381587415094) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 114362363895876) (lf 16443547813) (lf 16443547813)) (lf 3506491))) (node (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593222676) (lf 900819985864507422) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 14228111444) (lf 1744981) (lf 1744981)) (node (lf 62129856897103) (lf 118759067680776) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136283283) (lf 94568939094056) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 1080963973643681832) (lf 499755) (lf 499755)) (node (lf 123159866671304) (lf 1130531059214909452) (lf 123159866671304) (lf 123159866671304)) (node (lf 139104664576181) (lf 936831195797438484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15033958556) (lf 12885450816) (lf 15033958556) (lf 15033958556)) (node (lf 175926223011896) (lf 7896017207143898185774) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 114362364067908) (lf 3318163) (lf 3318163))) (node (node (lf 97318390292621) (lf 10469228572) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906183) (lf 112163071557696) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 1130534361642156102) (lf 16577847527) (lf 16577847527)) (lf 3211591))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 954848888546983964) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 131954281152576) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 127557308735592) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 12214255646) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 1080981566769725526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324271) (lf 1044936275599491080) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 810733704834072708) (lf 112155286634531) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516123) (lf 918844280247222312) (lf 516123) (lf 516123)) (node (lf 778315) (lf 138000521609230) (lf 778315) (lf 778315)) (node (lf 134705544077493) (lf 972874286468104212) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 918844288233209928) (lf 319523) (lf 319523)) (node (lf 12953526449) (lf 100067235512366) (lf 12953526449) (lf 12953526449)) (node (lf 1843409) (lf 1044926383417786406) (lf 1843409) (lf 1843409)) (node (lf 3514795) (lf 127557308907624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 918820094346887196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 131954818023496) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542600) (lf 1130534363923857512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 774704907278172292) (lf 864780749122306076) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508519) (lf 112158642372638) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 137998104625160) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 202317723713640) (lf 1071975465952673800) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 117657878806662) (lf 878300894926897196) (lf 117657878806662) (lf 117657878806662)) (node (lf 1400987) (lf 1080980466318344232) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 882790749048438804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805189939383) (lf 114361021677590) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026915284114751620) (lf 112163273293900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 9298122879135705120814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 127555161251944) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 8781623057767711047736) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 95660598951966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 963882478899740748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 1044913185854963720) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95667109314694) (lf 107213926793246) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418983) (lf 138546921832478) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 108862053597192) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057660081) (lf 1107999866938638348) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261056277933637652) (lf 918841538044854318) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953559197) (lf 783720901618548780) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 1130522263792844822) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675216444) (lf 972874287541846052) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035927981061849222) (lf 1135023665269669972) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 117659824472116) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 1130531062167699512) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 1062977069367787624) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 12282388627) (lf 963864884028997662) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 123153758814286) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091565) (lf 114360215437320) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 131948912074782) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 918833285130780712) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 1130481581190922252) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415253) (lf 8560117990604973473806) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14832345237) (lf 1008913530995081268) (lf 14832345237) (lf 14832345237)) (node (lf 4228243487) (lf 94566456344620) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 138002669273124) (lf 15101321431) (lf 15101321431)) (node (lf 16913400000) (lf 1071953479478394918) (lf 16913400000) (lf 16913400000))) (node (node (lf 11745468587) (lf 16912769148) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 8855401025763917086774) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 1130531062973005892) (lf 7047274567) (lf 7047274567)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 774704906270769180) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766045382) (lf 112163608428616) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129453998121) (lf 138004682899566) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 24740957888523) (lf 3359103) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025317) (lf 963880277192015902) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 138553498501216) (lf 117112149942421) (lf 117112149942421)) (node (lf 110620845065368920025317422) (lf 114362363183112) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519248516) (lf 116561319460904) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564861) (lf 1080973869248479272) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 138002669092878) (lf 1810635) (lf 1810635)) (node (lf 1103514964915290292) (lf 972891878654148628) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1368227) (lf 13422362691) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 112161863598126) (lf 1597507) (lf 1597507)) (node (lf 827459) (lf 1130534359494672422) (lf 827459) (lf 827459)) (node (lf 3408145) (lf 1108004267401068632) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 105015240155303) (lf 85770363322396) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601103884) (lf 1135017065716875336) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449976939) (lf 1130537662727225452) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 954852741669879836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93694038668630720082395158) (lf 138546787237918) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 85222217662472) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 792723703766220812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675913) (lf 918841537910636588) (lf 1543675913) (lf 1543675913)) (node (lf 4362575925) (lf 1080981565829988392) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 1130522263658627092) (lf 8389402717) (lf 8389402717)) (node (lf 1112522164304265398) (lf 936849887629606934) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30239724216359) (lf 1335374) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 138550143057966) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 130853696135278) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 8560181070686570725444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607919) (lf 109955994943518) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898083468) (lf 9298239989218691383372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 114359141564424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739465) (lf 105564055535646) (lf 1006739465) (lf 1006739465)) (node (lf 135801968320663) (lf 94563234840616) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 118757658394632) (lf 135804116066455) (lf 135804116066455)) (node (lf 16174948529) (lf 936831195394785294) (lf 16174948529) (lf 16174948529))) (node (node (lf 237595) (lf 1080959579020197934) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 819749695416352812) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1130537656955863062) (lf 14832738461) (lf 14832738461)) (node (lf 16980484317) (lf 8560118002699601379364) (lf 16980484317) (lf 16980484317))) (node (node (lf 57727112241189) (lf 1135024766928781398) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789314) (lf 12080627764) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 1130534360702631992) (lf 16443580645) (lf 16443580645)) (lf 3391797))) (node (node (node (lf 598025) (lf 3162487) (lf 598025) (lf 598025)) (node (lf 1482805) (lf 95662746484766) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1032270) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 828753594659684360) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3557007381) (lf 1597470) (lf 3557007381) (lf 3557007381)) (node (lf 106115288719541) (lf 12080021544) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 138000521592844) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329300533) (lf 1107999867072856078) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10551960965571011592206) (lf 918834384642424867) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 963864886713696300) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 1071946881670430756) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 138554573062336) (lf 9076626837863919976486) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 15772016811) (lf 1032259) (lf 15772016811) (lf 15772016811)) (node (lf 12101460469257547055112) (lf 123157516910646) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798663) (lf 1130537660042870852) (lf 7986798663) (lf 7986798663)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 7527136358968959959068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291179273090748661770) (lf 1135017065582280776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282128667113555558440) (lf 1130531064315183192) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 109959619084318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 16107159664) (lf 134705007206597) (lf 134705007206597)) (node (lf 1080995317913796782) (lf 972886377069330440) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2080563207) (lf 131954482479144) (lf 2080563207) (lf 2080563207)) (node (lf 2056381) (lf 954875276826345512) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130538755930636302) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 8781623037976501747732) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274378863047984037892) (lf 112163272900684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 11677581358) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 107763951951940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 7969885253729721565240) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 117658213859356) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 13690847308) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1130538762373087342) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 13087506460) (lf 3154239499) (lf 3154239499)) (node (lf 135802102669491) (lf 1080981565829988382) (lf 135802102669491) (lf 135802102669491)) (node (lf 103366625961301253300994070) (lf 91269867290632) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194321) (lf 8560036924712169029644) (lf 16175194321) (lf 16175194321))) (node (node (lf 5972877321) (lf 1080971124496269356) (lf 5972877321) (lf 5972877321)) (node (lf 4094074925) (lf 123153758814248) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 1130534358286712852) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 972891878788366358) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120682653817520134) (lf 138551552344142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 100067638165556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 135251742646390) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 8560262135479863541828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3162479) (lf 4765048839) (lf 4765048839)) (node (lf 131953275027628) (lf 131948911853598) (lf 131953275027628) (lf 131953275027628)) (node (lf 12322920488879339945998) (lf 14227767374) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057873101) (lf 96767089754120) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 18253709320) (lf 112163272884254) (lf 18253709320) (lf 18253709320)) (node (lf 9076626847213796245654) (lf 94566456066088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 129752774836232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852679219) (lf 792724803412082702) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269907) (lf 1135014320159031342) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 109962706092076) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 1130494776941264932) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 1044949473765949476) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31338833158153) (lf 123156242088032) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 109963377180726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 891820488761327684) (lf 15906676933) (lf 15906676933)) (lf 3424567))) (node (node (node (lf 1006739467) (lf 3309943) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 95665967710238) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 131955623329876) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 101166881374216) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801187861) (lf 10939777054) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886417590) (lf 100060793061416) (lf 12886417590) (lf 12886417590)) (node (lf 123159866687700) (lf 138002669076492) (lf 123159866687700) (lf 123159866687700)) (node (lf 13724904574675183108148) (lf 6789077440436839301140) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1573020) (lf 105564055650368) (lf 1573020) (lf 1573020)) (node (lf 1441187619047702584) (lf 138550008840236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802136) (lf 138000521805862) (lf 193520556802136) (lf 193520556802136)) (node (lf 3219847) (lf 1044936280431722552) (lf 3219847) (lf 3219847))) (node (node (lf 11068532857727317475340) (lf 819740897712521244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 12214845494) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1130522267014070342) (lf 16577798375) (lf 16577798375)) (lf 3293509)))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 7896125283639350624284) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 9298113886230101524552) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789388489) (lf 1130534362850115672) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049477) (lf 116561319460899) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 1008918473160097822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 11812429947) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 131407344877742) (lf 129756331606024) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447049751) (lf 138551552344104) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 123151745400872) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 96767426330644) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 792724803948953622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905692565637) (lf 1080976073842098252) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 9298113871936450363438) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 13960085659) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 1062963873617641528) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 1080949680932519964) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 8265105227498765598796) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 747675606019325960) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 10939072542) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 15033171998) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 101165472088072) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 1107982274752593932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5973155861) (lf 94568939765804) (lf 5973155861) (lf 5973155861)) (node (lf 8389107757) (lf 16912449576) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 1130504671606538262) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 7969741127546529169444) (lf 2056427) (lf 2056427))) (node (node (lf 127005338427527) (lf 1080980471888609364) (lf 127005338427527) (lf 127005338427527)) (node (lf 47834058006599) (lf 112162266251316) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 138002669436984) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 8560262136579375169606) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 900814488306286622) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 14362001486) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307900154029) (lf 1107967979624251400) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 116553870237726) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 1008901980485435432) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 134150821412872) (lf 5973401685) (lf 5973401685)) (node (lf 16577880275) (lf 1044931880103510030) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020038606868) (lf 918833285130903604) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 954857684640317484) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 1130504672546062372) (lf 6376054815) (lf 6376054815)) (node (lf 16980517057) (lf 1107999868549251108) (lf 16980517057) (lf 16980517057))) (node (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1008906378532208694) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 138002669535300) (lf 15369543845) (lf 15369543845)) (lf 3522875))) (node (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 918834384642424862) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 1135023662786642004) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826572574799) (lf 127555160834056) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339626117) (lf 107213926793256) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 12214255656) (lf 499739) (lf 499739)) (node (lf 778333) (lf 1130537656284774412) (lf 778333) (lf 778333)) (node (lf 134706483601589) (lf 7969669061156398088212) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1835200) (lf 13087801408) (lf 1835200) (lf 1835200)) (node (lf 12953575601) (lf 98967723868206) (lf 12953575601) (lf 12953575601)) (node (lf 1843421) (lf 1130512369261789222) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 114362498285638) (lf 3326211) (lf 3326211))) (node (node (lf 130304007577771) (lf 1134992876326076444) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013061) (lf 12885540928) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 1130537660177088582) (lf 16040911047) (lf 16040911047)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p26676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58c004801509260422890c58509ed082610481fd0659447e2c284faa23b04f4781511b816e001a88cc1351e35445e3f08800a22b002400a849505220432889c38705ed444641587bea21f16ac34b510d897a185c7ac85bd04163d4422180aa897b16e430b44bb897a12ec293510b8cea16ac38445158722171c24083a689b305047aa44d789ae145426c504580c64112884c483074d3fc61cc8ff0a20f00e40b190d8a20b0ab487b51038fc22134309510187b20fd430b85bd1ea143fe1c3817685b300b40148eb085af17bc25a83c480ef0b5c18c82d8809b013403b8006a1ef061c87b50fd89820f5287dc00d0012049287cc009024d43de2f48053036d40b61cd83ce853f01741e9429b853e0c4414d4b4b80c640b2096c335065e0cc45a54129825a005409447218bca16ec36a8611108a21f44378720a1eb063401d81a2a1e70bb45dc4713817a02fc523470d8e26167438650f188b6150422750ef8e6e14e404a90a30c9e07e43e3c88910ce1f1a876c5e70c2d43ae3dc87fb036a02fc863448f891e149a874c07b014d439e36c85db0e15439615e82b706593b1604a8ec49fdb0dc41684fc581b6049a7cfcf9d1f421a8c7cf4fc39f8a3f043518fc2832f089439c8fec8063061401881f5032d438e36c9012a1c3036c08650df82060a6244ac07b01551cc639d87688e5b1cb42d2873088570dbc21547df861a1fb43ef42b1856222543ebc87b0fad43763958729059e134a86dc2c309a5436603d80a8a1af05640aa80a8a1ab11c437150d38ffa21a643f8868a1a301ec06250cf8502041a866c19103d20092865c2a7036d432600b85b4a18f17cc1e1c393078543161c98057078921ae42e886aa187098419650c18082042285fc18f0c0216d285ec69d1089421e00a9086a177079c11f50b99ba209c469c481990f6206285bc5b50e7a1b7c29350b588061882441c5f50c451e064418781105e15c2859c391074942c643e87faa15f06140cb46db8e7a1b6c29340c38b7a0f9c30b408183ce020406150ad81b60422056c0ad001602c2855c5470752111a854c15106c604640b850a782a20d9c0608172a0fb0d6c83e50a58e021bec2da50a3867e193c3a4442f906a20dc3f4442b83ce092c122410f8856140c217410b821600340874777800e1ddc3ba50a18c6e107a1ebc06107ad427e2b9875b213b3f6c416509b90621e6e43d879aa10b160c260908487af0e6c267860307ad42662e883b2a12f16fc0cb5095831e4252831c39b20c5425615f81c6a127125427b50918d761a6a847c4bf07a942360c785fb03891cbe167872e846f020411b80c2a1171c8c2c68616a113049c843c01b018942161fc84faa10709a4196508184c20b4a83cd079018541fe020810ca0fb0cd41bc507b8082126c08650798036049a83bc87d108941d606d812aa0e70e342c3817ea0e30e640c68043004921b6237852690af21f442b477d8efa21b2837c7b5108d41b62ef8043076d41ae41587f6a0d3049400d80c28f6b21fc3da472f8db21cba833c26f05e541962fc905aa0c713041fc83d4a0c30374196408782b2021a82fc22f04520cb282ec08301890f461cd83d0a0b70e6c1e950598bfe41363038240a08b0e6c82647a7a08a1e9a82bc67b0489415622a90538f0a1eb23c5c78b0f4d1d1639b8744a0a303147f7c01b024920467f78810a09f0e2c791504d8c0e0f4a825c605038d07260c781c881c30384092504981b60492823c15b03014116448882ca087040407d8024a083079c122503f8a8e127a81ec60320770e6c1eb5039a04a15ca81bc39b0c0e0f5a81ac18f0c0e0722407c891101d214e4398852a0671b6438450318a82111a817c87f0fe140b630381c6a057214c43987f2a0531e1c41747858f0a20423e2c8850f891e2e3c59027905a15ca812cfe7105d207641b881c8f071e0c40d50238fee20ac3db50218a9a1132002c3452015000600280010b7a0e9430b901f8fe221fc4234fd782b20312427c5971fae213a431c8630d4940763e8887b110d223e44788910f9918ae0f382408c5318a42cc862aa03716942d58694a03316642cd8694a02f1e944455015811218fc80550138bfa1caa431c88f1122218a432c78510c93ff619e8ffc8eaf1ce42b0867f0ead404616d900f86420922806c19103260cb2805c1e7042d3f5639c867f1fa9402620d8526a00f1cec1a986710ea13fce39b8ff2a00b016406247c39fea0dda3d0c7850f26034a3cac7e50f0f22143d047738f0e1e520f2c7730f860792801c27b0fca1f3e44287cea0030e741cf85269fff09fc7fc4ffd8a7a19243a44ffb84c23fe60f3834b06593fde0a7853d02bd3fd67f387e49fe714f43a34ff18bb60ee23f5c7b30d3b21f43dc469b8d36168c34e40cb817a3f7a064c0c90026032a3c4c7890fd520ee3b9883b0b2d3fb67f6875a9fdf219c44b4fed912e1f2e43387ca8f9322443e44feb81b600927f4c46f09413f9e44288829fbf1ce47ef4fe582a20d741bc81731fc71f8c7f0c8910f4d3f7e2b181510cfe0dac3ad81731fbb22643d7c8370f5d3f6e448888e9fb30d2c1094fd790fa20ea7eac35f0ac21d6c7e9c3791fa3223c44887e29f9f15542ac8aac8f4b1e1c3d2437d8aaa15ca1bdc37d05f60dea2bbc419088915d62bb84ff0ae93f36171835906f53f2e31e83270a4d) (q (ReplayFast.packedGroup 6 0xa441508f5f1eba12ac89342558b46188a116cf571cce44e402684d90ffa3cf47a985f301623d1402c8ed3030e01146b38d65070e0be417b826105420aec12a8289065a0a040dc87c10fc220042c78f5b0d6a08b412c42819e8a3d5c10e821f1eb617d435a86390d3109562f9818707263c0c12a81b90f761f0443f87e10fe220042c78f5b0bea1ad431185b70ba23d4443083a684ab087410f8f5b0bea1ad431182550b9e08ae1a5829c80cf3d547a9912d0b1e3d7c7ad85f70d6a019a058c7fd1e7a399c26c8f53008a359c6b28f1b00ca04bc781806d227a3d7c7a2838705f20bdc14082bd016208ac0bb834d0659423e36c872890c317442e791791ea11ff6733805f1e36457402f8f1b09b23d4c0228009002a44e40978f03222a1ff417b83871e891ff61c98d6705823d7c16b87fd10fe1fc42c88109021a059c0b282ef0b0a1db43b486bd0ea113667a58e671ea613647a580452232017c02c8f3d1da617cc0e89139072604ec78180cf21d63ac443e90ad0fde16468b1913e8b1f17b422883c2809b013473344a7831e2d2a251c4a30a1a129a2c5c399077101d62fb8622809b3d5c03a85f9009a16dc8b98f4485b30a940db4209873200f484741158b1e16342c484b505ae0aa43ff91650e4501d67a981151eaa050403a411585b201d67a58f4500da01ac025804d0b22163c2c4858b070e0bdc17c82a104123ac4067912b1da63cf48a087c10fc220041e28075228a3c6a03ac2a1009645043dd887f0eea09846b38d65227a04bc08a8f5f1e06001c15e828900ea0cb411580c684130e1c17c82f704c20a840258d671aca45f4781812f1e360afc15d8f3d041243448a0825304b63b4c3e0821d0d421ad43f08f5b10c245c6228868e85b301b4026813502763c6c78180db22c642b475880cf22563b4c79e82d9024e130c7af5163892612548b88f50a287130c88bc2c30251433e16182f6a1970a24140832c87a7061c86542d980920a9c89e91411e361f0488b917683fb18bc32a40b18d960962033c6230c521744204404d80da019c0588f53009a3d7c1e98f3d03fa3ac416c80cf1e8a3b4c8678f1b21fa3d548b187bb10fe1fc40a0813d1e963c0c1c3916105f23d441489142a2c717c40c381b522c606da867c1371eaa0ff41d241fd81623d4c6b38d651e8a45fc87e8f55028204f47a58f03070e00e40b180db03fa0bdc17c90cf05760a24196517f9e3604bc09a8f031e9645f60b190fea2f7058c0bb50fd8bf20e6c87e43d381623d4c2fc839b07a642547a581411eaa43f61fe90fca257033c7a2885f1da50f4e78d80b11ea617e41cd813707a63d5242fc231211902c642f912b004e00bc01582d91ea23c0c7a2844302c6082c05851578b4e16a4012512b809a3d7c0259157225545de2f7804b2289455e42f85cd0bf6455a42fc06b1eb201347af804b10be44ae79e913d1e36061c2f7912b1d62033c76991450ffe20ac3df9141036a458e150821d20d145161c983c50952422289ec393055a0b5c8a09111a2221ffa895c04d1ebe3d142f7804b21a23b4c875887d0fde44ac7aa912d02821ffc7a5882b070e1efc17b82a1228144ae7af85ef00960e4c8be8f4b070e0bdc15091410f821f8440083c50952161489e485f809a3d7c2f7804b077a17ec7a2908d225608748a291771eb61ffc317882b10be1a3c35086230c520e342e8876d0b0a1022026c5f7009a17348abd16b1e89423e22183b6809b01347a9908f1e89110622084350a4d423e8478f5522ae458c7a55157a11e136289dc5d122ad444e2628526809b44ec79e804d1eaa3d1402481411e960e1c8bd82f6809b44ec79e8f591e8a17dc8bf8f4b009a444a8bfc13502763c6c78184c31f8945f609a813b1e363c0c06d803902c644fc084517b8be60e4c15082c322823c6c3e084ad0fc220041e25179890a3d72847c39b0bee0ff48475119a2323d2a8bbd12b228a3d6c2f683c2a2eb21fc3f88514a2e745843118f510d82170c7ac51718b8e3d728b7c04b225945b63a68766859b0b1c166832ca2d71b04311516982763f14781516790fe20f42cb5165905621da3bec77d0fed21be43e886ea2c704dc78d82c3222545862fc83f722bf174431351438a2a3d721d2c6cb0c510ade03d80c6809b0a8489c85f3030e012c1c98d671aca0b0c15b82bd1e3604bc781838705f20a2419681fd1d62450c2e88f51084e0e943fb87ef105621f43df87710ff606e41e2821d022a001c0268075018e3b4a0fec03902c601f40fe80a6a2bb04dc7aa515b8b9a188a8acc1870092432e2f890caa2af0fdc3105155872200bc1d35153895204ae150812aa29f17348a75137873244da8a8c5cd0bf6453e35e8622a29b1d34384514b8f0e1ea28a4c1ef0659451e017851487a70ff41e9513d89ee13ec23e84032279451689582311eb611447695137808244da8a1c6cb0c4545060c385f3036d1e362fd909480f31e3403c5121a24244fe23e8493227b0e9c7a8513ba2763c6c89e82c1026a3d2a89ec5fb038f063c0e3513b8bf6063c16781c6a273009c017802b1e063d4424983990ba244de20183b8a26b087406651338ffe44440da5131826e3c6a897c1411e9542b60b18039215944b61c985ef09560f12895c233211944a611981c4a24f1b5439150eb830e43aa881d1030f8144962619118a247) (ReplayFast.packedGroup 6 0x1d223adc7390eb51efe1f387be8f631fb43d847978fda1e5a406c83710691f8641b880c8f3b20dc3ce477f8fc21dfa3bdc82b0ef5202e433880a900b219c402479390ce1e4a401c87b10051f4643d87d08ef322143bc430d910a0c3203cc88500f1202644288088fb722443ed446d90ba11b2411c85d10e9105e43984168ee321f43b845979086165a410c8410b2d205641f85968a1320942844807904e14223edc8210a111de6411850888db20542364417900e105a186c7db0619001e3bc80068ee31dc4003477b8ef6001a3bfc77f000d359e3a685d52215163e2ff902c80a301442c74d6580ae45025a5c3e322dd0a7e1cd829e90ff1cf486a40318b8a00c243cc057218d217e1ce90a090b7158c853485987324262426c05f2129212e0309062846f016c11b40e582ae0392371c73d0dc507160c781c48387063c0e1441f873a107a0b5c15502d506ae0c681aa835306340d441a5831a06920d3c18d034d07060c781c0876b0e641da43bb87320eea31ec73f0c790f561cd83d484db064c136447b873e11ea0d1c18d03451d4639d875090930d047f943b787320eda1d9c3990765013602f804c9053180c42c478d80be1e3240dc05b10bd205e03190348fff0e6483647fb8a9a401a3fbc43b076d08b6190831b05a5086e23784d0836f17a40c3822d036d085610a831304351fc635186108f73142418687b910511efe01a87be8fbb17fc82d47c18c6219ca35ac5e70d6a41dc87642098bae08223dec3711ff51ee641b87dc8eeb1f843e042d983a60b6235ac18707261ee43fd81b722a60f122c8c41b089513e6159832c87a717f439443cfa17a1852033c5fd00cd0ee6284881b09710b3e0e983d3045b42f430b404d831e0b3c825402b9cce01b4733804d00560fac7a8839907da3d541f28f5307b23d1427c849300820ee42db85a10b32175c2ed8f591eba0f3c25484bf09823d7c78d85e5045a1b54391887510ba1ef442490f70c263cf4351806322523d6a27cce67009a00ac1f68f5507ca3d4c1ec84f90982447a27cc6b51ccd121e243848f905e0e0e44288168057399c0158f3d009201340158f3d0eea13e425485911e06123c78d84cf00c23d7c84582a1209100ae3ba838300563d548978e668f7f0e442de91088eeb13e4254802b1eaa399c02686091ea6103c1c985e700960f143ff882b1096433c09e8f5d1e0643b406185b71ea20e64020885a89f300ac7aa8e67009a0e0c27c87751ebe17943df80db0fe2018488990751e7a0a840c38049036e1f043f0884d20f51fc602687751ebe00ac7aa86091ea6103c2558c228f7f399c015911d1ea91dd627c9117070516460158f55027a399a27cc48f1e3512663ca8374891f00ac7aa81371ccd0e9e1c99126870700ac8958f5485030e340c04067a21e1ca2023c499091d00ae7a28e67009a359c6b28067005612a425f84c11ebe3c6c02381351e9608b48458f3d031e018c3038b4b038a0acc097905f1e060e0c0b28176845b0a8415684a71e7903ae2f288788057019c7338281222a0a040338f451cce01342c88f1b0f7e3d7c2f284f91e0600ac03090891da60e1c0268f5f0bca13e4781822d1e7a447c0c3804d07ea44047a88847108a0e442de887f10fa1fc43ba87b9074e06d4075911a89f30184026907505420afc79e8187036e1f043f0884d0c2e44048b184f88f7f164478d9143050118e61c883a68b23019c02685911e7a17a43df8f5f220a1f043f0884d0c2e44042dd85bd1eba18e47a847bf8b223cf47338067025e3c0c026911f07ea3d441c885bd005e013489087f710561efc87b82a10e591646733828100ce0e6c7a28d671aca063c031860707aa2d2c0e283f5025e0b04159905f1ea23c0c7af802f02ca1644144810a85033d2c140806700c245a47334877830e06da16cc1870bd20b62033cf5300ce3d141c4858502fd08b615f82f6822b061c2c7821f2265019e733804b009a3d2c08a8f3d00ce3c6c11684c309523d7c153908a845b3d2c08a8f3d00ce3c6c733804b009a179c7a2813b1e063f14009800900b23b4c8758eb120ee443208acf4b1cce012c02685e707263d140c7822d09520f143ff882b109621dc8928f5f219e43b47ae858d0b7a04543918f511e360a84248805f038208c409d8ed31e0642b475851259cce08b48928f4a845b3d2c733822d1e36017c8b44eb1819e3ac2898c5a52299422e2f48187036e1f043f08879909a21e4845512fa22644c283dc0c30c2e3d442dd8f5d052241ea889c18f222544ae8978e66a24f12b41e25115809244540c78f3c9037206c43d8824a2330e2c17c51158092011c79e8f1b22270afc5a550fd80ba40ea867c5bb21d9427e3198526a06f018c81b4591809a17941fa8f5107220f642c887f71056212c88044cb8996444a7abc7c10b2e1f84421486180c243f242cc39b00c2133c1ea483d8d1e165c42c887f1079216e24d83b890a3155c84f47fd90fe21423ecc5c7090a1bda026cf451eae01341ec83a48f7721cc42d46b59e0604bc78d4639892213e226cc5d1092644da15ec8910fb20c32140cf1b045b3d2c033c1351ccd01367ab804d00ce399c0308f1b22ba0ff41d28f44816317e489d40679eae01347a987fd1e7a17cc73384d9008a02c402c8ed31e8a08b47aa8067027a1ffc781882b070e21dc17c82f7219e))) (q (q (ReplayFast.packedGroup 6 0x1dc60748770a38737cc1f18e028da71b4c41d50cf8a5e41c62ac91c282fb05542c3817c925b12fc16a48ab862a0c9c10b91f3115523f60ac80cc915722ac18a8327042e14940ab831d0a2605646d58ced1b5e356449681f5089a0e64012818f048235d48f6821f019a3412455c315064e085c29281570a2605646d58ced115635640fa892d089611341cc8025031e35d42d485a111fa073c6d386b3219d24b66ac81f502ae056449684271b2e0e64012818f1aea32ec0e688fc915733b46d58315064e085c292815702aa144c0ac818d20e200942268d97084e24bc04888aaa3e7055c0ac81a7031a167c01251f186ba0dda496c15702b224b44978024a3df3f5c11f51ed82ae05644928923004947ae08d816ea0f3181c0319078a3d30a3c0d24097812e0582330c6570cc216d28f3c5d70baa12728f2c73f0c6e149a8f1c191031e08fa8f0c53122d1477e22e86650a9a11bc27783a9238e12742bb90a4a3bb155c39c814f0a621de28edc46f09de127a123c293048d47660f68244a3af0e641ce8444a3ab1bf438185b4a3a701b406b419783c202fc0cb51d1882210242fc903a832f0da43458196a39f14c48e051cd8aaa40a629891c1205215ca8e5c0bd02e647263d3857481a715d406987978f2e20e28e3c61d078e101a8e2c0a102d5145e28e851709a9470e0b981fb8f4e15c20fbc1fb05fa07da8e0c33d012205828dfcfb31d3a0f7c7dd42478bba06aa121c2470636090a413c52d0f02209a8dec665088946ee1168240844b1a2c1124fd19fa21d628dcc605038546de0f08866a36b11dc07251b380b60702443c82907aa0b4a245c48b110d46c61b585650eb546be2ec81a6a30f039c8c351ad8a721d2282bc0b320ad1d2e32785390e9546ae29c8826a353105421651a78a6a1d1a8d2c35f0cfe158443148198c7e1d42245c8190915468e0dd8fec8cb3198c32c85b4a3430d7c3ac518f8ac2463a40ec33b0de21d1a25cc81d0971467e2b1836b231d4676340875aa337145c22551999fea1d228cbc51d0895407619d901d0e8d46562ed83b6a3273f6c3ad5191839a3d928c7c67f0eb5463610885d90351462e3a68212a31311bc26951878dca0a628c2c41508ad460e073829aa303016c012517f8d02218a8bec0612091218e431875aa2f3414c22b517786d61d648b9cfdd02e545c6301902ca2df1a2c3ad516b8e3e320a8b4c0ef02bd407680e827a90231d6c4088456a2cb0c84109516386de09128aec71f0eb1207640e88988fc31f844455153883e149a8a6c5d50e1616ac33941a3807e068a8a2c1110e2a0b528a1c06107a145063c987aca27f0dc427c8248a27b173c89b5023806e172481185149fd701647f547b988d61ee289dc0dd04d944e602c8126a26f17d43588622a26701743ee4a8f890a2a3a897c5df07fe1fda895c58302f144a601d81a6a21b177c8865127898240ea892c3870b0605fa875c03f21d5448600481a88dbb1b7413650798bbe010c83c511d838a1ef40e3511b807e177414981a8a22f177c02183baa22b01fc42f511181b60a34086510f851e06a2886c0430b15442e11882b6a213160c880c38703013f2610f844e900f16f44034f919f2241cc7e440c3a05e211c06144f58b0613d287bc5d108021fda7a8c0411ea11fde01e87f6900f18e4859853308d610b44058806a1df058c87450eb8ba6437614681a88b9309cc2e450d58b9642ca856c5f9215917262e48198a19f100431250c7883218f285ec5f90c4942d613082d4a15b0fec14f50a78bf20ff431350a38bf6189a850c607038942663648628a12f160423450958bba06a2837c03707ba066483790eca11f166482d508b8696402a844c5d3034d41ee2fd85d320f3071c0e281a90f7a069a83bc5df035141d62ef81a6a0db08140d35069854a06da287c01b0219113e2f481d503691126224850f089d04ae34e90691aca006c09550698be6015c34e913503690e9e02a83a68e5f181439748238daa145439188230fe9418e2b88779105d417e06d907ea0a311f427b504b84d221fa0f7c1ef0b6940d64238610a0230afc094500789360eea7fed01f0c213fee2b5817e9fe7138c6414ff1893a04327e5d01911053d7e2fa85cd0d56188a7aec56b02f10b662ff903a80a7014c16c4f5b852212727acc54108893d5607e80e497ab16ec30b4a8f8b8e18e253eca7d151e04645ea4a7d823a046c53e430f861e0b6a43ec5d1076d186e2fb908e8c3321f47a145898c36162430c4f53908a18427a8c49b1fe1358e20d80869ac335846b185269e970dc48084f4580fe10d442f4f3d9da616f401a8847205e18e278dcfe102e13c0e2f383c29da716f430a4eb190f2399e8888d649123175c1db4885a0360f4a43ecf4903a63ce243dc2330c0207121eac60707a921d630290dc859f17a416741158bda0452439c5ed22e1219e19f90ee90bb0164834484380b241e2420c05920a120fe39f8fca8fef0e643fb483787c2433a41ac5cd22d50b5e1c982d69057061484b48278e6e428a412c5d12169057e0a7815e82db05440b6417382a205ca3a5c7370e9506660c2819882c3053c0b0415d829e05721d1c391074505c60a8817082df05440b741b9830e06e20d8c18703610f161c983c4836b061c0da41b3830e06ca3acc7390eb11fb639b8ffc8e8f1cdc3a347498e6e) (ReplayFast.packedGroup 6 0x42c483583c3078a42cc20a855b100d2ef60be843d1b3d02be85e8d9e804f009c017802d1b2e3564221820f015d21862de90b2906b087c68247d987e60952357c6310bfe1abc34c46c1a0721d22312d0250e91095621c87fe819b05f406682551976350436082570062017c31246c19b4e076c6ac462584aa34ec6d381db1ab2176412b8031001221840978d1e8be3369c0ee8d9284ab095450c8257807643fa12ad1511aea35640e68cba819b05f412a85f1106a03346c08835019a1b043ec8d54819b1894066867b106a095a3ecc58707121db212bc2071b5600243608327063a3f5c12b46258d82173403a40cd9ebe20d42f885cd019a36346b78e1d1c6a07340e88dab040e18b46e68625004e06946f591e904de0fa47188bbd0daa1df22f8c6c10b9a282c2f88caf196e033466786c10b9a146c18e83230a4201d426a82db19c60ab42578be71ebe336c5f5867f17b917c62f887d91aaa209601f8daa8fb3033436085cd02ae146c29080750fb236cc004812709a217e431145f18d8217c43ecc6290802332a316c0431b5517c606686c10a26148424f8cc30be2173489886228be320940668ccf1956120c01a8391196e061c36085cd19be171c28a87ef0fea21ac03a8ce30be21b543ec86f3107609dc3a0862d1af232ca412c0cd199e0f641ed8e0b198d09560be8dc904aa20946c3910e904b32fc8fe8cd284ab03346d5803f04aa32fc655813f199d095612a8e150282371212ac1dd1a4604f46e040cd8a4a144c4128dc923fe17646d582070076010c22382551aba033468642558d82095470c4d5d9aba334c65b81d3197d343641291ff1b5600ec68651ff9b9235548ff8cbf23fa20d466951ff9b9235548ff8835221d47fe6e48d55106a361a6aacd55196632dc0e58cbe9adf36340e68d6e9b0300ac0e68d809ad735ac9008cd28efb1df43ec4d79840e19d26aed1ff240535566ae81d703a235526aecd79039a3572887cdc503b635726c3c1dd221d35ae9028d87039a35aa902c1d503b63552901cdc503aa35e2900ccb7039e32ca8ffc1dd03a2361a8fec1d903ba32ca887ccd303ae35aa87fc5d9041e069a41ac5fb106942f621e90d69c331b042e686769c171b042e690bc9b93055487f4dab840e46ba66bc5dd221d05f66d58cd723fa38640be81411b9105f60be8e0aa3fb382c0aa8583050105f61c3817ca3f71fac85751f9864e0c540aa8159015202b401d8212a3ef0f7c1e142578492095a8fac15702b2063c0318024a3e708d40645157842644d629281550a26056405680a7007a1112066c231019942b62b28172a14f16e40ea8614819b056402d80cca14714f41a087489aa3047c38f8d50a143216c826cfe306ed378e1f583ed1bc53d6e03190a09a1b343467a80cf199536de0aa81769a8335d40ea8da699db05546934a19806233b450c8d05019e32ea69aca71017e2aa250cc0591431349e1c5817691fb0c9c18e88fc977b37ac3128dcd151e47a471846259ade37348758d3487f70fec31248fd848223f250ec15502f1282e2fd8622848f00fc123477b802216d2369cccb07d63772359c327063a0564066904d053d0b0e6938a0b025e35020dbc04b078906ce0ab8155007e04220bdc631217d00c63bd80310d66364a075c58702f1013e1cc839b081900c63bd817b1b4e00c40ab8a19024e049415082bf058635d40278bbd143a26140db80491975013e29084dd0a3613441cd8db70bd212a40ab81590da600940c68d590b7e073c0db80eb009e1dd46829135036536ce0ab81550a2614840848f5b020d1b4e1ec83e71b2e367c2eb86d2943328643bd4bbd87da32ea50ec1d51975286669d81371975282e0ab84c1024d26162de85bf1b2e010c6ac48ab8bca185a430c1dd03b6364c86e8d588ef7367c4128da28ee3175c1ff86d388720eda359c1411975171635e86768343055c0ac915682f7367c0bd8cbb19da06846d181570a3614840678d05028204dc8568d931a76049c82482c309a106860bd8da3197604f468f417b904a367a074c5cd0d7e10143104069854e2b92018c8ab00d2365c0218d59197605ec01881db039a369c6ba85d10806428a018c315064e085c4558dab19da01a46cb817b0086010468f80270d66367c6d38d5900621edc0fa8185197605541ff85c50342366c1c9804b07ca282c074808b0ef5068642581a08b8b369c6ac80310f6a211c2e28cbb0bc21b4c1f28d9b0fba36bc35186128da735640fa8aca8d67010c6ac8dab19da00c43d9869d0082347c65d800f0022367c3b886b31b3617ec6ba8d65025e0a8487d8d3a8d6717446ac8dab00621ecc2e281851a3e1dc46cd86b3072636ac292851b0a26148441f8daf0b6a18bc2f686d28ee321840d0c12f1a7505ee65d8041011e347a034cced1b5622ac18a8327042e149428983a10b86109c22691f303ea356401f8cbb1a3e01a4047c13d1b4501a601f8d1f07420554289852100d206942ee8db3094a12145de80ef143901a665d81a100d20fac1ef8da7214e366a034c03f1a3e32ec1c8802702aa42cc3f7817b130a2c1c50c8069011e1dc20bdc03f1a3e32ec0ab8155025e04ec69d8d9321f6049c17784f102f547ce2898525074211346768dab084e0c54193821716b544ae25484f68fbb0fe43ee482582aa44aa359c6b3104947b621383eb2165)) (q (ReplayFast.packedGroup 6 0x390e71e8e4303b2391a920c19d0b9e0a5a5f6cbed170948fe23d8526a47b06bc5f6411f8abe0dac67c811f242d2fb65f68a8317e248ee1b3922ca47316743115235871a48d23d2c88b0f4a341291bc34b033603fc14a5235a45230126c9c7bd241205640138a19004a18fc05191f88103364c76c832d00b20202915c1e7047e18ac059867b245642b2919c25d1ff148c66eb86910d26372439e91689dbb3af473e80cf1db948be1ec8616a45b1a045ca922b9fba46c2914c3730ed1375e3318dd6a0df152c83752278d6239fa7a9c56521511c7638c871d10763d4a912d1b9102e070402f84d6a28f039c8a35223817a158c661522184c6036c14a521f866a1d1a90ec1ad00ed378e3f1837a903305546f1832c82fb144c40c817ca3ef47dc5de521b8e9a0a6a8b7c56122dd401e1ae909c9137401c44d52198eb2485e7ee8170a28b1d648a28170a42b143428e844ca427064c8bb5057a362415c856519b8e92405c64f450b8a16466a908c73f03d60cb25cac56517291dce3b980d4a2bb02948ae47a18f421eb2907c36702e548367f38748a413055c1318ff8a0db14f41a0920902bd1f868d587e120d9471607f91c4a4173b648d98f60a413405c42452078752476a8d6d1ad0b6a1c242a590009bc70d2c1008de2a40b08643628210a05740ac32a51a7a34e31d2901c05f0389480607c80ff004947fe7f1816ca3fb024c40591a8a3ef1e541bc51f59fc60de28f7c3a9089147ae37290df869a437a8f4cfe302e541b629c864f20d9472e1a58321050608428d6c34b052e0a640ce8167200216d20d9c299052e06cc196519f83be0cb28cec32106260c9c0f7518784ca1b8a3bec77d151d460614b8299007e069a8bbc263004945a61a58ff9201a09942da4e358a8e0ea471a849ca2bb153c0b5515184ae0a728a3c6e505391dce3b987e8a283090487f8244a26b144c2929135089544c601e841083df40340f7832ca21f02f46614bdf97be02f4541510b8076422287fc05b038d435e3ca837aa1ab01b406a40c7815e16d400f80c6a193099419650c787320e6c2034b95817605ca13fc34b04fd2aae5558b95017a29ca85ec06d16692aae05d80bf155542be82690a88e271c4c58f50a7807a0eea3f5c7eb03311b7e36f85b49fff079c1a580271ffe084284ec0bd0ac605ca13fc21304fe0cb283ac6f710d62082837c10302d541b604a91a89bd7193c6f5506b83d6431a81cc1630899401e3c483769f930d4405282169e4f00ec8364e358a3a1112718c34b020602940b54e1d8c8e46b270cc53d23811fb63f6853d202e470270ac2ed06f5382e37391669be7085410c81e704b137ae04a81f89bc7058c14a4dd7869609340ce81e70425373604a91d29b931a4434985b490a31ce44284d238a96348a47ec3dd11f9201e1f688069b8b17a48534dc18aaa472a6d9c5cb20dd36be1b4919c8fbb178c3ee4da78b7622aa6d1c04b23ed065e2b081969b3f157c8f54d9b8aca45da6cbc33922d111b60248fc882a70e5c236407982a601e20f2c18903c9105e1ca8416812f0cf404b47598aca1d6267cc36519f1327e1a08c9e9b1b016c8854d87806e43526c0c5dd23d1207629a881c9af30fa48a34a8f806a2a3a3a5c33f0e951cbe261872e9aeb174c0d442d780aa0b5a412c28710491fc62ed87f09adf0e6c8fa4d59808641d21eac06307a935061b58fe11fb635026aad19f213a0df26a0c5650eb205c438a811109a934ee2968572812f14ec04b4d2384ae17640d48d1f820205aa3acc36b0eb134361a0853d0f0e3f9c0af91871091341629a80f10682057a67cc55d22b9338e29b91c099bf15947f08fdb02e20aa43ac4bbd8a762ef266dcf85026e3c9a669c5570ae1333e2a985310ae1331e67d8cf90a4d330e0b9914101a932fe2af811b02e132de2ac87390ae62144416867b1fc210ac0598172996715c484e875899570904122807b2301327e29e8160977b024c0b042a38546088221fc433087e149a4c2c5d502f523f62f385bd21da00bc4238845205e42c431c883589be06da346c62f0d1920ae2b1905502dd209606e86dc889f012422748078b7a3ff48a347f18082401a3eec5b90fe11ede08d811d150d023e0ab8159011d1b4e25f872c8d6717fc34a46af8e9a0fee2c08764834b002482d417d82fa009c10385d9062a0c8c412829903490f3e1e781b4878710e43394027804e32ea18ecdf31bba0f6c701411580ae0452161c0370b9642ba074c05b21a102be00c90c8804f367c0be8027087a2862013c3c3004e05f40048031007a365c05783df07d2366c6cf8da30bf203a2057c2c31b36009c0be80af1b3d0b0e004817d004e033402591511ebe35d46d788fd022a3412057c5f90b9a1afc1fd402782fa286401383d90412369c1f283eb0da6378c6eb87b7001200e4161408f831a00ec01240279b4e28640be8027001202ba013c08f004e1acc0be8327063a367c8f786ae8d67023c0138a19019a0c9c18e82411aea367c6d787b70072347c09e8da307f21acc41a8ad88f6f42f40be408f804e28640478063064e0c747eb82451eb5023e1cd91f50072018c68f8d9f0fba023a1e1d0d71431009e0138a18829b03cc0cc40279b36012c0be815502b2009c0be80af0bce327c04480cd029a055401e803b130a365c6ac8bbd015a07cc41587b30f6e) (ReplayFast.packedGroup 6 0x2fbc55f8c650ac6219e05e8bec8faf19ec05982428f8f13bc237874b875240fa36cc5d50ce91a4602f8242815f02bc3b441b391361d6a0b3c06d0fad02be6478179015e1b643b2834d04c20a640b1816701f203fc86f8bab06de055403386910f8e06cc35b86b1166a40cc766823b065906ce1308297031a2a0c0128ed71ab242240f691d901062c7c0d946d98eca2eac0bc8155069a0dbc057874b0db2098403386b70d62219c130834d189617740b18bab166a020411e90328db3098436c919b21911d2e5d5836f163202bc0bc8067153e1d2a58cc191031e090254fc2610b5e167c433c2470e111d2e0bc80af04c2019c123817917560dbc05786e50f8e09845418067166e002c7fa80c5163209140ef88670e962a7c619836b0aca2dc6036910e966f0d340aa91a701f2059c0b1802503da476404190c9065a1c242ea85cf0bb62c7e2268ecd16332c7c3f08b18950706ec8d1805904851a46130859f230102be64780af0ec90aae7bc8f4303ea3ae2123c34d20de040c76f40af82f202bc12386b7166a2cdc7b9424797560dbc1238321048a090402d80e1166a2cdc7918bef02322afa123c34d17560dbc14c80e700ce2dc419f8bab166a2cdc6488bef235a2afa057c179069a27540338b71067e2eac1b786e5048e19ec349869115060aac83787070dfe372405790d123c52a0e5f88a8317be46c41b5856522e50aae55f82ab18cd091e5d5836f048e0c8414291c481d309140748240a38b090459a9141166e17ec8dccf431eee46ce0ed8e76848f091c0bc4c49818a478a123c067069a2dc45d5836f02aa2cd459b8d95065a077c4338c491fea469c0b182471d723d0c0fa8f790d863dca8d3c2951896069a633c881234d0aae7f091290556319a8d6c06d02320aac3cc8142a33f176433a51498e7e45228cdc23905a5464623784ef0a8e0ea424e49d7817a1e8489442ab9fb6275c39c836302a23f847ed90ad055602cc15e81df04894516874805f047d44a61b1909c85570d942b28759055605c2864c73d219143a6122823f0c02071a436c54710d940ce73d8edb019e3aea7fac54f069a47127efc4770a4d3ce615481449dc70cc41bc4edf989644a414a4bab80ce2eac5b88c91032e3192649c56506d63f847ed914498970a542ee82988e97324c3a58c4a9daf0a5c2ec91808ccb15343328750835b06b41694e7586be0de2737c0590249398601e90e89cbf3fd41bc4e419fea2122112c369017e08926f5c54708891f1e0338b708e970cfc3a587c71bd5375e301872a85471ea43d6830d0f960a8a6c9c1d91ec932ee7378e6103b239d2646c51f0a22127a5dec537177902060408f49232239fa040c08103aa076c79c48118ac220425f6c36319852ef6078815e970b0c84142821280cf05fc1c580668103398c0e78e6c80cf019c39d8081143a1ef459a808106de092c033834b0ebe2ef439d8b8504ca079c0bc855117da18040e38019191a084c336817a991b09941a5819d050a05ec3a84c058b4e16b434a4bed957e10ac0598c91191a3f7c6324bbd992229cc55f4b8583ce0d2c19680270c7e084c0ce8bbd170a29525dec62b11063572040cb35071a020259bc2e517dd06be30086968103019c39d834b07021d7c0bc8155035e09841968b37046e2e140404b3799222cdc55f41af97da0b945d5923d035e3d825c2c5fb1dad2cde2b2836b04c20b4c4ed87150222486257dc5f724721caa56fc09302b92aae1a08bbc93af19ec8d848e186823fda033c7690702019c3b447d78e3e047472f42af86d6159490b91b080cf0e2c033824b11c2063c15781bb037a1d946eb89d515550abe033817902aa092c470834b035a2afc3eb8601037e17ec21580b321a2402c3b286c3166a0abc4eb8bf0855f0abc5f747d782aa063c0f381c7228200649188764855f0d8c85687ab0fae0dac1728119055e3b349194aab9b261cf439f85b494ab17c465d49d780da0b9474148e387ba3a52470c38b00ce092c0f3823f0c5623844718019002e1d9435892311aba2cda471cfd713ad23863158a730eca23844718a550d6235749184a7386d648aa4edc26105a1275e3b289db13ae48c2033d229180a0e2c0334713868214f48cd41c59fb633e2033c067246a06bc13087130bf639040e2805b0c461b245558eda8e2748d40338bab035e0984389805b00be0b54040924a8e2705e41a581af04c205540e2860505aa1c4c766832d046e0202389c11102f205540d6871314aa0d9c0b687ad0f960324683919f044106be0d681c3237207048d985fb00be06bc56f8b8514e601b417281191cb106be57d81af017649145414ed78c4639061a5924081032aac72080811db13b3665e8d9503ba36a257dcafb0e263b3490582a91dc520660368e7a899b01b473b41af9c82482c040c1dd1dbd019e5d581af04c20b44169834b246a05e492590331032133402c81231dae019c73b8081019e3ae2033d249235a019a76bce6d1dae033c75951ad83a2074c9139248a067491c6ca44cd869609840aa9211246e403440c832d20de40cc392872702421334866859f235940ce1a581271f8a488414c819d2065492e38a871314aa366c59b524983a2390410f8e80a48f35dc0e88cbc835f48d40d78adf170a491603682e51ced06be5f78b35035e0b947b0524390a61952718c54b1c61)))) (q (q (ReplayFast.packedGroup 6 0x460e1909182a58f1a0442852c5867e192495952c3868a40525d5c28f17554b0620c844aa57f08146ac50c5840a442a2f9c5f321893f461af855d1fa239d244dc89b23414af629f849ca57706541758f42a573159c8c452b78a8e127295ac11906c607ea8f3c54502d53fa629f84ed1fd1427e8f386730e7e427a07ac25f01e942f685e837aa3c30cd432491991dc545e633f837d0d4a219441951218cd61c043a84ed1818245e2245c81d0de2122a29bc5371da12b7e0e181c10b32448229dc53b15bd1abe36186aea2df0da48b7447986724782135c26b08f132de19380270c7e0c5410b46b580ae1ad2655c36b196d04ae02c812a96332c6465552b38a5e1b02443c061110d484e1a6920124260a72958d0a91605464e2ab91930ae149ee1cd818f24f54abe2718b6aa55b0cfc3a348b98a5e14c445c52ab8aae156452d52a99cf607347b14fb78ba23eda953c5570ab2154c55e4d058f0e3412952c5db07754a8e2488298a4a702ec92952a186ba32fa94fc05f1f89483e05d920ea53b004c00480a69e773cec2b9529b8c0e16d294cc36b10a14a5e2758c2c9e83110c7a05295809a13427b8c1db039a3dc20f8c1f10c794a4e7d6927f9d2249fc7525193a32620b2948c55723414a3e2ba842f06f54a3600d800d0155042606f8108a5070634941528b8aa21d42944c1d51aed4a1e1af8850a50b0c841309140a0df0d3483751658152066c8b286f484c711cc131487f84ca21fa7dfc3eb1f61199e3338c4a9f6f00f42c54fad9f5a3edc1ef8fbea507064410952819f5a3a4493fc3dd1d2d3eb61f283eb1f5939f67ba8e7d03ae3d1a73ac3351ce949f62ec8678a49f0d349009213249d49ee3038660a4f30dac83852779cf607447b152758b9e174c14b527386be397a5c2c34b17091da61c58768a3ab0d3c8ea87509967155c6595271854e2bfa937c34d24260a6414b818d240149b62a784449eab15643c5816e84c7098c7aa526b86ba0de28f4c6f50151289629785310a5a289243fc6ff10fd429e27184eb18453db63c381609e9f3ee47e083e51d353d062eb90a69e771e9c0b841fb8ab207ec0b84e6b86ba47a265dce6b1e823cec0e781db19753d0673581dd03a632ea79dce6503aa3cea735ce6b1e82072c0eb8cba9e833db40e68e869cd73d3c7a081d11cd549a62758b10a4cf176c384526586420c4c14e4f65a4ca3d847b281dd1cd949969328e7f03a639da932c1d503a23dda6f1cfe11bc5498e27484eb1839276e02c805b13b54986297852d1549497e1988335127549761a6815522ef40348bb832ca4b716942cc87089cbf0cd472f921ea4b313a455a52579fce46aa92acf891d7a07d47a341738ae61e9c0b9525386ce41c2928c52f0a5a14ac61e524f82d6009428680e49e0f492473e813b1e0d49367948e7d025e3c1a925c4e309d231ca66dccdb1cf549267ba8e77027a3c12923c4eb00de0fba3b9c77306f51c3e2d7859f0e1d491629d8d96a48311bc6a0427b8dca09ea91ec5dd0e152c7e00d800d163d3b9e2a5849e9d5338ec761813d1d5139e600580090189390e0388e788dbf400436f85268a6f390c0ee85369da33b4477381db1c851dee66b85dd0ef5489e2b080bf244d45761a8915c9a3f152c1a8809f1a3d48e602f80e0a46f05ac88d8210a46b073c74e4b9586d22e52829d053230942b61b890aca467110c251523186e605fa915c03f042148a601e88948a1f1ea4073850e9cf339f473f83e11cf142de30190b69f9319a47e452278d16461213dc0e704f5143e3e7827a861b002c287425d813e05aa0d6c7a90f5a0c343e5825d035a0882624c01d002e312290cc3530659485e2ec8672a423020c20f4aab86822aaa113c24b06de0d14113427981ce09e25f6c36b17d9482e1b8862aa3fb0d7c0d9447988f21b8a61fcc3f012628ca8fbc01b0151415e7f08fdb20ad4076378853501e6407280bc33323ed03de07b9017103947be17484991b2d478e374916681eb047407a50bda17a1f8a8d6cfe11fb62fc48d880b32359471605e8d9ea35b19ec1244ec18bf216d23bfc68308ad0ac61a08ec081eb0d9438f82b119f103b607680f50efd466e0dd823ea3070b1411f4889a3fa22228c0c1e7201645ce109910f807635d2114c229045942f67f08bf0a15b3f847ed8c930642415a113c1e7202a224c3d490568447089c1828222a0ef173c31185a50e153b5622e91ee8a6f075c76a40f7867214dc07b815ea02b0d0429e87871fce405282bc36b20ad2aae55590171c39405664f90150e913fde1b2918e9ef3010c83b4ec18f0e3f9c7fb827510911f463e887aa9d77085c1098bab8076425237cc39f0732127237ac03b00720a522c6c6f90b1a1bd254fcec11d06033c77240af86be463a033c17f07162a7c13080af00ce2eac0bc836f143a0d3c39d832d03da45248068c91071a02bc03382610aa23b7c5d5836f1d753b7e1a78ed70ea13aee057834f0aa205ac07c80ff04c22eac4ea802523aa06ec54185fd05a53ae67768ec3019e3a6a66fc4671d7532460b18ede98cf007c00880a698cb15941b5817098970d3c38285490ea130ce1b58cde97e30dac8564bef8a8e113428e84a4953f42f454f4bed86ee3f8c7a940af815e1da25efc3c7081d2cde0f6809b1ac52c7e055816a957f1b948c140af871a1da41c580ae953f) (q (ReplayFast.packedGroup 6 0x11320d7c73f046606ba7abccd90d8e32f26e5c03f21b931ce6e581dd19b10fee39d83fa8d9b07546c844d9a13210142e986cd18e6087c28f8511093a14641de871509a236646d284d91b69335e0a08da498e7174c3668db90bee2e2636486228d9b1b345c04b8383a245625c0c73b25b9087e39e873b2236087a57ec427198d136624084ab18e5087e6468708816f0f6410f80b709b21ffc9718afd0d7e33341ef8dde95fb0f6426c87ff043e02dc97186bf1be921563b485230a221b1c862844c89b302dc10f83d909b2443497186bf0ed3148c288885489b3148c28884d90ed22156223825708891da610f84d925c602dc35fc73b0b061b243b244d98d7e02dc01f8d75064a43ac88d90df0ba6069c10f83d906520c5c26c876904aa10ec10b82818b0e0a023b4cafd1be91afe05b83d9062e144439d83250a3e18a435f910b221e081442a90f71702128414c85850ed12e0610f84911b3a2bf666683e31c09215605b83d90c521afc12b85230a221b2422246bf8a46144442a8d59088e1afc22648558652148c18b85110cd2112c3668216816f215410f83d9062e0c9496c8cd51bf235647bc87ff221a0f8c71892e71c1202dc248849322120a6242ac21f10e20f643ff87d910aa2bf466483e10b06334257ec3e507da160c6fb4871a5d633241ee8cc490ab087c3ec83d9062e0c944388cc907c20f746688855198921c610f87d907b20c5c19283eb07ca0fb46ec8df710ab35647bc910d016e38c4248849303020e1c14c47d9999a0f946fa40b7816e356232acddf1c0a0f6c6fa421f80de087a316c5230a2218b495f844a8c1b446c97c460b8e76160436787648b2b18bc3518654879b379496b86af1bd1087e10f8ec107b233546628d590ffe0f3430685b90c1633643348b38879b33344388595043e331496f85ff19ba06342ef929b19720f64886847d0bc23de41378d591d82335419483170fb21fdc1e6821710aa1ff4834886b108e184c0e986f719820a3c6704871831a087c66285df253632e40c392df0bfe337428c839b0a221cfc291832b216e33942f083d9221a010c66687d9079a3364429862f102a1b54670911b19ae33042488cad027e33421e6d2df0bfe33743ff84211ab207cc2ef8ec119aa0ca418b87d90fee085c66c906903f9087e1cd873f0652148c39e832b0a320c7c2888325031a0e4484b85bd07d6423c94d90b70b6a17842ff8871008a018402e83cd19620b6c1248ca91972339466e82ad043e061c5c18b81171206e434287171ead21c684b83eb031a423c94d83d907ce32e40c3873d0e7e0e6c2da85ff19ba14642888523065642dc6728ccd19a217842de8391063e0c9484283d119620b6c25482ad197a41a457e81d319824bec67086d50e4621c48b3862f0d8e336257ec6cf15f9423e84b83e707d60f6466685978bba17642cc85bd07220a7c847804500c2018c6588cb919a233646708ca90bd244bc66e862f043e165c3b88ce48b2f061c36a82ad0b2e1dd40dc50979d82425c66a4ec1831a174c760509787d20f647048e171b521b3c84b512f8e7e17fc89793078d761a52496c4a7125a0f52982cd95026a34f28bacdb51b42212c2c48da522ea211a977c73f0d421a8c34a8db0a24f4bbc6e34ff18a22147c06d91271fe14a6e39f873d07364a6a328c7fd1c161942981c6b70d294c06321800322cd4a8e886849325450f0e25e85890d421cfc39d8dad0786368297fc4c325fb1cf43028728a22300fc88847718e7a1dc26ebc73d1bad1dde1ee8a8e8ee3180c25fc4bf0e5103662de83eb22a902de0218329062e1dc2046c5e90092113c0c38d990b7a4bec6da86170b7a00bc1c88847205e21848aa8a8f084211f4690803f051a043406c8777016e0234683910719dd4bee39e873b25f5441680f92cc90bb341c42290b10bbe0e642f4804910ee0a84227821d0e7e148c19585190a22063442e8d3d220a04746dc81b7216e367297dc28f247944ce1c58730a25f1cfc194831f0bfe44cc11f869e8ee344bc3b88216a5f304f46984e678e7a1ca439584a90542399a97bd08722714bd60a08e169ccf399c2f94ec18e7e1cf41cd8ec09aa7108444ac03b040a2252363c6c71aa5344639f8523065614642888df11bb20e6c85b46b587ca050435a80cf00b23442979c141027634ba8f6c0590d69440e2ef873d0e764bb2848c13f19593426881915882570f9402488450d3a42c40da83c5043a12a48488dcf022a04ac68448378bd216ec41b86151b8636fc35187711b9500a601485b923d94bc621390b2a5db1244384519f80920b3a6a9c73f0e76354a359c73f0d6541a639f873b0d421a8c66c8d53840e467a399c04907361cfc39e818d25be16d42db92ed25de354c39984bf25e1354e8348d52a5e31cf428c851f0e561352977c1351a914bb639e92ed1c56379c39983e9097e385a976c73d07da0fac6f88de5097e1cca975c3e507d63762974c13519a94b9e70b83e519a14b9639d85850ec94b8e9718cd11bee0f7c6f252e3a5c633141f18dd8a5c70f6c1f48cc8a5c3166439452df8e7e1cf40c683990bbe16d296ec5870ec94b6e2f385e91afd4b666fc8de707be335296bc5bd0b7637ba96ad10d08b6445a969c5db1fd14b4632392b2a59f16f41ee90eca59b17a430b52cb851a43d21e7c5e9079d4b265dd819516ad) (ReplayFast.packedGroup 6 0x37b46f487dd108a42c45a583a71be201346a14029828e179c26c805509ba0ef4206873d0e7606dc01485dd22360a3c64687108053136402a84dd077a10342f38147036e00a431f85d90d8e372c7ab813d1a4100a602a84dd0a3e144424e84d9077a103405b802900ae36d2014c05509ba147c288849d0bce13641de840d016e00a47178cd9090207544038d791842362c3f782f5216238b433f8da28053015426e851f0a22127426c83bd081a00a416b86cd19c10b5e05b85230a221cec2408c1f05ae19243238b55210a3032014c05509ba147c288849d09b20ef420680b705ea00a466e8ce120d20b5e24086cf183500a626e851f0a22127405b82d71c661f744238845205e42c4014805119fe363468a42d7816e015a0dbcecd19821b1c0ea8c731af606dc6e888070d421a8c0d78dce836f137405b85230a22177488d8f27191a349422681b719e1051e26c805509ba0ef420680b70a46144416e81dd1d9a33147ab86c7028e177488d8f27191a32b42268ca7036f120c2138c0c828f331426e83bd081a144428f849d19c2015e2408c1c80ab02dc0a3805700aa0b5c1dc8de51b8643dc6e18ca30b76179c39a8bd5108e211481790b1036e33421e6c9131c162c9a1dcc05505ae015c0a384d9016e16042dd873b0eca1a843678ecd0bce185442290b1108e40bc39a873b166a2d0459f852f19660c1c6ca8d99036e32f216bc14709b238ac70b80570e7a0b5c2cc87290986352466a81351b8d0bd635d81ae85af051c26c8e2b00ae371c70b805505ae0bd497f92e91a910bd66e380b71b1233540e88e670bfa389c08a8d13026a352426180db22710b5e6e38de70dca1cfc39e83170a220c9428f818d0532129469881a904ea12140088ae90b6a335430281d11b11015602b814709b2015470b8dc71c52446c69882f505ae36240e88cd485af04ec16b42f580aa136470b8e290bba1abc7128de70a4614446d48f2719fa113410fc4271635015602a85bd0b720f3202ac057028e02dc39a8055108e211481790b1043e37446528def19c206de2f3802f22aa04d40db8da3216611ac2ad84150a660ee210fc0572236087c6dd8d290276331210fd11b0bba02dc39e873b0e1211f431c80d9006a32b20e0c5230a32144428f86c715f9015602a8e210373177410f40558bce015c05b81c10372446c2ee85e700ae051c05b873d0e760bd46e98dbb1a4a00d4384847d0c721fbc85884b30e5e4bf469f84a900aa0f12259cd7b03aa330217ac1dd03a632e416bd11b19ca32b439781311961070605b8dd10372077467041b98c2a1a841fd405780ae16048994057828e13641de80b70e7a1464288851f1c2e379471185e725f61274710909900ae34bc6e585990e52436c3954057877a1cf428f851910ea361402b8a8f090a1fbc34e90b110f217cc25488850e5a387c15081b90d161a0c63c414789b20ef427a840d09ea425c5c086a10bde13641c980b725f60bd40a38cd519c216f43088847108a40bc858877705ae32b46588dcb222211f437941479702425c27a82f50bde136405b81471b960a342db85d903824bac4238845205e42c48aa82d708fa44440858d4b0052058c67441c1851a068c17c82511b51051e5c0909709ea0bd497d845f0bde136405b85110a3e12940a38e291a622a3c3f790b1225606da0a3c02f00964bec16e85ef016e1cd42de92eb108e211481790b122aa42cc16b81b71e0614cc20a84b3096207046738777193a1f6c3cc814699cf1cd46528d390fb603cc416856f00ce2bb20e0c0b703aa34645478d4f1b2236d442682bf00be18043638599038238cc6738e2e9a33075405b8d191a3a348442682bf00be18043638599038234dc6998ce79e4e08c4028802919cd0bd697d845f0d4217bc26c80b71bce331496b8611108a42c40db84a920a202dc97d84d91bce4b5c2f786a10c22211485882d71a8633140db84a90d3a211c4348def0daa117c288851f0dee09bc17a84a509ed0bd66e58599109a0bd46be82a103aa359227ad09717021a842f784d9016e144428f90dd25f6407c6f392d70c22211485882d71a8633140db84f5094a372c2cc884d1afa0754588501fa5f617bc05b9109221e16f480f847d2222456467092eb108a42c488f52eb8d424b8e05b8610a23f17bc88f515988fa16f435085ef090a184442290b1195a447e0db84f5895213d280fd10f0b7a1a8488492fb0bde0e4c05b85110a3e1bcc6e584a522b233846568ffd151d1bce2de80b70b32176442686f319c238bc6c89155203e3712379c5bd0daa1844423902f10d2036431c83a30de64c0466c510f89b2442497d85ef072602dc288851f1c5233542e386d5221e1fbc88f9159094a372c2cc85d9109a38946c48187107618bc35b8e26a2b301b4585511f88fa12148888d30a21f171c05b8a8f22aa34c423e9110a213146438a851f077a136c88f50dd970242663678da495fb386c7938afca12f2e042f7871509b20ef41c980b70a32147c84b90991c2e13446e185bd081a437487bc1dd19a1437670b86a10c22211c4828b15161a1c5c8b386c30d6e386c3178e1ea1334264862c4d917021b3c6d45099a12e2e0426c90990d9e3b3284cc0b70d9e160465e85ef0d423b4c42290b1108e40bc0db80d90952414284bcb810d9e3662847c73b0716161c3b55085840a))) (q (q (ReplayFast.packedGroup 6 0xbc6758d5310c10b3e2dc8d91059e087422742cf9bde34540db805d056e33fa146c21d0bc61a8c3178dd7205e16e414686d522ce1b3c48a428d9be2345c0db805d056e3402046c0b7197a067c6bb81d5011908ce00185b925c5087e2f180030d4616e401480b71bb23674664821f1ffa02dc0db8cf3040a2eac87a8dff051a2a3c695421f805e178c35185b9016e0c5c1928dbd03ba3b4c423902f036e21846798207884208140568c9121e906e61d1864f0d9e2da20cfc5190a3e181c253806322260b0482d903b07f213520a3ccd107f2165a001c029000637ec3638d9c80073b040018e250d8e36a2001c73f0006015e2ff930280674114897400380061b1c6f48e2d0bc6336401780330c16015a061c6cf161d015e6f480b71c3601540dc8e2e80ab030c28a40338d8e336401780b70e7e1cf40c68c7303aa362c30384a7109a1dec15082c11a9638bc7c8803307f2386c25788228067181c42685190a3e0f5489284d4800706340018033253617646d640339aee07547ab40039b32000c2de80b71b62178c30b4003816e211c8178dad04ae33bc019886108421b0c16b40018ed200040a38e0c800301546ef80291bea3b0470485bd016e0004707846b0fb900061dc8dbf005237d47608e0900aa377c2de80b70e7e17fc10f80010d421a5c6d08205046633dc6c19105036d000602a818d0e7a1cfc0148df5073617fc2da819f033a3b0470483b91b7e087c10380b70b12211c42280010bd217946c18e13009a351409a8ccc800338446ef902f151e34b470485bd0722144439d851f0002015c702849d0a2a120400183a316562ba432191e2800336fc7048e111bbe16f41c8873b1c261b5421184a71b06061c16782a7107600043218b0088470c7c19282d305aa018c7f843b9805237d47608e09040e384402a81f31bbe328405b87350772360c253806305420b0470984231c1e21ec6d044238bca1b542de83910c5e1a8c3ee8721108e21143aa87530ffa40bc8b3886f0b2a194c0c4800303161c8c21184250e861ee431c43b9805237d402a8ddf1d8238242de80b7077211ae423902f036e14ca1dcc4d92599081e0148df51d8238241cd8ddf0e7e148c39e832b0a3214440c685dd253642dc2da85e10bfe383c35192fb1c26360c2de8dbf03a634246664055805237d47608e090ed202dc02a8cf70772081c70643b98e7e1cec93e42079bbe1cec2138c511bbe16f40db902f108e1f74707842716b619246d086b9189901560148df51d8238246ef8769016e095c01d90f51c1a069c13785dd1c22081c1468d2d090a2a3c02a87f510d61634323864916b5081e0148df51d82382401d81a70bba38442cc82571c1a377c2de83910ed202dc39d846b040e2cfc39e83b9097e384a1dccda70daa179442283b9159a23ec321883a8773191432789071075081e7088ddf0a221cec28f8e05093a120458b8ad10c9e2caa02bc73d097d01562de8a8f0efa40bc2c99034805300a43b48055040e015c70484b31c22051c26183b919ee00ec87a81a708d60a3469687770fde42c46d080b7112a343c0288e0f0d7240621dcc0290ed2015410380571c1212cc0a384c31c1a16f42f380b70e7e06dc817884709ea068c1468dbf03a6360c6d087dd0772383a27ac5bd036e40bc42384271c22144439d851f1a5a12942428b59187a19243084147828e3682261c1f3040e00a402b8e090b7a02dc70684f51c1e18bc35184c319ee109c81581b6898700a426144f5805213d4299c4c319ed13d601480571c12015439f8329062e022427a8216896716f405b873f0bba36840a38f271c1a33dc21381b70fe6214c25981f30b2a383c27ac3b91b0613660ea8ccc89673604235cdbf043f0774666405780521da42e980570ba6081c0148769016e1cfc39e818d1c1a11ac70785ed0c5e087c2da85f70bf6384c6c184b319ee442c261c2051b4112ce0c385c30726109c0db87ef216220ec2f9871718a5087e0148e0d08d6383c31782070b86174c3b480b7002242240f9821f1e4e33dc21381b7134e265c3f9867f248511ae358873f0bea1a521dcc2330c021a7a16bc73f0e76485a103c0291bbd051e39f873b0bb2081c33c40558052377c16b85d3028e01540148769016e06341dc92fb1b7e04ec66643b981ce1cfc39e85110e76147c2528e111622121458d8b2b121e191c2da861d164d0b5e0a3805501ce00a43b480b70a221cec28f82d70bba129470485e71c2212145958b170c8e3cf216bc0291c12051c2e18029016e087c7938cf7036e40bc42392ce843f00a46d0414780aa00a43b480b70e7e1cf439d8e0d0bb219cc35086bd1c12179c79e847d090a1c24708405580aa00fc0148769077a02dc16b8cf7043e102c5838427028e383210fc3b9043e38321dcc5d300af1cfc39d805685af00a412b8e0d1b4200a43b483bd016e1cec79382050ba6102c5898b070c9e2b2a0dbc03325e1051e6d58da080af1af433940559a5a00a602a84dd037243142f3802900aa13641de80b725ae015c30b88452162051c41a8cc4828f137428f8511093a02dc2068b0a80af4314014805511fa015c2408ce080af015426e851f0a221274594802980aa13640148cd50c1a13640148de700aa13741de840d016e144428f849d00ae38a2014c5e700aa02dc0148cc503aa35f46cc82f50d8e) (ReplayFast.packedGroup 6 0xa3a103c45b040d0ae61af8376840f150410342b780ce259a147c57d0afe4002146c55513650a0627489c484ab1e1c7f388e1090a212210fc399073e14fc10f849f04671b94073906c843f0e641cf92bc840f0e741cc91d7088e18fc0448712840b1204241906c83830e6c1cc83e31f5506e622e90c6836f3e3c25a8f28833f0ae427c414781e603bc503412b95d203c45014115867e192429787488187092c96140b78b8606da02ac05514b1015e24f9195094101563078ac080a310e42ea83b3092e1234361874d213e15e4230404b806e18e2021c043000235bc83c4001809600046df80551c0a0504666400180aa012c0008f790bbe144428f828f1b961284061404b80ae0144025911b00aa4bcc848405780a200047bc804b051e446c692813d19810146025911b00aa00047bc828f1b864bcc668404b8002356402a804b0bbe372c288851f09424b5488b915d087610e419483172202085a025c00100964b54886911708ba000a025c05500024b7c2f08f7904de010c05b847d033e10041f980511982371c6e18dd11b7a16ec02580571ba617f43028dcf1af6075441b88451b2a42c409583a71a7d0146000819f07e6100418b8f79064a0a6407e805525be02dc0dc85fd0c0a014495f8147038233846688cc919ba32e42dd813903a6045465891ed195107060ee8605028204d47108df71b0a33ec6a385bb0d69051e02a814680a300040cf84011b5200040cf84011d9a4b7c0dc86050bfa0fcc2f085df016e32f41e18d9d108a42c434e8001016e36c46bb805110b906e6000819f07e610047bc832521be015428c851f09a206e47668a0916822cc42ae873b167e14f418b83251a1a161c4178573166906e60008f79064a437c140419f80020c5c2ef8d59065209543fb82170e76061e36792dc828f385c0a08cd480ab00047bc8317064a01540a383ff2545051e0c381471c21061e8818000828f01540008f79062e0c9437282990926030e88b862d1b4102361a087c32145015e36a912d21a61bda02ac585226500ce2b58764805f1c7c5a04029982230645e9811f1519000e39d8764800300a4017800119aa3b046644001805e00040018029016e00cc6ec8df90722170c2e9805521d64bec6958dff151e1fbc5c485e10bea17dc2fd8dfd1c0235fc31786d5030e20ea02ac029063e0c946de80550bee17ec7008d7f05a607449384055805236f42e980030e7e1cf40c685b500aa36742e980291bb22154793890b084e33ca02ac5d3005207446ce8d7f10363c9c68580cf19e500ce01780011d82015c0198dc703a2362430380551d8205046e3403380660004367908e80af00cc0178ec10002000c05b805725f6182c7148de70a221cec28f8e17093a12045858b2b0d9e0e24593876b0c8e116c58b40579d82371c97a8ec1016e0c7c19283f9224e2c542608829161a221c715871f15e9015670b884b224d00ce7608da9005f0004014808d005e37646f686b70d6500be0468001005e1cfc019805719b900ce0148cc8805f02343048001005202dc0198dfd005e030c97d80551bfe144428f8df7081a127424086b71835030e0148dfd0c1202dc6de81dd0186103435b8b0e818737f402ac6b707f500be01780290d42367417a8d7f25b6075402a8dbd02820fec6fb4055805202dc97d83fb1bfe01546fb4033811a000400185b9016e00cc97d80c31c66051c350908e828f00bc1c885b90e76051c6c781870bd207540248dc5100e211c4228e1f205e1a741fc877110c221dc5898b151c6e190c38e4147894e0a841608e370bca1b543088807108a387c43783f90e4612a41ea40c38e7e17fc34f8695028e0874350819f251202dc6bb8049079d00ce0468001000616e406183f900660fe430480b7063e0c946e781dd0372212c49682d11a9a363c57a82a90e65030e04680010186051c70f81411b9d06e630386031b1e467c71b41478e7e17fc98340c3873602340008003016e1cfc39e818d018617842da85dd0c123b3401792ef22ea4c12061c6091d9a000c05b80c3205e211c25e40c38e7e030c02b8e1e818735e40a08232811b000400185b90c1202dc31785e3043e02340618d99197a36547668391037204d469e8cd707f2130458a890510522c348b387171b71030e000808d043e178c00186a3016e051c0dc902f040e07041fc820503ba030a0e0c0030b7200a405b818d0466077430a88450d3a07046f785dd253634445c18d7c838302dc0178861028238842ee81c0846736ec6e18dd10f7e446c69242078002000c10f808d0d46178c0a381b9205e18bc10382331b7635e46e142338b721cec0ee82330d9e2cea119c6e50a3e144424e86cf122a0f32103c60b0001081600185b9016e0c5c1928dbb005e06dc430820719e106e62f186a30b7202dc81a4147800616e405b9035198a000c2dc80b70a22147c8178869036e329c1028f2721ea17740a3826f19c21374240858d093a06e2046c21f0bc6000c35185b9016e08cc4238845205e1a7404692fb033e0a346628ce1036e2a3c65382b719590a3697d902f000616e405b828d08da35f46c881b7151e33ac68e82b7840a4b2a146c0030cf640bc16b92fb0bc616e405b82cf056e061c0ea8049089e21dc150828c856f35f468181b700ba0adc67542d78b7202dc194831f043a09242278d7d036e)) (q (ReplayFast.packedGroup 6 0xe7422282f5132a1cec4c489930a5e18fc495833f0e9222047ed916f1286093c194855b04890bd61cd8399081106e6288873b0b5a167c33a91d705e9013e1fd815b0e76053c4ea81b90a66164c1fd804e8a6724ac4c98589132906e62ad8329063e0e3c0dc824f048906e62c983fb02b61cec36186cf1b5a16540dc85330b86165c4fa819712ad170e4a0892f124a16e620a85b386d21a2c05f88108b2f193c4d38197128d165649589951312065c4a145938d921cec2c6c14f0ec916262ab92c513150fee2ad83fa8af3261c495864f13250fee2bc814f07f6119c39d83fb0b5a167c33c85790b1a1b3c6d685330b1211446834589871e36c21fdc5790b120fec2c6c6cf073636722c4c5790b120fec3678d068b130e6c2bc84dd0e76053c4ea83990b1226ec4db89310aae14bc2b6882f1fce04544d5845d13121afc24745898af20fec1cc838f08a237b422e858907be33722c4c0bd11a515e626e85110e76053c4ea838f07360e741cc8205088a18fc7078df50ab6343c22889bb136e24c42ab852f067e15222adc019003e03122a4c7810e91081639d85ad0b3e19e47068011003e02ac00083990056377c1028cf68a6726dc4cb864f12610bd62d6873b0b3e19e417a8e0c89670ca425944f9a55200aa27acf61039e3dda1c7c38f09cf27540a7c585029d0e3e1c784e709ea109a273c5330cf613e4273453389ce0e3c602867b0ebe109c428836b11dd14560368e4489eb30143af838f0cf613d227cd28725322342273cc0509ce1ac435c839b073213e4205899489f30e6c1cc8f871efa0f747bf44f5934625fc4f8852d250d12361b28850874706a4109438f980a0e741cc838f09ce1ab4936438f980a0e3c35b83a2871f19ec1ce8399091a155c27388b70a6221442b982fb105e1e1c0b0815f0112111c2a3838e89cf1adc60244d986ba3b8a261c5550add0bd617a89e3127a192c4d244c191fe242c413891e892f169c2cf839b0732125a25fc30505f607e225ecf6d105d12ce0008212892f188c205448f90e24b62246c9f5011622f2241c00106520c5c12582128903092c103446d82763bfa235c3351c3911869508fe323e1117e2b59230889f0e6c1cc844f237e0f7422cc3e51d1d113e1cd83991f56031c7dd41fb89c6046c0fd440187b2100221cc8b7011627aa213c52f0a5a2692212c399073e151c25244238b4e167c3118cbb12422404461923b122d0e8e2a683a2880313f40ad43d585d20dda1acc39d073219a41ac43cf87320e7c77343cd86aa05aa1d3c343074d0f0e1cc839f0e0a152425243c18e7605542a8900087731e540af43a784c20bbc14c438f811603c44e443598a9e0294226414f86b2053c1c743a3873a0e648de438f8b4e0e3c2cf8622800b092c002438f87320e6c1ac8587080d0d660ad8990863b159c26842f585ea267c327893685eb191c324892e836f06dc7c042cf8ace134a103c36f217508160fa8427125d056e1cc839b040e0a3c0ad86c907320e6c1038205051d0ade2478488851f3eb41f183ed07d23eba103c15b040e1b2415b839b07320a3c10fc3db07c23a4a0adc15b043d0ade1cd839924fd081e1cc839b07b2169c2cf82072502188475242078b3e169c1ec839b040e0f6c1f386211d31081e1ec83991d22056c1038468851f3a3412ac3e71d31087e74d839b07323ec41ef8fb8816f15641b18f3a8117022c05b8585040f0e6c1cc8207051e161c18e420787360e642c38654840b0f640e0c5a70b3e18820adc1c107360e6410240c787d6238a05bc0b70116056c06342059d1e07961ed8e94818f0f642d3859f07360e647478e9507ba031a0adc0b7011607940ad882f0aea07061f481c082b7022c1cc87871fce056c64f90a3011218fc22480731215079604580731221056e04583d90b4e167c1cd8399074e3eac1f280c78c4e46fa05bc9d5018e056c05b882f0f0e327c0448fe7214618fc47080e7073221243728bef138902de2ba84dd016e27120adc08b07b2118a063c08b018e139c167857481730934845408b811602e44ea40c781ee0ada05cc5850afe00440ad801f1322081c05480c70172095410287a9043e07944d3899711ae088e05e8bf083cb031c21387a5214502e6008815b003e264410380a90172266c0f2809308be33d467b857d2001087e1ce839f198e15e476141e5955626fa0a7c39b0732117c20440b9932202e4279821e81db09841778d0c8173022c4ea40b787320e7c81f823305e9022e29e82d70746268c0638991071e0e741cc882d105e20cc41c87c9101e1e1c7f382550f2621944708c9f1092428c0738089016e1b9431f87ef0ff22fbc224844d113e11742888513137e26a43f686410116155405c86e90dae259448780ed017e1a0c11180d503aa1a9a076c9350682053c39b894d03ca030c3de87df12f20d644b940b98b8e1df441d80ed0cfa02e41e084588747031c1d1882f074f1e1c7f38c9f084e428a1d1c53d05ad0bd62a386f8859f341441740c7859e14f44ea82f50112031c16789d5012614f41cc89a3136611242aa863f0ae6409485140c7818e0b3c4ea853d05eb327c3c3882f05af0a342b940c78126024416789d5132214f43a085b30b5a169c2cf85af0732268c22e876f13c226cc49c837d105e030c06389530d3202fc3418eea859f161c1cc8ddf1bba) (ReplayFast.packedGroup 6 0xf9c66285db1ea201443fb8295195a3364653821904e114ce00083290a460cac18b85190a220c9428f83ed07d635a47108de50bb63d4402887f7052a34bc70d8219198e09c613881f515910f966e183ed198101a665c83ed1b09014e0008325062e1b9414b81d3063e014c65a8cd104e60f842998cc910520b4465882a515c9014e0008325062e1b9414b81d307da0f946b48df7005a156c2e480690f6620a434e80531a8d15e60d783891622074e00081d30af2357a0e9c00103b2074c6ab457983b2073c6bd455b9b8609cc7104069864a0c7c1698dc31b0a01a4711453399ca000465a8cc1063e0c9465c82d300d3072c03443fb830e36fa1c4c3fb071109de1718bec84eb000413b8d5f1ae609d468d4277a17209cc13b8d2489eb00046ad8cef03ea36b21c4c3891b51139e7a885db052a1c2a1c4c73b030e38220d7c1af0716161c39841d5800207540ed8d56835f0fec70481af1b0636841c480010e7617a401585bf039e1d9c3508613108e21143da869d199a0124016887703320a8483344c18e7a1cec2ed92ec892f00042df85bb1ae510e666683ed1c0906be21c8da10d7206ba21cc3fb1c120fec6d09045087200040158df51c1e125c0ed8ccc892f2c54584868b08a22b641188d0e88c300046b881db19b9113692b87e4887341143ec8e08885f0004194831704220824259442788fa1c32212ca4f162a2b6400c8b08884700046bb8d5b039a32f2200c40108462e8c33f8ba888471a2c3418c868803318c5c9868118b90fee31486c90d9636821eac2e908c10f3e23784ed09390f0e83e8fe317290f06008837103ce09843de920902b232dc37a802513b6466a1cfc32106260a520a3caef05d22c12095c14702550e6e00885d902f50a06008808f0061053e00690f8803345bc7ee885a8023139c0a788b7084a1374008828102060f3a008c0110032108c4b688ef1fc20cbc3f191f0871f15ac3b64011802225fa15cc53119a610bc00f414f8ad60044823408b865e0f5200fc33305710066008897f05d225b2008c011071e006400f814f01160e6a1cec36b197e138c8e4439b93c223bc4f8923b12a50e661b4917e86b30e34770402386da008a17ac2ef21010b5e2ab8dae851b0da496341c986de092c315414f818a10aa05bc119016d022e3af808b029e27541468573105a3f847ed8011071e006400f80c5085607244dd895b10b623e20e4c1c911ba2e544a541c9844645bc465408b8022053c4ea842706b222e2027c5570ae500460e4875f00220fec0278011117a053c4ea808b0022013c45881c918ce0e741cc8467115a1534226863f22f1013e0a789d5002214c416b882f0f0e20b47ed81c905ea47044a08479124e14c40278931126a463c1e182fb01ce057a16bc14f05ae27520e4c0110871013e5de82fb067a24dc498918f1281008e17790b4802310040a7875f073e0d1c200855100221d44027870f073a0e64226802305de0984648402388020f040a7839a8023022c20085510ebe013c1a38023002210f40b5810d0e9a0e341c0838b03910e6e4ea839b09ba10962ba882d1fc2108e4d989f1044623ba0e4c38f0b4e167c00c8011034e3b5c94282610392108a200c14f0b1a013c0458401132211744d9893913461f844f5439f88ce022a027c425092e0554027854b2002004400f80ab20de053c045859f0b5e0e641cf84630ad213bc385849c893f0dac65f4497884a022c0a7875f08cd0e6e2d385af0e560e6a212c08b029e125c234842502aa013c2a59001029e0e741cc839f0ad213bc8ed849d02c61d348104425892e152c0a789d50b5a167c1ce83990cea11340b18425079e1b9426e849f23b615d4416882f1fc23f9c27a852f09821d1c463893105f6370227ac8f5136e47144e7449f8116053c23444978116053c4ea875f08ba127c26e84f5092d127e3af854b0b3e16bc1cc839f093a127c081870a89eb15d44178fe7098227d447a83dd136d13062a5839d07320e7c297833f255a1d24372863f2072129224bc941118e24ac498836b09d63702227c06d19850e6e1cd80230032049426b8568888f0e341c58f491cfe075c7bb43fb829e275429888b685eb24dc8e088b08383186427a81cb1b25056e05d90ce811724e40ad839d0732022c223854f0a9a10e2045c08b0382278417a84dd02b61d7c1ce83990022007c053926d0c7e053c4ea89eb0a5e0cfc312857487bb0dac6e042058a5e49e20e0c6a1092e022e4c8808b0b4e167c310844e81170814045815b00220e6400f80a703821122102c15b073a0e64936808b03831af4227408b829e27540ad875f073a0e6449589951326155c297833f011622a4936863f0d8106e6297857282b706e41cd839902b608147de8fb51d3e0f7c0e04205840a16b42cf85c4840b16b42cf82050cf21d7c33b420582b606e41cd83991f7a3ed47e383dd0383261c4958011003e02ac762415b8372056c0e0875f089e0fea0e0c15b0372113c2bc415b8372053c4ea81c10ebe15e40ad84dd040907060dc81c087f724ac4c3864b131506e61cd83990372102a102c9eb134624e414688268373167c0dc85a70c4506e60a789d50b3e0e6c00883990ebe102420584dd034e00ac0dc86cb1cf6075c1c58f72837313042ab8920809f013c102838f029e275402781b907f6056c18f85110732))))) (q (q (q (ReplayFast.packedGroup 6 0x5f4014875f0ec619a41db81e50946019c9288c2d1526305482b882d06f900a6141840f1082135c7218029185a0e6e54980cb184d05f60be82838d86144a0becb1102fa0edc0f2417d8ce2457459f8b4114b2089c50440fd8686079c108836f015a422c2ec90c901d6111422386310d5a0e6c21c85f51eca144c288817d081e03f414181e5149d14461a180eb2116079c10885d90b0a1444339874f02d605e2288c5850a21144e2c384670a2345740bc44478856016c0e4428386de079c222908b068608442ec87ff081e1af40c3ca0b110607220bec36f03ce0d0c10880ad2116176432f8439037e07242fa81059eca0412075c1e7015a0d0c1b780eb239632dc19640eb815a0dbc90481e70072109c0c38fd9033a44dc1b781e7030e3f641a180ad05060cb4047844502c603ac0be444580ba018c11f417d83ce061c7ec834306de02b4141832d011e144c2238525088a448c149817d25060f040ce803902c6103c2c585112386332a288c51b080e3d942f8805f195e462453e444786de079c0c38fd9068602b4141832d02b2058c8b24407880e293a0c3c0ad0c7e009c3de836f02c6079c0c385990cde441c223823e83cb0a3c7a781e509eb087c74644478152071a212c447084a07648d944259cc607747a14407962a2c4c1138a04830f0dbc056863f004e079c1a190c900724824213820f0c6210e413a85f5038204161b78a5901fb29cc5a040ad86860c9439d873d00020a5c05684b30baa1c241a1832500020a541b78329015a08440b186f5052e12cc2ea80e70dca00dc39f873d0e76125424d80fd084e171c13a87650b0e04140c3906d11e229cc4f94187914629cc45d410583a615242fa8406815b0d0c1928001052a039c14b86e50e7e0ca4291873d0e760dbc05681750b0e1d8c36c81870e12041424d80fd1bd6172427a8a0d20da2dec5358b5d20ae1e7c29d4187864a0d0c0008297015a1d8c2ed92750b8902b61a1832500020a5414b873f0652148c39e85110e760dbc2ee8163030e02b4122823f04ea10942ed84450d6e1d922eec343064a000414b873d0e761774384906f02f117761a1832500020a5c93a85d509ea3b3456a45c9830e109c13a823e8b8f000419484b304221ab421345c5806e1cec97287650b0e1042054c013001202a22e1d04d02e116ee1ae91f5241d138627085748b6b088c3d3837c8b5f1e5c06a45ad89c615c22d3c01b002a139a2cfc4e3199d165e2ac920e8b2b0cd48cc83788b270d7c045458d83ce08fc805839b04210ee619983b9003d16261af8581865e14f48f745799da2216a24cc49917790aa601681cd009247ec43b42a585520a947b442a79e560a9c78f455ba1ae47022a4c6310bfe074a29bc52b0ae114ce05e84151055086e2b3821a8a3300f47a083bb0bb61d4203fc63300fe107a008c0111fd5139e008926e89830044909449780224752247c011249d122e008917688c3004492e443b8022480221cc01122d107be00881ee885f00448ce442780222c62047c011011d05ee008817a884b00444c243fb802219621f2c0111b910e2600891de8657004433042df8022410a161c011219909d600890be840b004485241d3802216d2012c011004906be82d85a3083d01a62f285bb0c25014e249905e8097124c83f4037806e014c192831f035e00dc0258275058601a41c481d30fb2081443842c390520b443694275806e014c6d081af00960e2401b806900a6074c13a8cb907d608146be4275806e06bc025838900d2014c192831f05a6074c16f82c3040a09d216fc1af00960e2403481d319ca0fac1028df08587074c93842759b760fac66042718a5e155c2a44187807243ba025c271071218240d78ecd030e012c212427180a600da0c3c389208a1cec13881870fb109c60d78389208a182476687d9091e081621780370b0213740d78001062e1cec19292e509821b0c14b820504ea2bc45798ac915da13d42ab843b104e2b9a025c1af071200dc82284dd0c1200041948317063e0c9402992e51d9a01a43ec848f0b021adc2608245052e02cc0258275040b124c27e404b8e76012a034c1af071200dc02986091d9a2c42029c585071a1cc2028c5350915012e5788af3149208145764037806e06bc000873d062e1cec19284e700a630b40258051071206bc000873d062e146418f83250a3e0a5c24b8bbb208a305443a84d1184609c416a806884e330b430480010a461464288851f00be3b3443d84610bc619fc34586850c22309c5c58845049a08c442b92c90a6e21cc6b0406997ae1c7c16f8dd28097014c588403780a601441c481af006e379482280011ad2370c0ec85bf0e7a1cec6fb8db321da09bc2ad8847205e1ed40258d87058611f438885d51c36192c3278da5084e381201bc05300a20e240d7806904e200dc6dd8141198900de39d803707f6365201bc5bf0e7a146428f81d920460f9447e8dff065600dc2df873d0e7640bc3da804b1b0e0b0c0cc847d04de1c442ea8dfb0c96193c6ce8df5084f1b3c61443e58b7e1cec6648ce11b6643b41378847205e109c025432b908e22ac43a8e0084e3000401580010e76061c6ad4069a08a0142029c38900a2014c822860925ce37da029c3ed07c241146644051871206bc000832906560c5c19281d30af210e403483e500a614cc65a8cd119c2) (q (ReplayFast.packedGroup 6 0xf8c10f44998632460a07ac2e101e9086e276821a891700342d342f586da0bd21e7c53f079d10de2a6912086af0c6c1ab407f886e01fa23fc317096510be32f906a8783000465a4361800235b2144c28902ca042a151c36105450ee61a8923686ff0d346484357865210ba191c56b02fe0a2c3af8b231672032c5a042ad84d21b8a14cc3550ff619c4052915d223637ca145c52f167d08ce0f38fc882f71cec90c41078b52168431140f1820e03c41b1837f02f605e2083c17f01e31d74119810702f60a2c1b8848b06ae0dec3f18fe11fb6067407889ae8517041c0bd8357051627b44ee922d11d50a2e4648959129e032c4a442338ec225ea115c35f06b62562103c37105b5041e3b0897b0eba22cc19989ed07822772056c18f032202b2078d09d015e2392010c59701761e8200fc8b3003e279c0788021031a041c23f82ac820f0bb448c402193ce081c45985a1001e00842d8823281e3279c10388b30b42003c01085b10466279c00f822b1165007e16e82071166168400780210b62007c38581071fd203c414c8407138d007e459820713da0b741af801f080e1f943c389e705ba0ee470c834b05120a2c7f48932855b12645bc429986be27ca14ac6e5055908ce38581071fd203c2115c34b046503c614c80f120d9064e0c9818d0455024604883228467064c0c6829704660a5223fc35f066614f423f43b986be0ccc0c9818d0a7a10e48a383b888ff10e455f83b8840f22cc19985a9030616c4394847f13da0d7c45089e71396157410384070b12007c04684390fc617047ed875b234218bc38d871720e9081e0c782dd040e01da24cc53d0ab511fe45989ed0916007c3f18fdb08fd122e171897488ff272c67c8974888f073c65c419b83360c0c80e44458ab242a221ec52f243d10e67208376880f0ccc24c43cd97e21f5c8d843c19faa26ba156c0e71fd10a0e274853681e303c41418962854f15441e642a587820a941538f22854b0ab41528f6087833dec1528f2a86c70e044f688eb189226bc00c89508647063c0c68eb31c7207347574299853225aa17dcf431cee07347b042998de22702141c0ef115d081e00b8021024d06760ce88f683cb0d741af88f68337066c40e40f181e203cc452419da13a26e20cdc88d0f12022a0bdc1550e760d5480641058fc613fc78d40eb8aca16ea061ce6b06f502b61b88248811f0dc40f3824502aa0d44196826704d2163404c809f004901c604a8093141d00a60148cb7015a0dbc90481e706860c8c37a842701d60a6414a913d011e11140c683c114aa2d048718a590cf6146c29082af2362044444c84db0f5e01c46a8822315ed01c61118b1c805302b41b7920903ce0d0c80690c91ff21ef4014808900e205ec7ec8b85033a00ec213867b07ca041405287fb0186066c5008a1513ae28ba0cdc0c30aae066c0f2852f145a032c4ff41e5891a32ac4fb40c38a62030c2ab88510ae60bec25e40c38a62081c41781e501862fe2103c5730ab20df455841e5905a20bc7f080c3158e44a4638419b833614c42978a3c833715cc4178787033632640618a3e8337214417d836502c2284a082c1e7015a1ef4014836f1ff205ec7ec803b068640340ce90c92412109c1f28b8500e215ac075810508ce0264273818700be21041034187830e396c797813b1df9061e0c38e4f026a3c220c3c131025e3a0a0bdc0710ad600a41b781e701d603a4107829b0baa1d3431886ad0ce6059e052817881fb09140bd823e80e300a4075807101fa083c90d40fd86de0d0c0388029015a1ef47fc81e71fb22e143a8803b0ff61544082407181fa079c0cd8fd9033a061c0cd807100ce00a40f38fd900760dbc05687bd068605d42c28587020a02742458445081d041686c80a921d101c60f3819b1fb200a4056836f241200ec213867b1ff20d0c5c280fd0f7a03ac08287ff221a029404e848b088a019c7f4807102ce2b0c8d88fdd02fb088c6364167958e05f45fc4071815a1ef41b781e70686432401492091fb200ec21390131ff22e140758fe90b0a19ec0388b411c8630b2038c07113fa46c444c87af044628aa038c129044e030c4498071150a2adc0b38a5680e301c47fb8a86820b0dbc1a181e7219202b43de802903363f640ce92090076109c03381e706de05d42bf8587020a08fc87482750aee02a2082c23d0209066e014836f03ce0d0c86480ad01d64824107829b0baa066c052809d0146110c21e865f0916109c21c844502f617d420581c100ce101c2c281e4833703ac014820f0536175407e836f015a3fe433985a30c624a120becc9b023e322207ec76300cd00a605687bd06de079c1a180eb2116084431f80fd21d202cc0be802909ba16140cd875f0cd2019c1418559088e41c42b882fb06d60d8c417920d17f1111e294816b14490a0e56187370a5e3f3c5518ac5155a15c420a8271105e0bfc1a088091fce418c4fe84290e8a41bc23f8ab4833702b43de81e706de03f4874819b21fe168c8458343042217640be80290b0a03ac1418178850b19c43b24071951a294c038860f1cfd0a0e8ae816b0aa219ca0cdc34303ce084407e80ad211605f401481c90c621ab4288417d833617641b7907b039218c42fa8438805302b41b7834303ce08440cd87bd01fa43a47fc828521161764075810521fe129c3028283081e) (ReplayFast.packedGroup 6 0x1a0c060905310b50fe61af8fd31b5d0fbe17c8076872f079c1b887bd14e6432423f81bd01e10e5607d874a83a7074c73a40ad93de14242ab80ad0a620e5c1ca91dd105e15ca1c9c475230d02b62e280ad13a50e4604480e7054d066e174819a87073b8c24387e2861317dc15bc3010c4502b615b80ad0705026e04d80a1002d0c062e785cd056502b618489e9056e0c044f784eb131e02b44d0852d0aae1ce42b98397072a20b43ed815111d902b605689b113be19fc2a488130f62088c476438389d2270a184c8ed0ab21cdc2978151072a0e5c3ed882d0ab626c2180c4e313990ade4f78509056e14bc39c84df11d90bfe3af817e856f0c044e689ef0a120adc17f83090aea20b4407875f11ce158446d43098ebe16a217fc9ef11e60dac2d942b793d227bc28488b505fe25f415b839107260c2423e82090aea20b441988391fb620143c4859312c202bc2d39247015a2572184c57501ce20bc1c189c307220e5c2958488856f0d7c07385570e7217141c8839707260e5415b852d0ada20b441787db101210a431f82b30fe237846ea8ddb092a0fe427e42b7856e15d44cc883904121e24045895e85ff0bfc2e2876c85ff22d44f7850912fa0c2417f852d13410bfe4f785090aae0bfa184c55706120a9c0448551240e0fbc4c742b787220e5c29582b70a6d0826237854b09421c14625810320de082425244a18aa211bc382810309de12822a4c393072a155422944df872e0e540a8855920c5121e12d90ac86130d541c883970cca1b944e1852b090e15c2180c8b509be14242a485dd12fa162c94742ff8ae220e43c48397072a0c04831830705fe1792180c309060217962c583768bbb046c46f854b068e17940b580e720de23342ee85748bcb022426088c08bbb20c43cd853b11811526284855307260e5c25b8783106215d228cc3550aa2146415380410fe20eec2eb82b289bf137c47645098b8a274a26fc5c5072e0e540a8855f0236152440f87830f62137c0b883090a1214ac4ec45c58b8a25f42ee876313bd17764f788ed019626c22ecc12300ed0a567f3878711c20a5442445298ace14a22eac0370a4d171647685c51361172681683d10b3200241db45b391e616cc4da43ef80de0e441c980d707de200c3c845618ac20e4c1ca867f08a517161ae85b38ac60e4c1ca80bd20aa42722d8c577003916a61b58395136202f44ef867f1021137e2b2836b197e137c3d587830a91169e4de810312d1168609c81351ca1162e176891a8b131b948c84549872e0e4c08d84b68a7701b4175814a8a370d0c861450582c648ac08644c18aea1e5c8e9449798961c148a8448f83ce0c441338213097a00ec00b4461857e0b0428b443d86c6140c2d9404f8a72013a21dc65b00390146274881d00a2222c282880d0505108e17082e317710fee2a1875087cb2f2463a86f1191d0e267e7857286c70da43458850865714b40274319895e12ac79642df827e392a0e8c1d11d0a07347a641d183960744734422b9e7e075c7b54205807e35d20fec319201d074e3f4880d0373155c0dc41818c8e0602047cf2d1e6a12ac798400f801e023a008c00f0021067600784c08323003c24b418f801e123a0c6c00f0dbd041e007843a81e3003c1fd40eb801e0f92056c00f07110246007832a804b003c16f401f801e081200ec00f03a5005e012800f81e206340c780ad0102041c1b1875d06c6003c2d480f103fa06340c780ad0102453c0c8819d05f23f6400f8090801f003c00b80f10b5207f40c6818f015a02048a78191033a0be47ec842304560074230837101d50d8e0ce817e845707f40ce82f683fb02b4078851b01e202b4176836312f50246007801d014e03c405689290122229a0f2c133027a395a0d9c567207503c6078891d117e0674481835d066a0de43f18fe1213a24320cec0ad06c5064e8548fe31f99060629c8594815b06cc0fe83350302063c0c88017003a079406283790fc63f840ce80ad11b246b41b8854912e102b60d9833503ca0de43f18fdb1fc206040c9824f0ac242743ad88bf0cf602b417b858883fb06040c9824f12ee240c0c78017031a007406288cf017a01b471e8e3f039e1b2c72341b381e2279a0cbc5572589064e1c680f10ecd030e05e8563018506061c680f103021d9a0c1cfcd023247fa0c0c9ed032e0604128897a830303c40c0891d12aa23c405d82ed21790606078819704a208ac0c0801f0366060c29c92730b2a1b9431f853b02c6064c48c82f90b11060e46a83c3128906060cb82510302065c115818303670294334853a830739d43f28fe70fc63f6c19a81970d4207cc0c1858b128a2674484889d0a5e4a4421e81b30b2a17ac36a85c10d0e213c0fe458b9cea1fa44068539009e27422c4c18f031a1b2c65d4197871a03c4075c0eb125224ec2c4893e81d703c44a88197130223c44f9925f01d5065e2c581e520fa1f8c7f0819d032e0f0c46c458b9306065c4bb458992460f0c462455b8a5e0df22a4c27711b114ee0c8818d06a20862294c46f09da135228dc18f031a0bea289c4a7252914462a6875085970b2c162832c89ff099c8da44e78bbe372a25ec24d20150ace1aa928a841b083410082cc81cb0afc15980e4820b0d74771810523c106ce2ab835f05da06ca259c01915b5128e785812f1d090f5619783d4843f))) (q (q (ReplayFast.packedGroup 6 0x6ac1958c8a835720bc3c39245178d057600f85930a9206ac3b0875f02b60e2c1c6834900ce18242e2815d0382083c62584f70c2a3c1a0aec01f0a92164c3b080670c12039c239815c83830e7c8c5829a83571d7c3b08c8102b61824396838d1d7e17bc5d2828d1915056e61f86090b8a024c07ccc41188e0a345c6401f8b26007c3af854881a70054004810c803f15240ba8c810b2607d41598549254e0e2c1c080f9003e0a9c1a4815b04e62ae406985370aea185c2b984dd2496429c0508323072a1c0438281ab013606ec0e088830c3608b407440d38b2615241a480f9071607d4159801f054e056c55c92a7070202240ba81550e7604a439680d307320aac2ba84dd24963fcc85383950e021bec04d86dd03de06fc15284a087334a9c0448617055720b44198fe10f26035c854806d15f1034e15380890e0a18540694273805218320adc08902b62ae20fac01f0b260a9c2a492a70e9a09cc1c5863f01f202240fa8ab90a6e0aaa139c57504e6492a155c01f01f2164c2a4838b0e9a0a9c55c92a702ea189421882738aea185c26e923283eb0e640adc021174903e61c6854881a72ae406980bd18bd007e2a4849506de058c0ba85930aa20d2439d838d071603e43a683b92126446c0ad81f50e021bec139848709361c0488d92a7157214dc30b857320420c8c20d8419004a007c0df81c11106186c8dd4273a236055409488250e5a0cb40f781ed004a06fc1528af916a22ed417582aa83eb18547c48ebd1e8e39f40fa8ad282b741bc30a862c81f315241c5838d092a0dbc0ba85930aa20acc2b480f9034609cc0ad8487254e2ae42f884dd214e14dc30b85730cd6196c1d48323093a11c400e81bd0382220c2fb91ba8be315d429bc82d215a322a0adc17519022ae429b87af113217c4036815a886320b47f0853684e713dc30a8f751f1a3d1c73e827315d503e62c98549092a0e341c582b30ad2058c0ba906f01f203fc27b8615235e10c22b4c36f02c60d240f380290422348c2b4462da4aa2daa312c61509ee32042ba882d15723dd46458c3317d115a60aa81e70a0a03740bd44318a92164c159855102aa0d2439d829704ca11ec2b485271f0a10c423343b98496079c1dc44958a921254064840106b31a6c1ac4619a13614ea30bc60f0ae614b46234399a54e2adc5388399157918569258c808a93164c0bf875d0a91081e0de82068a93320c2a48c03146e0ccc6458fd518bd16a622d83a909e610222a4cc030c2a15242d482990b25185664186151862311c0658a9c8c2b322c62f86111571184e0dd8f4a8c2302f42b182230cfe414a2d4c5a916d5183e1958c428c1b079c75d460b813e005a239c787105e0d8a1cac473072907e604a864b03f11826298852d143d180603682eb029117ce336865d003917c65978b3315f23fdc58e45ef990e45ac5f342b1866a0ac48f845e7867205821a0c3410a7a191c4448e1c8bcb14bc2b990252355125624a8d348b8b28d42e28a388bbb15643c585968b8b28cc1468a1083070d740c145938b26322229cc56506ba060429c83350b2a397c1bc864d0c861f8c7f08fdb044646848d885eb0daa169a2c9c593009d16a62d48ee28b270cd42c985a98fc63f8455c835d0b5116ce22d84f31c6916a655c909d18bd169e34787bb0a11164e2a483788b171bdc43584888adb1cf48414561807e06a22a4c35d157102b60568650800f02b40034509815a2052252c0ad22cd12260568820809f013c2528c030ec614242a48c830fda15842448a668ac32ae41138c8a89131fb424480cb16dd1526284804f01921a6c2008ab9092a15243d4838b0b0a1e1c7748ef1027e238206ac06f01a915265f88ba910b6318a29bc5371ea6088c5ee453797d644a46314509809e1d8c51a89fb1452032c51c44df80de035a252c04f02ea300a250cbeb01962f7224ac0bb017a2e4a1bec669014a3b52119c24d04650d8e1be836289131224514448f98be47345b5448998ba1fb45b0447986764b421b4c5570ae620bc3c38479051a0da223ccbc508f228d21b4ca1108f22df21b1c5730aae318a027c04f02fd0a8e17190ae837302b419f836b0a5e15cc428882d105e3f847ed8fe704461d6495687490daa17ac2e08645107906b60528004809f013c645415b8ab22fa44338c5e809f32040ad804f035a092c0f3836f06d22ae482b882d037106b6151852f035a29c41468ab6809f056c0bc825106c6079c1b7823309122ae482b882d009e156c618448984a208cc1b781e71576311482b882d06550d8e2448363035b06b44168fe1172a2e921b1c4890a5e29c41b18aa889132aec5d3801918c1056e0ad8c80890f2f0c596806d05d639da1b4cabb190a032c63042a395762e9c91d8c8482b70e340bc836902b60b7455c8c890a5e0a8c0948be902320b8495a8bc7249604fc0818ef4854742b441681ad8ab6317a0adcab906d6056c0d68c89067e054439c8ba517d22e5405d81e1054506b616e836d19120cfc5d2836b02a21ce45ca80bb03c2366c38a81ac82b7056c5a1436986d22ae42448129090e413a244cc890a5e155c1c590ad204d0da65d2836902520e2c7918ab9090f04645f4436986d2056c0f0838b15722e5405d87ad1b363b643e5871510864874110415b96da4abc0ad8a668047008c94f82f4885303c424740c18ac6) (ReplayFast.packedGroup 6 0x12fa277cffb0ebe14b47e78573105a3f847ed851b09de15a453a91b1176115a6296828d158a03060608c6e8a9718ec196451b958231a442d8bac89df146c2778b971aaa2ec228dc28d0d0631ba277ca6f0cfe29da24ed2b517c9125e1a78496883b0e2c20e404f8e82013a240c36d0a3511ce1988fd488c70b1491c44398042056a014c24b005110a618f85c6815b17040564425866610e220ec38d08490e261ae85c284ff11fc13f4323887a30da0f8c41d03e10b2e08382a68153079c054416782ce00aa142c2a502c646d2136c3010c4108563418c9683d731a45d6868b192d073e2f78b97017a29d20c3c5552309059e7b181cf1f0d02a60dd80a905020cb2010c1871ff600842b5821502ce00120c3cffb0042092c0f581e7068a0dbc136856d0ad60e2c01482cb1cf2061c11e80e90c35061e2b58ffb004209b412581eb03ce0d141b7856d05960a140bc838b03921ab435b800502c64344091818685970dbc1258345085612042c681bb0c810a162b58ffb004209b412581eb03ce0d141b7856d02f20e2c01487650e7605ec133800f1cf20b2c2f98727050a186a165cffb0ad6079c1b781790eca05ec13384670716001414281630592061a007c24b090206ec00742c3837a1942136cffb0042092c1b781e7071600a4136842b01d239e430d426d80423fec125838b005207ac0f383450ad60b0c1658e79210e09b42ce901b0d5a0e8a165c56b1ff6008412581eb058605e41c5848124720b2c35686b70c160012165c481049607ac16192390052119c80d913b030d0b0e1b781e702f60b0c349876485870dbc0f3834522920cb434a86ad09050a161c58179054a06ec2ec42158cd20a120f5c027143218fc8fc40a984d206f42144055817e294a010c2cb1ff602a4010856b143a085416181791a3e152c277838d0d8611fc364838b068a15a42128f5b244a07ac202805520dd0b0e7fd82150ebe0084054845d24a20e244168fe10c62077210ac0a90ad6119c7fd838d0eca05e40b3821522b907ae326812308e60b0a0f4c52d0a5630ea0e1c4e9165102a6064856b143a0b2c0548ffb07020e2c1c681c3004107762d7925303d1070e1a290331ee618940ee8f870c3e187435e9203038611fc0f5851b22e5085633887fb22360852054cffb07160e342b590330596059c819856b1ee618940ee8f87211a282c05483010ec90b2e5918b41087a2b82145c40f08121744441421788ea10fa010c0c90041083609a8f3683d32e5c2da865480ab3d6c912820d09ad00867fd856b004211a43af84630cd20e041c585f1068a059c3248217042a11bc2a3832103d2196c2b4817922ba38c488d80251ef22b7c24e805f05aa137438a8575105a3f847ed864f14ea1d645d840218be23fec1c58f73004218940ee8f870bf6189c2e9802b03ae39ea010c56b1ff617c4819816700421d7c1c5828b24d205e430a860d0596291a010c5f1206602247fd838b0c523dcc7c381dd00421964191805480432b640108a4e83bb077473d465b8516196657085dd14b1195656285dd1761194e2ba879701a1194639380768c9f165c2d7464d82461902324c56b02ce13f49318edc83d70c840f582d50c8f1c9400e42ad88ea0ab2321c3c900c919060bc8637854a058c27fc12109fd0ab639282ac8c1f43ec054860e8c6309cc92c8223045918b68b982168c4b49dc7b9460fa3ee0492115c73d08b211fa0e8c60f03a208aa30dc24b03ce0d148c6800485bf3c1c924814105bd186690a84d08c2f055c83042cb82220b2a30ad2ab0ade20b4407925314a629449138a5a8c1f0744739460da066182e0b181868c133c3c74d812f1e6d17c61c68ffa859715642b9882d1fc23d5463280bd17350b0e09082c3059517be05f80bb155903ce07984e90c3215ba1f3c3ed07ce3a3a1b1c12302420d8a2f3c6030bee103a1b4c70706d117162a6819088ab155420a84548b5f2ab4562843d14e916ae0ab8fde8b4713a4559436386c6027400b4593881e10242e883ba8ad31b3c3648f648aa3016482441738ab205ca29bcec71d46033c77744a19d3a3a843518e9e892b18dc9084423892a108c5e841ab83562ad224ac4230929126e0918121002d12561748bb6891f2ee460486f11801121e13685a5038d11ce01f816a88e3098416d44598cde197c00e436386c6005a218c233019110166ba8f790819100e2018405089110062d78574818f46fc06384591f550ee6297852d18a10146079805087333de484a849c835f06bc2934395a3ca10ba1b4c3b1256d0d8e1618d62869317cc15942ab803611dc8a9429984660a62152c0990c1509ce2748c7c845b13a462b420f84ce05ea0fac41f0b56168c39541c183ce093410841ab8de229ea0aec05d002d056e2a485930ec2320407cc01f01f2123c51b40f98a920e341c580f90052164c3b0801f069232040ad86712016022451b853106c620bc3c385e7178d056e51b8c8b0c1e06ac62140f98a920e342c9875f0ec2007c07c81c103ea320207cc5490b261d8400f875f01f2007c2a485930ec21d7c0ad815d143a0e2c1c6838106921cec130851b03d247a466f415d8a92164c3b08c81003e15242c9875f071a1d840ae81c103eb28dc2988369191507063388c4b09ee1854200869b1f1505762c985490ebe1d8400f815d01f3320430485c501f2)) (q (ReplayFast.packedGroup 6 0xba4801808a81fb0c8413280fc83171d3476b41898312062c15e41e986960e5a0eec3530cda173c3a841d39f663f041f48e9c838b0be431882f68373079c1b8820e81db4a4c14784f481a3411412140bf882217e4204400f801e01ac629409789c6155c1b2871f03ba1404659400f801e025c1c7400f80d6001c0078c4300d6138c2ab80bf0a020ee40ee8a7e817f0c140dc81c514fd003e00780bf01a2074c271806b03d2024c19580ec83a70c14076c06b1545034618380bf801e025c035833d01da15541288305037220b44178fdb0f0e0b5c05f8a6d0b560342076caa1144214c4182400f80d6025c003800f0a5e49846278c4502360abc33f8c38801f01ac04b80ed05720c145508aa5001e074c544400f860a01ac0dc882d1fb60b5c5368aa5105e3f9c08a8a6119f229fc41987930aae16ac53c833b256618fc241800f0166435452842b9800e007c076ca2500d603b419e415f871a413a04bc09706460ae4003806b003e07a43af8bfd0802024c333815e88032a8c1ea8bbe8773047c5ec432b8236127c3d58bbf16361e6c30041dd99f204740ee432387720ae2183c007003d0ae60358c53012e01ac003801f01db0c145514097800e01ac04b8a231886314c27182b905da2c6a04bc06b012e14c4512875f142d025e035833d012e1d7c5fe4097812e2ff40768a22851b07b400b40ed837220bc4168fdb18a633e41a18c5101da2f6204bc1b9105e1e1c04b4251944e0c144fc41fb820e05aa0dcc5530b59061e70a8b3e81530e2c014409384c2040c24b906e80f307b431840718c2e0432035cffb015201e4296800700d6007c27185530ade20cc3c98071012614b427185530ade20bc3e28b3d14b62b5c25f81fa80f301ac003801f00e21d7c03c40939b9a2de203cc52d09c6154c2b7882f1fce17c2038c00700d614b403880790126007c271828c8127001c128801e80f301c4003806b003e14b42a984e30ae220c43cd807917ee001c2d581b880e3001c035801f012614b42a984e3192e2f3c23c8c9b0e7601c2049c52d0126061c12884e30a5a0a3652d92b5160509462d58ae302de296a0c3c0930aa6138c2b888310f3601e40c38bf680f3047403c41878b561952049c2510ebe154c2718571105e3f9c64d8bcf06761d2431f847f00e301c45fb92b5158901c62a984e30ae220b47f08ac50372367c059800e80d7001c0498071148601ac5bc407180e2061c51c8a0f0aa617941464187830e1d7c191428d8ebe29120c3c787105e167c64540938a5a10e427185530ade20cc3c98b4100da290c04980d681533d740548007003e14b4182832b10661e4c5348dcd14b102a614680070152007c195882d1fb633e44198793101e20bc29683050aae061c54283071559061e39d801f060a061c00780b321aa29620c3c305030e29d2146c75f0151077638f84b8815314b4003801f060a138c31d80a90065061e1468ac08153001c00f852d0aae138c2b8882d1fb633e418281dd150e16ac0f3836f04a220bc7f3882d101e0d1c2968ac314f60cec3a4863f000a120c1098099001e02a405981c90cf6061c55641dd8a5a007c27181dc867b001c0ad41c5838a20b2183c739082a19fc3ab918f08a612c41838778860b0dac0fd42a38e36162a0dccac51762322c0b7c36703f5057e5ad833115462f642ac835d054505260368400800f15ac003817e80f301b41728148800f001c62980071546001c03c8c4d022f032c61b40d194c2338c19e815f1536039c38283a6817f27e46cb8a78812f288c6cb8bbe80f3001c62980070ebe155c03c882d1fc2008435080bf043a034455190a9012d03464168007017e2a8c1278620812f2f6c4b781b9169901e6233857280d702542969029012e141c3d1880b085a192c64b4007800e16bc30d4007800e20bc404852d00d601e404a864b23522ab203cc021000e29a2035c58d1582001e2b5817f0b1a008405f85690a5a087400388330f2620bc404806b012a373432591a9164901ae419879316ce02f486a8ad6800f15644198793105e2024416880f1fc214b463589e516ea105484e80bd230a115404a830502de03442f6842d00f2045c089806b0d1a1eec0034569905a02fc2f7882d1fc2156485485690a5a171a2f7c38b071a42b22c6c52d0b1a15ac0bf8625105e3f9c3af80210bdd18ee2ab8a69104e2b0a312c56b0c4a05fa318c371218518963af882f1fce00842f880bf105a3f84111824f1fc215648548021071642b45f185e5169d18861c590ac8b1b34ec2ac858c8c3714b42c6c58d0ae518561af8ac48c17000405445f1993646ac5bc45ef958646ac5344147828e0bac87945d99fee292a2e1c5c316a5171e5fb8d5517c115a64168fe10ad1170e6aa8b4e8b5f156469d45ab85de00a2277c5ab002d0c8e64f809716f502fe2778b8f09de3fec19180bf18a5119e2978c50817f10f42b58467186a48ec05f45558a62288a191c32309de314a191cffb09de0c8c297843d0aa902fe0648a99017e0e3476d432389de177455384ef064515563af8c3889df16bc27780210aaa2ecc5a387e1173516be2778555004214b42ab8573105e3f9c5d791ab1689155627780210b86155469d882d1fc2216c2d745c38a5a177453191b7155d16362aa8557156115a68548bf28a9713ac549451b8a96107a25fc64b012a) (ReplayFast.packedGroup 6 0x57e5e0881d18ad04be09790068297180c87e414586ae18f209dcff7155904be7f184d88137026c0b540a9817a05ca03cc0590d2100860ac8078800715ac0bf800304de02a401040038006003a056c56b05fd025e1b881bb08e101a60de847080073fec001812f0a5e3d7403484e309d6007c04b827308024a5a04bc097015a040c3e385b5182902b62da822c812f152c22e820280d33d747fa812f0a5e000c1378021049e01a42ac8571105a20bc7f3809705de42b412782ef04c205541a18b79255a1b941d3821f0916058c19481ed002e04ec1f38a82812f04bc03480970a5e4ad45fb40978a5e4ad42da8be080d33d74034826105de091c562800304de0084127806905de09847ae8ff502aa04bc29783430ad6155c2b8882f1fce29a495686e5043e122c0f6801723462a0c24d86b7085901a6562806908fa04bc297826f0aae15c44178fe714d223a4543833f255a0d941388aad232632cc2e086450d120f82034cac51eba153c097852f0686000c137802108421a842ab8571105e20cc4188fe7100a1e6c04b8ab514d223a455c8a87067e4ab41b282710dca464c659863f0c8a19ec2f58715015a0e4c4238145152601bc0a580e7090a05ac1f88089098201a20a5cf3902950516127836f08ba1b4430f861d08d904be001875f1eba04bc27184e9028a007c2008c7a825f000c0978f5d02be09bc010857505de093c3af882d215a326a0afc75f02be31ec081833d003e1f1c0a287c7031611147f08c2b105a0caa0c5cbf907ba2f8a0afc52b09d21d7c95a8bf90b6a31b20a2c4eb185504be00181238ebe2b0a001c003001d012602481cd0fd606c207ec02d033101162cc859b04a1008e5918b4101962962001c0030ad605e40bf834307161d947fa81030e0a10dc10440038ad605fc1c6826f004204bc2b58003143a12040f6826106de0d0c8a481791fea1d942a682ef008a469c09180fd00462214121412f871a15ac022815b0e5a04a492584f704de00841b7817901fa0d2c0db4045871a01147ae80fd84de00842b5800302aa3fd4843813b016604bc07e413b86de0d0c17789db051a18c2097d25904e6070c2ac836b089d03f67fa826f00420dbc07e823721fe16642fd81a7083a4aac2ba882d1fb604ec0978a5282773f8482b92b081fb3fd42b587650a9a02cc137802106de0d0c1c580fd04820c840c58edf234e0dfc149813b19760744201862882774aac2ba882d1fc23f6c591812f21522fc4581412f94b6176452b40fd816619ec11d8fcb1eca15d4416880f255603f422b85031682415c2468a4a8247062c8d38191037e041a07ec575105a3f6c7f08c570a5603f41e6849c81fb2ac42468a80808b15ac3b2826f00420dbc1a180450a2219ac07e838b1dad01162b58765000609bc010836f06861c0c37e804504c20bbc0bc8a1d166e0dfc0f782cb02460b0a022c38b0ad61d9437e870304de00841b781791fea069c022818f027604bc306413ba2c6090c0df8356825f15ac137802106de28743b286fd0e061d3400183432026220c23483c909ae13741ff8643083a08e413a832d08322c8c1439021011204bc32980bd14b104be09d815f025e3c1209dc13b026a3bec7808ef91b663bca022c56b0eca1c0c137802106de05e47fa81a7143a1bf42a6800306860874088914524420c841ab839f08aa0dfc2f081bf01ce011412184670cf6107495581c30aea20b4418880f0f3605145918edd206613f41ec84a909760ffc209845708a6033c1e288010eea06d475b8ead1b663ad210fc2610c62000414b40eda52603b4147821f04a911e6286919688db0d5c8a04467848608fc2fa835688ab0a34874418fa1d20c840f6837f031d10b627b8f84869740dc1a5824287cf1adc819438f871a3d921a5c23f203640642ff8356844311b472e4021804208841b64115950a045452e4221844210b219ec34b193508862718367239232fa04bca87012e2b12104c1a7053503e6758822080d71084035402181f211547fd836d04120db41f380070ebe00842ac920f0f523f843c3882d0bba14bc195838f003230bc200833c871f0e3c60b840182061f1a1f3c36d0ebe0f9c2334209806615ac0bc82090ab2119c281852b080211e4341857888f348ec62d4467a4a608b42da82728407001c26e92590406152a22ac36d085b2b1420bc43d1559105620a8c5887cf14bc29583e7082b006463f407b80f6005a200cc55003231e21f3c52f0a5631621f0c7190b150e5e271839686db0db45bf4397872e47121b6c36d1ff50e5e3d384c286db15ac0bc83970ebe29d45d7852f07c21d7c5d7852f0ab20f9c5c3826105de0db4416888105064ab48f58b9c86db0db46498bb087cf14bc05b43e1968a10e41828bb0877314bc2958b9e872f2eb453a8bb106d3032c5cb42038a8e0ea42379191238e0da437f80910b61080610182010891054e244850902a6105c8314215842a31ba1c7cb65239e28b21a5c09717e90cf652291cf16f50cae275857486230c8c74d430f86220c3a191c3e703a50c1e74e8f4f07c23a52180c041076d0bd6030812685af0b5c17a813f0282394a17acf1702763a9a16bcfa71e1a04f474441e5a49a079477a81371c950af6336870105650ae6177826124ea188c50585f705e90996180888282e305c47f087e31dc5094633585c4841f)))) (q (q (q (ReplayFast.packedGroup 6 0x47c582415188e20fba0a4c29d04c20bda0a1c3191f3104fe2a181dc82470bb41728bd0823f0bb41718afe822b176c1fd4113972e19fc5d840f999762c1207ac35f113503ce2378477021903c601e887c81cf13240fa8526811b0cd41af855d05da101c04691fd084a039c7e8405b80b608840a0813f1c91016e72c8f31027a3bda013c38d004e18fc193831502aa0dbc67681790b0e1d8c018800900b60904078901900520e8a078c38d02aa4a7450c403180620a041938315004e18fc8ab406986e21c9c03440e78c5e1b542e082a28007000c1f240d580062f22068c003184902a631f8663004e02a205bc0eb06ae091205ac73d0e7e007204dc35d06f21f8c3f28fe11fce401c0af8c6c80d70c440d88fbf03a5019e14f80d080a3000c59a404f8d5618b2019c1ab1585007e1af8382801f000c03340078abe16ea001cf5d0006001c53d856b2462001c001800f0066007c003800317721d7c5e640338a5e16d45e0401f801e001c0018a7b000e000c5e580cb1781003e0038003179d001e22f80331ff6001c00f824f001e08cc2a7800314d20d1c0d1805114b100ce003800f003e3fec027852f0066093c11983470a9e000c0d1818b0b6a0144591404f9ff6013c091801e80a30e2c95d404f803e3fec019836b0ebe155c6368b71167d007e0198557001e013c3a0852f00a20cec03584e309d6007c21c809b016a15cc4178fe70e8e1b948c8817314bd02d62d192c514c9026e03584e30872003c00f84eb009e0cec29780330aae16d404d80b5016e2fcc60982e104be03c205bc52f258a02dc2e140b58066013c29785b500d6138c21c80b481373fec03584e30872003c00f804f0a5e0d1c0198557000e035404d902681ab14bc2da80b580a2315429785b50aae4b1406a406b809e0cec028852f1ff600cc2ab800f000e15c4138882d105e18fc7ed8fe7035a1d1c37786e901ce03cc035811501f20522035c5570ae220b47ed8fe10e7201ac0a8836b1b822fc463291b10eb2062405a81130bd618bc0a940f381ce001c0078ffb009e0cec01982710c7e06b42ab852f0ae220bc7f3882d1fc203d424f811481cf013c19d8033000e003c7fd82710c7e06b402885570a5e15c44168347001e001c073836b1b820c1400f809b18ad039e53492c51581013e019804f01cd03c60a1844481cf155c5608c6906d602f42278b38809f03cc08f84e3003e10e401980e709d6003c078854b150e29a4170825f02760cdc447804e81e3003c0658be116c603c460a41438fa2013a073c0f3023e3fec00784e3003e10e427584dd0066001c0b7854b158629a455683a90f8e464433f80e70dca2964175806d037e1f343e987d51fb61e4c432879d0eae474c35281430e2a022431f81110a2e40820b7c3470196026c5b18c1516461f343e3919101ce07420a4cac106ca052208fc11f00662b041b581499b8231a208fc11f0aea20b47ed803301f215d44168fe1019611145f0411f81e615ac0a48765000e003c0198ffb068e15d4416811f01373f6c7f0854f17e231948d887590166044433d8715166e184c01284ff01350526019801f073a2b0c019801f073a047e52c857510621e6c26083910a7503ce07984e918ee13a401992590196315a07cc13b150d03ce07c8033156a155c0798a5881f300cc1b58dc118ae155c0798b2281ab155c5af80f3159d013e3e3827b232100ce01980f9009e014463e8ac5067614bc0078c6f0ab602f441788331fce1e4c3a386e52322035461640f98a5e2b141cb8c6e806700cc605875f193503c68c887c7066e0b8412f84450dca143a019c03301e2007c5628007001e02b42ac80f908de2de46378337017a2d0417590d502920654227878f09ba4a5c18187cf04f21d2a07cc55918fa03cc5a040f1958a138c2ba88310f3620b47f0811b238a180459240ad814a0a6433880048153079c1b8856d01d609340f383710ada08240de860b01e2084a024c24d03d1001e024800714e901260038417158a001e7ae80ad000e01241b58baf0a5e02a45cb40499762001e0248439003e165c7f0882d0f523f9c00380ad045a03e400c832b023e14bc0c592ad0b12305208fc5971fc220b407c801918d903e664d855b18dd012611c8003015a078407c8bcd0a5e012207cc59703c2047c00c8fe1105a13843d587830f361eb43e580bb06ce1564271816f0236140429784b70c0203e45bb41e182de14bc64d40f983c203e211cc4a90b2e02ec7f0882d045a09442b5800f08620df411c90a709f63bb2116c0ad04e608b41dc85b517220db40288b98845b02b4139843d04761054297822d24a508ee2cb8fe1105a08ea139c27306da2ecc0288ba084e7165c7f0882d047631fc2ad8c5a84ab17ac2d340ad815a09461288a7504aa094420b4255958a09461288bad04aa09441b4425597620946128843d247631a2128cc970b2e1eb43c280bb0ab21774281877f18dd091e1a882a5201508ee2ac8282847311748538574846f024422e844a834743d40d1816a841309343154203865e0b9c1ba41d18dca06fa0e1c4950a4d06fe19b819505d609f2024c003060a29ea016c02d009106e61b891ba836b0d0c15c418f849a063a0d8c4dd0645055e0ab81b88333141408540f38a5603ca0cbc1570555063e18b842883172d8c2da8b7882e72a5454b81971521) (ReplayFast.packedGroup 6 0xa1e0aa81e706e20d442b683d28297003c119854502aa159c07991e506c60b0c34a408383ce46348054011801e0be41b881e70492020c06d90e1002244e420d829d051e00da041c00f06e201dc168832504ce01c4041814b04fa18a4128c58504a2003a13ec5a9001d020e007856709da020a0b9c17505f205540f3837106a215b48bd827902e601dc168832500e209f490582f9001e1614839816e84fb003c0ba8351050e37cc7bc923d04f90a1e007914d0f82175c13ec3cf07a509ee23282fe84f308240758663097905ce00790e102ea051c17c837104f218a401b81730b06124c17f4173801e438406d817522f6079c0aa81731f8a0bd489c801302a603b4124885f0af6011a13cc00f21c2036c0ba917b06e2079c2798173227209e41244173801e0d442a281550ace03cc1cc817284f3003c17a8587051505d60ba800e83970a6417d81cb03ae39b2102c06b1ab202020bfcf79040a01aa028c00910f9003e0bf800f00a109d603585cd017d09c602e905c83e34a3409240d596362d043088b2280a301441c680d5071613320f5c61f0d7a1ac40f8818c82f309d473d41139ace05e2019c11303d5000e001803284bf380c70382751995031e2c180c682e30d740b8425d86b609c20dbc08504b905360db825e806b00d4423902f0f6a053414340b981723ec4747827d1f5502e613c80b904f63ee213cce9504f23a6a127c2f905ee093c00b81f1003a1c9443f42cb8b320b2c009905a86073f0c09e8f111e261a8c78a414982920be217fcf931d060a0c7ce42ef8b0a01aa175d2a11fc21f8c1bd8ee305da2b52173c3d7206e0b4a172ca4d14ae294c8d28a5a85c745c42c791431e950b862b384a70a260b3a042c0850a4d0b6e0178b308597166c1d8841e83132c6c59f8b4115aa0624582407183ce0dc43de80708573161c03542b185ee047c77242ab82c6016a151c0a502ed0a7e3708728810714fc23791890106149a017c02f15fd0a66015858705310a762b3886c8533003c06a91191e85050e15d90ca811f023c0a18f97096a3ea20a1c4ad02850a5e035804100b505e615681788527054c24880c6851f116c855428d86a617cc6f940578a7e015a143c3d90c7102e61f480b885070fac05c428189ca02e213ec3e3017109ee1ef80b884f30f6c05c427587da02e2101d059040502a612680a8842f085c76f4191842e0642107c32f041d063605a818c84e71744180427185d242820b7c13902dd098e0a980c709e213b41d941b7836e12b42558f2a84bf3c940db84af1f05097628d852684a3161c0a9405584a201545234251817602f456e406f80de02e2127c12104c506ce7998fa5026e3a1a099c4790a16112c26a84190c8d016e02d81328263181c03181b280b704c402d423b8f6e39620cac0b9028e0be40ca42158a42147426584c705b5044e0898681042904ce02d84a3026604dc72640bf817e01aa09cc139041b0504106422d8c1208b4099813d1cb508e630385fb018d08b67878efd026e393a035c06b082202e2110ce81039a3d9a098c1310b4104e674d81391cb504564488115076d085e2a1800e840740dc87e823e83f70efc05c41f589be02e2091c2170121047e091811e83df1ac412141df8d7a1122039c0730171054e20781530171057603082d8818f102c06380b881db03b405c4083810605720e9c34d03f507161c083850659064e010830c82c30d7c04587e31fb60ba41b9856507aa1d641c481110e2a14a42a440d18c961a9205ccc2d038a2fec0e98a1b066602e46138fd5182902e60e28bfb03a6286c1998c2d01a22a4c2b281930b762e2c0ef8b570eba19a4615853d182a058411180890f523f8405c87e305622eea0efc1c503ea2fea0e9cc15185a0e6c5498c2d038a2fec0c98019025e2e2c1198b56838b03440e28763184d05866168a9302c2452c11141c581a207143b08c2a838b2a4c61680d124762e2c0e982270389074e0688b570fda07160ba8a1a8327064c60780d106ba0dcc01b81ef184e405c0c08a1b185605541aa8c2d24762e2c0e98b5703ce1ef458881c5028e01b42c38e8283a715941ae81f30662192c26c81d31fca218c3f280b30cf61f1489f81df03f107be6168c0f01a207bc3ae8c2a83eb04bc60a41ef931a0f0c29c419397ae064c2b18c1483c30afc02f81e1038d06261af818883d30edc96983b483c340443c682bf00be2f7c303860502a6049407184d10ace03420dfc24b068a46047af85cd037d074e1b9801f8d42007a001c1d3000607840f486f102ea290419c8bbd0f3e05f67f0817d193507a60f0800303d205d451841e1891e0d740e981ef01161f8c7f081e083df074c378848f06ba07bc7f087e304062cfa0f7d09d18d907a663d81d30a7a365c3cf8fe118fa00cc1b581e1a13a315a0e9c1d303c21d8c00141e1979600cc5e080cb179d074e2478033179a0cd404d41d18aca064a042c085065907261269040837f282c0e441ab83562cfa0d8c59d25c106b605a81ee81ab0354175805083572ca43788aee8347068c0d58f19026e39920d5c139028239520d1cf1d1e9a04d473441959f263e541ef8e8283170d4412e407d80fa005a0c4c331089a0dda0bcc66b087505ce84f8218817f188c05f862882df3cbc74181371f35057e0158f71246a39c20a9c3071e9e0fb41f18fba823f)) (q (ReplayFast.packedGroup 6 0x49042a440e181522ffc6378aad017e31b41e18b97066a09dc5f0856502aa0d7c4d686a10a6a066c5e0804916462d8c1768e5f0b2a03d48fe86ed0dce191412a40c7846a05ba018c0d301ba00c420480f309a211dc0ba90c101521a6c01982d68063032406980dd006213540ba805b031e00e4819403187920fdc01880c72092476a018c3c9006202a440b85f907ee02640d98175209243ec09280e1003606f4053822b038a08041cf81cb20ee04aa0ded15b01c906ce0ba860f206506be13980e680af11d402b41ab839209148ec83130156039a076c0ed21ce03ca0d4c06b0016054a0d2c4511dc9068e1748bfc81e3024402b40e986ba1852014c0b901e2054a013c72d0bfa1ca437082d0800b0324002834506de009c12581e701d200a47af91808053079c125836f00523d7c13f4005868a032412581e71cf208446ba83450496079c1088001000a18fc1b78fff005104ae0858055025606ac7654199875603920cac2f908e20bda0c7c46f0211062e005887d02a5014613582ad0249002e005805120c9002e0bf85c9006e11bc06e80c704be149c16583b706020024005417f90b20ecc1da8599034a054a0b0c0a90c51051614081fb1f71015e00e80eb0289002e063805704be002c0d7415780ce0564804414b93fa2a8c1a08aac801f16cc007413f827e003a02bc057001d04c6098800e82870584007411da062003a08acf59001d043614a800e820314a400740f38436003a076cfe9001d039e8f3800e81cb43c400740dd8ace003a069c4f1001d031e29f800e817f1d7400740a98ec6003a04cc761001d023e22d800e810715fc007407d8afa003a038c545001d019e2a0800e80bf43f481b824280a717e4033404b863a003a01fc0db028600e403e4011801e159c87890450c310036007854502aa079c1a881750022003401f804b23ce45740c582a500a60dc4133832d0a3e03940a3800f1a4a330409e85851b85014e00781c705e204a42cc82ab0b0608e41db84f30775012e006801102ea0be413c804b094e0262025c35103ce012c01f815500220b3413c817505f200347e28549206e051c047404b82ea0d440aa8325063e45ec038403f801e00fc0698175002206ec21182f100c600540068059009613cc029403f801e004402f817503760bc41a891e70b0a013a006c00f002205d41a88545001a479c8ae818b007e020c0dd805f05e2013c278858303d20652041c00f007e0a9431b8477038e0b842cc85fb0b06098a01fc4a700c618da006c00f00220034004806300be034c07984ed059d0036006801102ea0d440aa82a501060934117800f015201c4243826908c606f4294810d007e0a343b3408386a2079c0418101033101c60f3817b00e20cb2054c1e70c0a071c1b882cd058e05ec038c001017d0036008817506a20554006801508ee037407d80db0152071c038815700020a1405fc1c10ecd02a600785670c0a181c26d404fa2f6016a008c01102ea0bcc13c835103ce013c12680bf21f6020c16f8011025243ec12682330aa2412406d917d01e6063c05440bf86a2016c11a817f22f64812027c175009e1d9a058c00f0ace15140aa82cf04e2149a054c00f0a8a05540328243025244542b385268133108c02c4077a0ba090a027c279009d014e2c18194809f013c008817505e6108c056805300b31524094872d011d014e007875d0a8a014c0ee8afb0151014e00785670e7615140aa80ed0a32086c95c80e700263fba027c00f002205d41798423015a0d443ae873b03e615140aa83bd009e014c28c80b107ea0ebc1f98f79197601642b383c908de149c82e8077022241248f3807f222a3e7c6268b210a66295a03bc2ab153d016617984230a9204a439682db00b206cc2f48f6e80a7003c027801102ea0bcc21181f300a617842cc85f90c060f1c2a481290b0a016602d8561036632ec0d1802f0b7e3cd47458f6f023a0aa2029c00f0eba0adc03b800e809f003c008817505e6108c056875d009e014c136827a80a7003c02782f308461d742fc827a809f003c1a885191a3e0452008c00f0022055c1b8815503ce05ec056875d06a2013c02991e7054a018402c84990492082c13282b30132161c1494053801e0dc40aa81e7002205ec02782c902ae02b43ae854500a60adc0ee82650bf2092489c85850153086c28c8587017d014e0278011015a05d40a382f902ae05540f3837106a215b404c8d1f057a06a4007875d22f60a34054858300a613cc17f40a9801e161c007806b02a604545ef82f48133003c28c80778b0e0bba027c00f02ea0be4008875d00ee0c2402785870b0a0a5a027c00f00221d740ba82f900ee0c240a383510e7605540f383710ada0a840f9804f00e20af40d48099051a08642f082c30c7e152465d82e502363c847998e591e3216fc15440998296013e0ba82f9001e0d448f3858505550046007837102ea0d440f3801123ce026417c828704120934054804f047e084c06290051ef20aac02e80c6850f05d43b342798b0a003a076c40d01d908d62c3800e82e70ae4007414b82ea45ea04fc3c1088e3352008c15503ce0dc41a8856d02ea004404f82790ecd00460ba82f906e20d440aa801100e2438419282d0802305d417c817302aa0d4411980a50022020c11a814b01f60a1c03b82f504fa18a4128c251001d) (ReplayFast.packedGroup 6 0x3564038917b017e05541d483ab079603c436d810b053632ec07c812d01362962041c2350d9602840358435000e08cc6ac807102d245ec0398b37017e012400b815301060ea41d581b3206e40ec2d2925b000a06740a4814701f2023e0618a58810701c40aa85d508ee0f42039c071046a1b1413c86cb02a609c402e90d10895015611a82f702dd001e04180a902ee024405f8073019208d400380550a92023c06980a50cd245740cc80e500820164158409181062d040418049012201242dc8ae0812312cc528408f84a63b6a041c0c9046a073c28a4073819208d40418073039e3912041c0c900aa08d40378e4480db0bdc08f812900da08ea003cb0514b22b8459f8335000d00e611a906f0071011e02383ba80f700f403d406798de04bc562405980ce1644225849b02661c9c28b404586e240ec81e82030642081a00ecb4105da302a00ad03702621352008c0491f2a06947d0400f8bf602d41b8824523b202dc19084750e4a0b5424d8245064e0c4c19086bd0152020c0db819b002100160078279000a007402c808f0286054c2e8828b0c46282c022809d0bce0bdc0488d590532088400a803281230bdc90580c9054640ca02cc23504f2003c0a98629003b003c13c82350286054c00e803f0bee1af402c808181e6012c7db847880b309e400e800f0092056c0fd805905023a5a02cc01d00e500fe11a815322be050a00ec279001e08d40a9861d028617440408435075a09f400280bf0d96499c00e803985f2010a018c11f05ee016200ec01d0122019c358807d0c7a069c41f926502c60422002c0a9000a028c13c800f011e050c1d6809f0286174403a8031071a00fa018c1430ba2282c09481b5080a0712002c0a304f2003c0478143075a027c2e8803907160e3403a828b1416072c6ac800508560d8c01840a382c2027e0078250813b011417b82f91b6e096412d81e706e209840bd8766808b01b4047809d008a051c73d825904b6333466587bc813b047c0368045811e3a0a021c1471ee500fe0a6815a807301d426b401584860dc4120832103da4014103400f82e602741d5800f002a00e4021808f00ce00fc00e811d0832112c31a83a907ea107412d8179011e019c225863f019a0eac05a80a7094e067c4268289045900fe0b9800f002a00e40218607197601140b9809d001e005401c80430c0e32ec04f83cb075a06841e386030146037c03e83a9087e1d3401f847a81bf05dc05383511be5028e00a8766813b05cc0078015014600e62fc83f7037900560078173011e00541fb81de802b003c0b98039075602041e3860700290206033801d083208da00ac173015200e40218cbb05f235ac1d483ab001e02fc38483ad011e019c04e850b0b2200541e58080813b05cc0548039008632ec17b82f904c20ea41d5800f017e1c241d684330122180c1e5809d00360bd40ca820706360324043409d99760be4040c19d02ed00fe17b80e301be0c3c0a4403982e6003c02180e524f6039404786c502cd003e0b980810072003c04e8043011e0454129827900d60ea41d58435088603ac07891350c06181c1e580bf1976027c38482f705f20dc40ca803f029249941a68e610491045613c8081001e02740b9808f00d60eac22186d101d63d6c102408182e6010c04e800f0072096c08a80d3206e020208ac173011e003c021809d007201ac21a83ab2262019c053903700c63d6c0d990d1166e05da053c25b010101161c380808073003c021841c801f02740218173011e17e41fb83fd001e01142e68115083605d41c5838d014e072c01c812a808b019c022400f82e60fdc2fc809d0086023c033800f008b00742bb86570c45003e1fe83f7011e173c2e6861f001e045409f825b039601148e8810ba53a058c0b48148808b023c1fe85cf0b9a187c00783f7022a04fc12d81cb08360f240cd82f7002e13fc3b38163008a042a0cdc0a102ed04fe20d903700c6129c230813f0072096c095413f802e13fc133876702c6085c085409d808605cc0478067013a066c2fc8459022a15dc2928523003a187c09f81c100c63d6c88e81bf0ecd07060e081c587160e340e541c1827e187c3b3419b813a05cc051c08f0335027e04f81d506c207346c4409d80ce05cc04780a3013a0fd41d583f7086a06cc021903702bd06ce06e8bdf079202d4277411d80ce007422c92c0808706cc0b9811d0086139c6ac915d1a4d06ce0b9808f023a09e4208411d811e019c2fc83f70ba6007420c857704ae0472021c279036605cc047806700d6010c1d583ad1ef235646ae8f651e4e36ac23c85910a160e5400e83cb03a605da0d9c17304f2023c0358043071d069e00e842f034d05ce13c81c1036605ca0e0c5f90c4e174c11a83a5208a13e20d9d161046a06cc0e085df1ef24434793906f071a05da0e0d04502bd06ce11a80731cf504360868f86833709e4035418f816a0eac01b4179a3720a640eb81d91cfd050e20480b881fb16fc07e412b83ca078416f410d82f23e1200ac067016a40ec00e8015083248fa07ac2351ee5038660580cb17fd02360658c9a809302a405f89ad18da31bc5ff835f009228ac2c08b2305da385404684070fca317c0868c56809302fc63680a917fe0cd46378aad04ee2f840aa835f07862e5c0708c5702862f0413c807d00922c8c70a82eb0fc6))) (q (q (ReplayFast.packedGroup 6 0x43b3401b80fa3f5c00d4019800200145608021200e3f843f18e1500490016000800500762b040118a3b0042325c00c8099192900ee0bb8023800200140ba8c06800b00140ba8a8b000a05d4070400582ee00ec4fe800514d21fb404c8ac2800b0264000803b155a2b1433f80050192073c1ac400580762b14561814b068a2ab44fe824b202a224c7fb8757150e1c542d58a7b01ee03bc55a906d0dca412c0028022807700fc01d80cb017a290c02280990085011600080c900660d62021cc9b068a092c80a878f21aa008a01dc03f145631bc91d8b970132089c01d403f8086026401f40438196290c5bc87ed013200ea01fcc6d14561fb45b1403d80fa011a01cc15500710066000822300321ea45d68787044e38645b9403b98da023456140398f7a003201bcde3254100c61a782610e7601a43de91490062064201ac0d5004900c605f8112805f172c01a402d800209d2015c32f04b900a60ed80fc804f000403a402580022ce2010c04918d10056000825a8027000412c401182b20212007c1770012040c17980c6801308d4116400782221c5425781010a91000e0d18bbe800302a40bb80030092003c000823506aa0d3400382790352419405c814502fe09cc0768548800f003c0008009000d000e0078001000e000c004c279001208d40d4818b0286411402e86cb03dd000e000800f046a09e40d49065017200a40d74001801e01c400380250002093400182f705f20d3413080130022034c00a4013804a000c17c834d000e0bdc1b8815504c2452400780128023000c17b82f904c20d340038001049a009400780710022005681d903d040e00dc17a4011804a000c17c834d000e0004126800f046a0f1c36586c50d7201ac6ac801122f644c40a492a50bb6093a008c007000209346ac800305f20d34007826f05ee0a84038821d046a039c83781d301fe0eec0c981ed0b6e148c0438231199a360c016802a80070094008801501a6031c0128011002a034c11a80010d9601ac35c83c7079202fc06e800706e201c40aa84c7099e08a401082c5004e0cb42b681ad0bb60ebc10f814700063742013c001000e05540388011004a005406e83c9046a1ae426384cf04520084118834d02d2020a010c37105a60924192801ba0ba149a00ac00706e240dc00a92f702ba07f41734015a06e001c1b881511fda180c14f4011804a08d408f801101a61b4c2a4806d005e3e8a008c2350022421c737816e8023047c11a80110252013c54f4011804a047c0038001049a003c11a83c9153e07c402740018002047c00a80f48003001c0388025003600540aa82350042037401884c700020c5c0b480110a4d00060138031058a001c01280150036008409084c700e20f1c06980dd06e202fc0078155046a06dc39e8329000202d430f806b02f20ebc93385d7043e091c0a38188806300c4003801506e208d485a80428063009c0128007002a006c01083c701a60f5c2628031046a013c819403181a603740388155000e08d4062905d016208f40f580b50da2175c0354027800e009400a801b0042034c1b8802707ae13147f68321064a02c411f4027800e009400a801b004203741b8800f00e20554169815103720c9426381c30931008681b903d05b206e200dc015004a001c03083cb00c60f2402f803106e2009c0a84015804a003c0aa800705ee0be41b8834d04c2452400a8013802601841e583c9012e107c026401585ee0be41a6800700e208d400a81d31b42008200ac007001e009417b82f9069a006c069837121a200e40f68021047e147c15f82c1002900e68688025000e003c17b82f9069a006c1e3807106e205541309149046a041c20f827900fa18dc055803b226200e40a4401b86e2006c02240398c3e1b6c05b401b80e24bdc0a781271f8a0afc11f801b02d6079c05540379f8a2c7a018c54905ee047c09487b71e45009601b800f000e08d413c80310286054c1b886cb0d62014c01e8593004a06ec032920b245200e201ece79007a40ca012c007001e00dc13c803106e208d40a986cb0d62014c0a18593004a06ac02d908700f600fa012c007004a03ec0f684270071014e97b814f00f23f140d5404d80fa01c40aa81b1031900fe83782f8806f08d4069815301a603740388155000e1b2c30e861f0d7a1ac405a80530a4e134c0258079009a01da007c007006e015406e807102aa08d401f80d3001e2f7c0a9806b031e0eac09180530a4e1104008c2712065003e02a8235007e034c06e8007006e01c40aa861d0c3e1af435880b500a6149c0078143075a0042029c51d00ad004602a80dd02aa08d40ab844109a6401402c8010807f09e4003803700aa08d403986bd0d62014c01f81430bee0202039c2350219003e06980dd000e09c41fb8243094e11840074055800e08cc01b854900aa08d440c405594b22c141ae82ea806f01f413c8036802308d417b811f002100de0038073166e01c411a803700aa074c17c8083828e2a7a02ac03701061ae4362823508921b2c0308073000e018c0fe808f0466356402a408f800e0b748d1811e80ab08d40af8054810708d4365815280ab01240478b04806f08d43658153010608d4365806b086a001c35c807300e20554030806303fa02442ea803700aa0dc410a82e28123020c03182350d9601ac21a80070466) (ReplayFast.packedGroup 5 0x2a8c00489fd000e0554002873b01d22b140018a690f7a29d42dc8aac801300140749016800300141ae800900320604003837302ee00040be87e3030d002600c811718a5001e0028009000e2efc197926b0fc63f848038c36800f0014004835d0032405c0038a430c2228aa003c00700120014006800b179e2ec40158c6e8017006491d8611172d0026002801914f60cbc5628fd51559001e0028007154629a40748002800f00140038b5b025e30da003c00506ba000c5bc800506ba000c00c861116c5000e00c800506623b8c32580950fca1f9c3e288090f2621940fb81f9021e035c06886a9030a0c2c0f185bd0506076c2f1922f108e00bc81787b5094a036401486eb041d000600283730006152439d8001000e0dec3f187e71fc21e4c00980f5001204440058c650072019c5bc4009801e0a44153808903ea034c004400f856609e411a802c8017006400580c11761002e01982ae800f0014176803480071cec002801906e6046c01b855f05da05c400e8ad5247600e45704001800a0dcc00780450032000c0038001025200141b9854902220e8428c809301d2002c53d8ac5065e022c2ae83f90fca29d4404800d14d2192c04a810e8017006400283d50abe2f3c0b8923b169200e45bf4003800e0004094800506e615240888aa3008e00dc28c80930005000613c800108de14640224001800a0dcc00c8235000e0004025800b0ba2009a005c235000a0dcc00c800702a60006007815500e24584030800b099e131c1e38023002239ec000803b0086004c0924001894200042eb8633004a00840288348802301c40aa802300c2006c0088f4522f601fc18140119d7200540088141153d005675c813d1d52033c764401180c201c40b2804101b645f400b82b505760042007c73b0041001e11a800506e6001c01e8279002a15246a2800902c63aac0678ecf016211bc007401584f208d409c8014807b001c0028373026a00f400a8548807b001c09b806f046a006406981550012336c702816300823ae4058851d007a17442eb91f31f85001e11a80071cb5011e002835d0032314419a810506f22d6c3f180391fc22e3c05d816c808b00141b98020801f14640104007800e0464002835d244608d413c8373199a336c0098be0800f08d413c8155000a00641b98aa31d360024666816f0272336c0b181650fe20dec3b98e3b0fca02cc04a8fe714d211ac56185190566003c00381ff21ca14da00ac00500320dec01b87e3155a3f6c0578ac48027004c01c8014802301f40084001800245b2019c0010065010e03e8196807f01f46a0403b80fa4792012c0010ced008e03e85268043)) (q (ReplayFast.packedGroup 3 0xbf444b8a690f9602b41128a748007011400080190012001c91d80cb000602b45cb4007846a09e4002835d008a000463780072446030c05280ad0282032475c4009846a09e4002835d022200246379223041a030a004c11104f201140aa8001000a00641b9923b01962e5c05681d102362d8c5f0854909b2007c1b887e3007e11bc01882f8800f00145bc812f18dd000e00c80050aca032c0b88b62800300140008003000e2f640c180bd186d001e00c80030002001c5fb861117c1001e00180050306074405e8c6e8007001400c8001150e3f343f18fdb02762b12000c005003200045518003158603a40c040038002) (ReplayFast.packedGroup 0 0xa0dcc0bb8001003200140228003155a2b147ea80af08e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26676 : (runProg 6 (evenMask 217) (s26676,get4 s26676 0) p26676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h40 h60 h64 h68 h72 h76 h79 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1127,(R (R Z5072 u79 79) u127 127),Z1127,Z1127⟩,⟨Z1856,(R (R Z5735 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z6596,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,(R (R Z5250 u79 79) u103 103),Z1336,Z1336⟩,⟨Z2150,(R (R Z5854 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2796,(R (R Z6825 u24 24) u68 68),Z2796,Z2796⟩⟩,⟨⟨Z503,(R Z4260 u84 84),Z503,Z503⟩,⟨(R u29 Z1472 29),(R Z5361 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),Z6096,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,Z7182,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4546,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5524 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u128 Z2478 128),(R Z6418 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3331,(R Z7653 u24 24),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1169 u24 24),Z5161,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,(R Z5773 u127 127),Z1924,Z1924⟩,⟨(R Z2675 u124 124),Z6644,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z291,(R (R Z3963 u60 60) u124 124),Z291,Z291⟩,⟨Z1360,(R Z5281 u79 79),Z1360,Z1360⟩,⟨Z2185,(R Z5922 u40 40),Z2185,Z2185⟩,⟨Z2840,(R (R Z6859 u40 40) u68 68),Z2840,Z2840⟩⟩,⟨⟨Z554,(R (R Z4312 u84 84) u127 127),Z554,Z554⟩,⟨(R u93 Z1493 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z6188 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3021 u60 60),Z7321,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z929,(R (R Z4611 u60 60) u124 124),Z929,Z929⟩,⟨Z1712,(R Z5571 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R Z6464 u24 24) u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,(R Z7708 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,(R (R Z5190 u60 60) u124 124),Z1196,Z1196⟩,⟨Z1968,Z5803,Z1968,Z1968⟩,⟨Z2736,(R (R Z6736 u24 24) u68 68),Z2736,Z2736⟩⟩,⟨⟨Z320,(R (R Z4191 u79 79) u84 84),Z320,Z320⟩,⟨Z1395,(R (R (R Z5307 u60 60) u79 79) u124 124),Z1395,Z1395⟩,⟨Z2224,(R Z5988 u68 68),Z2224,Z2224⟩,⟨Z2879,(R Z6984 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u12 Z585 12),(R Z4368 u127 127),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1510 29),(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z6254,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,Z7495,Z3158,Z3158⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4662 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1784,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6506,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,(R Z7797 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R Z5213 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2077 u103 103),(R Z5826 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2772,(R Z6793 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z446 65),(R Z4234 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1416 12),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2247,(R Z6020 u68 68),Z2247,Z2247⟩,⟨(R u113 Z2934 113),(R Z7114 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4439 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5482 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2396 45),Z6366,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3306 128),(R Z7567 u24 24),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4712 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1826,Z1826⟩,⟨Z2575,Z6541,Z2575,Z2575⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1135,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1135,Z1135⟩,⟨(R Z1866 u68 68),(R (R Z5750 u60 60) u124 124),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2628,(R Z6608 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1345,(R Z5259 u79 79),Z1345,Z1345⟩,⟨Z2158,(R (R Z5860 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2804,(R Z6835 u68 68),Z2804,Z2804⟩⟩,⟨⟨(R Z507 u76 76),(R Z4278 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),Z6128,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2993 u124 124),(R Z7240 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4560 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 Z1650 128),(R Z5531 u127 127),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2490 49),Z6428,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z7668 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1175,(R Z5166 u103 103),Z1175,Z1175⟩,⟨(R Z1945 u40 40),Z5784,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6664,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z295 u72 72),Z4152,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1370,(R (R Z5286 u79 79) u103 103),Z1370,Z1370⟩,⟨Z2189,(R Z5960 u68 68),Z2189,Z2189⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z6909 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4326,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6196,Z2329,Z2329⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7336 u24 24),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4624 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,(R Z5576 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R Z6472 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z7716,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,(R (R Z5195 u79 79) u84 84),Z1200,Z1200⟩,⟨Z1973,(R (R Z5808 u60 60) u124 124),Z1973,Z1973⟩,⟨Z2749,(R Z6748 u68 68),Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4198 u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1402,(R Z5314 u84 84),Z1402,Z1402⟩,⟨Z2231,(R Z5996 u68 68),Z2231,Z2231⟩,⟨(R u128 Z2883 128),(R Z7045 u40 40),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4390 u103 103),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),Z6272,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3182 u64 64),(R Z7506 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z988,Z4668,Z988,Z988⟩,⟨Z1800,(R (R Z5644 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2531 49),Z6514,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3536,(R Z7810 u40 40),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3843,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1293 93),(R (R (R Z5219 u60 60) u79 79) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z5832 u60 60) u103 103) u124 124),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2776,(R Z6799 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4241 u60 60) u79 79) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1425 12),(R Z5345 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2255 12),Z6040,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2953,Z7124,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z711 80),Z4455,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1568 29),Z5490,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6376,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z7576 u24 24),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,(R (R Z5695 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6552,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,Z5109,Z1142,Z1142⟩,⟨(R Z1870 u68 68),(R Z5762 u103 103),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2649 u60 60),(R Z6620 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z261 8),Z3881,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1349,(R Z5273 u79 79),Z1349,Z1349⟩,⟨Z2176,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2176,Z2176⟩,⟨Z2817,(R Z6841 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z512,(R Z4296 u84 84),Z512,Z512⟩,⟨(R u93 Z1485 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6144,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2997,(R Z7266 u40 40),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4580 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),Z6440,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3394,(R Z7680 u24 24),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,(R (R Z5175 u60 60) u124 124),Z1180,Z1180⟩,⟨Z1953,(R Z5790 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6690,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4176,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,(R (R (R Z5291 u79 79) u103 103) u127 127),Z1383,Z1383⟩,⟨Z2203,(R Z5968 u68 68),Z2203,Z2203⟩,⟨(R u128 Z2871 128),(R Z6951 u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4340 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1502 29),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z6212,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7346,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z957,(R (R (R Z4639 u60 60) u103 103) u124 124),Z957,Z957⟩,⟨Z1755,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6480 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,(R Z7741 u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1242,(R (R Z5199 u79 79) u84 84),Z1242,Z1242⟩,⟨Z1996,(R (R Z5814 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2755,(R Z6757 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4212 u79 79),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1407,(R Z5320 u84 84),Z1407,Z1407⟩,⟨Z2236,(R Z6004 u68 68),Z2236,Z2236⟩,⟨Z2889,Z7084,Z2889,Z2889⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4410 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z5448,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z6286,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3209,(R Z7523 u40 40),Z3209,Z3209⟩⟩,⟨⟨Z997,(R (R Z4698 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1813 u103 103),(R (R Z5660 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),Z6524,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3852,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1321,(R Z5229 u79 79),Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R (R Z5837 u103 103) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,(R (R Z6810 u40 40) u68 68),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z472 12),(R Z4246 u79 79),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5350 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2273,Z6060,Z2273,Z2273⟩,⟨Z2965,Z7154,Z2965,Z2965⟩⟩,⟨⟨(R Z747 u16 16),(R Z4482 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6388,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3317,(R Z7606 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z4728 u60 60) u124 124) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1844 u40 40),(R Z5701 u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2590 49),Z6564,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,Z5148,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R (R Z5767 u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2653 u60 60),Z6634,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨Z1356,(R (R Z5277 u79 79) u103 103),Z1356,Z1356⟩,⟨Z2180,(R Z5871 u127 127),Z2180,Z2180⟩,⟨(R Z2836 u103 103),(R Z6850 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1489 93),(R Z5385 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6172,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3012,Z7309,Z3012,Z3012⟩⟩,⟨⟨Z907,Z4595,Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6456 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,Z7703,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,(R Z5182 u127 127),Z1187,Z1187⟩,⟨Z1962,(R Z5794 u103 103),Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z307 8),Z4184,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1391,(R (R (R Z5300 u60 60) u79 79) u124 124),Z1391,Z1391⟩,⟨Z2212,(R Z5980 u68 68),Z2212,Z2212⟩,⟨(R u128 Z2875 128),(R Z6971 u24 24),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4360 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1506 29),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z6224,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7489 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z962,(R (R Z4646 u103 103) u127 127),Z962,Z962⟩,⟨Z1762,(R (R Z5605 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2523 49),(R Z6488 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R Z7769 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R (R Z5205 u60 60) u79 79) u84 84) u124 124),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2002 u40 40),(R Z5821 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2764,(R Z6768 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z406,(R (R Z4222 u79 79) u103 103),Z406,Z406⟩,⟨Z1411,(R Z5330 u84 84),Z1411,Z1411⟩,⟨Z2240,(R Z6012 u68 68),Z2240,Z2240⟩,⟨(R u113 Z2921 113),(R Z7107 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4418 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5474,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R Z6354 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),(R Z7541 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1004,(R Z4707 u127 127),Z1004,Z1004⟩,⟨Z1818,(R (R Z5677 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6536,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩⟩,⟨⟨⟨Z218,Z3857,Z218,Z218⟩,⟨Z1328,(R Z5238 u79 79),Z1328,Z1328⟩,⟨(R u109 Z2128 109),(R Z5849 u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,(R (R Z6820 u24 24) u68 68),Z2785,Z2785⟩⟩,⟨⟨Z491,(R (R Z4252 u79 79) u127 127),Z491,Z491⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5357 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6074,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2972 u60 60),Z7178,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4528,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5507 u60 60) u124 124) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2469 128),Z6406,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3321,(R Z7638 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R Z1119 u24 24),(R Z5064 u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1849,(R Z5707 u127 127),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6580,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1128,(R Z5075 u84 84),Z1128,Z1128⟩,⟨Z1858,(R (R Z5740 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2615 113),(R Z6602 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R Z5253 u79 79),Z1341,Z1341⟩,⟨Z2151,(R (R Z5857 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2797,(R (R Z6831 u40 40) u68 68),Z2797,Z2797⟩⟩,⟨⟨Z504,(R Z4270 u84 84),Z504,Z504⟩,⟨(R u29 Z1473 29),(R (R Z5362 u84 84) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z6120,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R Z7207 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z830,(R Z4550 u127 127),Z830,Z830⟩,⟨Z1643,Z5526,Z1643,Z1643⟩,⟨(R u80 Z2479 80),(R Z6420 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3333,(R Z7658 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1171 u24 24),(R (R Z5162 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1930,(R (R Z5776 u60 60) u124 124),Z1930,Z1930⟩,⟨(R (R Z2676 u84 84) u124 124),Z6648,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z292,(R Z4122 u79 79),Z292,Z292⟩,⟨Z1362,(R (R (R Z5282 u60 60) u79 79) u124 124),Z1362,Z1362⟩,⟨Z2186,Z5926,Z2186,Z2186⟩,⟨Z2841,(R (R Z6861 u40 40) u68 68),Z2841,Z2841⟩⟩,⟨⟨Z558,Z4314,Z558,Z558⟩,⟨(R u93 Z1494 93),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6190,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3023 u60 60),(R Z7332 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4612 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1733,Z5573,Z1733,Z1733⟩,⟨(R u113 Z2511 113),(R Z6466 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,(R Z7710 u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1197,Z1197⟩,⟨Z1969,(R (R Z5804 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2742,(R Z6737 u68 68),Z2742,Z2742⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4192 u79 79) u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1396,(R (R (R Z5310 u60 60) u79 79) u124 124),Z1396,Z1396⟩,⟨Z2225,(R Z5990 u68 68),Z2225,Z2225⟩,⟨(R u128 Z2880 128),(R Z7009 u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4384,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1527 93),Z5425,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z6256,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3176,(R Z7501 u24 24),Z3176,Z3176⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4663 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨(R u49 Z2528 49),Z6508,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3517,(R Z7798 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z5214 u79 79) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5827 u103 103) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2773,(R (R Z6794 u24 24) u68 68),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z447 65),(R Z4236 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1419 12),(R (R Z5339 u84 84) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2249 12),(R Z6022 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,(R Z7116 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z708 80),Z4442,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2397 45),Z6368,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3310 128),(R (R Z7570 u24 24) u40 40),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u29 Z1051 29),Z4716,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1827,(R Z5685 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z6542,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,Z5092,Z1137,Z1137⟩,⟨(R Z1867 u68 68),(R (R (R Z5751 u60 60) u124 124) u127 127),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2640,(R Z6610 u40 40),Z2640,Z2640⟩⟩,⟨⟨(R u8 Z249 8),Z3878,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1346,(R (R (R Z5265 u60 60) u79 79) u124 124),Z1346,Z1346⟩,⟨Z2159,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2159,Z2159⟩,⟨Z2807,(R Z6837 u68 68),Z2807,Z2807⟩⟩,⟨⟨(R Z508 u76 76),(R Z4280 u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5375 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6136,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2994 u124 124),Z7241,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4576,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5548 u60 60) u124 124),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2491 49),Z6432,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3341,(R Z7669 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1177,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1177,Z1177⟩,⟨(R Z1947 u40 40),(R (R Z5786 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6668,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4156,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1376,(R (R Z5287 u79 79) u103 103),Z1376,Z1376⟩,⟨Z2197,(R Z5962 u68 68),Z2197,Z2197⟩,⟨Z2867,(R Z6924 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R Z562 u76 76),Z4332,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5401 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z6200,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7341 u24 24),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z934,(R Z4636 u103 103),Z934,Z934⟩,⟨Z1750,(R (R Z5578 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2515 113),(R Z6474 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,(R Z7733 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1229,(R (R Z5196 u79 79) u84 84),Z1229,Z1229⟩,⟨Z1974,(R Z5810 u127 127),Z1974,Z1974⟩,⟨Z2750,(R (R Z6752 u24 24) u68 68),Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4200 u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1403,(R Z5317 u84 84),Z1403,Z1403⟩,⟨Z2232,(R (R Z5998 u40 40) u68 68),Z2232,Z2232⟩,⟨(R u128 Z2884 128),Z7050,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4392 u103 103),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5441,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6276,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3183,(R Z7514 u40 40),Z3183,Z3183⟩⟩,⟨⟨Z991,(R (R Z4682 u60 60) u124 124),Z991,Z991⟩,⟨Z1801,(R (R Z5647 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u49 Z2532 49),Z6516,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3847,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1299 93),(R Z5220 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),(R (R Z5834 u103 103) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2777,(R Z6800 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z463 12),(R (R (R Z4242 u60 60) u79 79) u124 124),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u12 Z1427 12),(R Z5346 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u12 Z2260 12),Z6052,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2956,Z7133,Z2956,Z2956⟩⟩,⟨⟨Z722,(R (R Z4458 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1569 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z6378,Z2435,Z2435⟩,⟨(R u128 (R Z3314 u127 127) 128),Z7581,(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4724 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R Z5697 u127 127),Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z6554,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,Z5134,Z1143,Z1143⟩,⟨Z1871,(R Z5764 u103 103),Z1871,Z1871⟩,⟨(R Z2650 u60 60),(R Z6624 u40 40),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u8 Z262 8),Z3882,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1353,(R (R (R Z5274 u60 60) u79 79) u124 124),Z1353,Z1353⟩,⟨Z2177,(R Z5868 u127 127),Z2177,Z2177⟩,⟨Z2820,(R Z6842 u68 68),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z513 12),(R Z4297 u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1486 93),(R Z5380 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6148,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2998 u124 124),(R Z7267 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4584,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6450 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3395,(R Z7689 u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,Z5178,Z1181,Z1181⟩,⟨Z1956,(R Z5791 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6692,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R (R Z4178 u60 60) u124 124),Z300,Z300⟩,⟨Z1388,(R Z5294 u79 79),Z1388,Z1388⟩,⟨Z2206,(R Z5974 u68 68),Z2206,Z2206⟩,⟨Z2872,(R Z6959 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z569 12),Z4342,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1503 29),(R (R Z5407 u84 84) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6216,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3051 u127 127),Z7347,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z958,(R (R (R Z4640 u60 60) u103 103) u124 124),Z958,Z958⟩,⟨Z1759,(R Z5586 u127 127),Z1759,Z1759⟩,⟨(R u113 Z2520 113),(R Z6482 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3488,(R Z7742 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5200 u79 79) u84 84) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1998 u40 40),(R (R (R Z5815 u60 60) u124 124) u127 127),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2756,(R Z6760 u68 68),Z2756,Z2756⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R Z4216 u79 79),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1408,(R Z5321 u84 84),Z1408,Z1408⟩,⟨Z2237,(R Z6006 u68 68),Z2237,Z2237⟩,⟨Z2893,(R Z7087 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4412 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5453 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z6288,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3228,(R Z7531 u40 40),Z3228,Z3228⟩⟩,⟨⟨Z998,(R (R Z4699 u60 60) u124 124),Z998,Z998⟩,⟨(R Z1814 u103 103),(R Z5664 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),Z6528,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3854,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1322,(R Z5230 u79 79),Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,(R Z6811 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z475 12),(R Z4247 u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5351 u84 84) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2279,Z6068,Z2279,Z2279⟩,⟨(R Z2967 u60 60),Z7174,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4488,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R (R Z5503 u60 60) u124 124),Z1606,Z1606⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6392,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3318,(R (R Z7635 u24 24) u40 40),Z3318,Z3318⟩⟩,⟨⟨Z1095,(R Z4730 u127 127),Z1095,Z1095⟩,⟨Z1845,(R (R Z5702 u60 60) u124 124),Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R Z6570 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,(R (R Z5154 u60 60) u124 124),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5770,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2654 u60 60),Z6636,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z282,Z3886,Z282,Z282⟩,⟨Z1357,(R Z5278 u79 79),Z1357,Z1357⟩,⟨Z2182,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2182,Z2182⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6856 u40 40) u68 68),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6180,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3016,(R Z7312 u40 40),Z3016,Z3016⟩⟩,⟨⟨Z926,Z4596,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5565 u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6458 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,(R Z7705 u40 40),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,(R (R Z5187 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1963,(R (R Z5799 u60 60) u124 124),Z1963,Z1963⟩,⟨(R u113 Z2726 113),(R (R Z6723 u40 40) u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4186 u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1392,(R Z5301 u79 79),Z1392,Z1392⟩,⟨Z2219,(R (R Z5982 u24 24) u68 68),Z2219,Z2219⟩,⟨Z2876,(R (R Z6974 u24 24) u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z579 12),Z4362,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1507 29),(R Z5413 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R Z6246 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7490,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,(R (R Z4648 u103 103) u127 127),Z979,Z979⟩,⟨Z1763,(R (R Z5614 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z7770 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z5207 u79 79) u84 84) u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2067,(R (R Z5822 u103 103) u127 127),Z2067,Z2067⟩,⟨Z2768,(R (R Z6771 u40 40) u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4223 u79 79) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R Z5331 u84 84),Z1412,Z1412⟩,⟨Z2241,(R Z6014 u68 68),Z2241,Z2241⟩,⟨(R u113 Z2927 113),(R (R Z7110 u24 24) u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,(R Z4420 u127 127),Z671,Z671⟩,⟨(R u29 Z1555 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2393 45),(R Z6356 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3235 u64 64),(R Z7542 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1005,(R Z4708 u127 127),Z1005,Z1005⟩,⟨Z1820,Z5678,Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R Z6537 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R (R (R Z5244 u60 60) u79 79) u124 124),Z1330,Z1330⟩,⟨Z2133,(R (R Z5850 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2787,(R (R (R Z6821 u24 24) u40 40) u68 68),Z2787,Z2787⟩⟩,⟨⟨Z492,(R Z4253 u84 84),Z492,Z492⟩,⟨(R u29 Z1468 29),(R Z5358 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6076,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2978,Z7179,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4542 u60 60) u124 124),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5508 u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2470 80),Z6408,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3325,(R Z7641 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R Z1121 u24 24),(R Z5067 u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1850,(R (R Z5714 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1133,(R Z5078 u84 84),Z1133,Z1133⟩,⟨Z1861,(R (R Z5744 u60 60) u124 124),Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R Z6604 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1342,(R Z5254 u79 79),Z1342,Z1342⟩,⟨Z2156,Z5858,Z2156,Z2156⟩,⟨Z2801,(R Z6832 u68 68),Z2801,Z2801⟩⟩,⟨⟨Z505,(R Z4273 u84 84),Z505,Z505⟩,⟨(R u29 Z1474 29),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),(R Z6122 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2991,(R Z7227 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4553,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5527,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6424,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3335,(R (R Z7660 u24 24) u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1172 u24 24),Z5163,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1941,(R (R Z5780 u60 60) u124 124),Z1941,Z1941⟩,⟨(R Z2677 u84 84),Z6656,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z293,Z4138,Z293,Z293⟩,⟨Z1368,(R Z5283 u79 79),Z1368,Z1368⟩,⟨Z2187,Z5942,Z2187,Z2187⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6863 u68 68),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4316,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6192,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3041,(R Z7334 u24 24),Z3041,Z3041⟩⟩,⟨⟨(R Z931 u84 84),Z4616,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,(R (R Z5574 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R Z6468 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7712,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨Z1198,(R Z5192 u127 127),Z1198,Z1198⟩,⟨Z1971,Z5805,Z1971,Z1971⟩,⟨Z2743,(R (R Z6740 u40 40) u68 68),Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4194 u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1400,(R (R (R (R Z5311 u60 60) u79 79) u124 124) u127 127),Z1400,Z1400⟩,⟨Z2229,(R Z5992 u68 68),Z2229,Z2229⟩,⟨(R u128 Z2881 128),(R Z7011 u40 40),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4386,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),(R Z6264 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3179 u64 64),(R (R Z7504 u24 24) u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4664 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6510,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,(R Z7799 u40 40),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3829,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u93 Z1287 93),(R Z5215 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R Z5829 u60 60) u103 103) u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2774,(R Z6795 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z455,(R Z4238 u79 79),Z455,Z455⟩,⟨(R u12 Z1421 12),(R Z5340 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2251 12),(R Z6024 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,(R Z7120 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z709 80),Z4444,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1566 29),(R Z5486 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R Z6370 u40 40),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7572 u24 24),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨Z1065,(R Z4717 u127 127),Z1065,Z1065⟩,⟨Z1828,(R (R Z5686 u103 103) u127 127),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6544,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,(R (R Z5099 u60 60) u124 124),Z1138,Z1138⟩,⟨(R Z1868 u68 68),Z5754,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2644,(R Z6612 u40 40),Z2644,Z2644⟩⟩,⟨⟨(R u8 Z251 8),Z3879,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1347,(R (R Z5269 u79 79) u103 103),Z1347,Z1347⟩,⟨Z2170,(R (R Z5863 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2809,(R Z6839 u68 68),Z2809,Z2809⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4282 u84 84) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5376 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R Z6138 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2995 u124 124),Z7244,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4577 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5553,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2492 49),Z6434,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3363,(R Z7670 u24 24),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1178,(R Z5170 u103 103),Z1178,Z1178⟩,⟨(R Z1948 u40 40),(R (R (R Z5787 u60 60) u124 124) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2681,Z6676,Z2681,Z2681⟩⟩,⟨⟨(R Z297 u72 72),(R Z4160 u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1380,(R (R (R (R Z5289 u60 60) u79 79) u103 103) u124 124),Z1380,Z1380⟩,⟨Z2198,(R Z5964 u68 68),Z2198,Z2198⟩,⟨(R u128 Z2868 128),Z6946,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4334,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),(R Z5403 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R Z6204 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7344,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z936,(R (R (R Z4637 u60 60) u103 103) u124 124),Z936,Z936⟩,⟨Z1751,(R (R Z5581 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R Z6476 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,Z7734,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1231,(R (R Z5197 u79 79) u84 84),Z1231,Z1231⟩,⟨Z1975,(R (R Z5811 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2751,(R Z6753 u68 68),Z2751,Z2751⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4203 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1404,(R Z5318 u84 84),Z1404,Z1404⟩,⟨Z2234,(R (R Z6000 u40 40) u68 68),Z2234,Z2234⟩,⟨Z2885,(R Z7056 u24 24),Z2885,Z2885⟩⟩,⟨⟨Z618,Z4396,Z618,Z618⟩,⟨(R u93 Z1532 93),Z5445,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),Z6280,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3195 128),Z7515,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z992,(R (R Z4683 u60 60) u124 124),Z992,Z992⟩,⟨Z1811,(R (R Z5650 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2549 113),Z6518,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3848,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1304,(R Z5226 u79 79),Z1304,Z1304⟩,⟨Z2107,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2107,Z2107⟩,⟨Z2778,(R (R Z6806 u24 24) u68 68),Z2778,Z2778⟩⟩,⟨⟨Z465,(R (R (R Z4243 u60 60) u79 79) u124 124),Z465,Z465⟩,⟨(R u12 Z1430 12),(R Z5347 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2269,(R Z6054 u24 24),Z2269,Z2269⟩,⟨Z2963,(R Z7145 u40 40),Z2963,Z2963⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4460 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),Z5497,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6380,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),Z7582,(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4726 u60 60) u124 124) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z5698,Z1838,Z1838⟩,⟨(R u49 Z2587 49),Z6556,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,(R Z5137 u127 127),Z1144,Z1144⟩,⟨(R u45 Z1873 45),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2651,Z6630,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z263 8),Z3883,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1354,(R Z5275 u79 79),Z1354,Z1354⟩,⟨Z2178,(R (R Z5869 u60 60) u124 124),Z2178,Z2178⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6848 u40 40) u68 68),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4299 u84 84),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1487 93),(R (R Z5381 u84 84) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6160,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,(R Z7268 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z894,(R Z4588 u127 127),Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2502 49),(R Z6452 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3397,(R Z7697 u40 40),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,Z5179,Z1184,Z1184⟩,⟨Z1957,(R Z5792 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z6694,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4179 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1389,(R (R (R Z5295 u60 60) u79 79) u124 124),Z1389,Z1389⟩,⟨Z2209,(R Z5976 u68 68),Z2209,Z2209⟩,⟨Z2873,Z6961,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z573 12),Z4344,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1504 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),Z6218,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,Z7351,Z3105,Z3105⟩⟩,⟨⟨Z959,(R Z4643 u103 103),Z959,Z959⟩,⟨Z1760,Z5592,Z1760,Z1760⟩,⟨(R u113 Z2521 113),(R Z6484 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,(R Z7743 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1249 u84 84),(R (R Z5203 u79 79) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1999 u40 40),(R Z5819 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2757,(R Z6765 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z4218 u79 79),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1409,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1409,Z1409⟩,⟨Z2238,(R Z6008 u68 68),Z2238,Z2238⟩,⟨(R u49 Z2895 49),Z7089,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4414,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5466,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2384 45),Z6350,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3229,(R Z7539 u40 40),Z3229,Z3229⟩⟩,⟨⟨Z999,(R (R Z4700 u60 60) u124 124),Z999,Z999⟩,⟨Z1815,Z5666,Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z6533,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3569⟩⟩,⟨⟨⟨Z194,Z3855,Z194,Z194⟩,⟨Z1323,(R (R (R Z5232 u60 60) u79 79) u124 124),Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,(R Z6812 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z476,(R Z4248 u79 79),Z476,Z476⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5353 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R Z2290 u76 76),(R Z6070 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2969 u60 60),(R Z7176 u24 24),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4502 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5505 u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6402 u24 24),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3319,(R Z7636 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z1114,(R Z4732 u127 127),Z1114,Z1114⟩,⟨Z1846,(R (R Z5705 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2602 113),(R Z6572 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z5158,Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R (R Z5771 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2660,Z6638,Z2660,Z2660⟩⟩,⟨⟨Z283,Z3939,Z283,Z283⟩,⟨Z1358,(R Z5279 u79 79),Z1358,Z1358⟩,⟨Z2183,Z5886,Z2183,Z2183⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6857 u40 40) u68 68),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4306 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1491 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6184,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3017,Z7313,Z3017,Z3017⟩⟩,⟨⟨Z927,Z4602,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5569 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6460 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R Z7706 u40 40),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5188,Z1193,Z1193⟩,⟨Z1966,Z5800,Z1966,Z1966⟩,⟨Z2731,(R Z6734 u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z309 8),(R Z4188 u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1393,(R (R Z5302 u79 79) u127 127),Z1393,Z1393⟩,⟨Z2222,(R (R Z5984 u24 24) u68 68),Z2222,Z2222⟩,⟨(R u128 Z2877 128),(R Z6975 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u12 Z580 12),Z4364,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1508 29),(R (R Z5414 u84 84) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R Z6248 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7493 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,Z4659,Z980,Z980⟩,⟨Z1765,Z5618,Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,(R Z7771 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z5210 u79 79),Z1254,Z1254⟩,⟨Z2068,(R Z5824 u103 103),Z2068,Z2068⟩,⟨Z2769,(R Z6772 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4224 u79 79) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R Z5332 u84 84) u103 103),Z1413,Z1413⟩,⟨Z2242,(R Z6016 u68 68),Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R Z7111 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4431,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1556 29),Z5479,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),Z6358,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3304 128),(R Z7543 u40 40),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z1009,(R (R Z4710 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1821,(R Z5681 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R Z6538 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,(R Z5248 u79 79),Z1333,Z1333⟩,⟨Z2136,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2136,Z2136⟩,⟨Z2793,(R (R Z6822 u24 24) u68 68),Z2793,Z2793⟩⟩,⟨⟨Z495,(R Z4254 u84 84),Z495,Z495⟩,⟨(R u29 Z1470 29),(R Z5359 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6080,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2979,(R Z7180 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z4543 u60 60) u124 124),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5515,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6412,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3326,(R (R Z7644 u24 24) u40 40),Z3326,Z3326⟩⟩,⟨⟨Z1124,(R (R (R Z5070 u60 60) u79 79) u124 124),Z1124,Z1124⟩,⟨Z1852,(R (R Z5722 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z6588,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R Z5081 u84 84),Z1134,Z1134⟩,⟨Z1865,(R (R Z5747 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u113 Z2617 113),(R Z6606 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨Z1343,(R (R (R Z5255 u60 60) u79 79) u124 124),Z1343,Z1343⟩,⟨Z2157,(R Z5859 u127 127),Z2157,Z2157⟩,⟨Z2802,(R Z6833 u68 68),Z2802,Z2802⟩⟩,⟨⟨(R Z506 u76 76),(R Z4277 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5373 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R Z6124 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2992,(R Z7231 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1649 80),(R (R Z5529 u60 60) u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6426,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3337,(R (R Z7661 u24 24) u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R Z1173 u24 24),(R Z5164 u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,(R (R Z5783 u60 60) u124 124),Z1943,Z1943⟩,⟨(R (R Z2678 u84 84) u124 124),Z6660,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),Z4146,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1369,(R (R Z5284 u79 79) u127 127),Z1369,Z1369⟩,⟨Z2188,(R Z5956 u68 68),Z2188,Z2188⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z6865 u68 68),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4320,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),(R Z5399 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6194,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3045,(R (R Z7335 u24 24) u40 40),Z3045,Z3045⟩⟩,⟨⟨(R Z932 u84 84),(R Z4620 u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,Z5575,Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R Z6470 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z7714,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,(R (R Z5194 u79 79) u84 84),Z1199,Z1199⟩,⟨Z1972,(R Z5806 u127 127),Z1972,Z1972⟩,⟨Z2748,(R Z6742 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4196 u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,(R (R Z5312 u79 79) u127 127),Z1401,Z1401⟩,⟨Z2230,(R Z5994 u68 68),Z2230,Z2230⟩,⟨Z2882,(R Z7014 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4388,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1529 93),(R Z5430 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z6268,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3181 u64 64),(R Z7505 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4666,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1799,(R (R Z5640 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6512,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3531,(R Z7803 u40 40),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3830,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1292 93),(R Z5216 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5831 u103 103) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2775,(R (R Z6798 u40 40) u68 68),Z2775,Z2775⟩⟩,⟨⟨Z459,(R Z4239 u79 79),Z459,Z459⟩,⟨Z1424,(R Z5343 u84 84),Z1424,Z1424⟩,⟨Z2253,Z6032,Z2253,Z2253⟩,⟨Z2952,Z7122,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z710 80),Z4452,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1567 29),(R (R Z5487 u103 103) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6372 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),(R Z7574 u24 24),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4722 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,Z5694,Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6548,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R Z5101 u127 127),Z1140,Z1140⟩,⟨(R Z1869 u68 68),(R (R Z5758 u60 60) u124 124),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2647,(R Z6616 u40 40),Z2647,Z2647⟩⟩,⟨⟨Z255,Z3880,Z255,Z255⟩,⟨Z1348,(R Z5271 u79 79),Z1348,Z1348⟩,⟨Z2171,(R (R Z5866 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2810,(R (R Z6840 u40 40) u68 68),Z2810,Z2810⟩⟩,⟨⟨(R Z511 u76 76),(R Z4288 u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5378 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z6140 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2996 u124 124),(R Z7265 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4579 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,(R (R Z5556 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2493 49),Z6436,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3393,(R Z7671 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1179,(R (R Z5171 u103 103) u127 127),Z1179,Z1179⟩,⟨(R Z1950 u40 40),(R Z5788 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2682 49),Z6680,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z4162,Z298,Z298⟩,⟨Z1381,(R (R Z5290 u79 79) u103 103),Z1381,Z1381⟩,⟨Z2199,(R Z5966 u68 68),Z2199,Z2199⟩,⟨Z2869,(R Z6947 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z567 12),Z4336,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),(R Z5404 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z6208,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3049 u124 124),(R Z7345 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z941,(R (R (R Z4638 u60 60) u103 103) u124 124),Z941,Z941⟩,⟨Z1752,(R (R Z5584 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2518 113),(R Z6478 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,Z7735,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1236,(R (R Z5198 u79 79) u84 84),Z1236,Z1236⟩,⟨Z1976,Z5812,Z1976,Z1976⟩,⟨Z2754,(R (R Z6756 u40 40) u68 68),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z354 8),(R Z4210 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1406,(R (R Z5319 u84 84) u103 103),Z1406,Z1406⟩,⟨Z2235,(R Z6002 u68 68),Z2235,Z2235⟩,⟨(R u128 Z2886 128),(R Z7060 u40 40),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4406,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5446 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z6284,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3198 128),Z7516,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z993,Z4688,Z993,Z993⟩,⟨(R Z1812 u103 103),(R (R (R Z5651 u60 60) u124 124) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),Z6520,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3850,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1307,(R (R Z5227 u79 79) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,(R Z6807 u68 68),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4244 u60 60) u79 79) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1440,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1440,Z1440⟩,⟨Z2270,(R Z6056 u24 24),Z2270,Z2270⟩,⟨Z2964,(R Z7150 u40 40),Z2964,Z2964⟩⟩,⟨⟨(R Z746 u16 16),Z4477,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5498 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6386,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7586,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1840 u40 40),(R (R Z5699 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2589 49),Z6560,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1145,Z5139,Z1145,Z1145⟩,⟨Z1894,(R Z5766 u103 103),Z1894,Z1894⟩,⟨(R Z2652 u60 60),Z6632,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z267,Z3884,Z267,Z267⟩,⟨Z1355,(R (R Z5276 u79 79) u127 127),Z1355,Z1355⟩,⟨Z2179,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2179,Z2179⟩,⟨(R Z2835 u127 127),(R Z6849 u68 68),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4300 u84 84),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1488 93),(R Z5383 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6164,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,Z7274,Z3011,Z3011⟩⟩,⟨⟨Z906,(R Z4592 u103 103),Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6454 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,Z7698,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,(R (R Z5180 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1960,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4180 u60 60) u124 124),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1390,(R Z5299 u79 79),Z1390,Z1390⟩,⟨Z2211,(R Z5978 u68 68),Z2211,Z2211⟩,⟨(R u128 Z2874 128),Z6965,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4356,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1505 29),(R (R Z5411 u84 84) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6220,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7370 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z960,(R Z4644 u103 103),Z960,Z960⟩,⟨Z1761,(R (R Z5595 u60 60) u124 124),Z1761,Z1761⟩,⟨Z2522,(R Z6486 u24 24),Z2522,Z2522⟩,⟨Z3495,Z7748,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5204 u79 79) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2001 u40 40),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2763,(R (R Z6767 u24 24) u68 68),Z2763,Z2763⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R Z4220 u79 79),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1410,(R (R Z5326 u84 84) u127 127),Z1410,Z1410⟩,⟨Z2239,(R Z6010 u68 68),Z2239,Z2239⟩,⟨(R u49 Z2902 49),(R Z7095 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4416,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z5470 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z6352,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),(R Z7540 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1003,(R Z4706 u127 127),Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R (R Z5669 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),Z6534,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3856,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5234 u79 79) u127 127),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,(R (R Z6818 u24 24) u68 68),Z2783,Z2783⟩⟩,⟨⟨Z478,(R (R Z4250 u79 79) u127 127),Z478,Z478⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5355 u84 84) u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6072 u40 40),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2970 u60 60),Z7177,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4522 u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5506 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6404 u24 24),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3320,(R Z7637 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R Z1118 u24 24),(R Z5061 u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6576,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z5159,Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5772,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2666,Z6640,Z2666,Z2666⟩⟩,⟨⟨Z290,Z3946,Z290,Z290⟩,⟨Z1359,(R Z5280 u79 79),Z1359,Z1359⟩,⟨Z2184,(R Z5907 u24 24),Z2184,Z2184⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6858 u40 40) u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z531,(R Z4308 u84 84),Z531,Z531⟩,⟨(R u93 Z1492 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z6186 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,(R Z7320 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z928,Z4608,Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5570,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6462 u24 24) u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,(R Z7707 u40 40),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1195,(R Z5189 u127 127),Z1195,Z1195⟩,⟨Z1967,Z5802,Z1967,Z1967⟩,⟨Z2734,(R Z6735 u68 68),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4190 u79 79) u84 84),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1394,(R (R (R Z5304 u60 60) u79 79) u124 124),Z1394,Z1394⟩,⟨Z2223,(R Z5986 u68 68),Z2223,Z2223⟩,⟨Z2878,(R Z6980 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z581 12),(R Z4366 u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1509 29),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z6252,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7494,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z981,Z4660,Z981,Z981⟩,⟨Z1770,(R (R Z5622 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z6504 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,Z7776,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R Z5212 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2073,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2073,Z2073⟩,⟨Z2770,(R Z6777 u68 68),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),(R Z4227 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1415,(R Z5335 u84 84),Z1415,Z1415⟩,⟨(R u12 Z2246 12),(R Z6018 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2933 113),(R Z7112 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4435,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5481 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),Z6360,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3305 128),(R Z7544 u40 40),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z1042,(R (R Z4711 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1822,(R Z5682 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R Z6540 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,(R Z5249 u79 79),Z1335,Z1335⟩,⟨Z2144,(R Z5852 u127 127),Z2144,Z2144⟩,⟨Z2795,(R (R Z6823 u24 24) u68 68),Z2795,Z2795⟩⟩,⟨⟨Z502,(R Z4256 u84 84),Z502,Z502⟩,⟨(R u29 Z1471 29),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),Z6092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2982,Z7181,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4544 u60 60) u124 124),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5518 u60 60) u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6416,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3327,(R (R Z7652 u24 24) u40 40),Z3327,Z3327⟩⟩,⟨⟨Z1125,(R Z5071 u79 79),Z1125,Z1125⟩,⟨Z1855,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1855,Z1855⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26676 ok26676)
