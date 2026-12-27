import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s16980 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12080185396) (lf 548871) (lf 548871)) (node (lf 35737416622097) (lf 101164465455116) (lf 35737416622097) (lf 35737416622097)) (lf 1827019) (lf 3285391)) (node (node (lf 95117487743115) (lf 828747552714588168) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651826838) (lf 135253889826896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7986798663) (lf 864790088998453300)) (node (node (lf 47832447049751) (lf 16845684774) (lf 47832447049751) (lf 47832447049751)) (lf 4228309023) (lf 17248886969) (lf 918813494458548240)) (node (node (lf 1035927981061849222) (lf 1130531062167699512) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 44535388921925) (lf 3391797) (lf 94563637510188))) (node (node (node (lf 872488965) (lf 12214517814) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 1153011674090078222) (lf 12282405043) (lf 12282405043)) (lf 8523604055) (lf 3408255)) (node (node (lf 1171471) (lf 1130481581190922252) (lf 1171471) (lf 1171471)) (node (lf 1581241) (lf 1153022670682914852) (lf 1581241) (lf 1581241)) (lf 16040943819) (lf 112155823800387)) (node (node (lf 101165137297544) (lf 16846274670) (lf 101165137297544) (lf 101165137297544)) (lf 1441187619047669808) (lf 1720444884563640382) (lf 1144000075715166236)) (node (node (lf 7046897701) (lf 1130537660177088582) (lf 7046897701) (lf 7046897701)) (lf 8707854107422429315212) (lf 3195205) (lf 9371810775139363586092))) (node (node (node (lf 1105927) (lf 13690830920) (lf 1105927) (lf 1105927)) (node (lf 101716973625493) (lf 17181212708) (lf 101716973625493) (lf 101716973625493)) (lf 1925349) (lf 10469531676)) (node (node (lf 79724190736521) (lf 1130534357749841932) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564827) (lf 1153052358302613552) (lf 1564827) (lf 1564827)) (lf 8523735087) (lf 17046986878)) (node (node (lf 10551960982613777399830) (lf 792724804284579878) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1614019) (lf 3449251) (lf 139648446742556)) (node (node (lf 59926403915789) (lf 78074452492296) (lf 59926403915789) (lf 59926403915789)) (lf 5436448785) (lf 3391829) (lf 100061195714606))) (node (node (node (lf 9731907717) (lf 17046683734) (lf 9731907717) (lf 9731907717)) (node (lf 93694038668630720082395158) (lf 107764488110136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7852630117) (lf 810742495423397932)) (node (node (lf 3422724115) (lf 747682760227078164) (lf 3422724115) (lf 3422724115)) (lf 499765) (lf 69826975031351) (lf 864770297587679248)) (node (node (lf 3557138469) (lf 140754334040102) (lf 3557138469) (lf 3557138469)) (lf 126457193447558) (lf 3522845) (lf 100066161770526)) (node (node (lf 8707709976289488437388) (lf 6789149491433807593480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1531287650685304900) (lf 3490145) (lf 5772050478)))) (node (node (node (node (lf 1138821) (lf 139650057355316) (lf 1138821) (lf 1138821)) (node (lf 4362477585) (lf 17181016076) (lf 4362477585) (lf 4362477585)) (lf 1728667) (lf 3449251)) (node (node (lf 86321394720901) (lf 891797947497889800) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825655861) (lf 135255768875116) (lf 3825655861) (lf 3825655861)) (lf 16577847527) (lf 107214464090164)) (node (node (lf 10671546503) (lf 16845832248) (lf 10671546503) (lf 10671546503)) (lf 8523341855) (lf 2089211) (lf 9664380944)) (node (node (lf 2617548809) (lf 1130517868833275972) (lf 2617548809) (lf 2617548809)) (lf 59928551661581) (lf 3359035) (lf 1144008871808188460))) (node (node (node (lf 1409392645) (lf 12885491776) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 8707800029585975410702) (lf 1482805) (lf 1482805)) (lf 8523603999) (lf 3539327)) (node (node (lf 3154370575) (lf 16845471756) (lf 3154370575) (lf 3154370575)) (node (lf 516139) (lf 8560081975002093977638) (lf 516139) (lf 516139)) (lf 7315693613) (lf 1144026463994478659)) (node (node (lf 1302683) (lf 16846340214) (lf 1302683) (lf 1302683)) (lf 106115557171377) (lf 9445881521099734106302) (lf 100066027552796)) (node (node (lf 7046832137) (lf 1062977065811017832) (lf 7046832137) (lf 7046832137)) (lf 7449747527) (lf 3162439) (lf 918828887621337132))) (node (node (node (lf 10134560903) (lf 17046683720) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 114360350015526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1990887) (lf 878296495940796446)) (node (node (lf 114908697059465) (lf 16845488142) (lf 114908697059465) (lf 114908697059465)) (node (lf 2056371) (lf 7674737355146901635140) (lf 2056371) (lf 2056371)) (lf 17047609574) (lf 85771570872336)) (node (node (lf 999886538786652302) (lf 882796796832153638) (lf 999886538786652302) (lf 999886538786652302)) (lf 1613893) (lf 3211529) (lf 9371720695450234617886)) (node (node (lf 97318390292645) (lf 96766150443016) (lf 97318390292645) (lf 97318390292645)) (lf 53331750395977) (lf 3359063) (lf 1144014369366392878))) (node (node (node (lf 11476787339) (lf 698134917183275016) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 135252279214136) (lf 101717107957927) (lf 101717107957927)) (lf 15638241445) (lf 918841537910636588)) (node (node (lf 7748434236364146507923) (lf 1044920335634071572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953559221) (lf 16577781943) (lf 9664053264)) (node (node (lf 1026919682631049378) (lf 1130511270421233712) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 57729259987013) (lf 3490079) (lf 918821191039942686)) (node (node (lf 61026049777679) (lf 8560081958509419560968) (lf 61026049777679) (lf 61026049777679)) (lf 65426780905495) (lf 3195235) (lf 6443155502)))) (node (node (node (node (lf 1138823) (lf 918834384642572342) (lf 1138823) (lf 1138823)) (node (lf 105564995944592) (lf 90169483231246) (lf 105564995944592) (lf 105564995944592)) (lf 14832738461) (lf 3391869)) (node (node (lf 112710479126669) (lf 1130531058946473992) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639157) (lf 17181884534) (lf 12416639157) (lf 12416639157)) (lf 16577781927) (lf 100062001127478)) (node (node (lf 819742003734659206) (lf 16845946950) (lf 819742003734659206) (lf 819742003734659206)) (lf 12819292319) (lf 208914994790460) (lf 711654509474201628)) (node (node (lf 7046832167) (lf 1130534361507938372) (lf 7046832167) (lf 7046832167)) (lf 130305886871749) (lf 3350935) (lf 98967589650476))) (node (node (node (lf 10000343173) (lf 12885590080) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412501) (lf 127553416003606) (lf 64324987412501) (lf 64324987412501)) (lf 23623114846) (lf 918813493921603600)) (node (node (lf 79174434898054) (lf 792718755963994124) (lf 79174434898054) (lf 79174434898054)) (node (lf 11584834534455200006170) (lf 8781695105466144456742) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 130307833233580) (lf 704579)) (node (node (lf 1279055281468424212) (lf 828752501791981604) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1153027620231151800) (lf 17249067201) (lf 9371810766343270563868)) (node (node (lf 15772000427) (lf 1130537662458789992) (lf 15772000427) (lf 15772000427)) (lf 5033746447) (lf 3440973) (lf 94563772039212))) (node (node (node (lf 11208351879) (lf 13690912844) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424645268) (lf 17181229094) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1925315) (lf 86867056287774)) (node (node (lf 114910844559501) (lf 882790748645785614) (lf 114910844559501) (lf 114910844559501)) (node (lf 9224227824150015983770) (lf 1153049061244076102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 2007157) (lf 9371657637358869921808)) (node (node (lf 319523) (lf 1130531060959739942) (lf 319523) (lf 319523)) (lf 112163408068740) (lf 3408145) (lf 86867190333470)) (node (node (lf 130304007577765) (lf 127552476479496) (lf 130304007577765) (lf 130304007577765)) (lf 14027423888) (lf 3490135) (lf 12885426222))) (node (node (node (lf 24740957888523) (lf 1130484879457419272) (lf 24740957888523) (lf 24740957888523)) (node (lf 100617327796375) (lf 135253084520516) (lf 100617327796375) (lf 100617327796375)) (lf 16443547813) (lf 13087637548)) (node (node (lf 10182981059645083369476) (lf 16845553686) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12685058205) (lf 2105591) (lf 9371756716550672252944)) (node (node (lf 1368103) (lf 1130531061630828592) (lf 1368103) (lf 1368103)) (lf 57729796874309) (lf 3457325) (lf 10603888670)) (node (node (lf 91277957943850287122169870) (lf 7674737322161552801800) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 778315) (lf 3178857) (lf 139646433230894)))) (node (node (node (node (lf 1204363) (lf 9371864823832450269238) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 127552879132686) (lf 3691421747) (lf 3691421747)) (lf 794719) (lf 3506557)) (node (node (lf 112711552966797) (lf 1130537656016338952) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515703) (lf 1153012775078117412) (lf 1515703) (lf 1515703)) (lf 1621353597059760200) (lf 105559559266368)) (node (node (lf 12416376969) (lf 16846225512) (lf 12416376969) (lf 12416376969)) (lf 11806208975238779568176) (lf 2089087) (lf 94568469331996)) (node (node (lf 3825606693) (lf 1044943975603830854) (lf 3825606693) (lf 3825606693)) (lf 8707854109071898132676) (lf 3506497) (lf 819749695953223724))) (node (node (node (lf 11074117765) (lf 12885688384) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337380) (lf 108862657576996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 942183) (lf 10939924496)) (node (node (lf 1187857) (lf 1044920335097200652) (lf 1187857) (lf 1187857)) (node (lf 1548443) (lf 7305739412282139934768) (lf 1548443) (lf 1548443)) (lf 130307430383788) (lf 786499)) (node (node (lf 990878240020267148) (lf 1062939682415673380) (lf 990878240020267148) (lf 990878240020267148)) (lf 565315) (lf 3260675) (lf 10469687324)) (node (node (lf 59926403964941) (lf 1130534364192292972) (lf 59926403964941) (lf 59926403964941)) (lf 12322920488879407054862) (lf 3457359) (lf 11543511084))) (node (node (node (lf 13356032135) (lf 139646433149012) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508519) (lf 127555160834096) (lf 65424767508519) (lf 65424767508519)) (lf 1876069) (lf 94568939110444)) (node (node (lf 936845489248256140) (lf 1044920335231418382) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362575901) (lf 1153052362329145452) (lf 4362575901) (lf 4362575901)) (lf 16443547829) (lf 7527046280379342618640)) (node (node (lf 1368227) (lf 1130534359494672422) (lf 1368227) (lf 1368227)) (lf 5839069255) (lf 3375389) (lf 7527082316872943042590)) (node (node (lf 8707709976289488486564) (lf 6789140484234552836104) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5839167571) (lf 3318163) (lf 589870))) (node (node (node (lf 24740957888517) (lf 738675560167014408) (lf 24740957888517) (lf 24740957888517)) (node (lf 7010591510958326464662) (lf 135253218738246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7986815079) (lf 6442999854)) (node (node (lf 12147990677) (lf 140754333909014) (lf 12147990677) (lf 12147990677)) (lf 4362592303) (lf 2105589) (lf 105562780467216)) (node (node (lf 88859811120685952352403462) (lf 140754334122032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 876619) (lf 3457327) (lf 139648580960286)) (node (node (lf 35737416622125) (lf 7674485122781442850828) (lf 35737416622125) (lf 35737416622125)) (lf 1810643) (lf 3178861) (lf 7527136372163099492404))))) (node (node (node (node (node (lf 548883) (lf 112162266251316) (lf 548883) (lf 548883)) (node (lf 4362477613) (lf 127552744914956) (lf 4362477613) (lf 4362477613)) (lf 2056415) (lf 3482023)) (node (node (lf 112709673787531) (lf 1130504670667014152) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653868811560468630) (lf 17181573200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040927463) (lf 918833285130903604)) (node (node (lf 10256632915856606773254) (lf 11812429872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8523341879) (lf 2105529) (lf 112159850332176)) (node (node (lf 1035927981061849222) (lf 1130534360702631992) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 59928820162629) (lf 3424565) (lf 94563771727916))) (node (node (node (lf 1409359877) (lf 1144014369366655030) (lf 1409359877) (lf 1409359877)) (node (lf 12148170899) (lf 6789194530728616263694) (lf 12148170899) (lf 12148170899)) (lf 6376054815) (lf 3441023)) (node (node (lf 25840603766799) (lf 698139315498287116) (lf 25840603766799) (lf 25840603766799)) (node (lf 516157) (lf 1153049058962374692) (lf 516157) (lf 516157)) (lf 16040943787) (lf 112156629106755)) (node (node (lf 237595) (lf 16375513115) (lf 237595) (lf 237595)) (lf 1441187618913452080) (lf 1720444884563509310) (lf 98966515908636)) (node (node (lf 7046733833) (lf 140754334302278) (lf 7046733833) (lf 7046733833)) (lf 8707854109071898083468) (lf 3227973) (lf 94563637723180))) (node (node (node (lf 1543626759) (lf 688200) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025317) (lf 96768163708966) (lf 134702591025317) (lf 134702591025317)) (lf 1876163) (lf 13087506460)) (node (node (lf 97316511015053) (lf 1098963530625744908) (lf 97316511015053) (lf 97316511015053)) (node (lf 2056383) (lf 1153030368606601272) (lf 2056383) (lf 2056383)) (lf 139654017663206) (lf 17047249022)) (node (node (lf 10551960982613777399822) (lf 1130500274633703462) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1630403) (lf 3482023) (lf 6641602572536254922782)) (node (node (lf 90671650296583557193433100) (lf 6493893499862860808200) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 6510223433) (lf 3424597) (lf 100061329932334))) (node (node (node (lf 79174032212100) (lf 17046683744) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407855654) (lf 108863999754296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7315693637) (lf 864785690951942188)) (node (node (lf 10134659219) (lf 1130494775867523092) (lf 10134659219) (lf 10134659219)) (lf 4094009373) (lf 17114783987) (lf 79169669414928)) (node (node (lf 99517413499013) (lf 828759098861748272) (lf 99517413499013) (lf 99517413499013)) (lf 126457193447558) (lf 3359007) (lf 864777996316704798)) (node (node (lf 26941189316623) (lf 8560036922513145774088) (lf 26941189316623) (lf 26941189316623)) (lf 1531270608053633044) (lf 3514795) (lf 6443139118)))) (node (node (node (node (lf 1204357) (lf 7527136373262611120182) (lf 1204357) (lf 1204357)) (node (lf 106114751766673) (lf 7674593209172499939340) (lf 106114751766673) (lf 106114751766673)) (lf 2056395) (lf 3187075)) (node (node (lf 95117487743109) (lf 1130512367248523272) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362543159) (lf 17181802604) (lf 4362543159) (lf 4362543159)) (lf 16040911047) (lf 12080930868)) (node (node (lf 12282224791) (lf 13153894427) (lf 12282224791) (lf 12282224791)) (lf 12953575607) (lf 2056435) (lf 9664462864)) (node (node (lf 7046750245) (lf 1044942876092203076) (lf 7046750245) (lf 7046750245)) (lf 12248998395249496195084) (lf 3391803) (lf 7084360466799689891884))) (node (node (node (lf 4630618117) (lf 918839882737614912) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 1153051256509267982) (lf 31339638579237) (lf 31339638579237)) (lf 17114587295) (lf 878288798419763216)) (node (node (lf 87420906365067) (lf 738675560435449868) (lf 87420906365067) (lf 87420906365067)) (node (lf 516123) (lf 8560118003799113007142) (lf 516123) (lf 516123)) (lf 7315497005) (lf 6443139139)) (node (node (lf 1269907) (lf 2097403) (lf 1269907) (lf 1269907)) (lf 141300197728433) (lf 9445881521099733975230) (lf 864776895999770652)) (node (node (lf 7046897673) (lf 1130533264412213352) (lf 7046897673) (lf 7046897673)) (lf 5436399631) (lf 3211591) (lf 918828887755554860))) (node (node (node (lf 11208302727) (lf 112155958083660) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 127554489745446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1892547) (lf 810734798842003486)) (node (node (lf 114910844559503) (lf 738675560569667598) (lf 114910844559503) (lf 114910844559503)) (node (lf 1400987) (lf 1153030369411907652) (lf 1400987) (lf 1400987)) (lf 7986913395) (lf 711647909048991760)) (node (node (lf 999903581552459926) (lf 1130511269750145062) (lf 999903581552459926) (lf 999903581552459926)) (lf 97926681079912863791333380) (lf 3178765) (lf 864777994169073694)) (node (node (lf 97318390292621) (lf 101164197019656) (lf 97318390292621) (lf 97318390292621)) (lf 53331750395921) (lf 3408215) (lf 918839882200645678))) (node (node (node (lf 13624270987) (lf 1130480481410842632) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091751) (lf 17181376568) (lf 105015777091751) (lf 105015777091751)) (lf 15906676933) (lf 94563637682220)) (node (node (lf 1220629) (lf 1130531059751780372) (lf 1220629) (lf 1220629)) (lf 12953559213) (lf 1144050111280365750) (lf 1143993478645399568)) (node (node (lf 1026915284114751620) (lf 891809493645049904) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 40136939708425) (lf 3326247) (lf 918821191174160414)) (node (node (lf 91276186993368266130636814) (lf 8560117987306438590472) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 12618104422856248672326) (lf 3260771) (lf 704558)))) (node (node (node (node (lf 1204359) (lf 12214403126) (lf 1204359) (lf 1204359)) (node (lf 12886352016) (lf 96766553096206) (lf 12886352016) (lf 12886352016)) (lf 14832730268) (lf 3416479)) (node (node (lf 112711552868493) (lf 1130533257969762312) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 6494001601647080685604) (lf 12416639157) (lf 12416639157)) (lf 15503777959) (lf 12215148598)) (node (node (lf 10134659209) (lf 13959299099) (lf 10134659209) (lf 10134659209)) (lf 17114325175) (lf 25502318652) (lf 86871887822876)) (node (node (lf 3825524745) (lf 1130537660042870852) (lf 3825524745) (lf 3825524745)) (lf 130306155323589) (lf 3375425) (lf 9371756731943835041836))) (node (node (node (lf 11074084997) (lf 1144019866924777536) (lf 11074084997) (lf 11074084997)) (node (lf 31339638464533) (lf 91270471270436) (lf 31339638464533) (lf 31339638464533)) (lf 193520556818512) (lf 79170474893328)) (node (node (lf 86871083442314) (lf 882790748511567884) (lf 86871083442314) (lf 86871083442314)) (node (lf 1564861) (lf 1153049059096592422) (lf 1564861) (lf 1564861)) (lf 1067481769849749676) (lf 1597526)) (node (node (lf 1279055281468424204) (lf 882795697320525860) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 1153027620231151792) (lf 17249059008) (lf 85768350007324)) (node (node (lf 1053936882281627786) (lf 1130538761970434152) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 7449698319) (lf 3457357) (lf 11543412780))) (node (node (node (lf 13355835527) (lf 13690994764) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796967) (lf 101166881374256) (lf 31339772796967) (lf 31339772796967)) (lf 1925283) (lf 86867861594142)) (node (node (lf 114910844559497) (lf 1130511268139532302) (lf 114910844559497) (lf 114910844559497)) (node (lf 1548349) (lf 8707908152260916215888) (lf 1548349) (lf 1548349)) (lf 7852433461) (lf 774698303832293392)) (node (node (lf 352291) (lf 1062940781927301158) (lf 352291) (lf 352291)) (lf 1026932878448541828) (lf 3457297) (lf 86867861422110)) (node (node (lf 103915728511117) (lf 135249057988616) (lf 103915728511117) (lf 103915728511117)) (lf 14027423888) (lf 3359067) (lf 1144019866924613678))) (node (node (node (lf 24740957921293) (lf 1130485978969063432) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418967) (lf 17181474884) (lf 135801968418967) (lf 135801968418967)) (lf 15369543845) (lf 1144008871808360492)) (node (node (lf 10537312403) (lf 1130531059885998102) (lf 10537312403) (lf 10537312403)) (lf 12684992669) (lf 2023657) (lf 7527091316375616405520)) (node (node (lf 3691372583) (lf 1062946279485440048) (lf 3691372583) (lf 3691372583)) (lf 57729259970569) (lf 3506477) (lf 10603905054)) (node (node (lf 91277957943850287122137102) (lf 1153030365385375752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 680011) (lf 3211625) (lf 17046683694)))) (node (node (node (node (lf 1335435) (lf 100061330178102) (lf 1335435) (lf 1335435)) (node (lf 3691405331) (lf 135249460641806) (lf 3691405331) (lf 3691405331)) (lf 8523620447) (lf 3539325)) (node (node (lf 6346382602072256233604) (lf 1130538755527983112) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953526453) (lf 6789194542823244169252) (lf 12953526453) (lf 12953526453)) (lf 15638249700) (lf 12886237248)) (node (node (lf 1237129) (lf 15838961772) (lf 1237129) (lf 1237129)) (lf 11806208975238779568176) (lf 69826975227999) (lf 85767544487964)) (node (node (lf 3288637449) (lf 1130531063107223622) (lf 3288637449) (lf 3288637449)) (lf 8117504253868195217548) (lf 3522881) (lf 100067101294636))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 114360215797796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 876611) (lf 13087408144)) (node (node (lf 26939175854093) (lf 1130531059214909452) (lf 26939175854093) (lf 26939175854093)) (node (lf 2056381) (lf 8560118009296671146032) (lf 2056381) (lf 2056381)) (lf 1957999) (lf 1597536)) (node (node (lf 990895282651873428) (lf 1071946881670430756) (lf 990895282651873428) (lf 990895282651873428)) (lf 581699) (lf 3293443) (lf 1144000075715493916)) (node (node (lf 26941055082509) (lf 1130537662727225452) (lf 26941055082509) (lf 26941055082509)) (lf 12322920488879407022094) (lf 3490127) (lf 139649520484396))) (node (node (node (lf 1122313) (lf 786516) (lf 1122313) (lf 1122313)) (node (lf 65424767508503) (lf 130853695766576) (lf 65424767508503) (lf 65424767508503)) (lf 7315726437) (lf 94562496659500)) (node (node (lf 936845489248256136) (lf 1071941932995690510) (lf 936845489248256136) (lf 936845489248256136)) (lf 532541) (lf 2023543) (lf 94567664025616)) (node (node (lf 1400995) (lf 1098969578946330662) (lf 1400995) (lf 1400995)) (lf 98531217821732469624815622) (lf 3391773) (lf 98966650126366)) (node (node (lf 8707655931444491223180) (lf 8560027915313891016712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 133055068520594) (lf 3375457) (lf 112155823800366))) (node (node (node (lf 42334217805837) (lf 747682759421771784) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 17181491270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047274567) (lf 376867)) (node (node (lf 12147925125) (lf 11007123492) (lf 12147925125) (lf 12147925125)) (lf 4362592287) (lf 2007273) (lf 9371810759746200797200)) (node (node (lf 100066766635142) (lf 1130511270958104632) (lf 100066766635142) (lf 100066766635142)) (lf 13758980235) (lf 3506479) (lf 819749693805674540)) (node (node (lf 26941189365777) (lf 1152999579327774732) (lf 26941189365777) (lf 26941189365777)) (lf 1810635) (lf 3195245) (lf 105565196386356))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12080300084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288702993) (lf 129751768203276) (lf 3288702993) (lf 3288702993)) (lf 1826971) (lf 3309941)) (node (node (lf 95118293049483) (lf 882790748243132424) (lf 95118293049483) (lf 95118293049483)) (node (lf 1515577) (lf 129757942218856) (lf 1515577) (lf 1515577)) (lf 15638257863) (lf 98961684193332)) (node (node (lf 10671546515) (lf 16845766704) (lf 10671546515) (lf 10671546515)) (lf 4228243487) (lf 1908921) (lf 9371864802941729341456)) (node (node (lf 3288653861) (lf 140754334187576) (lf 3288653861) (lf 3288653861)) (lf 44535388872717) (lf 3359031) (lf 94564442816556))) (node (node (node (lf 2483101701) (lf 12214599734) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 8560081961807954444302) (lf 12282388627) (lf 12282388627)) (lf 1040479) (lf 3473791)) (node (node (lf 2080514063) (lf 1130484879725854732) (lf 2080514063) (lf 2080514063)) (node (lf 499755) (lf 1153052357497307172) (lf 499755) (lf 499755)) (lf 1941613) (lf 13691543628)) (node (node (lf 253979) (lf 16375832692) (lf 253979) (lf 253979)) (lf 106115691389105) (lf 1720444884026638398) (lf 7084369465202851627036)) (node (node (lf 3825606665) (lf 1044949473161969744) (lf 3825606665) (lf 3825606665)) (lf 5436432455) (lf 3260741) (lf 94563771940908))) (node (node (node (lf 4764917767) (lf 704584) (lf 4764917767) (lf 4764917767)) (node (lf 134702322458773) (lf 101166210285606) (lf 134702322458773) (lf 134702322458773)) (lf 1876131) (lf 1144021518205829148)) (node (node (lf 114908697059469) (lf 140754333827084) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466539) (lf 8707800052675719594040) (lf 1466539) (lf 1466539)) (lf 16040935654) (lf 702640709794234384)) (node (node (lf 86441664369572064459407374) (lf 828753601303609382) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1663171) (lf 3514795) (lf 774706002963824670)) (node (node (lf 90673421238059478307651620) (lf 90169080578056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436416017) (lf 3473749) (lf 100062001020974))) (node (node (node (lf 1006739467) (lf 2056219) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 127555697705016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564549) (lf 918828892922937388)) (node (node (lf 12013707411) (lf 792718756500865044) (lf 12013707411) (lf 12013707411)) (lf 499757) (lf 16577880247) (lf 918813493921431568)) (node (node (lf 125906229502117) (lf 1130504673351368752) (lf 125906229502117) (lf 125906229502117)) (lf 126457193447558) (lf 3408159) (lf 105563719991326)) (node (node (lf 61026184060967) (lf 1153012773199069192) (lf 61026184060967) (lf 61026184060967)) (lf 1531287650685304852) (lf 3539297) (lf 688174)))) (node (node (node (node (lf 1335429) (lf 864791190456238134) (lf 1335429) (lf 1335429)) (node (lf 12886352044) (lf 8781587004781436207116) (lf 12886352044) (lf 12886352044)) (lf 1663131) (lf 3219847)) (node (node (lf 112709673787525) (lf 936833943771676680) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362543157) (lf 135255903092846) (lf 4362543157) (lf 4362543157)) (lf 16040911015) (lf 918834384642531382)) (node (node (lf 12282159239) (lf 13154607172) (lf 12282159239) (lf 12282159239)) (lf 12953575583) (lf 2056427) (lf 139647641436176)) (node (node (lf 3825606695) (lf 1130531062973005892) (lf 3825606695) (lf 3825606695)) (lf 12249124497688531386380) (lf 3473723) (lf 7527082324569524437036))) (node (node (node (lf 4630683653) (lf 112163071557696) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579221) (lf 127553281785876) (lf 31339638579221) (lf 31339638579221)) (lf 193520556818512) (lf 774698305241579536)) (node (node (lf 87420906365063) (lf 747682759690207244) (lf 87420906365063) (lf 87420906365063)) (node (lf 417835) (lf 1153022670817132582) (lf 417835) (lf 417835)) (lf 13429720636300764741676) (lf 13087014996)) (node (node (lf 1269899) (lf 747687708499165220) (lf 1269899) (lf 1269899)) (lf 141300197695665) (lf 9445881521099197104318) (lf 864776896133988380)) (node (node (lf 3154485291) (lf 1071984265065775208) (lf 3154485291) (lf 3154485291)) (lf 7449747471) (lf 3375437) (lf 112161729380396))) (node (node (node (lf 13355786375) (lf 13690896460) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 130853024677926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1892515) (lf 107212987498526)) (node (node (lf 97316510998665) (lf 747682759824424974) (lf 97316510998665) (lf 97316510998665)) (node (lf 2056363) (lf 1153049061109858372) (lf 2056363) (lf 2056363)) (lf 16577880275) (lf 7084261372214724771856)) (node (node (lf 999903581552459918) (lf 1130512369261789222) (lf 999903581552459918) (lf 999903581552459918)) (lf 97926681115941660810297348) (lf 3195149) (lf 86866250809374)) (node (node (lf 103915728511141) (lf 107761266884616) (lf 103915728511141) (lf 103915728511141)) (lf 53331750363153) (lf 3424599) (lf 105558753935406))) (node (node (node (lf 7453250302387237781643) (lf 698136016694919176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 108864805060676) (lf 135802102669479) (lf 135802102669479)) (lf 15906676901) (lf 94564442988588)) (node (node (lf 46731190509573) (lf 1130533258775068692) (lf 46731190509573) (lf 46731190509573)) (lf 12953559197) (lf 17249001717) (lf 7527082309176361648144)) (node (node (lf 1026919682161262724) (lf 1130512369932877872) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 57729796874311) (lf 3375405) (lf 112160789856286)) (node (node (lf 91277957943850287122169894) (lf 1153022668803866632) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12617996332616565440534) (lf 3309923) (lf 139646433148974)))) (node (node (node (node (lf 1335431) (lf 918834385179476022) (lf 1335431) (lf 1335431)) (node (lf 105564995944592) (lf 101164599672846) (lf 105564995944592) (lf 105564995944592)) (lf 1826911) (lf 3441021)) (node (node (lf 95118293049477) (lf 1071941932593037320) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953526455) (lf 6789149506826970382372) (lf 12953526455) (lf 12953526455)) (lf 9076870068535266164902) (lf 918839882200670272)) (node (node (lf 12416376981) (lf 16846028880) (lf 12416376981) (lf 12416376981)) (lf 17114325151) (lf 25502253116) (lf 9371657643955939688476)) (node (node (lf 7046897703) (lf 140754334285892) (lf 7046897703) (lf 7046897703)) (lf 130306155323533) (lf 3408193) (lf 7084369473998944649260))) (node (node (node (lf 13221568645) (lf 12885606464) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864341) (lf 96768029491236) (lf 64325255864341) (lf 64325255864341)) (lf 23623114832) (lf 79171280199696)) (node (node (lf 86871083442310) (lf 1130511268005314572) (lf 86871083442310) (lf 86871083442310)) (node (lf 1548467) (lf 9076870032243798425638) (lf 1548467) (lf 1548467)) (lf 130307833036972) (lf 786467)) (node (node (lf 10478020865789331144716) (lf 891802896575283236) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1153027620231119024) (lf 3162371) (lf 10469670940)) (node (node (lf 1417261) (lf 140754334580840) (lf 1417261) (lf 1417261)) (lf 7449665551) (lf 3490125) (lf 1144008871808499756))) (node (node (node (lf 11208417415) (lf 139651667968076) (lf 11208417415) (lf 11208417415)) (node (lf 34638441930791) (lf 108863462883376) (lf 34638441930791) (lf 34638441930791)) (lf 1990851) (lf 10940039198)) (node (node (lf 792713258540826760) (lf 1130512367651176462) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362575925) (lf 8781713142954398154832) (lf 4362575925) (lf 4362575925)) (lf 13724904574675183108148) (lf 6641602564839673528336)) (node (node (lf 417827) (lf 1130533259983028262) (lf 417827) (lf 417827)) (lf 125357547602052) (lf 3277077) (lf 10603577374)) (node (node (lf 130303739076749) (lf 17180983304) (lf 130303739076749) (lf 130303739076749)) (lf 1712272) (lf 3391835) (lf 112155286896686))) (node (node (node (lf 42333143965709) (lf 10402988040) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015642742935) (lf 114362497499206) (lf 105015642742935) (lf 105015642742935)) (lf 1892455) (lf 112155286855726)) (node (node (lf 12147925139) (lf 1130533258909286422) (lf 12147925139) (lf 12147925139)) (lf 1564735) (lf 2023609) (lf 100065222246416)) (node (node (lf 30239724199943) (lf 1071953478740197424) (lf 30239724199943) (lf 30239724199943)) (lf 1663051) (lf 3359023) (lf 1144001175227121694)) (node (node (lf 1450033) (lf 1153049057083326472) (lf 1450033) (lf 1450033)) (lf 1558297153620230170) (lf 3228009) (lf 100067638165556)))) (node (node (node (node (lf 1597579) (lf 12214501430) (lf 1597579) (lf 1597579)) (node (lf 7717969971) (lf 6789140487533087719438) (lf 7717969971) (lf 7717969971)) (lf 6510338079) (lf 3359103)) (node (node (lf 7526974222789667537028) (lf 140754333794312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953526453) (lf 8560081973902582349860) (lf 12953526453) (lf 12953526453)) (lf 7449976939) (lf 13087801408)) (node (node (lf 1220745) (lf 16846258284) (lf 1220745) (lf 1220745)) (lf 1441187619047702584) (lf 69826975227967) (lf 85768349794332)) (node (node (lf 7046832165) (lf 1130533262130511942) (lf 7046832165) (lf 7046832165)) (lf 8707800064226900869260) (lf 3547567) (lf 864785692092792876))) (node (node (node (lf 13221798021) (lf 112155823800392) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 127554355527716) (lf 101716973740197) (lf 101716973740197)) (lf 106994141370981130044981282) (lf 107212853067804)) (node (node (lf 26939175837705) (lf 1062934733606715404) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564851) (lf 8781478938181588418608) (lf 1564851) (lf 1564851)) (lf 8523735147) (lf 139646433230915)) (node (node (lf 990895282651873420) (lf 1130534359360454692) (lf 990895282651873420) (lf 990895282651873420)) (lf 614467) (lf 3318163) (lf 10469769244)) (node (node (lf 59926672416805) (lf 140754334613612) (lf 59926672416805) (lf 59926672416805)) (lf 1712209) (lf 3539279) (lf 12080021550))) (node (node (node (lf 9740205138888510980100) (lf 17046683732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424633258007) (lf 135251742343216) (lf 65424633258007) (lf 65424633258007)) (lf 7852597349) (lf 107213926809644)) (node (node (lf 936845489248239752) (lf 1130534357884059662) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094074925) (lf 69826975260759) (lf 9371720687753653223440)) (node (node (lf 1466531) (lf 1130537658029604902) (lf 1466531) (lf 1466531)) (lf 15436669122) (lf 3473693) (lf 7527091324072197799966)) (node (node (lf 8707709976289488486540) (lf 1153011673687425032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 64327135158293) (lf 3408225) (lf 112156629106734))) (node (node (node (lf 81000834017446539126980612) (lf 1130494775062216712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 127557308317776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047274535) (lf 1335342)) (node (node (lf 99516339626117) (lf 16845668388) (lf 99516339626117) (lf 99516339626117)) (lf 8523358271) (lf 2007225) (lf 9664266256)) (node (node (lf 126456052375714) (lf 1130512370469748792) (lf 126456052375714) (lf 126456052375714)) (lf 1053954476615417994) (lf 3522863) (lf 864785690750468140)) (node (node (lf 4362477615) (lf 90169349013516) (lf 4362477615) (lf 4362477615)) (lf 2056413) (lf 3244397) (lf 9371810779537410097204))))) (node (node (node (node (node (lf 1106053) (lf 12080382004) (lf 1106053) (lf 1106053)) (node (lf 35737416605713) (lf 135249326424076) (lf 35737416605713) (lf 35737416605713)) (lf 2056403) (lf 3252619)) (node (node (lf 112710479093899) (lf 1130511267736879112) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737953558581) (lf 135255500439656) (lf 35737953558581) (lf 35737953558581)) (lf 15638257831) (lf 98962489499700)) (node (node (lf 12282159251) (lf 12349300792) (lf 12282159251) (lf 12282159251)) (lf 8523341871) (lf 1153056760913526968) (lf 9664364560)) (node (node (lf 3825524773) (lf 1130512371275055172) (lf 3825524773) (lf 3825524773)) (lf 59928820162573) (lf 3424567) (lf 11543101484))) (node (node (node (lf 4630585349) (lf 139650191573046) (lf 4630585349) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 7674737325460087685134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778271) (lf 3506559)) (node (node (lf 3154255887) (lf 10403020812) (lf 3154255887) (lf 3154255887)) (node (lf 499739) (lf 6789194543922755797030) (lf 499739) (lf 499739)) (lf 7315742765) (lf 13691805772)) (node (node (lf 1286299) (lf 16510050422) (lf 1286299) (lf 1286299)) (lf 141300197744817) (lf 14093884494345342271550) (lf 819740900531290140)) (node (node (lf 7046897713) (lf 1130534362313244752) (lf 7046897713) (lf 7046897713)) (lf 5436432399) (lf 3293509) (lf 94564443029548))) (node (node (node (lf 9597689991) (lf 786504) (lf 9597689991) (lf 9597689991)) (node (lf 6936804533563976614036) (lf 107763280150566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1925351) (lf 774706001822973982)) (node (node (lf 97316511015049) (lf 10403037198) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466523) (lf 1153049060304551992) (lf 1466523) (lf 1466523)) (lf 17047609578) (lf 7084252365015470014480)) (node (node (lf 855771350710796430) (lf 1130504672680280102) (lf 855771350710796430) (lf 855771350710796430)) (lf 1728707) (lf 3547567) (lf 94568603549726)) (node (node (lf 90673421238059478307651596) (lf 91268592222216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510223377) (lf 3539285) (lf 12214255662))) (node (node (node (lf 9597722763) (lf 138004279394331) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730988573316399126) (lf 130854232637496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15906709733) (lf 918828887084392492)) (node (node (lf 12013723795) (lf 1130512368053829652) (lf 12013723795) (lf 12013723795)) (lf 499741) (lf 17114783927) (lf 79171280027664)) (node (node (lf 810742502000967812) (lf 882802294390292528) (lf 810742502000967812) (lf 810742502000967812)) (lf 44535120453701) (lf 3473695) (lf 10603790366)) (node (node (lf 61026184060943) (lf 6789194527430081380360) (lf 61026184060943) (lf 61026184060943)) (lf 65426781003799) (lf 3162467) (lf 139646433132590)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (node (lf 11879678096) (lf 1153052355886694412) (lf 11879678096) (lf 11879678096)) (lf 9224371956932425629850) (lf 3375485)) (node (node (lf 95118293082253) (lf 1044920334828765192) (lf 95118293082253) (lf 95118293082253)) (node (lf 106115288719541) (lf 17181818990) (lf 106115288719541) (lf 106115288719541)) (lf 16577781959) (lf 100061195821110)) (node (node (lf 100615985488007) (lf 16845930564) (lf 100615985488007) (lf 100615985488007)) (lf 17114341567) (lf 7852630077) (lf 711654506118758428)) (node (node (lf 3288653833) (lf 1130533261996294212) (lf 3288653833) (lf 3288653833)) (lf 12249124496039062568972) (lf 3522875) (lf 810742496564248620))) (node (node (node (lf 9463472261) (lf 9371864829330008408128) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412517) (lf 91269531746326) (lf 64324987412517) (lf 64324987412517)) (lf 193520556818512) (lf 810727102260609040)) (node (node (lf 711647915559436422) (lf 1130494775330652172) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 352283) (lf 8707800042780114944038) (lf 352283) (lf 352283)) (lf 130307833233612) (lf 139646433132611)) (node (node (lf 1286173) (lf 792723704772952100) (lf 1286173) (lf 1286173)) (lf 869299194305118384) (lf 9408965512754617893054) (lf 105563585773596)) (node (node (lf 11611234443) (lf 1130534363923857512) (lf 11611234443) (lf 11611234443)) (lf 7449698375) (lf 3391821) (lf 9371864818334892130348))) (node (node (node (lf 10134610055) (lf 1144026463994544204) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 135251071254566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1990891) (lf 918821190502998046)) (node (node (lf 114908697043081) (lf 792718756098211854) (lf 114908697043081) (lf 114908697043081)) (node (lf 2056347) (lf 8560226107782356140102) (lf 2056347) (lf 2056347)) (lf 16577880243) (lf 86871082516496)) (node (node (lf 8191210140077751713934) (lf 1044926383417786406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 97926681115943859833552900) (lf 3244301) (lf 86867056115742)) (node (node (lf 97318390243469) (lf 108860778528776) (lf 97318390243469) (lf 97318390243469)) (lf 1712332) (lf 3473751) (lf 105559559241774))) (node (node (node (lf 1155085) (lf 1130481580922486792) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 127556503011396) (lf 135802102669463) (lf 135802102669463)) (lf 16443547845) (lf 11544059948)) (node (node (lf 46732801187861) (lf 140754333892628) (lf 46732801187861) (lf 46732801187861)) (lf 12685058221) (lf 17249001705) (lf 98965710602256)) (node (node (lf 8412526040113556504708) (lf 1044931880975925296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729259986953) (lf 3391789) (lf 9371864810638310735902)) (node (node (lf 91277957880799342247591950) (lf 1153029265873731592) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 12618104422856248672278) (lf 3342691) (lf 786478)))) (node (node (node (node (lf 1597575) (lf 112162400469046) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 114358739402766) (lf 1466419) (lf 1466419)) (lf 6510338135) (lf 3473789)) (node (node (lf 112710479093893) (lf 1130534357481406472) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953526455) (lf 8560036937906308562980) (lf 12953526455) (lf 12953526455)) (lf 1908841) (lf 105558753960000)) (node (node (lf 1237141) (lf 15570526312) (lf 1237141) (lf 1237141)) (lf 1581121) (lf 208914994790460) (lf 7084324429206577840156)) (node (node (lf 7046750217) (lf 1130517868967493702) (lf 7046750217) (lf 7046750217)) (lf 130306960629957) (lf 3473729) (lf 819749695819005996))) (node (node (node (lf 10000375941) (lf 1144019866924793920) (lf 10000375941) (lf 10000375941)) (node (lf 64324987297813) (lf 101166076067876) (lf 64324987297813) (lf 64324987297813)) (lf 827459) (lf 107212048171024)) (node (node (lf 86871016292486) (lf 1130512367516958732) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548459) (lf 1153052357631524902) (lf 1548459) (lf 1548459)) (lf 1067481769849749676) (lf 1335392)) (node (node (lf 846763051944411276) (lf 1044925283906158628) (lf 846763051944411276) (lf 846763051944411276)) (lf 1153027620096901296) (lf 3187075) (lf 85768350122012)) (node (node (lf 59926403964965) (lf 1071986464089030764) (lf 59926403964965) (lf 59926403964965)) (lf 12322848423588385046542) (lf 3359055) (lf 11543429164))) (node (node (node (lf 13355901063) (lf 704596) (lf 13355901063) (lf 13355901063)) (node (lf 31339772698647) (lf 114361021104176) (lf 31339772698647) (lf 31339772698647)) (lf 8929278100447367282850) (lf 13087522846)) (node (node (lf 936828446616682632) (lf 1130517865209397262) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362575917) (lf 1153051260938453072) (lf 4362575917) (lf 4362575917)) (lf 16443662517) (lf 7084324422609508073488)) (node (node (lf 1351843) (lf 1071947981182058534) (lf 1351843) (lf 1351843)) (lf 1630279) (lf 3211543) (lf 1144001175226794014)) (node (node (lf 6936768500368374268044) (lf 6125057697579801018376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027423888) (lf 3440987) (lf 5637734446))) (node (node (node (lf 42334217707533) (lf 16845438984) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968320663) (lf 127556637229126) (lf 135801968320663) (lf 135801968320663)) (lf 7449944167) (lf 5637693486)) (node (node (lf 10537312389) (lf 1130534358420930582) (lf 10537312389) (lf 10537312389)) (lf 4362592311) (lf 17248985321) (lf 7527136352371890192400)) (node (node (lf 56628540203047) (lf 1130534360165761072) (lf 56628540203047) (lf 56628540203047)) (lf 630859) (lf 3408175) (lf 10603986974)) (node (node (lf 3288719405) (lf 1153052355618258952) (lf 3288719405) (lf 3288719405)) (lf 1827037) (lf 3309929) (lf 9371765743541136310324)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144014369366638646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 7305649321597894688782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 778327) (lf 3383707)) (node (node (lf 7527046280383705464964) (lf 698136016963354636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515701) (lf 8560118002699601379364) (lf 1515701) (lf 1515701)) (lf 16040960235) (lf 1597512)) (node (node (lf 1515657) (lf 15973179502) (lf 1515657) (lf 1515657)) (lf 1441187619047702576) (lf 1720444884563640414) (lf 10469359644)) (node (node (lf 3825508361) (lf 1130534361642156102) (lf 3825508361) (lf 3825508361)) (lf 8707854109071898132620) (lf 3178821) (lf 105564659515436))) (node (node (node (lf 7231862348606289805445) (lf 112155958018120) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103916265447589) (lf 135250937036836) (lf 103916265447589) (lf 103916265447589)) (lf 1892581) (lf 10940022812)) (node (node (lf 10035389090457605750796) (lf 1071941932861472780) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1564843) (lf 1153022671488221232) (lf 1564843) (lf 1564843)) (lf 69826438324271) (lf 17046683683)) (node (node (lf 10551816850382935736334) (lf 140754334023716) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 680003) (lf 3416479) (lf 1144000075715575836)) (node (node (lf 59926672416781) (lf 140754334679156) (lf 59926672416781) (lf 59926672416781)) (lf 6510223437) (lf 3375445) (lf 918834384642424878))) (node (node (node (lf 9731907719) (lf 786518) (lf 9731907719) (lf 9731907719)) (node (lf 65424633159703) (lf 17181311024) (lf 65424633159703) (lf 65424633159703)) (lf 7047258181) (lf 810742494416699427)) (node (node (lf 1543675923) (lf 10403086356) (lf 1543675923) (lf 1543675923)) (lf 4094074909) (lf 69826975162455) (lf 819734300642885648)) (node (node (lf 1351717) (lf 1130538757541249062) (lf 1351717) (lf 1351717)) (lf 13356253318) (lf 3490077) (lf 819742000042917918)) (node (node (lf 8707709974640019669132) (lf 6494001586253917896712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 64327135043605) (lf 3473761) (lf 13690830894))) (node (node (node (lf 86321394720907) (lf 1130500272620437512) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076626847213796245654) (lf 130855843250256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449927719) (lf 1597486)) (node (node (lf 1237015) (lf 11141341222) (lf 1237015) (lf 1237015)) (lf 4228309039) (lf 2105577) (lf 1143993478645612560)) (node (node (lf 126455045701766) (lf 1044936279022436408) (lf 126455045701766) (lf 126455045701766)) (lf 1679437) (lf 3277107) (lf 918828887084220460)) (node (node (lf 3288719377) (lf 91268860657676) (lf 3288719377) (lf 3288719377)) (lf 1810587) (lf 3309933) (lf 918833285130944564))))))
set_option maxRecDepth 524288 in
private def p16980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e3e188827c971b0a541974b8b86fe12ba5c4c57105612e1e2188b858afe17725c1c221048d0e061c0858a96cb0c34199460788c6019401581bf00fa181c1a54b4187062d0a58ec2b702792a7622d8498953717cc24c4a93862a28e6215814c8bdb00ac2f6434d88ca0d32508c2ed0275187e18681468c27012c031460d8dea040438445e18bc22a7c54a8191153517ae2f58a108c170a6413f45eb947617ac026835e8c13121c24d46038856053a300c37b00d917be233849a8bdb0e145a145eb875628e22f1c07f003d17862f08a9d031a2a5a2f0c195034e2a4a2aac48d16f500162aa800486470b8c19145d985ca2d922ebc1591639078602881e086b70cec1ad459d877e2d0209fc125027d050e09281428267048c0994135824604d21a7c339069d05160928144828304940a0417982a205e22b0c59d0ac117562f185e08b77178c2dd45b58bc616d229dc5d90a7516ce30185b28aa7180c2a945838c12160a2bfc6130afd14e630985388b5f184c2d7458b8c3e162a2c2c61f0b09087e300821e8a9b18342a645358c1614d221ec5ef0879174e2f6843c8b1b17ac21e43f58bae0fd22c5c5d307e915fe2ea83f48563163415845398b160ac210fc57f043d001629c80048a6b14d4002453b8a7600120b7c15702dd2cfe2138b3e965f1424597452b890e2c9a074c12b01d106ce0ad81b287b71424295417d82b205f21bec34506f904de09381368273049c09c416d82ae05b20b4c15702d105ae0ab816a82f705640bd435186820d42113c15d044d0d1e1a383da82cf055c0b34149825205220a7c129029d051e094814697030b9c289435386820d4a5bfc051164514b6284852c82ff007c225817e96fb041400f41e1818e018a0edc1db056e07822d3c04d0b23122c1b2428186860a022b5c5910ad509a613482d086c70d8c2d34b2d88362cb25bdc15902fd06060ac818096f317742e0c6130b810d3619c834c84ef12242fb418380aa056413b818296ef014c1b24181892206025bac56b087a16442f74b738906126a2fdc60d0bf5135623283df09a92dc60df846307122db22c4c61f0b120ac25b7c44f09892c560ac8b1486ab0d041aa4b6d893a12b2308c44b089a007a2f4c60d0bd210f229ec53d0b4d09b603380c30161060613681808bef127c26243e98ab615920e9c3150856052a0e5c1d303960b421b1c4990bb217da1b0c05906c10d76237861086b712041f4835a8503123c026836284ff09fc15e828084a30d0c1ae424d84a20ad41264b6b824a106c184852315c6050258ac05916292c962738b2496d32da45b58a3d033e29925b5c1a3035628da5b4c9d1139606844e24b6782ae00e40b344b985f6107459944b58972110425a4b6580ee2ce425581c716c7185c2b8c6030ae12d860d681f082df11cc0b74b5f8a1202d2577caef03e12d761e0885296b7019c04f41838922060a5acc6290b1f0ac42ce858e96af09945aac6230b0f18242c3413d824e04f25a9c06701392d460ad81af003d2d3e00a8456969b0f845a5c6150b8718242e14611868200d41aa44cd88ae142c266840e86370be418d453f8c2214fc5a4c5dd08612d1e16c831c86970ce41a545a98c1616a25a2cb45168e292c0c28a3c968f06740c88a32968b28d452c818b14852d0e19c845f06e20d2a5a0c377071514b621583150a59131e18884c696672ccc2184b3f824a0c140548142967b0c3c28484e30a6214aa59dc2f9163d2ce617284ab0a292cde16d8417166b10cc599c31f166317842f18598829704a40a54b2f861e14b219bc157006611c4121816c866b0cdc1598334965b10cc595c525165318742ed4b2788d2126a592c3130a512c8e0ac848702fd2c86110827a963f0b6c18f452f8a1214ba302c34102ae00f400f453d8a7a181246dc8dd11b6103a58cc5d90b4d1746242836480db04b403645638ba2158a1afc34306bd0d861a1836095db2c642b145b995da16e258ec50903061234248852e86c3124c1b04b1b82b2060a58cc61f0bb50d961a1836496232c442194b0d824e2c3258bc2eb0661181e2d1854f8c0e153a585c127161516de30f85b68b4b03c42d285558c0215522fec6070bf9168630685a0962b124c0c045c98c3e1722589c55b0bb9150e2a185b88adf184c2b74b1195d21772587c5c90ba3187c30745cd8bc617422a0c5410b992c362088b0b85da04f204cc411013114a628485289613127c2584b078b06182430a4b05887e110426145458a8a1862581c61d0c1d2c06175832e95ff0a6c56f4afd82b605741684afb831628fa57cc5430aa602fa57bc5950ab7184c2ad4af595e20c6a2c0c5950c261602579c3d907dd04c6091813095e32ba42ca45e785e203e409d44c984260772263c1290216052a05ac4c7088e1322059c0b3002202d22cdc6290636151e2a3859a8afb151c2be45378a6e179c21e4aef95d61492576c6030c492bae31285798c0615e22bac61f0ae9038e071801e829b04a40a64ae98c261842573c59315cb187c2b14ae38c4e15a62f185688c3b187c30e4ae180de077256fc2e9065d157e30e861f0b250266093809905e604f22a8c2f905b2048c0fc831f00e6166409985458a8a157a191c12300e604cc05f855b0c261542190c419086504ee093813a85470c8c151832095bb048c16c813095b7049420e82fb0281) (ReplayFast.packedGroup 6 0x9c45941bd920617440de82c11206192461784088bff07e436d44098dd22c8c20445d185822254617886d076a1744444459185720b1c5da88d10076092a012c025004222aa160c237122e13cc01a849f080a0b042c884ff07b5164624184c2849f093c1b58b731331093e5b9898a846f240c0d48874837b02f445341bb825604b43084035920600d448d417f80ca02ec03e403585720b2c0ee817f037a21d40dd8035121a0ffc2068035074206fc32e41bb90d200d40198031037622ac0ce88b909f6228c45588b305720b1c461824f046d06f645381bd02fe17fc2c88607035230bc46c46078352181c4c5803d0337066c49b4607817a0dac30345918b2206a44cc466587120dcc1a5465d87121eb22ffc19b0bfe016c61581bf02fe0ae416581dd081a04ac1ff812d0c0a00ec23483a1034a1974613818f129223844ad838907be1ea232ec18f128917fe0d2852b0bfd181e1c486068bff141449843538bfe2c641a5423787be08dc3c741bd837a0d4c47d4659883a304a1a9c353037a30ac0cd819d16f6121c4474649985e03521a9c8a707fe10340bf803507420ae416581dd037a247c0dd80350c9224cc1c4877f03ca0d4c4964649806a06740c286490712262c59189488c931dfc0ff80610db106f648f83ff081a04b40958605074205fc01982b9059607740de8869031e22b45bd8487035222e20dec12d025206fc0de83890efe0d4c05b840886a71dfc20282c116f6124429784c10f5d06f6442818f12922dec24381a9131505fe15c82cb03ba234432e82b9059607741a981bd037604ac09686590c9226dc0f2895302b205fa324c659025a04a405b812b025a10240ac801f068219220ddc1bb185222f20dec3530cba0ae416581dd081a04ac1ff812d07420d0400f8159185e102432c81bb037a22f20ddc1bb037e24e2204c40903ce078c4ab4409881a10141ff8409119a079446d43538cba0ae416581dd081a04ac1ff812d025225cc4588975125e0d4c0e083a10682007c0ac89410cb207a405b88ce8cbb0ae416581dd081a04ac1ff812d0cba25cc4588c2d125e0d4c1d08341003e05644a0844d088a062c24d896e86a724bc0e0812b025a19941c489670682007c2228352985b0ae416581dd11a106f6456889f1156078c0de865891a304ac0968c2c8cbb1974095812d11a206f40df88ab02ae007c618c45108961312617c12d025202da616c16b02ae110c00f48d185720b2c0ee812b025a19bc338801e8cd30bec18e4665825604b43328669003d192609486690c9202a44688389113d30ae6158185033621ea615c92d031e21e24d4c9a9033a064449649a9926e06144a7465d825604b445e865d003e055c49c81bb05720b2c0ee866e8cbb0ae416581dd0cba254c4d48185127126a6221816a8cbb04ac0968159003e110c32e89a902d624e24d4c443091a067424d89a88cbb19740de86708cbb110c32e81bf0ce119760b588aa8cb304ac096865d0cb2007a614c1bd1155309e121816880f701ec0994c258836048c2bf4c23835a029c6114837882e106c41b45cf8622042c0a34543876e150c2e74c2383f6308618384c115dd307e188810f028d30766078c1b962610c260cc3c70832305e6078c15962610ca609c14318232bb42184c0f85c601cc0994c0d87aa0e72605c06f01420362604c0f90499301616b81f918092f361788bcc980f2c4459c4c05835a071a601c3d90b153006311852297ff157c2914bfd812204e25fdc49102f92fe6037813697ef06b40fd85d897d30a845f44bf188520c242708bf097eb0ba45f74bf380a205ea2e9c5d30c292f3607c81368afb11b40b541f183e215f41dc4b5981d62f325aacb590a45149e5aa852697e304042938ae3028915b62c4856d038915a62b481f097df0a741984bed88da05a22b4c5690af52fae0b981ea960f2c1c11c4be985da0cc25f3c09116192f9625585168477134c11d45d38b860f9229dc53b0ba52f8e17e852297c30efc2164bdf85c2134c2894bd5879e0372045c2f3011e04dc07980f717720fec02f801f16a22f54063806c8103022c040801e88d710041cf437b86f60e7c1cd846b06a92f762a4805c97b72bc428a423b85c208ec2894bd9891a05f22e3c5610b8d2f5e150832e97ab023c09b81dd03ae03dc236816c97a70c3c29882eb05420cc25e8c2e7094a14525e7c0f904952f36268824a9797023c09b4bc985420cd25e3c5d508592e361858b8c978b2d8c0e242b1843205cc158857903d92ef627082191779094624782508b7310941bb85b897871304292423b960e08ea2dcc5250b720ee25e0c5b50c4d2efe2e183e0977b2d642934bbb89c2148a2dec0ef026915f62be85bc8b9b1734313438d8c2e16cc1c64bb9811e04f256fc30b051e2b7a5dbc0ff09b609f25dac46902d12ece185829506612ec6234803302d5038e02780e281cb03941134baf80a22e421a6c3df06992eb6028855496df11245b74bab807205aa5d4c32705a12e8e2398ba2848b00ec238824502d92e9e2e583ea974b128c0d94ba3807a0d525d0c24102d92e7e110827c847b2e745bd843f02da05ac11e81c905a209ac0bd4b9d839a08fc0b34b9b88e205b21b2c43f06c92e66234816a972f11cc0b64b95839e05aa5c9c03302cd0e8e07c82f1082204ea1cec39d07f60e8a5c8c48d1635)) (q (ReplayFast.packedGroup 6 0x136412441af85f20804177822105b60c7c2c9859515ca18742a1873f035e23ec29041af84420c4408581af04f9175e21488c68a43197438843c582122df20eac04700c506be26d84c10a41060e0c181af0442241c16d892f0bae0c7c2ca8ae90e3a16542ad81d4835f060c0d783a3110906be05c8183042206ba0eac7b9181e1cf20d7c8cb120e0b6c18f85950ab61ccc05c83d5078a295a0c1c1830172241c0d782210bae0bbc16d831f0b2616545728ae90a86075438ec9350bdd07560ea871c899301bc25284c891f71c44051871c8307060c05c80b311860f5450b83c5108d060e47d818292070d6453a48fb862a10ac48188fa8307225418a842b030623ee05c8907042623ea3d3c16509b209320d7c2ef044206ba39bcaf90acd1cce3998c0f0f4d075638881d50e6d253e10b858892930c140a1494582c603ec126488994462fcc55341d581460c1444441af8626142409482c702160b440ea81af00a202c24a0c54517011d7e051875e927702cc4618a14927324cc5e6493782c62d4a49ac4d10a2524ce0a68067117124c602a8b7a925f10ac263492d95ee0c7a492cae7063d175e17c82fb0ea5060e0c185d700a2075248fc5d700a228e248dcb3b122f164c486cae5167d241e10087ee92072ebc2eb8055029d23ee3f7882511d305cc1458aa691cb03d400f44d589aa0d32455c6bb0d6e115a442c8ab10a622143dc48e189e2225246fc28b157d236e14f88068ad32cfc182856891b300e45cc48cb85f2232a468c2071109233e3e781ff14261f3c4068bf3119b05cc0ff8a4291970bdc3e248c78146050a09fc101027d230e05380a50ea522e60a5814d009e02c2459c04b02f522c610a8a5e915b029421381429157081c3dc48a385961224296489588560c54297488f84022cea03bc4ab00ed22362a3831c9113108c0a1488585b62ce42ec861b0552151c18f488180722e5243dc10110f3108c0a045b5858a077a0e3c4e509d2115a03bc077038d15ce2da857290db08845c7486985e204ea045c49f01150cce18683328c93105c579460588ee2a722ffc2010bfd180e2128c228bdf0bc45e7421f82aa087a03dc2e300f51526214854889870c0c26145d185ce04ca136c05104d91646026878e869b00b41a6454d85ca2f921adc2f317710116022835a82df00f40b745498612148a2a1c2e70ab62ba40988b59170114f61738130898710845dd449f811e2f32233c3110442042c148840989ce09f21cbc41708610016032802900090cce1058332872710c41c8cb290a450b2e215831507b50b1e085831104f10b06208813c849f01d409941d5862a180a0cdc391072e103a078c41f07b2150c1f640bd8916130a02ec017169d00d622f834a804b2c4428a40239236009407882c70596066c0c0803500b203c4163819b08da060401a800702d606d40ea816d04820b2c0288041017a01740d488e9117223640118065133211b41da83ab135a269424f84af06fe0e4c03e824f0a9a2f7202ec0f1058e0b2c0cd8181006a0144236800702d606d40ea816d0482010405e85d112d6233c47288b100ca0ed4011897500ba127c2a4854d171601f20cdc19b12de068c497419b8352066a0eac1d5035606a44b141d5881225ba078c5ef110a21d4243850503aa03c44a041d5831e064c4b1418180720752012c025123504b6456888f10f606544404025881a00941ff8181025a221415c8467110222ac160888e88cf221409682b908ce0b044634467910a04b415c82c111450ae6468887910f6061c440412d804a221415c850502590ae620683ff030315f40e88039007a21a2096c12b0c920ae42aa812d08ce232c1d68180857304ac02c82b9111a22241d5886c8573232c46d83ab030328ec0d189a4825b223443683ad112904ae46188b3111d009647082c705720344466846d0afa074401d80250a0a13ec2c8402582d208a4096812b0c0a0094486891711be065c0d5837311fe241c0c08c27124e2494265834d09ab14f426a48cd919a0b1a470c2c7000e15f446648cb91b2068c46548db9332068c49a42c7910a21d215cc88510ea2334236857d03a200ec0b48215053a0ae4163824b09f622f648381ab122d22b645688bc919b233428282c111a323440cf8193125923464a281891261233647d81a3122d231e4bf81a31261228e0d588a29187230c4a78189126d230e0cb81a3125922f64bf8197128922ce43d818b10f122b60d58193129d22ae0d081ab10f1228e447819f126d075623681d502d5221645182c111fe047c483818d030e2212451c11f120e245c0d081a7110b23ec48180330af921a61cd84b489131224262457d83a215f23c7c0cf005e018a11bc12b025a08da32ec42902851926096812900a202da308c2e70a29181e573831c8ba325bc1b7896a88cf24ec0d189ac85970b2c4a081a9129d0b2e0c7819712dd03c60d28944800b001407841bd8b12176a05ec0351206229c05d80bd118e011c43a4035806a240c0de815702b226a20dec1bd08ce00cc16585d11205119e1658903025a04ac00f8443032206740d381bb11f623fc483816d05222c6a165c917006b06f401a82cb0572119c24d8447037600cc0eb84b08ba3067447d42c1890e17ba11bc1570066007a012c12b025a009430282c0837b08dc0de8916881306944bf42c18042) (ReplayFast.packedGroup 6 0x270e10783348b7b0b7c2de49c18142173a04bc41101ee025a2cdc59b098522f616d828717be22c6578831a901b2bac0f7422b820220320e1c1230456070c09a475380ba201c3a988b101722702458c73d135a216a2ebc3070bad1d4e45e875301720c5c45848bd917a275c4e18838938f05843dc49c38f7201740b089c700de2c344e149d780ba1cf43dc807302c2271e5048b671481025e04b8138938302644e049c585b61452266c48f099915be0d682dd0a71145e1768b648a230b8428b422f95d214442b78539045e07124e1c4b51516236e46d87b893830f4c5ae8a82816311b425740138032004c058452f89ce14ba4dbcae5115908e610c82388a4f0c0c29382668b0308641438580935b25ac2a28bde935325cc44649a5861a2f5a4ccc86309821fba118c60f0ab20b7c09882311701262e2428456845b0ad413e41c3846608b45c481c284570b7411549858626139c4bfc53107b525ce1738972845715642ae85890ae20ab411581c2901b0c0c2708b5709850b1e2e7810b101a0b1a456c30911590aa623682a892eb11a40b642a9806605b20f9c4bb164907be0f982a903dd25ce2ad8ae9026208d45c0496b85be03bc098496781de08ea4b2c2f7063921ee180887a92af068c563494f807a2e5a2c0c3190b0208e24a1c047016122f602e8806813f00e45cd409d8036003404e40118022001c04f461388520c240a0402f805e184a32ec3090cb9091e45e8033048d25060ca89e491b712ac42948c396c6144245ec24707e605aa442c46d0961097618184290a9209740a0424d806e00e4126405d80ba08a446d45d993a2271c0c589c48aa30c54499406980d22e920afc2d7063d017602e87ef117a057c46181ad0bb20e8c429453b87e62eac123452188520c24572861d0a410fce12384710495092618380a7098210941e0837703e1057e39e815f0fde1544461417785fa0c7a0afc15f107105d60bb81750a75057e3f782e9110a01741f982210492092c0af80eb117a0b9c098855d0ae21ee40398935835a070a1f9c7ef05d2221446181ad00e60b8c02e88bd0246303c2ac855d0ae2070c0af882504920bfc4a743ef883e16dc2e483b907e60fba483c53117e9237e578831e919f14cc52f48cd861a053203bc2e50a9a2d8c03b488591861344442873c918701743dc48bd83f61ee2442c941181d220e1868afe90eb0684554480d89d209f23f4c9e113ae06844f1476392d6272c522819714c91d4e0ff82050f091cce57b831c8beb029c05f45678bfa17d2127c30d0661060e173824e82e306940d4818f155501760c1805d02e20c3c41c4171830620e414e805d06161ccc2b3830d116605c419a473380ba0c2c4128567119a1fba2b3c05d0616209402e830d03ea218c3f781730acd13de528825914d504b61b489f080bb060c02e812d053a1ccc09684f7052624d2399c7cf0ec6028c14888ce89ef060c27b87cf025a017414988cd101913de14e812c809f052c027814c81fb0bbc07e8095026d13b6307861d098513965218a1303d2296a248c2371106069c448423790fe25940d5897082e305c40be8bf3090e08dc29884f6846f07fc46189c3111206ac51241bb92ca250c0c9887e825b060c02e82ef065e20e2089c90713c9017614f805c822326144da81ab1139017627688df022204b4177833104420bbc0b2811304fa124427284ef16f6012c02e84d9117a21d2089c159017201545918b7b0166112c11082ef020e044c5b48163039e072400f81bb0e65044e1778113048e058c0e781c9046e007c399c2d1081601b2276c111025a0884085827d028e13a6248805116f504b60888bf3025a05f424388b3110a230c4e081ab143104b649a811191be04441778331044209ec13c82ef09de13b4274824b022604b2388c347081d04464b3811111bd159e17f88c30eee19744ab856682232fd429884f7104a04440b988fe89ef1f143f487f10ea6088e2118309098604043884111822220940b98a45145e096c2788a4e82230bbc11184f701ea044c088804f0e6625bc0e482d110ee064c48044f785de092c12384f703920b444808909032a2462111c2230222012402789730e6729143998a1492e713fc4b5496f92de067c0c98a3292df271c0c389c492d725ac0ca819313a125ae52581ab138d259e094896709d30bbc11084d904f6059427484e51155259e46f88250fde05cc5fa8531016a2934260886292c72ab44f2819f1531256e2a1862092af15e447d49538442139c13d44c985ce132249dcbd917f614a249ac17b17e601540a3491f80962e420c1c317030523ee26088fa920f27740c589f491f7029c0f948df8172084a130c1eb055a0982465c42b062a247a463c2db0a2516d617785b5048d221605c893a8ebf12ec26d889483070a7c0c1473f884a2f0a399c1730ebd1c9e18f859315ca22b238ec2fb11591c4657181408a4315245db814088d7156c1038595063d06be1fb846a830702e40c18533120e22c40d787ee89932ba42ad82ef0a86174428a82c5099106be0c1890705b6148417e831f0b2a2ba429981af179a297c0e78935181106be29082fd0306241c16d831f0b2a14cc05c81af0e220bbc2a187270426237a388c2db05fa0c7c2ca8ae90ab60bbc162873d0ba2132428a45218306218a26cc50d03620b420b2c2ef02ca))) (q (q (ReplayFast.packedGroup 6 0x44422e8507093217cc2d0803b137e26545ab88ee807700ec5d0411186ae010408b843f02ce014c26d84bb092a120400c850d048a13f44ca88ef08be00b424c85f30be216842d4834b008a0dfc47c84af00aa26f41c488c50f1e0442029c16709b612ec0208357022e125424083bd0032102c20182c307fa142427c85330a0611740298179093217c42d48045076a211c424851b085a176c5728aa90ece23340a580cb07ae090c1d0417985760b0c197416780822462029c2bb0586014a08bc11702ae142c286845700321a7a08bc04108e211b422c84810032059c4d5898f137612642f985f10b4216a45ab804511da045c47a4167893a11c422c848109b601041de833b0032059c43389b1099605e428d851d136a140c4c088eb037616ac2f4815302aa1ad428781bd085906ee022811711e505e6284884882cf1274240833b0a1212642f881670a6e211426e884882cf1afc260867a80b70dfc015836306950106020817902ce006429587d900b61bf40ff81bb0a0225840c7897882cf059c1e8417982f2032c020890516fe063c480417988d22dcc0bc404188d201045b983d5019205e649083b51191010602084eb10fe11a400c8b730a56225c332887c808301045d883d5008f0b3415d8046808313fc44e401997460064020891110ee0dac487416788160ff427588d90741015e20583fd073606041cc405389d60cba023c0cf01a6077200cc0410032014c0238509016a015c4cb88d5075a267a02bc509016a015c46b83a911b9015e28480b5076a0eac4d340538032017c1ea40198066010400c844302da0aec164848f09f624644c98341121d006615d82c902f200cc031805300320aec1648157023a047c02b80810a76059a02bc03308160b3403180530506047c08e850d05760ff4164806d0736031c02b824707e612bc0ee42838f1e0324036405380660b24203815700a6007a02bc2cd0576059c0b6846d03b9014e08d811d01d10106020890f00ae014c15d82c902f3253c1ae848e80af01044c580571746263202bc041032e2e8c1b0894a80a701045d1888680830d0c286840b0a160b3c20182c307fa14241648157067226cc22f8373087a124c266845708ea122c1af804100ae014c0268873050621bc43e889b112e097c0f481510f861f240bc84bd09ba2dd2247c11d023e092a21ec9b306e609e6238846d087e117c19c82c305922ddc1b2804100ae0164026887310fa224c44c886f08fa02f444b849d03d210f444d84f504f2123a21ec1510996097c21e856b02f126ce4c5891880630b3420582c9080e0324067806d003e00c408d80e89317055c234898a891f142c284848e91d726c44c689b311d6132c58c4b59804e2d02249c50d0a160d0c249495f89ea257a5abc36906992d3e27a89b293171434285834313152d1e01c81cf01862d6a332c1e50fb10086010845b0cc92cae1c4834a910b2474275c50d09d502f62868509017913ae0e88884891f123c27549d98a66141a4c9c3691221117622f845d1325012e02589d896370bb409b4b19846a1352589c24116cd28ce2ec81a3032e28ca586c2fb083a2cd257cc0a5078e28e257bc5d50861241e18a890695e72c4c1cb497f861e25fa121c039039e05ac21f8930813f090c04f4af185de1364262496392c6064c0c389dc91b3073c46c4353871200ac1a98b70939728dc522818913952bae4968adc95cf0bf42108bff02ed271e4e3880695c31ecc255884c8723106c1c84abf96f210ba2e9cbdf09a6174a554c30902892a7e183818c92a70a4c4a9413f860204fa017c0cd005d093e176824e8e7f0c1c39f433385d60cca158c2ff05612a5e1818bbc8e670b643994a9588362cac2184a8385fa0be417b87c894bf0b8c09947338e6604ca3bac41b083a105c3ba4a4d8146288a2a2c54516710b162ad85d100de0bbc0ee82c50a8528562a185d1058a2b824f5c2fb168d252605189488927124c22b49e388362cd249bc2d916691df65e3862687230e4421944918402081c3c441d985de076449b81dc846f0bf459641a5846e12440d281a9130105c60b8877c93c30b64099417785b605da126c24d16b50e4e36e86eb03f21bea0c6c41b072505c60b8818d0322069c4f0418d82e2278c0c689ea93d310441cc49e781fe237a472c2f716650236046801e806f00dc47240318062239201fc0fb007d277e08088de93b701344ecc03300c5237e20e8c1102811fa646f89db13b2062c0d187e893b7237c0d581950fd127664ec81971529237e46f89db030e067c3f449db955606244f548df953e2a5c0c989da8efb1df45538aa90356277a3bec77d13d206544f3477d832e064c55d46d98dca07e436c46d791be1b5a370c1e703c6293236bc6d70efa081437048df841228523a5c2db11be231a366c6cd04121d2a366c6cb03fa1b323a5c1ff0e950b0604882c094b72ba459c4a39883a0bec517c43315da050a512c6070285288e1828658942f107417d8c12942b07f410186d29427105c1f546d783fe07dc36b49e583ee27924f8c12901ce053a4f2c1ad03d909ce5b3839c822b045428b42638b0e098a137c2190add039e07382d08397025407b813681cf09cc073411585960bb412783150856052c1378a930a5a049c28480e705a201a40e58115026d275e08c814a81cf039c267c4cf044d) (ReplayFast.packedGroup 6 0x8d402b402b8d3e04441b480bd01820dac4e8811f14ca280c01581170192047408d8a2d1462037c02485dd086a015c4d686ac809301244b985a50259032634f80bd018204441b48a0306d6274453e84510886034c52c80c9036a06fc2588a8481931a7c0888369017a03041b589d114fa032450c80d314b2280c08b802b08a2112c221845502fe153c2d1812d0bba10d4455412d95d201245c08465069d045e228844306fe0e242578a8482231a7c1a180bd14ea030453b8a7b06e6273c1a18017001e140c531806301a6069c52a40c18896110c24d40bd8d3e02f427f834306820304536836d14dd03061b3837114ed02f61a1834114e60d9c53d40b386e604b2058c54500f5027e0a981550a71016e2ee8059883210c202bc63700ba1a22029c3bf0d4d01361e3862a8093156c574853d07be2e02022c5ed06e20d8a018c26b04d100b623180b080430eac50d4019974604441b0802d0222262c01080310032055c022898d12a2009c231838302a20d2c2cf8193130213f44d8804d135e11fc024404d86861434285850909162c1422b4049931a118c19c80bd135e127429b84cb169d01160108045032e252a022c031005a008400c8b590b4217cc0cb81ab128e2a7423c895e805b0134088802d06c22552016c04d0222262c4d58197004300c41de805700420b3415d8157005a11a44c58987111600cc5d8897500a601344ce81dd070601244cf80c100890126286850b0091014e01680211316222c5d881b5130e11a401883bd00ae00640ab81bb1102267445b8463070602c42d185fd0a1a142c5b6899f0093120c3538456805b00840168910808b0eb446a402d80620ef402b802d008a012402d8892809b00c41de805700b5012601883bd00ae055c024898f08da06ec249804d12d1012601883bd00ae006416182c90502014c024811b162a0e1447888111202097c4944049923a06044544045805a0d0c01883bd00ae0064286850b02ae26ac4c6818108da06ec45d849308ae25c41c28951091626bc0f287d4805b01140248919121e0b0c164802d162a014e140811b023e09f2016c02d017a25640c88976805b00c41c1845b120211f40188019005a0d8c5a1402d805a00ac08e89db019a2292024c045031d011e02c8554808b00c400c80451122221c23b804710fe014c43580490bd9014e01883bd00ae2d1c1d6886e808f00c4022888707060ef402b81670fbd011601883bd00ae0064022804701660d84026c1911295011e023804c80931684024404d808a00cc01883bd00ae14240b5804d039e25a41c1885509821f7a026c03302d606d422d80310032013445a83870c0a159c5b6404d806605ac0da847708b600c400c838316da17ec024c5f315390116018898d07060112023c04d06c9011601883bd00ae045a018c0210032245401884a500a6027c023899b131a2244231816d0b2201140a7404788d2262c4458bb116e6011c024899e813f014c010809f1336069428089a2834b0084593897d090e064c4a6409f9366014e029809f004224440a7818f817a225a0a7c5a71241027e010809f029e140c4d1414f804206ac4be409f80a602f41b0819712b1014e48a8497013e053c02981a5122a027c0298111029e11dc0c781ab1211063e018845b00322a6c443803108b600642d080b110d609e444040538222053c23b803108b6006402985f30b42241427e8361037a221c44c80b1069a21ac0c78870837b13f42d0803108b600640cb894b12ba02c41a688af11c6063e0e78b1280a700c422d8052829f00840b6896d01a60126019801908060b0c02581d500c6253446a804903d21b8c0a780a50e9905b60bc8904813f245401884a50222027c019804d13b6011c1b2816a813f027c0d48886813f245408884770062116c00c835302da06a4435809f11320d8c00c834d10e209e401d416d83ea125c0d2416783ca0d8443e411180422442018c021003200c44c3899d08da13ac4b681671336063c445803302da08a40d3897d066e09044d0811111cd063e0b3899b09d606a44b6416789d611b44b680190c122dcc4a68665133d00c60ab83431316059c4d5846d09d6124c4b88951031e2244019804d13b600c40b64167910a059a0bcc0d313b5059e1b0890503222402088c45f069a13542d08439153500860888b5f0041030601983fd0182179c5a940b387062102010c0b30752008402b805b13720e0c08bc019108102ce01080570a1a02cc4c6846902f200844c4811702ce1294059898d08d200844c480570a1a142c0ab848308ae06f445a83870d4d06f6059898d08d2055c285850d0906115c007816d02d62eb44a5802100ae0b341fe888112d2063c44380c10bce07620b3c02102ce26220ddc50d08da074425b40b38042262420182c307520eac4c888d3175a252c0ca8197032225ec4438969018e275c0594179895e263a0b3c3ab11a5045e1d489908223008448a40b180562caa02dc50d016100860b38021121206ac0ca81a710ee240402580d31209008601084f51251014e00c8498808b0d4c45d4041875e162a010c1670082120400c850d16be264422f80211372060423684af00b62302010c45f0902006424c85f30be216842d4804511ee046c44b8027004206a41a588c112ee0dfc06883d28083010408b843f02ce014c24084db0032)) (q (ReplayFast.packedGroup 6 0x28c39b411d830a140408e43bb82b2056c0ae88ff14a224045d4431d85ce0a2c18e41d589a607521d7c3a9063d0eae20d8524875316641d2c5d501190e7626080a917e10e6620e8948842b188439f4205840a19ba00ec01d02b2055c2828b44803b055c0ac801d089a111424d420589561a920eac3d903a90276229844502b6055c04e84af03bd061651985d91496062451e40638cde2ce43524015802a19bc1028215030a018a10ac39901720a5410a418582b2290c0ab8a350312047c4e4406382b2055c51b8a45030a294a00ac0b9001a00540ab815900c625ba1ccc0b902b2003400a815700c6272a1c4c48516ed0506303814086bb0bec1008925129103161ac83ba804b00945e687f5103a2f7c30c85d500b22092033c77d0e7d00963e38067101e009410081f90dea023c3cd4025904a0e2440b8067101e0be41ae86f5011e1e6c16b8025104e106c1df8b34804b00943b088251526031406183bf14ad0d761c4881700ce203c17c80250ec201bc41283cb06ba2a4c05080bf0aa6165c58f435d80ce0d744074389804a1d84033880f0122026404382110bfe233c0c7c42b031d060e2558366804b019c40783890822205c0c186f5011e1e6c255802487130e241cc86f50122205c3cd839d14b617721cec825083a2f821ccc79b00ce203c10382d705f61c9a1c4c35b0dea060e412806715f2203a033c7c70306209c40e8067179a0cd43fa406780ce1bd43e38183104e2f9c40b808f0f360e1600b8b38830714c40c14383915a2bb40464067904a0f1c0338761104a107421a85db15ca25243e341838542060a19ac01717bd060e1768331066a0e0c10586f50132205c1878827103a20941e581828707270c5f388170f3612d42558a8a80cf2094410806701fb105c5a4406795d22074186869317be1fd42f383a3179a0fdc40b814d02962ce4033879b01fa0d321b6c3a5075215fc310851e86cf0b6c5ed831e86cb0b64039846b14bd0d8e20d835f8a7e2f7a012c411104a205c1df841905b600921aec82705fa20941e5824f89822cb20c1c825083610cc2ed85dd15ca156c574818317be1ca43fa835d0ec20a6c127435d8bae1f1a0eac0ef03a90d5e23d845f06d212621a9c14d069f0acc09e40058a7a00142e8417d87b2105c1f640e3891a00c40be400f801e038a01bc00f006d0d3600783c4838f003c0e34081801e0202045c00f01150d2e0078b50803f003c00f42c988360b221a2c3d90ba50d0e00c88fc802f005c3074341850e259219bc7eb09822182046c3c70641020e007808301190b3e00780890bc509f61e1884084d31cfc5718b3e83b70ecc5c3411b840e057a08bc3c71669010621083d9085a176c30e85c90a46147c1f582ab008102f621989b70bb5014e17e841b04bd012621a85db002f187439f400f8d76012400785e50a8e19fc0fe8b3a801f005c0078419086614cc1674049801e1a7201dc20b134900ae050827c801f1aec00780170d85003e00786570d76107419b81170d760124029400f817a003c01586bb083210cc2ed861d0e7e046a007c11708a2110c5f3800e805709a4015400f895e0c34007811704160bac1978443011e2c6c01d81da822f1aec00b8341022e1aea1a0c6c30d76106c19bc4330bb6187439f867e833b0c2c0ce42cd851e2c8213ec6e109c9032620d80c8833b0a3c5cf4199822606240d18ab2825b04b4520418b835606844ee401d8bc200740cc819d030a2aaa00ec18b030e21d2007c01d07aa003a060c30f0a51007600e804997ce012200ec3cf001f19c406082cd066e0304007801d01360d141a0827d13d10cde03780c10d762f9c32184191836297a167cc31068629ec1d48a8e859b0d0413e839c859314fc28a42c385da2e32060c443001e0b0c060816b147503061668451088612cc16180c105922b4c28181a115890b26228844309660b22166c4ff08a2110c25982c30593030456b42c380a61aea0c5caa703162aea15dc0c70bd50a064f7828113e50a0e03780d885030da44fa427d88a2110c258427985c606fc099402b80561912135c2ed065d09a600b86ba84bf0b6c599424585b22c320ddcc1512d5005e00b834300a60f3c53a82450d650136187804c802f005c0dd826904be0f0c34f426988a2112c26280ae84bf106421785db15ca195c59f811b805618f2057c8e10a59005e00b80a50d660c5421583d50296046c31d869f078e02ba059c2f7166d02be1ac80b2814b13fc27982ca809b14c45f44017803a005c05783d506861acc052804d12061932052c3d50c760d0c05283c7144e09161ac869e81670d0c1a08ac901662b3a121cb85085d09062d985de846b2cc418e41e586ee2e1a0ecc31102162e7a0eac96b0b8e0f920dec1ad015215a20ddc45108860d141a0841101220e841ad84b082cf0ba40b341a588222ff20c8c221062610220c7c315117105b61708af517bd059e110828f0495055620c8153877e301a0a7c30d17dd04ee1838a94825b27540c48a50823b25bc4e54117878e18ea088c5dd15d22f7a067c31312a503261e5843281831a9c255867080af0fdc09d40498c8600ae34f844b0686005c1a080c1005629b4537836f139a047c530819516f6291a015c69f017a0304088836b06d229f44e8811f14ca00ac03780cf0ba204742ad8561145a177430d84351702) (q (ReplayFast.packedGroup 6 0x25c07980830226194c20f86ab0d0e0494058411381d6044c08d4083827a0acc0ae814706a60424041804682bb02b40ae41698b9e055c0aec0ab003d046e19f86510ba6192a043c0870c660e8c069862e810f057420b81690822046c32883a30132025c342866b05c205ac34b8b0b010e011c0e986af0c0619da0b5c33f067a081c5c382ab1665046e0ae8417082202641d1809702360ce40b580b109a6242c491846f06a905ae19c833f0d02284407583e3078e2afa08dc33f067a10c40698b870bca19841558547023505a60ae8113824a105c089415d8746056e34380d30d5502c619c833f067a134c0584159808e074a0abc0ad183d053e19f833d024a2e1a045c417067e0cec509808b0a820aac6004139867e0cf421881390bb60a9c2c54139867e0cf411a82ab170d04b6011865082570ce419e83cb023f10c4120838a823b12ac1c741198a661d4a041c40101050456069868682270cfc19e8b8680470c340118a1081e3053c08a40e381fe0284078408b867e0cec04540d386720cfc5ef80cd89a62d32045c08b174d02fe59c84ab0c2e16cc1c740b1977e0fd204ecac713ea064c559409b81362b341b58ad081370dcc1b78aca81170cf419f857e8107003458e806c810324b40994073860e0f1c127406385ae0f4202bc2190475003600682ce80a30034041400f801a003a01bc00d006d011e006834c808b00340e34039801a020201ac00d0115007e006801e805b04dc09c82b300470fdc0a5401d898206f2006c00d003900661838aee801b003401180450031008e00680470cfa114c22684c5006a00e426080c10d81003600680470416111422984b10cde19f422684c502ae034c06380cd00a2015c0118063075a2b640e08aa48047003406680d3008e082c222845309620cac1938019005a1034011839f0409018e51581c114410066023867d08a611342628159065a0cac193840915fa1b04260801880af003406680c7008e015c4fd88a1113e0cac1938afc80af114c226800d008e131433e820b0cde111425880d3018e033402880a9075a195450788c1117e0c341958afc80a305640ab8a3b00a207044fc8a0d03d2282a028cad5155e07a4514404b88322cca023c6b70832011c025869b03ea2a4c32a82fb04bd012e34d82db03ea1b0417e842516661ada023c00d02b2055c063811d025901160ac815705721404095403d92c62ab4550818913d900e60ab8159006313cc018403582b2055c55b8aa5031227da019c2e5167212ac5e240318332044c54c8197154500b61fe83ff15f9006e20e835c802b2c445ef400d8c7207d400682a505b60b9c172869b0c7e19bc01a80990d8219f412486a4801b1adc31c8453088a0564018869b0066003409382ed013200d425880150cde1b04349841b0776006c57e8327064a0c3453584f70caa095c5b5401b86060d0c432892b123a06dc196890904b2094c5aa400d80621a6c31c81f502b2056c0ae81570c7e00e4006867d003601bc0ef84a500461024360841b060e0eec28a81730c1e1a4c572861d06160e64291865509b600b413d401b8ba215742a98322801b18fc31c800d0036026c3378073114e22a457e8327141100e631f812300621a6c31c8453088a0564006815700360ca417482eb0d1612c404d80150cde0f5c34980730ab2086450289fd140227fc0db82550b1100d609382ed081100ce31c83c5088a114c25781f502b6055c019812705da10241dd86c1083610cc2ee85df15d2154c03181df0cfa01bc05f830703d22cb2019c6a50c7e02c433782eb013900c631c81f5075e0be433e402d865a05640948afd080625840e1814b0312046444e40198032260c0c38958804f09d413882d08043037c0218534800f00f45388443150e001c1b4837106e629e454089d308aa29741b0817907c9004602b814a800f00f45388443150e117c49389290042274c01381a90356065c0d18a5d14d2293c51f8033008a2a040038a89093217cc2d08035005a0dfc5038039039e0344008823c800f11b40e8857d02d20024003823f16f6111c0d9803102f501160258a7908862a1c019803d14e2009c22f804506ae281c2f980470b422d04544404b88862a1c0cb8456808f110c54381a3030228fa019c443008d00862218a87004228fc0d0844a8043038c53c8051149e110c5438021034e2972010c04b0066078401040e388ae01462218a87032a112a010c0d3004100f62218a87007a29a40d08ba3147d011e543847b008e29e201ec45514ba249c4948459149e047c51f803d08e62e741b0823d02d629e402881c91436038c228411f823e274c22181a3150d11662218a87032e047c4e9404788fa11dc5278047151900860108a8088af0d84527445588862a1c22a81a7834e112a22ac9d3088606a45434451876a2a32225c11f14d1110e27f8a90869f05240a383f7069d10e616a843883f70f1c0fd427d877e09f20a7c2e9029d0b3618582cc83230a4c0c8443d804a1ca200cc0191279070e00c893e82eb0b8c0e1415182a205d221cc2f70b0110d62108a96885f0c1c47d423d803208f211ac2350861102e48685da8813056c0ae8509061e0b42203c28511190fce2608a8e87cb2bec52743df85b22baa191c3c70be907ee0fd80a706450f5e31f8c0f0cdd0f4617e89e2878b0f2c35241858732) (ReplayFast.packedGroup 6 0x37c00242a789c207f457342978a622c9425182a68527139c44a80cf091a0884094831315e106061838a9f0b1e137426f8180829b0a4c0a6422d861e139c5d9829704590a9e24484c5091a0b32152c4bb015d0a3e20e840b17c10a060548a22843f0b5c16a87928303087c0c04277882e301a0afc3bf09c20102071c59301c6057a13ac2ff02e62792137c30704dd09c6175820b171904ee260813a84cf13043bc426596721d1a120ca5703ce028452b81e3048108161e3820480db0d2c03640bb851602ea130c3c70399053e174814e84bb10941b6414185f6050212dc2f706390966050801884ab0be417b87be84a70be417e82fb0ead093e17c82fb0ea906a61e381a8846b0b6411a4249877e20b20c1c2f90305090e59c87948483036c53f891f149108fe6038b3909560fc41c6418383f2060a11ec2ef00e908ee142823183ea01d2113c2f903f2057a001c2db000508161df86f6834f1e845fb882e80eb2ba45e88074832f133c0d3415b831627d204ec09d02b627b40cb8aac83ff184428a82e10e4507a60f4875483270ef40e4406d803e064c03641e980e61de20f0c3cb0fbd077e583851083a32bdc3134187830e152a0e7c9730bb907361df8702839707f448d41c9883a28ba0e3c4a100d60df20e1c2870469056e0ad809c8137026c14041c185aa0d020c9c085032506f616d83d0836f0afc027834a836708043aa41ab82e610ba0d4c3bf0e09047e18280a9023d069e1a582d0834710641df801483430c1c08f41998982203439f408185b202020c9c095003d05ee39d896b10b10026004870903fe1faa0bcc2db12e619a2008c10501e600420b5c2df026500260b58317001105ae42f883502f61c240bc816b0e1105e61d4817882d710ac263819305f205aa0cac2f3039505ee38482db02f60eba0c9c2db075d06165818bde80eb156c50a400980ea002441a41678ac62cfa004c0090e12059c43087730612217c19b83c71659059e1508709061e14c402687530e722c5c3b9841d0fd61edc4a483e9181d056e0d589408013217c3848167061a14c4215897f0a5a09dc24488b9126611040048355181903260e481cd05a101d6384885f106a1fac42883cb02b61dcc1cc818515ca01d42ed873901920134430415b8e12217c3f58bf70f6e0a8418682eb066214c40ad4189898a2252010c73f10c1002e0058354800300040104005800200120a8c00102a1061e0008534830300042c6417b85f60be43a84179911e05dc3f6416b85ee1f0a031c20700c505a618685170a0609aa009c4d913e2004c11341678fd6056e039886080370b6c00d414f861e14c45f7414d8442150a081c28f0205051e07f861e82730ad416340f18a6203c202acbf302f6015430f412d8a622f22095c0a11841047e26083bf0b71002e0058346823b0a7c3d3411b922e0c7a08ac2310add041e184812515ca187412e858882070ba41108543017d038e2ac860f04f2184205fc5650c42152430984db01fe067205dc5850aea0bdc0fe817304c1000600086b902460cfc19e80bb170d00ee175803a8177106435c40b184ca06541334083834a0244208809701e6020a043c3c3086500b61798bca800300043584003967207e445840018c82021c01680bf01621ae420b80010c620efc19c833d085a301c2ee80030c59000620b8339067a000434a83cb085a301c2ee8663000716bc1798bf90715000620b800300020cfc21b843b06760cf416d814f02d610c45c381390bb6177415585b70b922ba45998a1307da145412d81030aae17ec25683cb025602ec1db40b1817e0ce419e8b1b00de02c431a86a301c60f041c540e38d560ce419f85ad0b6218742e183e109a2134c02686870d7a059c2618690816302fc58d806f06720cf420b8107016218c41df811e816304541e38417067e0cf407180b10c9d038e50883f706760cf4011830d01c6053208ac417163601bc0954107882e01bc19c833f06760cf431986a107960e2c2d685c90b160fb409280ff025902fe07c815b01ee0ce419f833d082e2e1c1a8890a81630494121408b820e0434006402d810e02c401680f301ee03ac19c833f067a022c1f185bf0b8a17242d9811500de023c05f864f023a191a05fc08f00fe01bc0ae80470c3e02fc0a381810d45045607c811501f203cc07b80eb067605f407f811b01a705741a7408b8d5619440ae816915261a3c35784e1011500b619f833b01a61aac32886a1082e05e409b802d05e603fc33583ed161e2ce20bcc08900fe05e405f40d381a61a8c3298187011201fc0c081790d31061e19c833f179a04dc34382f309a619b41f08b4b0a99060619c833d00de023c33684ab0cf20e3c2b98c0481a7061c20b833f067602fc5e6813705e606042e583ed01fe00b4069864a83030ce419f85c115d20f8426986831672198205fc41700de022403f808f0302011c0e980bf0d2a1aa43338675011606b426081f909c200644e0868c817f0ce405f865b0ce616745e0873e817f0ce419e80be83030ce419e8180830f0ce419e8b1b00de022403f808f02f2060632380bf0c9d05e602380228163021c211812506720cfc19e80b1179a127c037858b0b5a053c336811d0d45051e19c833d0cc6047434a40b1884604940a780b082272b8428a40b18d5602c434340878822021c04885e7034a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d42848129053e02bc08e89450b6a135c005819a814f074c54980ab008e01840b888cb02c9021600c8907014e00c414f80850df21cbc04684c90bb9029e00c8907003200c4215831512721cbc37c81fb0f3d01262ed83c7014e0fba00cc031003205c402a8049025603fc1868aff041607d401b874110c2209c17f841702461eec42e81ad02e603442ed842d07862122068c3d9082e15d42e4858b03d60ec40be4049860e106c09580ff061a2bfc0b8820b03ea012429180d10c4618942a085790c92038440e412b861a2bfc14d861f015602b4063825881c31ecc260827481a3106c18385230c4a15e419b882102e607b40f782ad0142051c2934049861a2bfc105830703ea05c406884e1103a0f64024843d09821cfc31086250f3630942bc832a81a30c1c20d830d15fe05c410583370a4a18942bc882104ea1eda02ac83b00aa02c61e1882880ab20dc033404182460f64020825d07d5006601880e101a2006438680b1008a015400c882702e60f1c1ea8a48816300640fd87ba80330064022805500e60c345fa800915fe07d405a83070dea130439f84e102e6188c3128199156a161c2bc80a109de07b430f8ab1055a03fc058401980e60c3457f81f50012048c20b86db0e0e06b41ec84c10e7e006431086270afe17541d3842c81a300c4068883a81c3038406087410182002436483c70e7e2ca420b843281830c345fa829b0bce02141fb80c11199038607087310d8e04ac39680450e4a13841e380410e5504ae301871681c30a7c1d1808501c2069c37d40e1906e0e8c14f8085001203e443483f7098e03841d18205085903862ed85dd0c3a2ba426182431015034603986f8814b0c1c0d682e302460e5c54a8a9f0592176c2ee85e5097e138425485890ab6027c0c080e1026100c605287bd0062029409580d1035e2a4c40181bd0f2200b439141bd86ee0efc20c80a105f207e40d682a503e106be01880a501a2020c39140d1814a04ac49781d315261fd407f80a1058a096a036c2f901a100b6016835b032a03cc1fd806c82570c5c29980b5014a2a3c2608808815f00dc094850908562a4c0e98105015e104c5b781c70e210296095803102e206bc54981d3119602ac0238061053e02943b141af82e21fac0c7c3970313176c30e81758fe6130c3e341718622088414882c682cb0a7c052820d02e105260fc87188257106417c81fd04bd03f616b81f9126903460fc825e81030b640408367070e2cd201bc5e7179a022403f80368197138426185cd0c9101ae37281550da501a60e98105152610ac28481290822063c035840f068e112422784e30311012e0fd87908063012c3de8069008a0a7c04282ef00121c7c3e382f7006207d403a80fc80630b6c018404585de0a7c0948311044207640b284d9008901a6374878711a21f7c1d1871f06ca0bf417b87f308ce1f1a029c3c70379012e004804b01961bba025c04b053e021403486c900a60a4c37a82db05de0c5c10980750555014e177829f00121c341cb85dd0462014a04ac5dd04622cca042c0f9179a21a404a808507ee011c0a489430241032e17c8201018b0f1c59b404b85b60be418b86d70095030627c83a3049a2f32034c2db04020be40188008806701cc4044031882e2cca00ec807054600c400e899900662f9c10581f50f721fbc39e82dd035a048c158812a803b0a8c018820b03ea1ee43f78863003a1dda018c807054600cc10580310636039c0348a930a6214b45d6822f02de00f2018c2a300662f9c39e812304161ddc06080cb018e030c3f7830503ea14c405087ef138e1ee418781f3094a05bc0d78b2f07b62eb401840c185461ddc019820b03ea03140688531018103163f7830501520a8c0198be70e7a1fbc10587b9035a271c0fa80c500de2d9c0ba8a21065a2872062c2a30416271c15d40c1877a1ee43bb87ef108e0c140548427018212ec5b0857b0b76031442f40c1908e271c0608b2f04a2217c1fb840106b20c9450f422f8bee10fc58441f3835a0b74117856d0aee08645b081f310490a8e151883885770aec06b422f85c208ba162c0bb0b250a8e403828d054504ae3dc87ef104a06b4497812b10c50a8e0fa82a30b2a2ba45ef885a838b230c0e2403380660b1410587b88067201c0fa816110a600cc0d687ee81cf032c549406983a60c540948509065a0ca454982cb0a5a01a4073431b818e2a4a15ec0d709d21fa2074c83903fa1fba01bc04707f20fdc0a58149057a02b40ae803701d1091e123812084e70b740d6831a82df05bc13942bb97260aea195c3a716c10c9e1378620864b05bc5f683a0859f0ddc167431b898210d212cc0f50241042618882c681a7131c2e7841504b101b6047815d01a6042403642c5858a1464299831a86470bf42cd412b898e173c20a812a86371fbc28c80b507e50b1641c8323058a218a155c59505550b1619288250fde0b6c16287771526074c05080ff01760a2c0fe859306350c964978777058b1fbc17c81fd058a127c42d8807051a05b2162c2c50e790c4e189852e86471fbc46d87b903f20be41b340fb80be007a07ac0f501f6007a162cb3f15ca164c2b28ae9138a246c4f58179094a07d414282c5100d0c761bb82cf0c1d0c662768b38859f107c60142cd83ea0372155c2f905550ae6006813c85570a2c0fe8318800b) (ReplayFast.packedGroup 6 0x1cc3c040198042006438340338e6a0086005841906bd006601080190066215c0228033004220c4005892f0fca0be420b881d00b70a1c11a40458e6a00ce01080330032002c4b5855b0b2a24bc2ee8397025620d2019c02115260284005892f008a1c7a010c00b01fa0b7c01084c70b9e042c188841500b60a5421885dd0ab604c40758121018e00ca02dc05b00ce04ec3f240678042131c20a805b0fce1ed40368832804303f4091800b00b62174010881b0f62034c3f0402180b6217401080671099008601080fc8267130c2af81c081fb1cd402dc0fd001625ac2ad805a825707043e182270f3103f600580fd06c61c82093c4170dee04761df8377085a176c2db85c907721d7c3244067882e0efc03387e4820f0a1c19140d384de0852037c3c7002900660e98a930156011c030892f1196014c15085310031008608381230042217403787b3035a13040fb80d280df217408e800a8043041c00580ef0042131c1fb806f024d04a6112815c80df0c1c20c806f07b20cdc0c2852480df01bc39f402181de049c09181d510421edc1938020824f0d14430411d8f662074139885680df03bc31086270ab6170461285d50b7a0f8c1ba842d00de0d241de839a820f1f9400580ef0fd60d1400540458e322f7c3078575087a0bfc02240fd8e6a1d0439f862115d22f7c00540e182921c7a068c741014b040406540538452014c093811d014e105c0058031086217942a382270ec9014e093811d0452029c20b800b0062014c0a78431014a0e8c0688106814b1c4c052877880a7053c08e8229014e105c00584310bba2ba402983a301f9014e11480a7082e10c42ee855b023a002c02980e0824f0474114800b0e8d047611482810061041e2ed85dd0c3a2ba459c875d0ed6130c3b740fd84ca1db2068c29101a103b620e84310bb62b9446f86130602207a002c2fb05ce10740928431142e237c2ee855b15d2027c0988133000a144c28a80ed00ca11841ee80010afe17e41bc8377095903d61c187ba81cf04040a040e581ca056c4f640e581ca255c55040e5833e062c5514013824a10c42ed8ae506122a540c6865d0026184a070c7150da2303c3a440db983604c2067c2e30261030606d839501a9009e1748509004d029e005803705021dca04ac95b0e7d01d620d83c300cd014e20d86cf0e8e3074389405185de0b6c2ee85e5080e01d2022c1ad03ee2faa020c06f01f900fe1e1876680771d940fc8746806f1ef4018c00b006e00fc01882e9053e1fcc20d803b093e082c38f8075169100ee3aa87f300620ba4004803b0082053405f404184461f1a01dc009044600ec38d80410f8100ee184812508360302018c7550f0e00ec3f982e7025e1074057843100621f1a01dc71f074603e458d806f0fe609f4184841d08660e442ed84db15ca184c3ef80ff047e067401d403f829e00da013c191130a033c14b8405004d00de02287d1006e014424f803f0e3d014616d829f0012029c1cb8221007e12e42ee8ae9118e13442f782090d8900de01b800b008a1f44129875708360a7c028849f012a1c3a028c6cb0d9a014a01bc00b008a1d543e882ef00a2127c01b80e10f8d00de0c880ff15b600dc2b240e185f6277c3f540a780120bec16d84b911be040410486de80a3002417d8050812b0b6c17780950861011602280a681a3088417880f9179a022e045824681930b6c10184b8808b1f4417d82db053e1fac0228397044212e42ee855b15d2231c4e284d10bde1e1c13c871e81830e5c1ec8a950cb2176c1d9858a815f107416484310bb61774083855b03721742053c00b0ea9014602289e70321012e0c3817e808b237c08087c68083179c1fe80f9024e0a6c174830b04420b0c0648b82807f0bbc16d82fb083a10c425c823504761772002c043000a04c201dc78310f61dea01bc14d0e3d00c62ee85db053a0ba41858221029a1484390401387ce076a005c0310016004c3de803702e21f44483871f0fd6105c3f981750f8e00ec3f240138062002c3de80130fa2002448380c1007e0114374841703c20624219403f807e1c7a009c0130fa100ee27086230a820102009c03b007e01144838012807f1ba4483800905d20f1c20b8c1708661e242ee81d1029a130c3bd403b87461c7a009c18f0011002e018800b0076004c3fd81d3020a10ac5498509025203c42988b3d165e071c2098710802700ec21583150026013c0e9810500a22a4c055804700c2002c0258531054225fc5978333179208bc073816f09e60af201dc00b1012012c009800b007e00ec39f862115d21e4459c8802807f012c009803b0016004c0258be70e46048c02582a10e7e18942bc862909820c1c186800b0f2206b4171858f042e0b1c13a87f4806704e45c6401380161bbc01f800b006200cc00987fa810b10ac18a8509009304a40ca82f30022131c0278551036e065c09b82d1112a2dbc0724033801600ca01fc00b0dde00fc018800b0ff6074c07f8009085614c44bf852d09b612ec1e38417009210b201fc085001600fc01ec2a1041e00f2042c00b00621ff4301878a80270bac2158985167a14c44bf842b062a142409488a30362004a025c00b00621fea01fc04b0e4500f6186826a803300f45da809c801700640428907014e074c54980ab008e01840b18105062a10ac0278039007e)) (q (ReplayFast.packedGroup 6 0x52025c00300a6008e03487728033034421e401580260064029800700462f9c426841d000e2f9c13e801480472f9c4014019800e004c5f380668027001c150801900d6008c185804b083a01b44d6885d0026215a036c735083a0d7a011c41d000e0a840368531004610c40e78a6a804710f439a8bdf09a618542c1802280db0b7420e806d135a10c4076881d0bba0404057855b02f501b621e87410e6a029439c406b8032001c150805300d60c3c2988331056a01b42738b25045a09ec086855480db14c401b8305061e0a8449d8a6b11be294412b87f480d7006420e8053100a016600988088097139c2988b25045a2ecc08682b50aaa09ea00cc00300a61d6c389877303aa1dc2003c019000e1e7a022c063106100660038835000e20c420b80070032000c02983d90eca04943fd806b1672301c1c0860e8077107405e402385ba05840254019803220b4003c059004601b4010841d000e1e941e480150f61001e02c802300da008400380630f45001e16d841d00760bec09283c911be011403784e7000e0f9c0f2406f80c62072022c2db0f7601143c3406d80a6016400c878d0f56018c3d4406b819a2ce202cc0c90032000c029805900d6060c3a8406b877e09da034c77100c61d6a02cc0590ed5019e001876c80b31d64031876880330064004805900a620c403187fa80b301640018067011a176c572871d0bba2ba4029874317be1d12033c05900321b6a02cc0c900b1018e088839680b3016402fc0030ee10166029800300321b3c3ad8bdf074a1862025c2890471006600c841900a620c41af87fa803f0054418401980320b0415b82d3034a03cc04b80910822000c011841d05f6007c050814303922b941de8593063e07d406e805f06f602da00fc6010096007c1de805f166a07d406a40238006008c02987710eb6134c127874a8097180407d80d6808b28e458681e7046d010e21885db15ca2cfc3e8403d860a02a41e181c880770a1c073402380761d5200cc019007a000c0298765083a10c42ee855b0046010c3ce896b0f15010e03d80cf105603bc3fc40238e5e006601e8043083a10c42ee85e50a8e00640bc8066803310c42ee855b00a6008c00c87908087000c0258062807b010c0018765083a10c42ee855b00b200f402240598e5e010e021805905f610740338235039e10c202cc0430006012e02580590bba17942ad854712d61d14113874e8097000c389404380d20bec20e837f00a6008c12f8a170862237c2ee80430ab62b744f080df00520194035865f009501ae20e84310bba2ba42ad82fb04be09e40ff40698006018a027c55b009d019e16a80e10971018e029875a809f0a0c0b5404580a61fea01ec96b1061008e0298722803301ec4014011882e021c3ec400d904e01d44094003803200440018017004624bc004841701e209840068c070f65003638087a9102a20ac10380b28007011400c8011125e008c00581d3020a2a4c0ae80f7062a10ac027800d163600f44188025050e000c3d940458032004400b8023109900f600c8011002e008c3c081550fb5008e0118009007a105c037800a807b00640088023001203c40e9892f002e03fc54980a1082e002c093806b023a1bcc36c88bc8047006400880170016008c20c81a3002a0f0c41f40238046105c00c801103a60414549815d00c20c54215804f001a03c40058017125e00541de80dd03ea092445e80248047105c00c801103a60414549815d00c20c54215804f001a03c4005801701fe0284497811d082e1efc3e58255050e00540b683bd0599005e0418068802301b40338019002e004401e8023078e018c022406d802e2172033c01700221c1a011c7cd0c061e7200bc011002e008c03681cd00ce014c36a81550dd9008e00c801700220024011806d80160f1c033402387b2002c208802300822842033c41b0029008e05a86d7042214cc56084c10dd1005e00b80110012105c00581a90029005e0088019002e008a020c0eb0ba5008e20c800900160f6420880150ba60f1c0758a110df5005e00483d9083210440298317043e005c26384010016008c17c806707261b740b681ad17be134c00a85d30466185c0e283bd0ae21294020839e80cf014c10f84911665008e03786ea802f005c00a83c707861bfa00bc053043e1bc43c987f7040e2392008c0110f66006400887e50016020c16e885d002e044a008c01900da020c00887b700e6002a008c00b00221fac19a886080230064036800b01060044069800b0106045c0aa885480230064036800b010600440d187be8023019c00c808301fa0bb418680110fe6032c07f80230c3e03dc0ae40fd8fa6057c3e54067803201b4005808305aa2a0c03380fd0f6a1e043d887a90f2e1cfc27081a104320a1c083862303c6098a07ec06d0016020c07e881b0fc2212c143800281fb01b400580830fca03f440f8385102903f60fc82d5050e041c001884e80cf006403387b700da002c041807381fa01ca08bc185098503f619a81a30f5d01ce3c4877f02be1dea033c01900da002c03387eb00e60cd4411406780da002c041806700e6034e0aa8335103101ce0fc88bc80cf01b4041806680db131c0ab831105320fdc16382b5044a0ae2033c0250fe6057c3ef403385f2080408b402180a61e4200cc0330042006460c87b2808b) (ReplayFast.packedGroup 6 0x3e004800f007e187a007c00f00fe0224023403f801e030c0b4400f861a0bb409b813d07ee23340a580ab01ee003a01ec221179a03e424f82f101150006000899880770004074401d8002007201cc001138d00de00088da806b000402e40338002217a018c00110a500be0008824805b0004423402b80021cf2014caa7162a2ae2012c001023100260018008804700043a9401980021ee2001c0010006005c02e8014802f000440340038002008c01287c500061fc4261862115d22f7c3f140038002008c00187cf04521b9c00c80850f0a1f8c000820709a6005c3ee80770a9a0abc18e40258002006400180230dce24bc08c40038002008c3f1804d0fe2000c08b87c480070bb400c80031765008e000801900460c5c01281190e150096000892f002a080401288bd10b5008e0008019025e008c00a81190ea6000c21e8007098618845748bdf0015000e17689a50006173a011c001009a20e200fc42117c5006600c801b80021dda00cc0130032005421182e106b90066000877700021fbc0008015014600140058bdf0c1e2b9409f882500020c1405184230ea60f645ef860f15ca051407f804105860a8458d812109e200bc13f401580021c2a009c0010fdd002e000885a800f00044314005800220e2001c4c707ee2c2c13684f1002500060008007001100060018015000e000420b82610866176c1e989130fca0b3c3ef40038002000c00587e5000a1c7a000c13b0001004e085860a8003001c001800b0012018c000885c800b2bcc4b54003800e000400181e90d9e000e0018383000a2934001c6e904d2000a002c0010fe5000e3868001800e000401b800305f2002c00280090d9e06cc0624005800200dc001801b000a000401b800305f2237c07f81910c1900160018001006e006c3774003800e000400580130eca000401b8a4d00261be2000c0190006004c000801f000a0be4018808c803f002403187068007004c000800905aa105c00186c900661c7a001c007003e000a010c54705aa0a3433440038012000c04c84170032098421985db15ca018c3b8871d0e0d00660038018803f0c5421582290a12012400140198026011400440158132000a009cbd30005004609186210c3a0452006c42b0625001e001800104160bac150832f05ea0044049800d000e0ef406c80a10cb1001e001800104160bac09682a1065e0afc008809303ae077400982a9000e09c4459800d05ea072405a802a80270034001800104160bac150832f057e004404981dd05ea030406e80a103250036001800104160bac150832f057e004404981dd094a0bd409689a500321844307861d001a0eac3bc401180220004001820b05d61064150832f05ea09c400c83cf04fa10cc0e480210bba028402780368023000c000820b025a0bac05a89a5001a00d41e78a7e801b099c3aa40018002003420e8042800b00dc4d687e480030034002837f05f6006416c841d0246005405c801103ea0f7c18f85930b2a2b942ad8adb028627840148065000201f2008c01500320034002837f0006004c1de8011003e00f40168b3f100208f42b2401f87861f62009c2fb05b210740918a39048a10cc2ed85dd15ca156c56d89e115ba00a4032817f0003152c04f8000800b006400281f500260bec16c811a80270bec20e80810fbd001600c8003000a0bec011801f002601441cb4023805a00dc4d683c30045001620e8019002a10cc17d80310009007e1df83c30ffd004617d801905b210741428a2518161cca006c00d03ea00443b28419007e006449b82f90ea900460058011083202c400f4011801a002c01c8a9303a624bc05080ff00320b7c0fa801105f20f7c18f80ef0b2602ec40e40118032014c00887ea80730064006800b05be07d401d8a8307be0c7c07785930c3a1f9439f885c801b003401c87650832000c00c8755007e0be4219804b00a21d6a025c2f9006210ca01cc00300162a4c0e980ab015a0414023803900c203741de804b0832007a025c06101ba0ef4005801900960be4018832080a71774018855b05ee25ac3e0404b883206ec3f2400d801a1d9400682530eaa099c54a8778801b003402a87d0801b1064005801900762a0c025805b0019012e541801908320b7c3f5804b03861f22025c1330f8d00ee20c80190532173c08584310bba156c56e80eb024201840948108806b0efc3b6403185be17744d485e4805b0b64182841d167e02a42b289731449008e3eb828f1079008612081c88033000c010820b003200d45f3808f17a90066001802104e210f4175820b025a269438980190e4608643a0828904561ce200cc01300321cd2010c0210006026424f8023005a00c414781a30fc900c63ef884d02ce2f7a016c037051e200a011c0210006127c016802280431cbc010873500c61ce2010c021039600da010c00b0e2500560da8002802708a40534007845200c2001c0030f66012c00180070026013400a80f50db50056001804b0026001c0268be70f5a1eec08f87868027000c02580210e320b7c0294003802a016400180070026013442e803b079a210a02cc00300bd005600180150e0d014e0778066800700540348007009a000c029800900c61dd400480590eb501a6034801500c60022034c01500a6002420b8723183a1bba033c41d01b50056025841d02a6))) (q (q (ReplayFast.packedGroup 4 0x44007800d003a04b2008c269000d003e000801b002a008c2988044800324bc009800f0056001c0068017053202d4000873f14ce25cc310400f8022003c012801480230104006801d000e0c4400b829904d609c400980010056109400c830700221492006c035002a0a64006803d0055003601a8015004e00141108299001a006c17d804b0092013400384290c2619742a4852501fe136c5cf80130566079c2a1859502ed00360198013006a0054013800504420a6417c8049001a136c273801f000d003601a8015004e001417c8311053221b4590810f007624c4591874b091a134400689d88093188430e8048808b0114003404d806a0054013800504420a64497803d003600cc01582fb032203fc43c804b8aca2b94024c54301c60bbc00c4027804e001c00982e904420a64024801b001e0254015404995be00b400c8103017e00ac5748be7167200c2023c503004501161348012808700b45804041800202d42998a8e805b0074022820b03ea012c024829f000a00b40208033008e0d6456183890085012e00e829f041607d429984f9128a010454980ab02b1012614f802d01ca02745d183610135011e020828b02e200ba022c01d018e082c0fa8041008705c4549802f000a004c01982a7000d010600d80051236004a01fc0eb00ad) (ReplayFast.packedGroup 3 0x4017808f05e604dc01f800a800f04b4001c013000e00cc0078003003600040178015098618840158123004a00340fa8010801b000401789a511060bac006401b800200bc111801a8023003c00a8033000200bc00384c30c4a15e40d5400f802601040198007000200bc007801900860c341ce801a801f000401780070066130c31285790c422ba42ad804108420c0c0d682e5063200c45f3802b024618445c0853904de12a425384d1042e087410d801705d2092c0758135001601c40df807907b205442bf81eb076607b2006c01704de0062000c00d0002006c0078005002e002c5ef80210c35003e000801b0026)) (q (ReplayFast.packedGroup 2 0x10e2003c4d305c2000401782190452000c1428be7007200dc0ef40038006002400a8007005a0832001c0070012005400e814f0005002600180230a6200d405c8001005e001400b800904320a1c007c02b12ce002a003c007000a003c0098001005e0a2c474817317b2222401483b51579003e003803a801b) (q (ReplayFast.packedGroup 1 0x5c10c8005001d001e14f8002800b000c002829f002d00160058003050a00140068006800b004c0018285001a0014000802f09a608a400c81f90072) (ReplayFast.packedGroup 0 0x1002a011c001400180060a14000802f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16980 : (runProg 6 (evenMask 217) (s16980,get4 s16980 0) p16980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h56 h62 h64 h76 h80 h87 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s16980 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1209,(R (R Z6935 u16 16) u80 80),Z1209,Z1209⟩,(R u109 Z2319 109),Z3823⟩,⟨⟨Z276,Z5986,Z276,Z276⟩,⟨Z1411,(R (R Z7466 u16 16) u80 80),Z1411,Z1411⟩,(R u49 Z2589 49),Z4427⟩,⟨⟨Z531,(R (R Z6300 u16 16) u80 80),Z531,Z531⟩,(R u29 Z1565 29),(R u124 Z3096 124),(R Z4869 u106 106)⟩,⟨⟨(R Z986 u84 84),Z6512,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1925,Z3564,(R (R Z5424 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5694 u56 56) u107 107) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),(R Z7094 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2394 45),Z3882⟩,⟨⟨Z300,Z6032,Z300,Z300⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z7521 u64 64),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u113 Z2719 113),(R Z4595 u106 106)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z6336 u16 16) u80 80),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R (R Z1631 u16 16) u64 64),(R (R Z3233 u61 61) u64 64),(R Z5114 u87 87)⟩,⟨⟨(R u20 Z1004 20),Z6592,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1975,Z3633,Z5463⟩⟩,⟨⟨⟨Z88,(R (R (R Z5757 u56 56) u100 100) u120 120),Z88,Z88⟩,⟨Z1347,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1347,Z1347⟩,(R u113 Z2507 113),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨Z380,Z6088,Z380,Z380⟩,⟨(R u93 Z1491 93),(R Z7684 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u39 Z2807 39),(R (R Z4718 u56 56) u120 120)⟩,⟨⟨(R Z747 u16 16),Z6402,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u113 (R u65 Z1695 65) 113),Z3333,(R (R Z5189 u56 56) u120 120)⟩,⟨⟨Z1114,(R (R Z6733 u16 16) u80 80),Z1114,Z1114⟩,(R u39 Z2034 39),Z3708,(R (R Z5525 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5859 u56 56) u107 107) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1381,(R (R Z7434 u16 16) u80 80),Z1381,Z1381⟩,(R u49 Z2527 49),Z4319⟩,⟨⟨(R u1 Z414 1),Z6182,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u62 (R u29 Z1507 29) 62),Z3018,(R Z4815 u87 87)⟩,⟨⟨(R u20 Z894 20),(R Z6448 u64 64),(R u20 Z894 20),(R u20 Z894 20)⟩,(R (R Z1814 u100 100) u103 103),Z3458,(R (R Z5254 u56 56) u120 120)⟩,⟨⟨Z1147,Z6807,Z1147,Z1147⟩,(R (R Z2157 u44 44) u46 46),Z3762,(R (R (R Z5566 u87 87) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5649 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1218 20),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u109 Z2324 109),Z3861⟩,⟨⟨Z284,Z5994,Z284,Z284⟩,⟨(R u20 Z1415 20),(R (R Z7481 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2612 113),(R Z4452 u112 112)⟩,⟨⟨(R u76 Z543 76),(R (R Z6308 u16 16) u80 80),(R u76 Z543 76),(R u76 Z543 76)⟩,(R u29 Z1569 29),(R u109 (R u93 Z3147 93) 109),(R (R (R Z4890 u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z992 20),Z6540,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1943,Z3589,(R Z5430 u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,Z7147,Z1307,Z1307⟩,(R u45 Z2398 45),Z3886⟩,⟨⟨(R u39 Z320 39),(R (R Z6044 u16 16) u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1474 29),Z7572,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u62 Z2752 62),Z4619⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6344 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1643,Z3259,(R (R Z5134 u56 56) u120 120)⟩,⟨⟨(R u20 Z1008 20),Z6654,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u39 Z1983 39),Z3642,(R Z5474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5785 u56 56) u100 100) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R (R Z7415 u16 16) u80 80),Z1355,Z1355⟩,(R u113 Z2512 113),Z4196⟩,⟨⟨Z386,(R (R Z6112 u16 16) u80 80),Z386,Z386⟩,⟨(R u93 Z1495 93),Z7733,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨(R Z772 u80 80),Z6410,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1712,Z3352,Z5221⟩,⟨⟨Z1122,(R (R Z6781 u16 16) u80 80),Z1122,Z1122⟩,Z2041,Z3716,(R Z5531 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5954,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,(R (R Z7442 u16 16) u80 80),Z1388,Z1388⟩,(R u113 Z2552 113),Z4336⟩,⟨⟨Z455,Z6210,Z455,Z455⟩,(R u93 Z1527 93),(R u124 Z3034 124),(R (R (R Z4822 u56 56) u87 87) u120 120)⟩,⟨⟨(R Z931 u84 84),Z6456,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1821,Z3465,(R Z5278 u106 106)⟩,⟨⟨Z1167,Z6823,Z1167,Z1167⟩,Z2209,Z3767,(R (R (R Z5572 u87 87) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5663 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z7068 u16 16) u80 80),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,(R u109 Z2364 109),Z3874⟩,⟨⟨Z288,Z6008,Z288,Z288⟩,⟨(R u76 Z1442 76),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2616 113),(R Z4495 u112 112)⟩,⟨⟨(R Z564 u107 107),(R (R Z6316 u16 16) u80 80),(R Z564 u107 107),(R Z564 u107 107)⟩,(R u93 Z1591 93),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z5068 u112 112)⟩,⟨⟨(R u20 Z996 20),Z6556,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1956,Z3613,(R (R Z5439 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5734 u56 56) u106 106) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1317,(R (R Z7301 u16 16) u80 80),Z1317,Z1317⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z4015⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z6054,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨(R (R u29 Z1483 29) u61 61),Z7619,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R (R Z2782 u120 120) u126 126),(R (R (R Z4679 u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6358,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R Z1655 u80 80),(R u124 Z3297 124),Z5147⟩,⟨⟨(R u93 Z1077 93),Z6664,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z1990 39),Z3674,(R (R Z5488 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5803 u56 56) u107 107) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1359,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1359,Z1359⟩,(R u113 Z2516 113),(R Z4227 u106 106)⟩,⟨⟨Z395,Z6130,Z395,Z395⟩,⟨(R u93 Z1499 93),(R Z7786 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2946,Z4783⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6428,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1760 u100 100) u106 106),Z3393,(R (R Z5229 u87 87) u107 107)⟩,⟨⟨Z1134,(R (R Z6787 u16 16) u80 80),Z1134,Z1134⟩,(R (R (R Z2079 u100 100) u103 103) u120 120),Z3722,(R (R (R Z5538 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨Z255,Z5964,Z255,Z255⟩,⟨Z1400,(R (R Z7451 u16 16) u80 80),Z1400,Z1400⟩,(R u113 Z2557 113),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R Z483 u12 12),(R (R Z6236 u16 16) u80 80),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u93 Z1532 93),(R u124 (R u108 Z3084 108) 124),Z4837⟩,⟨⟨Z936,Z6472,Z936,Z936⟩,Z1830,Z3531,(R (R (R Z5294 u56 56) u106 106) u120 120)⟩,⟨⟨Z1172,Z6848,Z1172,Z1172⟩,(R u45 Z2303 45),Z3793,(R (R Z5580 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5679,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3878⟩,⟨⟨Z293,Z6020,Z293,Z293⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z7500 u64 64),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R (R Z2649 u56 56) u60 60),(R Z4535 u112 112)⟩,⟨⟨(R u76 Z599 76),(R (R Z6328 u16 16) u80 80),(R u76 Z599 76),(R u76 Z599 76)⟩,(R Z1627 u16 16),Z3211,(R (R Z5098 u56 56) u120 120)⟩,⟨⟨(R u20 Z1000 20),Z6578,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1971,Z3618,(R Z5448 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5743 u56 56) u112 112) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1329,(R (R Z7402 u16 16) u80 80),Z1329,Z1329⟩,(R u49 Z2496 49),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z353,Z6078,Z353,Z353⟩,⟨(R u93 Z1487 93),Z7634,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2786 u120 120) u126 126),(R (R (R Z4695 u56 56) u112 112) u120 120)⟩,⟨⟨(R Z719 u80 80),Z6382,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u49 (R u1 Z1669 1) 49),Z3323,(R (R (R Z5179 u56 56) u107 107) u120 120)⟩,⟨⟨Z1105,Z6676,Z1105,Z1105⟩,(R u39 Z2001 39),Z3684,(R (R (R Z5499 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5842 u106 106) u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R (R Z7428 u16 16) u80 80),Z1369,Z1369⟩,Z2522,(R Z4314 u87 87)⟩,⟨⟨(R Z403 u80 80),Z6146,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1503 29),(R Z7845 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u124 Z2987 124),Z4804⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6436,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u39 Z1770 39),Z3451,Z5238⟩,⟨⟨Z1143,Z6795,Z1143,Z1143⟩,(R u45 Z2084 45),Z3756,(R (R (R (R Z5547 u56 56) u87 87) u100 100) u120 120)⟩⟩,⟨⟨⟨Z264,Z5974,Z264,Z264⟩,⟨Z1407,(R (R Z7459 u16 16) u80 80),Z1407,Z1407⟩,(R u49 Z2577 49),(R (R Z4403 u87 87) u112 112)⟩,⟨⟨(R u76 Z497 76),(R Z6292 u64 64),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u29 Z1555 29),(R u124 (R u108 Z3090 108) 124),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨Z962,(R Z6492 u64 64),Z962,Z962⟩,(R u45 (R u39 Z1885 39) 45),Z3540,(R (R Z5309 u56 56) u120 120)⟩,⟨⟨Z1203,Z6893,Z1203,Z1203⟩,(R u109 Z2314 109),Z3810,Z5599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5621 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1212 20),(R (R Z6940 u16 16) u80 80),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u109 Z2320 109),Z3830⟩,⟨⟨Z277,Z5988,Z277,Z277⟩,⟨Z1412,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1412,Z1412⟩,(R u113 Z2602 113),Z4435⟩,⟨⟨(R Z533 u12 12),(R (R Z6302 u16 16) u80 80),(R Z533 u12 12),(R Z533 u12 12)⟩,(R u29 Z1566 29),(R u124 (R u108 Z3097 108) 124),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨(R Z988 u87 87),Z6520,(R Z988 u87 87),(R Z988 u87 87)⟩,Z1936,Z3566,(R (R Z5425 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5697 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1286 93),Z7107,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2395 45),Z3883⟩,⟨⟨Z308,Z6034,Z308,Z308⟩,⟨(R u29 Z1468 29),(R Z7556 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2720 113),(R Z4603 u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6337 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R Z1632 u16 16) u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z5123 u56 56) u120 120)⟩,⟨⟨(R u20 Z1005 20),(R Z6600 u64 64),(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1976,Z3635,(R (R Z5466 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5770 u56 56) u100 100) u106 106) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1348,(R (R Z7411 u16 16) u80 80),Z1348,Z1348⟩,(R u113 Z2509 113),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨Z382,Z6090,Z382,Z382⟩,⟨(R u93 Z1492 93),(R Z7704 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4720 u56 56) u120 120)⟩,⟨⟨(R Z748 u16 16),Z6404,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u113 (R u65 Z1701 65) 113),Z3335,Z5209⟩,⟨⟨Z1116,Z6736,Z1116,Z1116⟩,(R u39 Z2035 39),Z3710,(R (R Z5526 u87 87) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5865 u56 56) u112 112) u120 120),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1382,(R (R Z7435 u16 16) u80 80),Z1382,Z1382⟩,(R u49 Z2528 49),Z4327⟩,⟨⟨(R u65 Z434 65),Z6184,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1508 29),(R u124 Z3026 124),(R (R Z4816 u87 87) u100 100)⟩,⟨⟨Z926,Z6450,Z926,Z926⟩,(R (R Z1815 u100 100) u107 107),Z3460,(R Z5263 u112 112)⟩,⟨⟨Z1154,Z6812,Z1154,Z1154⟩,(R (R Z2158 u44 44) u46 46),Z3763,(R (R (R Z5567 u87 87) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1241,Z6963,Z1241,Z1241⟩,(R u109 Z2325 109),Z3866⟩,⟨⟨Z285,Z5996,Z285,Z285⟩,⟨(R u20 Z1418 20),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u113 Z2613 113),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R u76 Z544 76),(R (R Z6309 u16 16) u80 80),(R u76 Z544 76),(R u76 Z544 76)⟩,(R u93 Z1580 93),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4894 u56 56) u112 112) u120 120)⟩,⟨⟨(R u20 Z993 20),Z6546,(R u20 Z993 20),(R u20 Z993 20)⟩,(R Z1946 u46 46),Z3591,Z5432⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5718 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,(R Z7166 u64 64),Z1309,Z1309⟩,(R u109 Z2424 109),Z3984⟩,⟨⟨Z328,Z6046,Z328,Z328⟩,⟨(R u29 Z1475 29),Z7582,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u62 Z2754 62),(R (R Z4655 u106 106) u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1647,Z3260,(R Z5141 u106 106)⟩,⟨⟨(R u20 Z1009 20),Z6656,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u39 Z1984 39),Z3644,(R Z5475 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5796 u106 106) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R (R Z7417 u16 16) u80 80),Z1356,Z1356⟩,(R u113 Z2513 113),Z4203⟩,⟨⟨Z389,Z6114,Z389,Z389⟩,⟨(R u93 Z1496 93),(R Z7740 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2895 49),(R Z4770 u87 87)⟩,⟨⟨(R Z773 u80 80),Z6412,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1735,Z3372,(R Z5224 u87 87)⟩,⟨⟨Z1124,(R (R Z6782 u16 16) u80 80),Z1124,Z1124⟩,Z2045,Z3718,(R Z5533 u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5956,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1391,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1391,Z1391⟩,(R u113 Z2554 113),(R Z4343 u106 106)⟩,⟨⟨Z459,Z6212,Z459,Z459⟩,(R u93 Z1528 93),(R Z3051 u107 107),(R Z4825 u87 87)⟩,⟨⟨(R Z932 u84 84),Z6458,(R Z932 u84 84),(R Z932 u84 84)⟩,Z1822,Z3506,(R Z5279 u107 107)⟩,⟨⟨Z1169,Z6833,Z1169,Z1169⟩,(R Z2210 u44 44),Z3771,(R (R (R (R Z5573 u56 56) u87 87) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5668 u56 56) u100 100) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z7070 u16 16) u80 80),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,(R (R (R Z2381 u106 106) u112 112) u126 126),Z3875⟩,⟨⟨Z289,Z6012,Z289,Z289⟩,⟨(R u124 Z1443 124),Z7489,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2617 113),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨(R u76 Z593 76),(R (R Z6317 u16 16) u80 80),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u93 Z1592 93),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z5069 u56 56) u120 120)⟩,⟨⟨(R u20 Z997 20),Z6560,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1962,Z3614,Z5442⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5737 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1321,(R (R Z7398 u16 16) u80 80),Z1321,Z1321⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z4023 u106 106)⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z6062,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨(R u93 Z1484 93),(R Z7622 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2783 u120 120),(R (R (R Z4680 u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6362,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R Z1656 u80 80),(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R Z5152 u100 100) u112 112)⟩,⟨⟨(R Z1091 u87 87),Z6668,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u39 Z1993 39),Z3675,(R (R (R Z5490 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1362,(R (R Z7423 u16 16) u80 80),Z1362,Z1362⟩,(R u113 Z2517 113),(R Z4235 u112 112)⟩,⟨⟨Z398,Z6132,Z398,Z398⟩,⟨Z1500,Z7803,Z1500,Z1500⟩,(R u62 Z2965 62),(R Z4799 u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6430,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1761 u100 100),Z3395,(R (R Z5230 u87 87) u112 112)⟩,⟨⟨Z1135,(R (R Z6791 u16 16) u80 80),Z1135,Z1135⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3733,(R Z5541 u87 87)⟩⟩,⟨⟨⟨Z261,Z5968,Z261,Z261⟩,⟨Z1402,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1402,Z1402⟩,(R u113 Z2558 113),Z4367⟩,⟨⟨(R u76 Z486 76),Z6272,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u93 Z1534 93),(R u124 (R u108 Z3086 108) 124),Z4840⟩,⟨⟨(R u20 Z941 20),Z6474,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1834,Z3533,(R (R (R Z5299 u56 56) u107 107) u120 120)⟩,⟨⟨Z1173,(R Z6855 u64 64),Z1173,Z1173⟩,(R u45 Z2306 45),Z3794,(R (R (R Z5583 u56 56) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5687 u106 106) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1266 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u45 Z2385 45),Z3879⟩,⟨⟨Z294,Z6024,Z294,Z294⟩,⟨(R u76 Z1451 76),Z7501,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z6330 u16 16) u80 80),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R Z1628 u64 64),Z3228,(R (R Z5108 u87 87) u106 106)⟩,⟨⟨(R u20 Z1001 20),Z6580,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1972,Z3619,(R (R Z5450 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5749 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,(R (R Z7403 u16 16) u80 80),Z1330,Z1330⟩,(R u49 Z2500 49),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z356,Z6080,Z356,Z356⟩,⟨(R u93 Z1488 93),Z7637,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2787,(R (R (R Z4696 u56 56) u112 112) u120 120)⟩,⟨⟨(R Z720 u80 80),Z6386,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u49 (R u1 Z1675 1) 49),Z3325,(R Z5182 u107 107)⟩,⟨⟨Z1107,Z6680,Z1107,Z1107⟩,(R u39 Z2002 39),Z3686,(R (R Z5505 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),Z141,Z141⟩,⟨Z1370,(R (R Z7430 u16 16) u80 80),Z1370,Z1370⟩,(R u49 Z2523 49),(R Z4315 u87 87)⟩,⟨⟨(R Z404 u80 80),Z6154,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u62 (R u29 Z1504 29) 62),Z2999,(R (R Z4809 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6438,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1789,Z3452,(R (R Z5243 u56 56) u120 120)⟩,⟨⟨Z1144,Z6800,Z1144,Z1144⟩,(R (R Z2133 u106 106) u107 107),Z3758,(R (R Z5552 u87 87) u106 106)⟩⟩,⟨⟨⟨Z267,Z5978,Z267,Z267⟩,⟨Z1408,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1408,Z1408⟩,(R u49 Z2578 49),(R (R (R Z4405 u56 56) u87 87) u120 120)⟩,⟨⟨(R u76 Z499 76),(R (R Z6294 u16 16) u80 80),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u29 Z1556 29),(R u124 (R u108 Z3092 108) 124),Z4858⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6496,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u109 Z1906 109),Z3542,(R Z5419 u87 87)⟩,⟨⟨Z1204,(R Z6900 u64 64),Z1204,Z1204⟩,(R u109 Z2315 109),Z3811,(R (R Z5604 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5639 u56 56) u107 107) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1213 20),(R (R Z6941 u16 16) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u109 Z2321 109),Z3848⟩,⟨⟨Z281,Z5990,Z281,Z281⟩,⟨Z1413,(R (R Z7474 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2604 113),(R Z4443 u106 106)⟩,⟨⟨(R u76 Z539 76),(R (R Z6304 u16 16) u80 80),(R u76 Z539 76),(R u76 Z539 76)⟩,(R u29 Z1567 29),(R u124 (R u108 Z3098 108) 124),Z4875⟩,⟨⟨(R u20 Z990 20),(R Z6532 u64 64),(R u20 Z990 20),(R u20 Z990 20)⟩,Z1937,Z3572,(R (R Z5426 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5698 u56 56) u112 112) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),Z7112,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3884⟩,⟨⟨(R u39 Z309 39),Z6036,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1470 29),(R Z7563 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2734,(R (R Z4606 u56 56) u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6338 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1637,(R (R Z3235 u61 61) u64 64),Z5127⟩,⟨⟨(R u20 Z1006 20),Z6606,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u39 Z1978 39),Z3637,(R (R Z5467 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5775 u56 56) u100 100) u107 107) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1353,(R (R Z7412 u16 16) u80 80),Z1353,Z1353⟩,(R u113 Z2510 113),Z4188⟩,⟨⟨Z383,(R Z6100 u64 64),Z383,Z383⟩,⟨(R u93 Z1493 93),Z7707,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z4754 u87 87)⟩,⟨⟨Z750,Z6406,Z750,Z750⟩,(R u113 (R u65 Z1704 65) 113),Z3337,(R Z5215 u106 106)⟩,⟨⟨Z1117,(R (R Z6779 u16 16) u80 80),Z1117,Z1117⟩,(R u39 Z2037 39),Z3712,(R (R Z5527 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5894 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R (R Z7438 u16 16) u80 80),Z1383,Z1383⟩,(R u49 Z2530 49),Z4334⟩,⟨⟨(R u65 Z440 65),Z6186,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u62 (R u29 Z1509 29) 62),(R u124 Z3029 124),(R Z4817 u87 87)⟩,⟨⟨Z927,Z6452,Z927,Z927⟩,(R (R Z1817 u103 103) u107 107),Z3462,(R (R Z5264 u56 56) u120 120)⟩,⟨⟨Z1155,(R Z6817 u64 64),Z1155,Z1155⟩,(R (R Z2159 u44 44) u46 46),Z3764,(R (R (R (R Z5568 u56 56) u87 87) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5658 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z7012,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,(R u109 Z2326 109),Z3868⟩,⟨⟨Z286,Z5998,Z286,Z286⟩,⟨(R u20 Z1424 20),(R (R Z7484 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2614 113),Z4479⟩,⟨⟨(R u76 Z546 76),(R (R Z6310 u16 16) u80 80),(R u76 Z546 76),(R u76 Z546 76)⟩,(R u93 Z1582 93),(R u109 (R u93 Z3151 93) 109),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R u20 Z994 20),Z6548,(R u20 Z994 20),(R u20 Z994 20)⟩,(R Z1948 u46 46),Z3594,Z5434⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5721 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1310,(R (R Z7196 u16 16) u80 80),Z1310,Z1310⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3991⟩,⟨⟨Z331,Z6050,Z331,Z331⟩,⟨(R u29 Z1477 29),(R Z7587 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2757 u56 56),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6350,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1650,Z3261,(R Z5142 u107 107)⟩,⟨⟨(R u29 Z1044 29),Z6658,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u39 Z1987 39),Z3671,(R (R Z5477 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5798 u56 56) u106 106) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,(R (R Z7419 u16 16) u80 80),Z1357,Z1357⟩,(R u113 Z2514 113),(R Z4216 u100 100)⟩,⟨⟨Z391,Z6118,Z391,Z391⟩,⟨(R u93 Z1497 93),(R Z7758 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2933 113),Z4773⟩,⟨⟨(R Z774 u80 80),Z6416,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1736,Z3373,(R (R Z5225 u87 87) u100 100)⟩,⟨⟨Z1132,(R (R Z6783 u16 16) u80 80),Z1132,Z1132⟩,Z2048,Z3719,(R (R Z5535 u87 87) u106 106)⟩⟩,⟨⟨⟨Z244,Z5958,Z244,Z244⟩,⟨Z1395,(R (R Z7444 u16 16) u80 80),Z1395,Z1395⟩,(R u113 Z2555 113),(R Z4351 u112 112)⟩,⟨⟨Z477,Z6216,Z477,Z477⟩,(R u93 Z1529 93),(R u124 Z3079 124),Z4829⟩,⟨⟨(R Z933 u84 84),Z6460,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1824,Z3527,(R (R Z5281 u56 56) u120 120)⟩,⟨⟨Z1170,(R Z6838 u64 64),Z1170,Z1170⟩,(R Z2211 u44 44),Z3773,(R (R Z5576 u87 87) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5673 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z7071 u16 16) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,Z2382,Z3876⟩,⟨⟨Z290,Z6014,Z290,Z290⟩,⟨(R u76 Z1445 76),Z7490,(R u76 Z1445 76),(R u76 Z1445 76)⟩,Z2626,Z4519⟩,⟨⟨(R u76 Z594 76),(R (R Z6320 u16 16) u80 80),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u93 Z1595 93),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z5072⟩,⟨⟨(R u20 Z998 20),(R Z6568 u64 64),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1966,Z3615,Z5443⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5739 u56 56) u107 107) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1323,(R (R Z7399 u16 16) u80 80),Z1323,Z1323⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z4031 u112 112)⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z6064,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨(R u93 Z1485 93),Z7628,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2784 u120 120) u126 126),(R (R (R Z4693 u56 56) u112 112) u120 120)⟩,⟨⟨(R Z696 u46 46),Z6366,(R Z696 u46 46),(R Z696 u46 46)⟩,(R Z1657 u80 80),Z3317,(R (R (R Z5174 u56 56) u106 106) u120 120)⟩,⟨⟨Z1095,(R Z6672 u64 64),Z1095,Z1095⟩,(R u39 Z1996 39),Z3677,(R Z5493 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5813 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1365,(R (R Z7425 u16 16) u80 80),Z1365,Z1365⟩,(R u113 Z2518 113),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R Z400 u80 80),Z6136,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1501 29),Z7808,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2970 u60 60),Z4800⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6432,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z1762 u100 100) u106 106),Z3417,(R (R (R Z5231 u56 56) u87 87) u120 120)⟩,⟨⟨Z1140,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1140,Z1140⟩,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),Z3735,(R (R Z5542 u87 87) u100 100)⟩⟩,⟨⟨⟨Z262,(R (R Z5970 u16 16) u80 80),Z262,Z262⟩,⟨Z1403,(R (R Z7453 u16 16) u80 80),Z1403,Z1403⟩,Z2575,(R Z4387 u87 87)⟩,⟨⟨(R u76 Z488 76),Z6276,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1553,(R u124 (R u108 Z3088 108) 124),(R (R Z4845 u56 56) u120 120)⟩,⟨⟨Z953,Z6478,Z953,Z953⟩,Z1871,Z3536,(R Z5302 u107 107)⟩,⟨⟨Z1201,(R Z6873 u64 64),Z1201,Z1201⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3795,(R (R Z5594 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5689 u56 56) u106 106) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1267 29),Z7084,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 Z2386 45),Z3880⟩,⟨⟨Z295,(R Z6028 u64 64),Z295,Z295⟩,⟨(R u124 Z1452 124),Z7506,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2682 49),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z6332 u16 16) u80 80),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R (R Z1629 u16 16) u64 64),Z3229,(R (R Z5110 u87 87) u112 112)⟩,⟨⟨(R u20 Z1002 20),Z6584,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1973,Z3620,(R Z5457 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5754 u100 100) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,(R (R Z7405 u16 16) u80 80),Z1335,Z1335⟩,(R u49 Z2505 49),(R Z4136 u87 87)⟩,⟨⟨Z365,Z6082,Z365,Z365⟩,⟨(R u93 Z1489 93),Z7639,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u39 Z2801 39),(R Z4707 u112 112)⟩,⟨⟨(R Z721 u80 80),Z6388,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u49 (R u1 Z1678 1) 49),Z3326,(R (R (R Z5183 u56 56) u112 112) u120 120)⟩,⟨⟨Z1108,(R Z6688 u64 64),Z1108,Z1108⟩,Z2030,Z3688,(R (R (R Z5517 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5849 u56 56) u106 106) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1376,(R (R Z7432 u16 16) u80 80),Z1376,Z1376⟩,(R u49 Z2524 49),(R Z4316 u87 87)⟩,⟨⟨(R Z405 u80 80),Z6156,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u29 Z1505 29),Z3011,Z4812⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6440,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R (R Z1812 u100 100) u103 103) u107 107),Z3455,Z5249⟩,⟨⟨Z1145,(R Z6805 u64 64),Z1145,Z1145⟩,Z2146,Z3759,(R (R Z5554 u87 87) u112 112)⟩⟩,⟨⟨⟨Z270,Z5980,Z270,Z270⟩,⟨Z1409,(R (R Z7462 u16 16) u80 80),Z1409,Z1409⟩,(R u49 Z2579 49),(R (R (R Z4406 u56 56) u87 87) u120 120)⟩,⟨⟨Z502,(R (R Z6296 u16 16) u80 80),Z502,Z502⟩,(R u29 Z1557 29),(R u124 (R u108 Z3094 108) 124),(R (R (R Z4864 u56 56) u100 100) u120 120)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6500,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R Z1920 u103 103),Z3543,(R Z5420 u87 87)⟩,⟨⟨(R u20 Z1206 20),(R (R Z6932 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2316 109),Z3813,Z5607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1215,(R (R Z6944 u16 16) u80 80),Z1215,Z1215⟩,(R u109 Z2323 109),Z3854⟩,⟨⟨Z282,Z5992,Z282,Z282⟩,⟨Z1414,(R (R Z7477 u16 16) u80 80),Z1414,Z1414⟩,(R u113 Z2605 113),(R Z4451 u112 112)⟩,⟨⟨(R u76 Z541 76),(R (R Z6306 u16 16) u80 80),(R u76 Z541 76),(R u76 Z541 76)⟩,(R u29 Z1568 29),(R u124 Z3100 124),(R (R (R Z4885 u56 56) u106 106) u120 120)⟩,⟨⟨(R u20 Z991 20),Z6536,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1940,Z3575,(R (R (R Z5427 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5704 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1304,Z7137,Z1304,Z1304⟩,(R u45 (R u39 Z2397 39) 45),Z3885⟩,⟨⟨(R u39 Z310 39),(R (R Z6042 u16 16) u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1471 29),Z7567,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u62 Z2743 62),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1641,(R Z3237 u61 61),(R Z5133 u112 112)⟩,⟨⟨(R u20 Z1007 20),Z6616,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u39 Z1981 39),Z3639,(R (R Z5468 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1354,(R (R Z7413 u16 16) u80 80),Z1354,Z1354⟩,(R u113 Z2511 113),Z4195⟩,⟨⟨Z385,(R (R Z6110 u16 16) u80 80),Z385,Z385⟩,⟨(R u93 Z1494 93),(R Z7722 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),Z4757⟩,⟨⟨(R Z771 u80 80),Z6408,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u113 (R u65 Z1705 65) 113),Z3339,(R (R Z5218 u56 56) u120 120)⟩,⟨⟨Z1119,(R (R Z6780 u16 16) u80 80),Z1119,Z1119⟩,(R u39 Z2039 39),Z3715,(R (R (R Z5528 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5930,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1386,(R (R Z7440 u16 16) u80 80),Z1386,Z1386⟩,(R u113 Z2549 113),Z4335⟩,⟨⟨(R u65 Z446 65),Z6200,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u62 (R u29 Z1510 29) 62),(R u124 Z3032 124),(R (R Z4821 u87 87) u112 112)⟩,⟨⟨(R Z930 u84 84),Z6454,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1819,Z3464,(R (R (R Z5273 u56 56) u100 100) u120 120)⟩,⟨⟨Z1158,Z6818,Z1158,Z1158⟩,Z2205,Z3765,(R (R Z5571 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5659 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z7033 u64 64),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,(R u109 Z2328 109),Z3873⟩,⟨⟨Z287,Z6006,Z287,Z287⟩,⟨Z1440,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1440,Z1440⟩,(R u113 Z2615 113),(R Z4487 u106 106)⟩,⟨⟨Z555,(R (R Z6312 u16 16) u80 80),Z555,Z555⟩,(R u93 Z1583 93),(R u62 Z3176 62),(R Z5059 u87 87)⟩,⟨⟨(R u20 Z995 20),Z6552,(R u20 Z995 20),(R u20 Z995 20)⟩,(R Z1949 u46 46),Z3596,(R Z5436 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5724,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1316,(R (R Z7294 u16 16) u80 80),Z1316,Z1316⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3999⟩,⟨⟨(R Z348 u103 103),Z6052,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1480 29),Z7607,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R (R Z2781 u120 120) u126 126),(R Z4671 u106 106)⟩,⟨⟨Z671,Z6354,Z671,Z671⟩,(R Z1653 u80 80),Z3263,(R (R Z5144 u56 56) u120 120)⟩,⟨⟨(R u93 Z1076 93),Z6660,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z1989 39),Z3672,Z5480⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5801 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,(R (R Z7421 u16 16) u80 80),Z1358,Z1358⟩,(R u113 Z2515 113),Z4219⟩,⟨⟨Z392,Z6122,Z392,Z392⟩,⟨(R u93 Z1498 93),Z7770,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2934 113),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z776,Z6426,Z776,Z776⟩,Z1737,Z3375,(R (R Z5228 u87 87) u106 106)⟩,⟨⟨Z1133,(R (R Z6784 u16 16) u80 80),Z1133,Z1133⟩,(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),Z3721,(R (R Z5537 u87 87) u112 112)⟩⟩,⟨⟨⟨Z247,Z5960,Z247,Z247⟩,⟨Z1396,(R (R Z7447 u16 16) u80 80),Z1396,Z1396⟩,(R u113 Z2556 113),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z478,(R Z6232 u64 64),Z478,Z478⟩,(R u93 Z1531 93),(R u124 Z3083 124),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z934,Z6470,Z934,Z934⟩,Z1828,Z3528,Z5284⟩,⟨⟨Z1171,(R Z6847 u64 64),Z1171,Z1171⟩,(R Z2212 u44 44),Z3774,(R (R (R (R Z5577 u56 56) u87 87) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5676 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R (R Z7074 u16 16) u80 80),Z1254,Z1254⟩,(R u45 Z2383 45),Z3877⟩,⟨⟨Z291,Z6016,Z291,Z291⟩,⟨(R u124 Z1446 124),Z7495,(R u124 Z1446 124),(R u124 Z1446 124)⟩,Z2628,(R Z4527 u106 106)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z6326 u16 16) u80 80),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1606,(R u62 (R (R Z3183 u46 46) u61 61) 62),Z5091⟩,⟨⟨(R u20 Z999 20),Z6572,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1967,Z3617,(R Z5447 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5742 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1327,(R (R Z7400 u16 16) u80 80),Z1327,Z1327⟩,(R u49 Z2493 49),(R Z4032 u112 112)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z6068,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1486 93),(R Z7629 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2785 u126 126),(R (R (R Z4694 u56 56) u112 112) u120 120)⟩,⟨⟨(R Z718 u80 80),Z6378,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1658 u80 80),Z3318,(R (R Z5178 u107 107) u112 112)⟩,⟨⟨Z1102,Z6674,Z1102,Z1102⟩,(R u39 Z1999 39),Z3680,(R (R (R Z5495 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5839 u56 56) u106 106) u107 107) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1368,(R (R Z7426 u16 16) u80 80),Z1368,Z1368⟩,(R u113 Z2521 113),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R Z401 u80 80),Z6140,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1502 29),(R Z7811 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u124 Z2976 124),Z4802⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6434,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1765,Z3424,(R Z5234 u87 87)⟩,⟨⟨Z1142,Z6793,Z1142,Z1142⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3737,(R (R (R Z5544 u87 87) u100 100) u106 106)⟩⟩,⟨⟨⟨Z263,(R (R Z5972 u16 16) u80 80),Z263,Z263⟩,⟨Z1406,(R (R Z7455 u16 16) u80 80),Z1406,Z1406⟩,(R u49 Z2576 49),(R (R Z4395 u87 87) u106 106)⟩,⟨⟨(R u76 Z496 76),Z6280,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u29 Z1554 29),(R u124 Z3089 124),Z4850⟩,⟨⟨Z954,Z6480,Z954,Z954⟩,(R u45 (R u39 Z1873 39) 45),Z3538,(R (R (R Z5303 u56 56) u112 112) u120 120)⟩,⟨⟨(R u20 Z1202 20),(R Z6880 u64 64),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 Z2313 109),Z3799,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5692 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1278,Z7086,Z1278,Z1278⟩,(R u45 (R u39 Z2393 39) 45),Z3881⟩,⟨⟨Z296,Z6030,Z296,Z296⟩,⟨(R u124 (R u76 Z1455 76) 124),Z7516,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,(R u113 Z2708 113),(R (R (R Z4576 u56 56) u100 100) u120 120)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z6334 u16 16) u80 80),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R (R Z1630 u16 16) u64 64),(R (R Z3232 u61 61) u64 64),(R (R (R Z5111 u56 56) u87 87) u120 120)⟩,⟨⟨(R u20 Z1003 20),Z6588,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1974,Z3632,(R (R Z5460 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z5755 u100 100) u107 107),Z87,Z87⟩,⟨Z1344,(R (R Z7409 u16 16) u80 80),Z1344,Z1344⟩,(R u113 Z2506 113),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R Z377 u16 16),Z6086,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1490 93),(R Z7642 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2802,(R (R Z4717 u56 56) u120 120)⟩,⟨⟨(R Z745 u16 16),(R Z6400 u64 64),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u49 (R u1 Z1679 1) 49),Z3331,(R Z5186 u112 112)⟩,⟨⟨Z1111,(R Z6708 u64 64),Z1111,Z1111⟩,(R u39 Z2032 39),Z3707,(R Z5523 u87 87)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R (R Z5853 u56 56) u107 107) u112 112) u120 120),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1380,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1380,Z1380⟩,(R u49 Z2525 49),Z4317⟩,⟨⟨(R u1 Z408 1),(R (R Z6174 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1506 29),Z3016,(R Z4814 u87 87)⟩,⟨⟨Z883,Z6444,Z883,Z883⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3456,(R Z5253 u112 112)⟩,⟨⟨Z1146,Z6806,Z1146,Z1146⟩,Z2156,Z3761,(R (R (R Z5555 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨Z275,Z5984,Z275,Z275⟩,⟨Z1410,(R (R Z7464 u16 16) u80 80),Z1410,Z1410⟩,(R u49 Z2588 49),(R (R (R Z4408 u56 56) u87 87) u120 120)⟩,⟨⟨Z512,(R (R Z6298 u16 16) u80 80),Z512,Z512⟩,(R u29 Z1564 29),(R u124 (R u108 Z3095 108) 124),(R Z4867 u100 100)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6510,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z1924,Z3559,(R Z5422 u87 87)⟩,⟨⟨(R u20 Z1207 20),(R (R Z6933 u16 16) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u109 Z2317 109),Z3816,(R Z5608 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16980 ok16980)
