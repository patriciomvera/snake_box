import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 127555160834096) (lf 57349)) (node (lf 97318390243469) (lf 138552156323916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1130531058946473992) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 118756383260680) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 4899282953) (lf 11677491246) (lf 16376332404) (lf 4899282953)) (node (lf 33538661720085) (lf 7527172388865490616350) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 85222218137622) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827109511283) (lf 828752500919402510) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 98966046916740) (lf 819750800632234030) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 138001998348358) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050138345532) (lf 7305649325995941199894) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99517413499013) (lf 109962706092076) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 8855401025763917086774) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 129752774852716) (lf 6912794663) (lf 6912794663)) (node (lf 3375405) (lf 8707745998485074772004) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3178857) (lf 129756869099628) (lf 1335443)) (node (lf 61026049777679) (lf 139653010145376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062962225558880396) (lf 1130500272888872972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 134149546344456) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758472331) (lf 14362001475) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 9371954882630858309662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687688) (lf 1130512369127571492) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204444672183) (lf 14496677902) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100615985488007) (lf 109956800512067) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 9372026947921477763116) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 1044942876092203076) (lf 876645) (lf 876645)) (node (lf 140204511772862) (lf 891813891356016662) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 127005875364007) (lf 123156980039726) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 918844280784126024) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820840) (lf 7231790284410349322248) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424567) (lf 1044925280886259748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3195253) (lf 1062968272469459012) (lf 11074084997)) (node (lf 35737416622121) (lf 1080950779504033822) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716473473078755400) (lf 1098963530625744908) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986913395) (lf 6493992581253686394892) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302671) (lf 89620801191966) (lf 1302671) (lf 1302671)) (node (lf 135802102669479) (lf 900819985864507432) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 138003206160422) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 91269397528596) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 94568603549726) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 9298077843139431333934) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 138001997742150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 1044953870872936470) (lf 3383707) (lf 3383707))) (node (node (lf 10920688686960707141640) (lf 105565330604086) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57729259987013) (lf 1144037459110920276) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 90169080578056) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 107763280150566) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 129756868477008) (lf 2617434119)) (node (lf 132504104607917) (lf 7895990176750040891422) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544200348022960848916) (lf 1130512368053829652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 112434676557187077582389332) (lf 108861046964236) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 138549404860456) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780468) (lf 1135019264605519912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369941) (lf 1130512369932877872) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933528) (lf 8560172037099036901396) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15033958558) (lf 12080021544) (lf 15033958558) (lf 15033958558)) (node (lf 17114325151) (lf 9298059832039456702516) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 127557845606504) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 828759099465662500) (lf 3408159) (lf 3408159))) (node (node (lf 26941055131685) (lf 136352327729216) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 1130494775062216712) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873101) (lf 1044936277747367944) (lf 132507057873101) (lf 132507057873101)) (node (lf 3244369) (lf 12349472816) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 891820490707484740) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 16107044948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 137997836992520) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007367613317292) (lf 1107960283043332104) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 109960357789828) (lf 12215148598) (lf 135255500439656) (lf 109960357789828)) (node (lf 11363716799950764785684) (lf 9371846796239801221150) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122609976533143) (lf 1130531059885998102) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440148023) (lf 8560027918612425900046) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 1144009973803499566) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 129754721378412) (lf 17114587295) (lf 17114587295)) (node (lf 1139548161054703836) (lf 9076536757075279380502) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 810742502000967812) (lf 123156845821996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 9372080996614564446262) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 15838961772) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 107763145932836) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3342697) (lf 15570763880) (lf 872488965)) (node (lf 91277957943850287122137102) (lf 138555109113976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13624729743) (lf 1130511268005314572) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695729) (lf 5534689831825006821388) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552835717) (lf 15033983072) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 783720896249823272) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007624) (lf 90170356252708) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310421719) (lf 828744804740546580) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819742003734659206) (lf 1080976073842098252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 107762542297156) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 12349259798) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981061849222) (lf 139649654702126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736542807803314182) (lf 963880277192114248) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205353373736) (lf 8707529810309797806088) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506491) (lf 11006754852) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3342711) (lf 129755526299716) (lf 13221601413)) (node (lf 62125695672361) (lf 6420241643651337650206) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513271053890756680) (lf 1130511268139532302) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443662515) (lf 972867688861040652) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745353871) (lf 1144003926154002462) (lf 11745353871) (lf 11745353871)) (node (lf 135801968320663) (lf 1116998268757737512) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 1130533259983028262) (lf 1826971) (lf 1826971)) (node (lf 1693419988264583272) (lf 96766955749396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10551816850382935736334) (lf 105563719991326) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 9150593962542034059310) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 16846094416) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 127553416003606) (lf 3293449) (lf 3293449))) (node (node (lf 3154485291) (lf 117659958689846) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9298240000213807661152) (lf 57729259986953) (lf 57729259986953)) (node (lf 1126029664986939562) (lf 747672310303211528) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3227975) (lf 1062940778772955174) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 127550731649104) (lf 10134560903)) (node (lf 1466419) (lf 7084360459103108497438) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1044920335634071572) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 1044953870201847820) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570224147) (lf 810742501865848876) (lf 5570224147) (lf 5570224147)) (node (lf 516157) (lf 138546787287080) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 138003206242352) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 1044916484390387732) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 13690830888) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 1144013269855010868) (lf 175926223028284) (lf 175926223028284)) (node (lf 15369543845) (lf 14496784494) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 8560081973902582349860) (lf 3522847) (lf 3522847))) (node (node (lf 59926403915789) (lf 13422461000) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 138001058430984) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307900154029) (lf 7305793433487435923464) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375445) (lf 107763951239216) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1107993272821661764) (lf 1597573)) (node (lf 8707709974640019669132) (lf 123159664394326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 16845438984) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 118756383506440) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7453250302387237781643) (lf 13422362691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 1134993975838146590) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 16845553686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975162423) (lf 90169483231246) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3691241495) (lf 963870386754863158) (lf 3691241495) (lf 3691241495)) (node (lf 1466539) (lf 9298059827641410191404) (lf 1466539) (lf 1466539)) (node (lf 193520556818524) (lf 2056376) (lf 193520556818524) (lf 193520556818524)) (node (lf 9335178535360133824700) (lf 7305658333195195957270) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113556504708) (lf 139649520484396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 918839882737614912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 16846323828) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 9002902910864219226148) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3244399) (lf 108864805060676) (lf 1409392645)) (node (lf 792729753094504590) (lf 783713199668396062) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 13557612686) (lf 118757658820620) (lf 13557612686) (lf 13557612686)) (node (lf 13577312604388730732592) (lf 6051207673089068548108) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961448981879698046982) (lf 16644333688) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11437512780695877238806) (lf 1116987273641295912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778323) (lf 1130500274633703462) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 82473304375316) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870386419851398) (lf 136347495596099) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980123837) (lf 8265006131814288850990) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 16845930564) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 107762206408726) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241189) (lf 112162266251316) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 9298276015816687157320) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803273) (lf 7305586267904576503816) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440961) (lf 8560081975002093977638) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 1062958370958999622) (lf 7231862348606289805445)) (node (lf 11216124835161333678120) (lf 8264916051025648255006) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16309215443) (lf 85221681512462) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867123) (lf 91268860657676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171593) (lf 95668450738216) (lf 1171593) (lf 1171593)) (node (lf 9076626847213796245654) (lf 1080973869248479272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 1130538757541249062) (lf 2056395) (lf 2056395)) (node (lf 136905775554777) (lf 118759605043220) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86441664369572064459407374) (lf 117658348077086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 9372080992216517935150) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 138004547862608) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383))) (node (node (lf 7181033515) (lf 138550679928886) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 2056219) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 792708306576998408) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457353) (lf 127554489745446) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 15838576720) (lf 11208351879)) (node (lf 12148170899) (lf 7527091324072197799966) (lf 12148170899) (lf 12148170899)) (node (lf 12617996332616565440534) (lf 85222084165652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461493) (lf 129751768203276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 918828892922937388) (lf 14161191059) (lf 14161191059)) (node (lf 1007677) (lf 1144037459110920232) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 1130533260654116912) (lf 6510338079) (lf 6510338079)) (node (lf 2072827) (lf 14496727060) (lf 2072827) (lf 2072827))) (node (node (lf 1466531) (lf 16107044904) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 7896071254737473241142) (lf 12953575609) (lf 12953575609)) (node (lf 7986815079) (lf 1769627) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 891813892295540772) (lf 3260709) (lf 3260709))) (node (node (lf 90673421238059478307651596) (lf 136352864600136) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296258696) (lf 891787497707888648) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091597) (lf 8707745983091911983112) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539285) (lf 118759067615280) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 14497022032) (lf 1597575)) (node (lf 26941189316623) (lf 139652339056726) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 738675560435449868) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 9076842994153359736840) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270128132100) (lf 1335380) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759972) (lf 9298122870339612098590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 1130500274499485732) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775538391) (lf 12349194254) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447049751) (lf 1008911880586788928) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 107762542051396) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544902398014) (lf 972874286601994262) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811084653856798556166) (lf 109962840309806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 8855446067257749012544) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642281) (lf 972854494452875272) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 1044953871812460580) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 1098986069003206724) (lf 4630683653)) (node (lf 1450033) (lf 918821190502776862) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1062934733606715404) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506990739632) (lf 972859992279531532) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1171595) (lf 17046986878) (lf 1171595) (lf 1171595)) (node (lf 105015777091751) (lf 918833285130780712) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 1130511269750145062) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363702) (lf 972867689397911572) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 18790662164) (lf 1144031966183538774) (lf 18790662164) (lf 18790662164)) (node (lf 1564735) (lf 9298059828740921819182) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1130531063107223622) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 118757322784790) (lf 3416479) (lf 3416479))) (node (node (lf 26940786647049) (lf 131953475846196) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777927) (lf 9298239989218691383372) (lf 15503777927) (lf 15503777927)) (node (lf 1117020816129425608) (lf 82472499068936) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 1044936279760633894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 127556637229126) (lf 4764803079)) (node (lf 12953460911) (lf 7084333437505344225310) (lf 12953460911) (lf 12953460911)) (node (lf 64327135158341) (lf 101165002088468) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 12349177868) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11879424137) (lf 109964249595944) (lf 11879424137) (lf 11879424137)) (node (lf 136901614297269) (lf 112155823800360) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321749) (lf 138001058758704) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238745) (lf 12349243412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140077751713934) (lf 138549069316126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 7896026217641687826484) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 138005219033168) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 8560036937906308562980) (lf 3424537) (lf 3424537))) (node (node (lf 11745452171) (lf 12885590080) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 1130485978969063432) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429613) (lf 882806691161735176) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440973) (lf 882806693846089776) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13356032135) (lf 548904) (lf 127557845237864) (lf 13356032135)) (node (lf 16308920467) (lf 9297978755151535980574) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748167) (lf 792718756635082774) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117027414004498612) (lf 6051207674188580175886) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1220629) (lf 1116987276527599660) (lf 1220629) (lf 1220629)) (node (lf 1007679) (lf 7527055302971760164908) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 1130538758212337712) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 6125057705276382412822) (lf 2072701) (lf 2072701))) (node (node (lf 55528357437477) (lf 95669054717996) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 9371846809433940754486) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 127553751597160) (lf 7449927751) (lf 7449927751)) (node (lf 3227943) (lf 12349374500) (lf 3227943) (lf 3227943))) (node (node (lf 130304007577771) (lf 117661435084876) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679563) (lf 118756382826504) (lf 1679563) (lf 1679563)) (node (lf 139104127590573) (lf 891787498379329544) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490135) (lf 11811815472) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 129754184122416) (lf 90117)) (node (lf 130304007577765) (lf 139651667968076) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 1062934733338279944) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855504637150434525356) (lf 1044909887320621064) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9740205152082650513412) (lf 13087653934) (lf 16510550134) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 7896107270340352737310) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 137998776270870) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827109511271) (lf 7231862345302922264590) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10000416900) (lf 864786796906020910) (lf 10000416900) (lf 10000416900)) (node (lf 1548459) (lf 9297969755648862617644) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 14497022107) (lf 14967038111) (lf 14967038111)) (node (lf 114852565098911132447113276) (lf 972867689532129302) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229502117) (lf 112161729380396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 9150548930943806783542) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 138004547879020) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 882795694300626980) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3211625) (lf 135254427238518) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 136355548954736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464460) (lf 101165472776204) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913457) (lf 135249057988616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11610988677) (lf 15033172003) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 9372026940224896368670) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 118758262923300) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775440087) (lf 127552879132686) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118208171532423) (lf 963880277192015907) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 9372080991117006307372) (lf 4362575917) (lf 4362575917)) (node (lf 843811) (lf 1130531062973005892) (lf 843811) (lf 843811)) (node (lf 1148555360443547838) (lf 101165136740374) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 819750800901554310) (lf 131953073193006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026932878448541828) (lf 7896125307828606435400) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807456308923179341512744) (lf 7305577260705321746440) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522871) (lf 9076843009546522525732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 14497120324) (lf 13221568645)) (node (lf 62125695688745) (lf 1116979577059868702) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513262256791060552) (lf 16845471756) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986896947) (lf 828752500785184780) (lf 7986896947) (lf 7986896947))) (node (node (lf 1433743) (lf 774708756708950046) (lf 1433743) (lf 1433743)) (node (lf 135802102669463) (lf 963870381587218472) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 1044926383417786406) (lf 1827027) (lf 1827027)) (node (lf 2039929) (lf 828759098391920660) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 95668115193886) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 9371864819434403758126) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 1130537660177088582) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1062968269382451222) (lf 3178761) (lf 3178761))) (node (node (lf 10920940892388331929636) (lf 109963377180726) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 40136939708425) (lf 9150593984532266614870) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 6494001586253917896712) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342661) (lf 108862791794726) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 14496415824) (lf 4764917767)) (node (lf 16174686381) (lf 8264925058224903012382) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262509879316) (lf 85222083919892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434676557187077582389300) (lf 118756651696140) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 139648916504616) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475188) (lf 1144026463994478632) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389369933) (lf 96767425773616) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521933496) (lf 891794095449096212) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 303139) (lf 12214255656) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9371846808334429126708) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 138004280311912) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 7231916400593078714404) (lf 3440927) (lf 3440927))) (node (node (lf 26941055082509) (lf 138551351017536) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906181) (lf 792718755695558664) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 1062950676256882696) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293521) (lf 7305793455477668479024) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 107764488208452) (lf 1106053)) (node (lf 8707709976289488486564) (lf 16643981396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 1130537656016338952) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 9127460872) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1006739467) (lf 12214362166) (lf 15838593132) (lf 1006739467)) (node (lf 11363716799950764670996) (lf 7896125284738862252062) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116066455) (lf 1062934734277804054) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 738668411596603406) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 2080563219) (lf 98966985932852) (lf 2080563219) (lf 2080563219)) (node (lf 1564843) (lf 8855301941074556616748) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 138004548485228) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 90170020102166) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026919682631049378) (lf 131952938975276) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 7527172407557188288576) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 16846258284) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 972886382169604132) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 15839199340) (lf 1409359877)) (node (lf 97318524477583) (lf 139654620758136) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 891797947766325260) (lf 14966907023) (lf 14966907023)) (node (lf 62129722499121) (lf 828743704692031500) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918828891447050372) (lf 16107462768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437260579116744491030) (lf 900814488306286632) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778333) (lf 11007123492) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 7231799298206673846292) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191810515078) (lf 1135019269370642508) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107757) (lf 8264961095818015064110) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 138001863524420) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 882787995705966614) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707295297670) (lf 100067638165556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 1080973869248577608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 6124994647185017716744) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 135253084520516) (lf 11074183301)) (node (lf 62126769446957) (lf 6715389548831227346974) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078755400) (lf 1130512367651176462) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577880275) (lf 8560027917512914272268) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722761) (lf 1144001175226966046) (lf 9597722761) (lf 9597722761)) (node (lf 7010591510958326464662) (lf 918844280247222312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 91269867880486) (lf 1728715) (lf 1728715)) (node (lf 206716307161192) (lf 882806691967041556) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10551960965571011592206) (lf 109961766567966) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341871) (lf 9298167915131978907694) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 127553751547984) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 129752439291926) (lf 3326217) (lf 3326217))) (node (node (lf 3020251147) (lf 123157516910646) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 9372063005305799114848) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 972868788104249352) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 11140726822) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 1108013059601662032) (lf 11208302727)) (node (lf 3691421747) (lf 8264952079822667284510) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 1130531059751780372) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028069) (lf 1062968268711362572) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 819749701120606252) (lf 5570453523) (lf 5570453523)) (node (lf 499763) (lf 1008923970718318632) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 1044931880975925296) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 1062930883168305172) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 688168) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 8265105214304626065460) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9003074085041038983332) (lf 16846094446) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178789) (lf 792723701753053220) (lf 3178789) (lf 3178789))) (node (node (lf 90671650296583557193433100) (lf 117661166649416) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874296258756) (lf 882780298318929928) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091621) (lf 882780299124572168) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391829) (lf 891809488611885104) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 13154844740) (lf 1138823)) (node (lf 8707709976289488437388) (lf 131955757547606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 698139315498287116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324271) (lf 14496628744) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 8265105202209998159902) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 747687708499165220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 747675608838094862) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838725143) (lf 1116992774085738550) (lf 5838725143) (lf 5838725143)) (node (lf 1466523) (lf 9371846803936382615596) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 891820483057057819) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 747680006884605974) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 98967723868206) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9298077853035035983936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243881) (lf 16846340214) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375413) (lf 9076689887159191650340) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3260783) (lf 118760409792580) (lf 2483134469)) (node (lf 855780697969082510) (lf 819741997224230942) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14899822734) (lf 138003205947404) (lf 14899822734) (lf 14899822734)) (node (lf 132507057856689) (lf 6124994649384040972300) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1215988393071165446) (lf 16643981379) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 11437512784544503480342) (lf 864786790262095912) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007711) (lf 101166211096614) (lf 1007711) (lf 1007711)) (node (lf 140204310192311) (lf 6493992585651732906004) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026205551422750854) (lf 138549404860500) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 7527172397661583638574) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 108862053679174) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 891795194960723990) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663433) (lf 12080283700) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 9372081006510169096264) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579048063176) (lf 675614716265152520) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473729) (lf 9076590809066900946982) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 13288210502) (lf 1006706695)) (node (lf 106114751783085) (lf 8855211861385427648542) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 137998239645710) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415253) (lf 828759097855049740) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11879440521) (lf 98966985670696) (lf 11879440521) (lf 11879440521)) (node (lf 9076653869361651826838) (lf 1117002666804314152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 11141341222) (lf 1663131) (lf 1663131)) (node (lf 136905775456473) (lf 1044936278552674324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10671546511) (lf 123155906297886) (lf 10671546511) (lf 10671546511)) (node (lf 12953575583) (lf 7379517383576880857140) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 10402775120) (lf 7852564517) (lf 7852564517)) (node (lf 3211535) (lf 7231871364596804927524) (lf 3211535) (lf 3211535))) (node (node (lf 11745468587) (lf 139650191573046) (lf 11745468587) (lf 11745468587)) (node (lf 12101532530700077023300) (lf 698134917183275016) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 68727060930605) (lf 972874285662470152) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539273) (lf 11140972582) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 901200) (lf 13355835527)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672278) (lf 10403086356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135043461982863588) (lf 6051198666989325418510) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 1135043453861691432) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 138000521347120) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 8707908119275567382548) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 16643981352) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 8265006136212335362102) (lf 12953575601) (lf 12953575601)) (node (lf 7047274567) (lf 2056408) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 118759605174308) (lf 3309861) (lf 3309861))) (node (node (lf 90673421238057828838834188) (lf 138551887888456) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296242312) (lf 1130512367248523272) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091565) (lf 9002893888271801679880) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359063) (lf 1044931877553176624) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 127555697705040) (lf 1204363)) (node (lf 61026184060967) (lf 131956428636256) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 747682759690207244) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 127552476479496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1207006484530044938) (lf 688195) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 9002857885867424759956) (lf 9371909846634584522782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930391) (lf 101166076878884) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775538359) (lf 107761669537806) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100615985488019) (lf 1080969474624847936) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 9150593961442522431532) (lf 2056347) (lf 2056347)) (node (lf 15101305049) (lf 138001863278660) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544365527102) (lf 9076590800270807924758) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120682653817520134) (lf 112161863598126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878649893058) (lf 9371954901322555981888) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129453998121) (lf 8559919828922833928200) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506485) (lf 1098997067341004836) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 1107993268392165444) (lf 4630814725)) (node (lf 26941189365801) (lf 86867056066590) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843418185) (lf 1130533258238197772) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175169712) (lf 8559964867118130970636) (lf 16175169712) (lf 16175169712))) (node (node (lf 11745222791) (lf 17046683715) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091735) (lf 98961684070440) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 1130512369261789222) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968232630) (lf 90169885884436) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 18790662152) (lf 1135039060579942512) (lf 18790662152) (lf 18790662152)) (node (lf 4362592311) (lf 9371846805035894243374) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 1062958374113345606) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 1044917583902015510) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128485) (lf 136351522422836) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 9372026965513663807564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465800) (lf 6493992579054663139336) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178821) (lf 101166210727974) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 129755660517446) (lf 1543626759)) (node (lf 132504104607919) (lf 7379481342685233922078) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327135158293) (lf 101165472841748) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 972885281047347212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1450125) (lf 5637693480) (lf 1450125) (lf 1450125)) (node (lf 136902151184567) (lf 1008918473160097832) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 882802294390292528) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 7305793440084505690132) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1581215) (lf 139648580960286) (lf 1581215) (lf 1581215)) (node (lf 17114325175) (lf 8265006135112823734324) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 655387) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 8707610890496253411364) (lf 3490073) (lf 3490073))) (node (node (lf 15772016811) (lf 117660629778496) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 738675560167014408) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 891813890416492552) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490125) (lf 101166881570864) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 11544059948) (lf 15571026024) (lf 1122313)) (node (lf 8929043885775664726162) (lf 9371765731446508404766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 882790749182656534) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 82472901722126) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3556941843) (lf 1135014320024813612) (lf 3556941843) (lf 3556941843)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 11812429872) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347548) (lf 6493992586751244533782) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274378863047984037892) (lf 98967589650476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 7896125297933001785398) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 138004279443560) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 7305793448880598712356) (lf 3309863) (lf 3309863))) (node (node (lf 130303739125925) (lf 123158993305676) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 118757658787848) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 972886380290555912) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539287) (lf 1044953872617766960) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 11812061232) (lf 286725)) (node (lf 130304007577741) (lf 14362001492) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 1130533257969762312) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007368015970476) (lf 1062924286098538504) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13490004103) (lf 12080930868) (lf 1062977062791118952) (lf 13490004103)) (node (lf 11363464594523139899412) (lf 8855337962174994251806) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415255) (lf 118757658902550) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511255) (lf 7305649321597894688782) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12080816274) (lf 918829992434565166) (lf 12080816274) (lf 12080816274)) (node (lf 1548443) (lf 7527091331768779194412) (lf 1548443) (lf 1548443)) (node (lf 2089183) (lf 127555698122856) (lf 2089183) (lf 2089183)) (node (lf 139104664527069) (lf 8560027923010472411158) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905692565637) (lf 11543412780) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 9298122883533751631926) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1099008061853302892) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 9002893903664964468772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 1769656) (lf 7158066364012550996100)) (node (lf 91277957880799342247591950) (lf 138554572243056) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 138001058463756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 6051171644292049518604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13758472325) (lf 15033720928) (lf 13758472325) (lf 13758472325)) (node (lf 65424633258023) (lf 9298275992726942973982) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354006221000) (lf 1044925283906158628) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775440055) (lf 9530359822) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118209782210711) (lf 1080973874818842696) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 7379508373079091216430) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 1062957274601717828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204511576254) (lf 118759605059606) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1035927981531652258) (lf 136351119769646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 666607517010395144) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 127554355527716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 9076843027138708570180) (lf 10000375941)) (node (lf 62126769446959) (lf 1134993975837786142) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884082760) (lf 1130494775464869902) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16577896691) (lf 7231862344203410636812) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 783715955963707422) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 1008906378532012072) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1130531060959739942) (lf 1827019) (lf 1827019)) (node (lf 66528440393833) (lf 7231916391796985692180) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269899) (lf 98966650126366) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 1135002771931168814) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 16845946950) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 14496743446) (lf 3211529) (lf 3211529))) (node (node (lf 10920940892388331913224) (lf 112162400469046) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 57729796874311) (lf 9371954913417183887446) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 828753600028393480) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 118758396526630) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 1769552) (lf 4765048839)) (node (lf 16174817457) (lf 8855220868584682405918) (lf 16174817457) (lf 16174817457)) (node (lf 12544308434414017740820) (lf 137998642053140) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104933028083) (lf 1044912086343876620) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 783720904101576748) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 123151745450024) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 138000521101360) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521802424) (lf 8560181044298291658772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 319523) (lf 12885426216) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 8855355988668131672116) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 129756868862060) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 7305703376888051138596) (lf 3473695) (lf 3473695))) (node (node (lf 59926672416805) (lf 139650862661696) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 1130500272620437512) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639757) (lf 101164197462024) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342673) (lf 882802289357127728) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1044942878038360132) (lf 1204357)) (node (lf 8707655931444491223180) (lf 16912449620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140365) (lf 1130538755527983112) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856929839) (lf 1044953869933412360) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9597722763) (lf 12886237248) (lf 135255768875116) (lf 9597722763)) (node (lf 101716973740197) (lf 8855355976573503766558) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 85222218383382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975260727) (lf 9002749776382260445198) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838659603) (lf 1116991674574110772) (lf 5838659603) (lf 5838659603)) (node (lf 1564827) (lf 7527172396562072010796) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 1507483) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548161054572732) (lf 6494001593950499291158) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1026915284114751620) (lf 136350985551916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 9150485886046581620800) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 134150821412974) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 8560181053094384680996) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 891820483728162884) (lf 2483101701)) (node (lf 7010555477762724118670) (lf 139654889193596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14899822790) (lf 1130512367516958732) (lf 14899822790) (lf 14899822790)) (node (lf 62129454063665) (lf 7231790286609372577804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503578662) (lf 918828887084204072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761939) (lf 16845668388) (lf 761939) (lf 761939)) (node (lf 135805995245751) (lf 675621313334919188) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386419851410) (lf 117653516222531) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 9297978763947629002798) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 1130537660042870852) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 8560172038198548529174) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663461) (lf 105565196386356) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736550504384708614) (lf 8855401035659521736776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404873) (lf 828744803935240200) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 792724799251415078) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 118760544010310) (lf 13221666949)) (node (lf 62126769446953) (lf 7084324430306089467934) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 1130531059349127182) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 9076536751577721241612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171597) (lf 1144021518340046878) (lf 1171597) (lf 1171597)) (node (lf 9076653869361651925158) (lf 109956800512040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 137999850258470) (lf 2056403) (lf 2056403)) (node (lf 206716307144808) (lf 891813891221798932) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10551960982613777399830) (lf 112160789856286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 9371954891426951331886) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 138004279394384) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 10067230742) (lf 3195149) (lf 3195149))) (node (node (lf 7181017131) (lf 131953610063926) (lf 7181017131) (lf 7181017131)) (node (lf 44535120437257) (lf 9372081028500401651824) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722712141) (lf 91268592222216) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342663) (lf 1044953871946678310) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 15570108496) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 7084369466302363254814) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 1062934734143586324) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028021) (lf 14496661516) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10134659219) (lf 864785697394393132) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 1135024762163740712) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1130531061630828592) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 9932767252) (lf 1040507) (lf 1040507))) (node (node (lf 1368227) (lf 14362001448) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 9371954894725486215220) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 138005085618292) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 96768029491236) (lf 3195173) (lf 3195173))) (node (node (lf 90673421238059478307651620) (lf 123158724870216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 972888033719779464) (lf 882790748243132424) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823949) (lf 972885280778911752) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424597) (lf 8560181059691454447664) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 108863999836230) (lf 1204359)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 1130484879725854732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438291503) (lf 8707908112678497615880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217674763) (lf 13691543628) (lf 42334217674763) (lf 42334217674763)) (node (lf 134702591025301) (lf 8855401012569777553438) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 1130494776941264932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113038991888536552793096246) (lf 91268994875406) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3691175943) (lf 1144014371850010678) (lf 3691175943) (lf 3691175943)) (node (lf 2056371) (lf 8855355984270085161004) (lf 2056371) (lf 2056371)) (node (lf 193520556818512) (lf 891820488761327684) (lf 193520556818512) (lf 193520556818512)) (node (lf 69826975227999) (lf 9076545764274534137878) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 30239724216359) (lf 100067235512366) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 8265105220901695832128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227497) (lf 5460866824533992112136) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391797) (lf 108862657576996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1044942872669454404) (lf 4630618117)) (node (lf 855780697969049742) (lf 864777994169024542) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14899789966) (lf 1044920335097200652) (lf 14899789966) (lf 14899789966)) (node (lf 16175169768) (lf 828744804203675660) (lf 16175169768) (lf 16175169768))) (node (node (lf 1215997189164187654) (lf 16912769148) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101717107957927) (lf 918829986595848232) (lf 101717107957927) (lf 101717107957927)) (node (lf 778267) (lf 138001058676774) (lf 778267) (lf 778267)) (node (lf 135805189939383) (lf 828752501322055700) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1543675913) (lf 138551552344148) (lf 1543675913) (lf 1543675913)) (node (lf 16980091061) (lf 900815588623450158) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 138001997496390) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 8560181045397803286550) (lf 3326211) (lf 3326211))) (node (node (lf 57727649128487) (lf 117659824472116) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503909063) (lf 1135019264605585484) (lf 15503909063) (lf 15503909063)) (node (lf 1117024664621465828) (lf 8559964864919107715080) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506497) (lf 96768163708966) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1044953874094161990) (lf 1543577607)) (node (lf 11879702701) (lf 9371720695450234617886) (lf 11879702701) (lf 11879702701)) (node (lf 16309182611) (lf 747682760227078164) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415221) (lf 96766418878476) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1450127) (lf 100066497314856) (lf 1450127) (lf 1450127)) (node (lf 9076653868811560468630) (lf 1135017065582231592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 16845684774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456441) (lf 101165002768404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966579351) (lf 131951999451166) (lf 14966579351) (lf 14966579351)) (node (lf 17114341567) (lf 7527091336166825705524) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 16845226064) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303))) (node (node (lf 11611234443) (lf 109964048269376) (lf 11611234443) (lf 11611234443)) (node (lf 12101532526851584983048) (lf 1130480481410842632) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129722466349) (lf 8560081958509419560968) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375437) (lf 134151559610406) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 16509747280) (lf 11208417415)) (node (lf 12282388627) (lf 8855256897381701435422) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419007622332438) (lf 16845537300) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9298276040563618513076) (lf 828743704826249230) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161207443) (lf 963864889196724268) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 1144050653250650152) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1098975076504469552) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 127553281785876) (lf 2056435) (lf 2056435))) (node (node (lf 29140078370853) (lf 16912449576) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 7896107283534492270646) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 1062977065811017832) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1044936279626416164) (lf 3326245) (lf 3326245))) (node (node (lf 90673421238059478307602444) (lf 139651399532616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 85221278613512) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 9076680864566774104072) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408215) (lf 1062946276331094064) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 129754720993360) (lf 1335435)) (node (lf 61026184060943) (lf 136354475212896) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 1130494775330652172) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946257) (lf 129751499767816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1207006484530044932) (lf 14362001443) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9002839869819446395028) (lf 8855446048566051340318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043081) (lf 882795697320525860) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204444672231) (lf 108861181181966) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118208171532435) (lf 918844280247222307) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 9371954890327439704108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095064) (lf 118760409694235) (lf 123709958095064) (lf 123709958095064)) (node (lf 115457101795695841518534718) (lf 96767089967126) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120685952352403462) (lf 11677630510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 918844288368394372) (lf 9150666030031676768320) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500509225) (lf 76974940848136) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522869) (lf 1108004266595762212) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 13153992772) (lf 9463472261)) (node (lf 35737416622125) (lf 963857187447570462) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 85221547294732) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175136944) (lf 82472767504396) (lf 16175136944) (lf 16175136944))) (node (node (lf 1171591) (lf 17047249022) (lf 1171591) (lf 1171591)) (node (lf 135802505339063) (lf 1116991671687872552) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 91269867634726) (lf 1810635) (lf 1810635)) (node (lf 9150697582724241866934) (lf 6494001592850987663380) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18790645768) (lf 1135043456478969976) (lf 18790645768) (lf 18790645768)) (node (lf 4362592303) (lf 8265060175009817395246) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 1130533262130511942) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 1062931982679932950) (lf 3482023) (lf 3482023))) (node (node (lf 57727112224777) (lf 138550545711156) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 1117024664621449416) (lf 828752500516749320) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195205) (lf 12349390886) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 135253218738246) (lf 2617368583)) (node (lf 16174686383) (lf 7527055295275178770462) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 882790749048438804) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 107761535320076) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1450121) (lf 123156241842216) (lf 1450121) (lf 1450121)) (node (lf 136902151184565) (lf 1080976068271767592) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389402717) (lf 1130511270421233712) (lf 8389402717) (lf 8389402717)) (node (lf 136905641107641) (lf 882786896194338836) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1843359) (lf 11543085096) (lf 1843359) (lf 1843359)) (node (lf 12819226783) (lf 7527172400960118521908) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1269840) (lf 15638241445) (lf 15638241445)) (node (lf 3522841) (lf 747687705479266340) (lf 3522841) (lf 3522841))) (node (node (lf 8633859947400709554314) (lf 123158187999296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 1130493675550572552) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016382146554406048989228) (lf 101164197216264) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178833) (lf 118759605272624) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2751537159) (lf 11543273516) (lf 15839461484) (lf 2751537159)) (node (lf 1482805) (lf 7896071241543333707806) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1130511268676403222) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135043461982748852) (lf 6125057700878335901710) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3556941829) (lf 1144008874291871788) (lf 3556941829) (lf 3556941829)) (node (lf 94905178124558540946620442) (lf 9371729710346070769708) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 16845766704) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050675347516) (lf 828752501456273430) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 100067101294636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 963870381587464246) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 15570526312) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 972885282657959972) (lf 3326247) (lf 3326247))) (node (node (lf 130303739125901) (lf 131955086458956) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 138003205914632) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 8560181037701221892104) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359067) (lf 1062968271127281712) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 135251742343216) (lf 90119)) (node (lf 130303739076749) (lf 15033172052) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 85221278859272) (lf 51132727140421) (lf 51132727140421)) (node (lf 9298226494919463764140) (lf 1098953083654373384) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13490004101) (lf 12080144436) (lf 15570157672) (lf 13490004101)) (node (lf 11363716799950764785700) (lf 9150485867354883948574) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 118211661586583) (lf 1044920335768289302) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511223) (lf 972867688995258382) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12080816260) (lf 1116988376039227438) (lf 12080816260) (lf 12080816260)) (node (lf 2056381) (lf 7527136367765052981292) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 138004280049768) (lf 1826975) (lf 1826975)) (node (lf 139104664527037) (lf 738672809643114518) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229436549) (lf 117659287601196) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 9371954895824997842998) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1130537662727225452) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 9076680879959936892964) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1062977067757174888) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 139654083887216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097415308) (lf 882790748511567884) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695761) (lf 78074720927756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758734477) (lf 15033172035) (lf 13758734477) (lf 13758734477)) (node (lf 65424633258007) (lf 9372080983420424912926) (lf 65424633258007) (lf 65424633258007)) (node (lf 1117015867454570696) (lf 1062939682415673380) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775308983) (lf 6124994653782087483412) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145159) (lf 112163272949836) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 819750795330633774) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1130533261996294212) (lf 1892581) (lf 1892581)) (node (lf 1148555360443547838) (lf 101165136986134) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1035923583015338118) (lf 138550143057966) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 9298077857433082495048) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807751488355205487591464) (lf 8559955857719852957704) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391803) (lf 129753378816036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3277175) (lf 127556503011396) (lf 11074117765)) (node (lf 35737416605737) (lf 1144001175226744862) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513271053890756684) (lf 1130500273023090702) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16443662547) (lf 7305649320498383061004) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 1116982328389730334) (lf 11745222791) (lf 11745222791)) (node (lf 105015642742935) (lf 1008911876090232872) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 1062940781927301158) (lf 2056415) (lf 2056415)) (node (lf 206716307161204) (lf 972874286467776532) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302559) (lf 100066161770526) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 8855446057362144362542) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 14496784464) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 8707908120375079010326) (lf 3227913) (lf 3227913))) (node (node (lf 1400875) (lf 12214501430) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9298239994716249522262) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 7305658325498614562824) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 1044926379995037734) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 1062977062656868432) (lf 9597689991)) (node (lf 1080969475564880044) (lf 9371729702649489375262) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308438262509764628) (lf 118757658886164) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641320629) (lf 9395896332) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422740499) (lf 878297596391964716) (lf 3422740499) (lf 3422740499)) (node (lf 136352328261812) (lf 136347495596072) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980386013) (lf 118759068229680) (lf 16980386013) (lf 16980386013)) (node (lf 1121531562716496056) (lf 118757188567060) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 352291) (lf 13422362664) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 1116991671688134708) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 138004548747372) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 972874287541518372) (lf 3490079) (lf 3490079))) (node (node (lf 59926672416781) (lf 112163608428616) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 101165472743432) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 12349145096) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162451) (lf 8560172052492199690288) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1062957276547874884) (lf 1335429)) (node (lf 8707709976289488486540) (lf 17046683732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 10402988040) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574823) (lf 1062968268442927112) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 1080950779504394270) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 10403102742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975162455) (lf 9076536752677232869390) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 2080563207) (lf 1135006073083625524) (lf 2080563207) (lf 2080563207)) (node (lf 2056383) (lf 7896107278036934131756) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 1507451) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548160517701820) (lf 828753600967917590) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026919682161262724) (lf 138550008840236) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904130) (lf 9371846814931498893376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1108013067185733798) (lf 2056302) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3244337) (lf 891802893555384356) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 8560181070686570725444) (lf 4630585349)) (node (lf 855780697969082534) (lf 774706000279437342) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122059348295822) (lf 85221547048972) (lf 122059348295822) (lf 122059348295822)) (node (lf 13577312605488510992432) (lf 8559955859918876213260) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 25840603750411) (lf 16107724912) (lf 25840603750411) (lf 25840603750411)) (node (lf 11437512784544503578646) (lf 1080958476085461032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007709) (lf 792724804284579878) (lf 1007709) (lf 1007709)) (node (lf 140204310323415) (lf 972859992816402452) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870385950048390) (lf 136350381572180) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 9371765740242601426990) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 1130538759554515012) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 8707745990788493377558) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 109963242962996) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 9372026963314640552008) (lf 14430052551) (lf 14430052551)) (node (lf 136905372803301) (lf 7231799291609604079624) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 972874287675736102) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 1044943972181082182) (lf 13221798021)) (node (lf 11216124826914795126824) (lf 7527046288075924013086) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 102158438002440724053245970) (lf 1130533258372415502) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 90169349013516) (lf 2007157) (lf 2007157))) (node (node (lf 11879440525) (lf 94568939094056) (lf 11879440525) (lf 11879440525)) (node (lf 9076653869361651925142) (lf 963880277192015912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 1130537658029604902) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 101165002522644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777399822) (lf 10603888670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 9298276001523035996206) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 129752774836304) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 6494001601647080685604) (lf 3244301) (lf 3244301))) (node (node (lf 3154468875) (lf 136351656640566) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 9372081032898448162936) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 828759097586614280) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375433) (lf 14496874534) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10134610055) (lf 3539327) (lf 129749754937424) (lf 10134610055)) (node (lf 12282405043) (lf 7379517371482252951582) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 1130533258775068692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641205941) (lf 127552744914956) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013707411) (lf 900827139401121836) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 1117015860944044072) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 1062946279485440048) (lf 8523620447) (lf 8523620447)) (node (lf 1007723) (lf 1044953870738718740) (lf 1007723) (lf 1007723))) (node (node (lf 1400995) (lf 15033172008) (lf 1400995) (lf 1400995)) (node (lf 175926223011888) (lf 7379562420672666271798) (lf 175926223011888) (lf 175926223011888)) (node (lf 7449944167) (lf 138005219836022) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 882806693040783396) (lf 3227941) (lf 3227941))) (node (node (lf 90673421184014633310388236) (lf 131954818023496) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044945627757707400) (lf 1130511267736879112) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823917) (lf 8560172030501967134728) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490133) (lf 108863462883376) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 13289062470) (lf 1335431)) (node (lf 26941189349415) (lf 138552827412566) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 698140415009931276) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143666995246) (lf 9003056017858387312648) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1207006482449645572) (lf 13690830915) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 6936804533563976614036) (lf 9150548917749667250206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 792723704772952100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672243) (lf 96766553096206) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5838921751) (lf 918839888039215168) (lf 5838921751) (lf 5838921751)) (node (lf 1400987) (lf 9371864818334892130348) (lf 1400987) (lf 1400987)) (node (lf 193520556802128) (lf 1130512371275055172) (lf 193520556802128) (lf 193520556802128)) (node (lf 14093884496544902529086) (lf 828759098526138390) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30239321546759) (lf 105564793733166) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681115943859833552900) (lf 9371909865326282195008) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642313) (lf 828739306377019400) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 11006509092) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 1062957271447371844) (lf 2483200005)) (node (lf 855780147877691534) (lf 900806791724859422) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122059348295822) (lf 1130531059214909452) (lf 122059348295822) (lf 122059348295822)) (node (lf 132506990739632) (lf 675616915288408076) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1215997190170861574) (lf 16912449603) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 135802102669491) (lf 1008901980485435432) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608356753915930) (lf 882796796832153638) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957968363734) (lf 7305649324896429572116) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 153933104447496) (lf 1144031961552699459) (lf 153933104447496) (lf 153933104447496)) (node (lf 16980091053) (lf 8855337970971087274030) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 118760543928347) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 108861718052886) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 123157382692916) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 8855446073854818779212) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461640) (lf 8707538817509052563464) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522881) (lf 101166210482214) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 14497136710) (lf 2617319431)) (node (lf 132503030849709) (lf 6715398556030482104350) (lf 132503030849709) (lf 132503030849709)) (node (lf 1089988771729391762) (lf 792718756500865044) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 1044936278015803404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155209) (lf 109955994943523) (lf 1155209) (lf 1155209)) (node (lf 106115288719541) (lf 1144024264971190312) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 101166882185264) (lf 1810525) (lf 1810525)) (node (lf 136905775325369) (lf 1098979474081218580) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12819095695) (lf 136350046027806) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 819754093865517108) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 138005084799056) (lf 15906709733) (lf 15906709733)) (node (lf 3326223) (lf 972868789983297572) (lf 3326223) (lf 3326223))) (node (node (lf 15772000427) (lf 112163071557696) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 1130484879457419272) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792429645) (lf 96766150443016) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391821) (lf 135251071254566) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 1335336) (lf 1062977069904658536) (lf 13355901063)) (node (lf 16308953267) (lf 9150404802561591132190) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248573974) (lf 747682760361295894) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982863540) (lf 81373390077966) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7748434236364146507923) (lf 1080971124496269356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516123) (lf 6715398563727063498796) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 1130537658700693552) (lf 8523603999) (lf 8523603999)) (node (lf 2056427) (lf 134150351650836) (lf 2056427) (lf 2056427))) (node (node (lf 24741763391493) (lf 17046683688) (lf 24741763391493) (lf 24741763391493)) (node (lf 869299194305118384) (lf 8855337975369133785142) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986864231) (lf 1130533264412213352) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 1098979475154960420) (lf 3162407) (lf 3162407))) (node (node (lf 97318390292645) (lf 13690896460) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181279307) (lf 137997836746760) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590605) (lf 107761266884616) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424599) (lf 96764405874736) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1507408) (lf 1597579)) (node (lf 25841409253391) (lf 138553498501216) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 792718755963994124) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946225) (lf 9127706632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11610988683) (lf 14362632278) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 9150593953745941037086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930377) (lf 891802896575283236) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204444672215) (lf 9530114062) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782145171) (lf 918844288233209928) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 9150666019036560490540) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 118760410406980) (lf 843877) (lf 843877)) (node (lf 140204511772894) (lf 882806692101259286) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 100617059360903) (lf 117659421818926) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 9298239982621621616704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820872) (lf 78074452492296) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359031) (lf 14496858148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 1044953873959944260) (lf 10000343173)) (node (lf 62125695688749) (lf 1008893184392364062) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 137998105427980) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506990739632) (lf 6125057699778824273932) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 11745353871) (lf 86864103235614) (lf 11745353871) (lf 11745353871)) (node (lf 101717107859607) (lf 1135006070465789992) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 118758397141030) (lf 2056413) (lf 2056413)) (node (lf 9372063017957162926262) (lf 828753600833699860) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 253979) (lf 10603528222) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 8855355985369596788782) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 108862053924934) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 10066984982) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128457) (lf 139650057355316) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 1080981565829988436) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 972867688592605192) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 882796791798988838) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 127557845188688) (lf 4764852231)) (node (lf 12953460909) (lf 783713202218582046) (lf 12953460909) (lf 12953460909)) (node (lf 12544308438262509879364) (lf 1130511268542185492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329169461) (lf 891789697402585100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96766553849992) (lf 136350381572136) (lf 96766553849992) (lf 96766553849992)) (node (lf 105565532897460) (lf 1117004865827602472) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 891809493645049904) (lf 6241820749) (lf 6241820749)) (node (lf 136904835801273) (lf 972885281584218132) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1843393) (lf 11677319208) (lf 1843393) (lf 1843393)) (node (lf 17114325167) (lf 8855337974269622157364) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 2056272) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 91270471270436) (lf 3359007) (lf 3359007))) (node (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 747682759421771784) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091627) (lf 118759604944904) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211601) (lf 1044936280431722544) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4899020807) (lf 11678277678) (lf 1769582) (lf 4899020807)) (node (lf 64324987412517) (lf 8265006123018195828766) (lf 64324987412517) (lf 64324987412517)) (node (lf 122610110881943) (lf 1130512368188047382) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 6493992582353198022670) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 810743601377476654) (lf 5704687637) (lf 5704687637)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 138001864130628) (lf 1827031) (lf 1827031)) (node (lf 14020088513050675216444) (lf 7231862349700968775702) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274414894044026257412) (lf 105564659515436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 16846225512) (lf 7986798631) (lf 7986798631)) (node (lf 3457321) (lf 8560172045895129923620) (lf 3457321) (lf 3457321))) (node (node (lf 103915728511141) (lf 136353133035596) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 1044920334828765192) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167116) (lf 108860778528776) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391835) (lf 14496956464) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p29514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe421641a982da06a28e6c80b0fd721643f543a187020e821cac3790729472e36e84a4833705940cd51c98ae60ea2290c5210b45432e0b690ca818b0314012518182ca4602865c2bf21951f162a4856f0c46168a0d4c58b03511d2e3a587c50b45471e3e2874aa2db01dc8b6442b8856135287fc38300ee122c1dd43a1809a0e82419c847106a20ca21ac4ef21fd10c621884c5086947160218088a38702d43a8c8510ea120c64228830a343079c2a68411234147063bb824e8f1b05943c651bf807e022241bc6170efa1eac41b415382a604aa3d2c8650f4a0bf28dec3bd0111464e2c29192a37714c42da51b989f614728dbc6450d6d46d628f83a8a36705b486551b1a2de02d2424c69510921df28d7c6a705a146b61978208a3570e041d051a98eaa1f228d3c5830b69469626584c509191e360cc82510eef1e343bb441b8702012420d51a387f210ca8d0c5c10bb945b62c2838307ba45b28cfc5350a6e009235fc6bf0f95106e20d839ea327156c8c9519d89fe13528cdc519094d466634b8540a32f192418e48498f56212240cc853103214928cac2950cf1461e2ad9186a3270f642d941a9858206a28c8c379005e0e528c3c381230d450e0ed831c8f7b450c3de518f82ca15fc154819aa30f01348c3518d82ca16040cd518b8b0e43ca8c4c16d0351461e1f183a0a153002c00c90a8a30b43343e351838016005408146bf900e1dea23fc6bf0f7511ee23f847b09a9460610d8198a25f14e433943a786f60e9a24ac38307b644ba249c493098612528bfc4a9075e128a8bec565226145ee1c090a885430aa415043ab8afa11b41d54749900e1d228bcc06901110b4e2c4806d07750b46168830905a545de2ac86d90b7145d62ac86db0b710a860b282a0a2e701048b8c06d011145be3bc8755908a1d5229ec53d0a6645b624183baa2d700340058128a2d3002c09542a18aea01840cd429d85420c0414e516789fe0ebc24650cb80f2432a8b2c5050e3d2c0e1af90d48e470c941908323160504c625f84b906b61c8a096c131002a04b28b1c6a121e145860b58047031119f619f84f1221d19de1fc842e8c1319f429586768c0b18242948604a2bf0c1c17f8724a2bb21743c2c83d0f0906462b48190a13f191433a48298aca19d2076c0ed0255089e11386ed213d1f163d588288d7f21443e283a882f7058c01981e902f51aee35d85330d7d3fde7fa8ff70c363fca884c3512211456e1c084e507454566157915790d21e8642687a0a2ab0e042b483a2a2a70b0c247484190a621028a8c16f03aa009289bc059226d453e2c083a986f60ea2421c83510854536137831ca29701340815149a14a1d0a8a3c0f508f6115a8a2c4fb085d1db6041876d2287214c3a25141904a1e3e422878ea27f168c89ec1992277429441047e3900e1f8a3c6c8510f1944e689387dca26f0dec1d480830f8a21443a1513588be44ce42d87ed909a1fb2898c38107ca44be02183a08c97150437a864b09a944b617e87ad10ca1e9242bc33d06cd1ce642b87391097202c288473b8e76212a895c3250df944a626e86fa87270de41c94e2d806600ec716512790a21f12892c4c109a6107a891c16302f51bf637586fc8df71bac37d512186f215241e58392a23f1d3c3b7511d81da040a88dc50906c21c92887d10f0a21446637985010d661c8a88bc13f068a04440a651158b6218fa874c33d21d1444e19585db0e014446289910f86d6443640888130f69442e27e9106a213074c1298232a20f1bcc1aa8724a20b11cc881c7f70ec51c3e274870ea2030ff437b85050e4a0c2c2e441078de21c3438786450abe1502082c105001a041a397c04d07391cb6004872f0e5943fe289871b21fb218c4044759909a1d6287dc35f0e4d43e62ad839aa1ef188c2b785a6a1eb152c0bd50f382da0afc0d450f186b61c82877c16d0b0e069a876c277063943ae13782cca1d30c941b547278de61c9a873c38102d6013c0124c538ac210641cd4c5198a6314426a50e58eea208a871c569009e0e7a3e0c8070f811dd6429876c81df03bc18e47378e6e1dd2048c1450121438627290d987f2107a3afd0d90ebd1d063af87411012144a86fc5630c0543762c581a8a1b7032411950d990ca202286bd0c90a25435637985050e4906ae0b6858d03551d3e422874e905b211441650d38c8a19ca3cec4e5083d1cfe39f879ca1a3139c19a90cf8de21c3a866c8530f79432e2c681a88fe721943f9478390b21e0a864d09d10151fe640987f88fef1cec3fb50c78f82201c3b947218de61c82862c7bd10a6208a861c65906521bfa41dc797109a216a2dec1d3045d16ee2dd85270b791cf639e883aa18305bc0b8831ca17f074c10750ab867642aa85ed0ad06d142ee856836696230c941918b108f2b21643ca50b9870a0e1c26a50b7889a11ca85ac28d215d42ce13790aea1630c944f950af83a60ccc18e50ada13a1eba855c26b055d42a62b283a0a14f1dac852c8510eed428e1b7836c902f0d9c3dbc73f0f6d1cae39588170a49427e84f871aa143089c84fc86b0f1720f43c5478790ca1e1a84ec85910ad426e3d6909990ca1d7a84bc86d0ecf204c3b3486390ca218a84ac3330415145e1b5836f90c621943d6436d86de0ba41b645158a2e12ac28a509386760db2848c5c9062e1352847c3fd0859) (ReplayFast.packedGroup 6 0x46a68d08f970d7e219402d80d701ba3e0c8f6808b10b146862ba85811f193e867aa83c51eb13e1e28c86769f07392c1e28e4690a71afc7cb806d05a620ac1dd856d10a6016c0448043007a46848fc808b1f0608849108fa307963e1a7c1cfa107963e0a42cc21910b1214e8e2920a909b3e5c42688531d0d213642680431f2701ac04448539f2e213435f8f732432214c781855b00b6037406b8f671c92022c90f8f931eae3e742c0821908da02d48d483ac9f27156c90f805b1eaa086490e8f9324430aa4423521f8b061b542dc521d8ada15fc2dc86d51f25486e22387570fc948664269217808645c2428cef900ba3c047828efb036a214290acf71077e3dba8dbc5830d9e46da909c16d0049484632c8f76a41f3dd47a881b51ec1483678083bf1dfd00263aa8008a4173c141e58efe88ff00d4889857308fd481e7188f051e023bfc2b9805f006a11fc88952058fc21efa426c84d00da20ac7be83cb1f3116a641085a78b52147c2d35203908a11128f4c56123b13936036882a994314240ac4c9f993e328426a48659e0a0f1478046bf9f2e01a48bc800d004e010c01e8865240604ac09781470546481406e8e4d1c4a3a0c73f840b0d7e462c74046bfa3d239f435f914f0b021f243e687e10efa1114121819c9c9b017c7b5920721ba161c0d38215016e1d4c3aa90cd0f920ea428f857d1f0e3934904c40b0725481e02f8e3f1ea6480404580b3236b1d4c3aa90cd0f9246d41c95205a2f20034034812b10ca20ac0ae84a11f15480e0348865105645e40218f971f2a0efc7c451959d0a0efc7414e8b8f7e1f8422286211d1545be39487ba90cb21942184f6b80be453c3e48755016602dc04582191c813d767c68f55036a3d92432cf9722f20034021803d232a01a41dd88350ada04ac097814706b2141c06e8433046a0fe44328e891c4a3a0c73e8e7f081606d4565486590ca3dac9008f5d1e9e08745994f6b9ed606d410c8f7f22de392a7b5cf6b1ec63904110916f88162cca432c865159645bc900519580d246c48fc90f701160eec41a856d23420174095812f028e0a8c06e80b3232a1d5410c87790339480671f840b1ea547fe86291f2a3fb44ec8f951fb9ede102c72150f7a1ee3e341e58f7aa3f3392c1e58e44a3ef47cc2a48039104643341ca48659cfe3d3c7b58e4100ba21928fac05d043215d40cc51f38a92168a8f8cf75078a3dc28f7ce89078a3a128f6cf65078a3da28d8ce8907963a0a8d0cf5907963d4a8cacf6907963d8a8c6c5730c5a0ea489c8448a2df017410c819922de02da8aac62d0c4a3e8235fd14f0d7e451a89fc5570b65444e2059120a1ef0f141df8f7ea1eb00c439650c38986132c21750918ab646aa428d14f0b02086442848658116088442cc0b522de0662429cf8b078a3e62428c7cd0efa0662426cf8b077e3df240fc4b9103d211e8d8819c908b3d943168f8c907b0a8c09648358b1a0eea415c5850775207e25e842e903b15d489f481b8aea43da409c04f22a9204637b9090900f187c8d048058dba46521d5c37b0755058e0b190f490071bac8894149827e05220a7c13f029d1c0e375870282ff058c0bf417d82c605f21c7c379071d0e461bc8390872f0de41cb4151827e05420a6c13f0299052e09f814a833b05940ce419982ca066238bc6ed0e2d1c76376871c8e331bb438c47b98dd6430a37fc6eb0dfd0eb61bd83ac8e031bac380471b8dda1c6a3d1c7b90f451da63dc87688ebb1ee43ae47a790261e9a3f7c81310211f6e40987ee8f57204c3ed475b90261d6a39ac7ab0e691d5e3d587568e67201c39947cb900e1f2a3e8c83d0fa11dfe41e877e8f2f21343cb479190b21e42398c8590e611f5e42c87d68b8721942e147a990ca1ea23cfc8650f3d09b641a826c900320d442347e1908a1f823a6c8530e99113e428844e8e53214439445c39056170a292c81f0a491ffe40e85248ffb206c29244b7900a12da3f3c801096d1ea63fe84b68f4f200c25b47918ffe12da227c7e7089d0bf63d482fc8e631e9c17e426d8f2209b2004c73100111ca639480088e671ccc00447358e6a002229ec0770a79451e032918c85a70e0c169419182d606420bdc54f02f50e1e1c39146a2cb1bcc8b2514f80ca453a8afc4fd22bd38b601b8e2c8e1f1bc4387472f87021cba629c38118a543e61c090f8a1e701d487940f7828603da326c6f50c9907760b781dc8e3f1bcc38f47258de61c920d3c16d034d06960b681a4831f05ac0c7418b82d6062a0c6c16b0319068e0b681a2873b0e041ce43a387020e8a2e4c6f70b911c36378870c8e171bc438547098de21c221ddc383077509ee0b8827a88af0e1c22b418982d606220acc14102b11c463788710873f0e041cf439b87020e6a86ec07521b947ae28290faa1ff162487f518b80ea462a88cc35b2231446e379911a835701e40d550e38702438a8f4c05f00ca39f28f3c0250a6a069a8f2c7510f75084e035816d0456069a106c20d0606084a8f1c4bd0865478630d859ea3bf010c1ed8088a27f06d489f51dd87be0e0c24082d28837158420d50b386ae42ca8edc06b03511df63d5877ca27b0ad418e50f7836a059487b821b227947661fc8422a27f059410d8623227d475e89d85a2a3ab010c1f29178a1bb05b416490dca3a7132c24b51d182da0b042c581a4a39f)) (q (ReplayFast.packedGroup 6 0x1f26185820e8f8f15a40c6475580820622213c4ff23450e462ba83908843108425e84268ea7163406181a682cb43641fc84b90859038e8ff8ac0812f09f40824031812e00c474340b5828e0582018c09700620f9474183e91d123e5c1de80d71c4a102c7458ac0812f02d404b806b01ae161c0d3821500620f9c1f483bd1f2e059402f8f7d1c92022c205803501c5059604b80310b2205923a8c34f06ed16a628887911015025e04b83a508610e5e2c581a6812f00c41de8f97012e0f7c1cb816501ae391c560840b0f7e1f8490180d91f1e391c31080b6812f3e2c0188f97016a025c03580d70b1a432c0d38215072e05947248f0301162b0402d91c30f75025e7b8803107b6037406b8fa500620ef47cb80970c5a3dbc8fd85a91c85025e7b18e4101162b0401a840b012d076e0ed85408e5b130c26584328a3f14c42ff419d8a0e05620b2c1651f1a0fa47c5416587be0f847cc40b79582102c39440b59d22037401883bd1f2e147c02f80b51e9e3d5c1f483e51eb23d4c2b9862d0a920ea43e491270fc22084224859f0a161b0c25140b58a3e017c01883bd229e1f343be858102ca08640ce87c90eaa02dc088851f00be00c41de914f0f9a1df42c0816504321f243aa80b501161d4442941658a3e037401883bd0ea63bec41e83e71ec6035c8a787c702ca017c1bd8f6b1c82022c01a810b0e5920f601883bd0a3e453c3e6877d0f921d542c0805f074a037441e8219016e06743a8811110a120f606e8f6c8ea7453c3e3816500be0dec03480d71ed639040a3808b01da04ac75980e121e91d4641e80b68a3f037401883bd1f2e147c7a78f5507c20f6c7ac80d71ea618b49008e3f0b5311149028ac08a3f3e5c01880dd0ea21d4c1f38f7b1eca0ef42d4821900ba147a3a9cf65077a3e347ae8845234247d4852882123e60e5a3a8c3bd07c20f6c06b805d159e1d442ba81b50c5a47d442c90a5011620848f98e448ea3086402e8f7f1c96147e0458035081602d43a98751219a1d343ee83930132111428f824910b12b3e7b18e410816022c01a8f691582025e3df874f012d2a0e0a389238a16058241ec147107a067246bc40922411ca69028444872f1ca41ef83968e533e2c1ed8f7c8d7f0fe420e455186b60c7223fc4e70e110eae40f91b8873f1514313859e872f0f947bd4391a3ea18b48fe40b189ca1072018cf970d7e00c41cf806b106a02c473c8e8500c602240138043007a00fc7418e251ce6102c1c88e890b0e248c8bb8e811d1a476c2a8845d1d1e0e5c8c283aa8723018c23f40b19f2e1afc018839f00d620d40588089004e010c01e8587034e0854394803f01ba235c491917707221b7c2dd85b90aae18ea1c8c05b042a3e5c7b78e4323f63ad47bb808b08ba02d48f283909247161c7be8f7323b645d475c8f9d1f3611b422e8ba891af016c7bd8e471d6e3dc40458fa122ea02d47c8875308ba154486683968e533c0477f8e3100be022c20580e3a36a02d2058c39f00d620d401886bf1f2e2a0c02d8089004e010c01e803f01620374071872911ae3e942b9862d07521f2489387e11042112428584a70d861b742cf85470a923e1246bcf7d1f3215cc1d487c7219a2b0472447299eea390c23f8f6e81c73da47b1847f1c8102c602d8f8d1ef6391c75b83791582102c04580e30f761efc3a887290e9e248c46b8099022602c406e823b1ec92b0601a9112950701ac41a8089008600f4903439f873e39342184a6f8c321112432c5510729214e06b8e308b53035c72345218a422a0c0888b748a43045c0898a6e873f00c435f8f97073e39e473e8e8900c215d406e8e7f0c5a06d45678ac1022e05740cd8e87094e429436185a8873f00c435f8f970a42037406b885100b621947ae88531eb238fc7a78573011618b41d487c90eaa1f8405980b5088a044c11d84012402103c5d68b0f00863d6c2f7839e90a7016c8d0914f1ed61f34088877d033a08647b6452180621afc7cb806d077615b40448027008600f401f80dd0a4218f4782915510a53c1602d8f691e9e3d8c7208eb302ca0de4045911301c645ba432c865109a2b0277ccf99036a3d5a290cf051df214840da8efa95832b3c0898a3690cb2b3c08b8ac090a72eb408b811316ee2a14426c50706b20562423c219033114867828ef91e0e0174110862103321de485288311042148430b40319f2e00c44238e7d00d620d48e29194908f1afc0188e79109a3e5c03088471c9a3a148ca85810ab63e0c20088530dbe487c25385bb1d1e142c30c846d075a44e4223485380623a02423d1ef242e46c2018c84d0d7e3e5c018806b106a211c2c38089034e010c01e8215241a016c90a86df094e16ec2dc850b0c32155c7ca83bf1c8a3e04045840f1f45211e018806b106a21347cb90f7008612847c3839c8063213435f8f9710a6219406e80d71e16016c7ca83bf00621b7c253815f05ce0b94151917d1c8a3d8c0458f530b020864423517d84de45f42ad9187243e0a7c8d4c2ff05a900c67a88f97109a214c43286bf01ae3c2c7ca921506f603748c38f6d02ca016c10c8e431d6a022c07180310013002405a4fa3a43602d27d0c40108163dec7c1c0430ab60e7a432c853109a1afc7cb886500b63e848d091f12352035c06e8f8323da3d740458219036a02d43aa87c9075a11b47d186d70949) (ReplayFast.packedGroup 6 0x43bc65b40af9882134c2608c3d195202bc6038043084a34a42088aad037606b455440af987a009c26984c1037205ec3b7874f015e31c402684251a52293e2088aac815f30f426984c10846354c20784d30286132426084cf02822be45278099015e314409a8d69191a10b42418152906f0c1418b820f09a6050c260814521ce109441b8d29187a10440f389829553332c8778d78906f130426981450286439c21288e70082009c1828317041e170430f8aa917a620dc60d81a70ada161c61a81bf184520de0d988369553187c0f38aa9082215344038af9162a20bc10d87c107263a2c5ef83cd19793a2e0d385870c712aa60f38bed11e232dc0d3858d0b0e34546908059079215140df8e8b1a3123c610d81b315511dde10d857b00ae093c3bb8198906f086c2bd8057106e0662473c305062e083c93d8305062e083c0a1830d028a49f49398c4111e2239c117816d004a0e0493b8381187247dc69248e7988223c40a1814511ce49fc9098d810436331c8f3c16d23cd484e47388f109a6050c2648145081e354c216821b0706484c65e527f91ce050c0a28c39187a086c60d816d004a0e0493b4c41a4fe310461c527f83c6079c653527d860a0c5c10784d3098233bc60f8423192e07a4478840f19c549ee0a18145031a05ac2968024a4f30cfc1b448f18286051447888f3004949de93b840f0812309a93bcc2f0822346293ad275035a06e45ef5275992606cc5ed527389a6130421152718ae644da8fbc40b1a9d239e0a1814511ce23940124c4183ca3062611c1450286439c613804100962f4c60983cf23ee117462085670bda308a0a5c113029517b6149818a8bc317842f68540a4df137485e8700a4db0cec155836924d71e843d8526982de05b41165267823a048c012526583b208ca931c5eb0bbe1502930c6690ce2150292fc4ef1efa43f42884b9789da13bc5cb525d8a66149c33c4f7d868e3df292dc4cb098a1242176c14f03eb1d7c28841ef83ea0bb40f75259a1320d340a780ad086d474e27f91d3086d495e81a8e030786413a92ac3bf079a376a929c3cd0796386a928d03d1bee0f448235133817a0edc218470389c2197c381913308c5493e226847088c71134231524d86be08d634f85010e4d08c611a830b0461492e061825d0465492634f9164a48f01cc1dd480389b6435c40152458cfe0b32889c7191f16444a42ec35f0e491e5e32c832b0ba61bf442d885d0f2e1e14143524386de1c62920c58b034948fe26e87b8a47b114c07b523b876e19da91cc331219d48de03881a2a46b07240ca8222a46746cc21845ef8bde216a918c611245f0d3427b871a8fdb1fb4366522d8a02441a915c32702ea0a2a914c5630319489e2718700a44b078414252239d121292910c6c71f161c6290fc71d212e054290ec0ad0465486e2829106a4330bac155521580ea068a906c5630315482e3508726850f09240ba81ed05f60a1a904c6110e2d481e1358286a407072442a885d0f0e1e1439e822303da06c431752018316159c2b187109efb13bc7be51ff89c6200a8fec0c3086547ee336870c8fdb1cfc42745ef8fda118a05cc3ff017202422f1c5ef0bc615028a0c4f3228147e61a08718a3e30ca432f86fea3df1fe423951ed89fa47961ad8724a2df0cdc8b751bd814646f28edc1d304aa030c1af8232a38b09341b351c38c221c6a8dec09f004946d62628422a36315848d550bba1761bfa8d0c67f02120b427bfc4f71efd3dde27086c71eee1bfa8cac367230b42b43805181866e139c38647ab8f56104a41dc32910761bfa8bec7a10ec545be27390c4a2bb218c38d5155858212427d8c1af1f611fc63f8873f0515453e3db884ea2831a1438c51138cb61b1a87bc3b50a810ab60ca82aca1eb01c401250c58be6433a7d1c5f5014e083a7d0d15d03d93e761a5834d14b53e6e1a68719212e053a41dc83b05113e6684e87b89f23138432b86fe9f1f176c5124f8d8d8e3e2e39d88689f0f1fb422f4f858d261c627c0c117055d3dfe1a38f7d8d0e1c627bdc58703493dde39d885a8ff31fe443647ab8f56217a7b8c56703153dbe42d873b0d99062602581889ed702047064f65821219fc1674f118aba062a6e3c18b0312149c00581a69b573c446e3806500c636aa6e3cf111b8e01846d84f1180aa015c02c8f10975b15545d64f638aba01040c64e4d87c239327aec02d0eda3c027adc4fd0e4d219622e88649eb309f40be4f578f5a0daa742c04b1d09025e04b817c9eab011c06f4f5380920e72783c3d723553c161eb839c9e0715941d14f018a962eb277fc78f049d3bee2b983c9005a152c3a54eb986b61c9a428c54b0ade188c4288bac9d6f120c1eb88349d6b15a402791aa9d1f00a40414e8d904e1d240414e8b805215bc310874b8e96020a744c47d08f21352215c42908553a1e2bd91809d0b1574741c291031d3a062aa83929cff155490443fb87f6172273ec5850b6d39e613782ce9ce701248484e4b8af6015c11080831c9345240cc4e478b0a1b7c722c3dd0b71390e2c681a69c8307dc18e4e3f8fc21112718c40b159538961c990c50b452eb601981e322452ea61f4804122f12dd62b3818e8b4f093c8a085a6961f01040444acf814e108242cc0412379214e2ae818c90a31dd441185a2908b46240d3818f2166063241ec569031d))) (q (q (ReplayFast.packedGroup 6 0xef467d830d0282086c2bd8e87045e1de43f087430c4a1e341b181610a1621442234743828a050c8738f9703c625e22dfccfb000e134c260841f0e861dec02b8e870ef220c43c7857b04360ef42ab8305099213040a08a6f0c321e3430b824f06c616fc0ef81610c0e14748bb870c94df0ef4432c5570b6d1dee65e83cd196d1d0e6a983cd1a510f6667d80b707b21d0a3a3c6650e191d0e01485850706050c0a2877b02d600940258c1300ae020c3a287430e8e433485287e11d0e354c6948c71081621946c68d6907ba29bc41b4c138ef605140a1838302d600940258c55026a31dc8b68cbe8ef700a43bd8cbd196e324c5d68c07a18e39fa3bdc02900ae020c3a287430eea42947438ca9175a34a21ecccfb016e0c5c0a18305028a439c1ec82090ef6015c669477b99a600a40418743214a05140a190e71d0e32a40f18980816f02dc67d8c3517fe352c6618d7900ae06cc0148143028a189410d8e870ef21dec3c78749049e020c0f183cd194a439c6904c03805200bc6134beda23e02625f1c02d00523062568c1b917592146200839a816f02dc0a1814510a2439c56883cf07a23462568cbf507962fb2428c0b719f6303c0a18145037e0f3c1e883c91a32351c6178d531f2e34cc1c0862303c63c043b7878f049e086c65e816d1d6e0094640804d026a318a2f6cc71026a323205bccfb181e06fc05b8c31185e18b45f140b799f6303c2f680b7180618b46ae40b789a613040a281430bda439c20f8cfb181e305c2c880b70c5a214468f83f308162e92428ccfb181e17b405b862d182502de0a2814321ce351c6a98d190c4602da2f6ccfb181e17b44288ad1180e307a568ccfb181e17b44288c17037e328c7cb862d195215bc0718c9d07ae2b42428c1bf09a6132426084cf193e214469f4c03805206fc2c884d3028613040a290e7083e0fbc60192711a29300e0148c231a6615cc02c8c029847102c4f34c1f837e21446b44c178b2218f2609c383028605140b590e7004a012c05b8c5d11ce04d463d47c58a72181a05bc383037e02dc41190cd18262b0409a88e7190102de3e280b71aa5304e0a1814502d6439c012804b18c62b0462e4c07837e3d74428805511ce32325f1cbe3182630642a5802d180e1d2441385a30ade30f2603c08300aa301a609c1bf17c60e0c0a1814502d600940258c13026a301e4738c1697c7050c0a28c2b17c615cc02c90e7184e00bc601ce8d23e517b601485ec97c730646158bd380b23bea57cc4d3099210b2557c1bb1e01239e0a18141090604aa3e5c18104111f0622e828315751dce56087bf0fc2102c1e584448bbb050c0a2919e830f14c430341638ef61f2c1d640af87c61b7c2dc400791ce02bc0b18cdb009e010c64b8be319ce001c0de81af19d6335c657855b07c61b7c0bdc5870b71001e47380af19de307c0b18cdb19ce013c64b81e900862f8c013817b0ede1dcc3a78749030e33ac671840f07a202640038082830f0f8c26984c1084643e20b1c0af183e33bc4738305062e083c26984c107121044212816303d2325c673804b18ae061c0c5856719ea11744fb418780822f8c02583050626061c3e083cf078633ac66f85851c8e177414d47c193ce012c62b804117c6050c0a0813518f2335c8b5812b05ae12640b045dd877a45dc67341638982134c1c48425015e307c6778411060a0c5c1078982815f02bc1828317041e239c0b18d250bba300c0208c410982134c2128c391a9e102c4c145dd815e0c1418b820f11ce058c6928c39004e003c00887c1194e012c2ee8d75037e0f3c6c086230ade038c6a745ed837e49c22eecd250f82329c2ee8aaf0bd917762ae84d3062e06cc6638d090b0e17742e485408bdb34943e08ca70aba31b457c8745219a21946c285ed1a112be609a80831aca322c02c916d1a751f060dc8bad0ee61f045578e7f1a9d2abe1e68d4e82c730e4013804f008601346208ca7180631b40dc8aaf15f2359409a8c8b17a635d40b1876b214a050c0a0916b025634241518483057e34ec8a38cc697a7009c09a8c8b22da34ec02c8083078e353a57cc1b90e8a1dd4891854309a61304211839a955f010c601804f194e06e40138aaf0e8a1dd47808d7507c63592557c3bd010601646b283d71a75293e0458098906f156436c85b2905f01ec06f45dd8626133c0d485dc905b20bc3e083928bbb17b432640af862e0c34057854f818608ca057c8e7060a0c5c1078837188202bc30f8a4f0a9e2f6c2ee882d0eee324a416c837149e153c2ee8305062e083c47380af0c3e310441648f189e20bb2416ce8b155d17765ed9275037e069c2c38ca48a9f293c41b854f24ea06e40dd81a70b0e2ffa2a7c8f1060a0c5c10788e7106e02bc2e08c410c3e153c0bd876f105a1774207878f049e086c65e84d30992390c21648f1949e0c1418b820f11ce20dc057861f188230645e981b911e12aa66098135182d23c61828317041e23c45578e8b1835293e1828317041e239c41b80af1882293c60c8aa9037606b461a90ef18352aa62a780430c3e17040138af92245293e26084d311ce010c2128305062e083c41b80af0c3e17046208aa9149e153c0bd8af98ede20b493b85dc955b08741274a4f8086293c64e4aa98086187c5548c9d08222be458a821b1d16324a554c043037606b44c184111a42) (ReplayFast.packedGroup 6 0x12e48da4e7d8dee075c18e4e438666060c33782989c8302b421342a5854a088a063c5d3039207b2062c0c7018936360a18271215d361632b8f769b0326840ca896e9af319cc14c4d7580ea069a6b4c33f1a2a31ea6b2c33f15a231ea6b0c1170271354e08b8f2896ff0c44181829894e72dfc0898a729a9f1384380427384e619326a5c2990536012c0c64d4789c627ea69fc3fd0b91205e40b883e9a771d6409d4cef8d6233ba692c22f1a4a08ca0edd0c103b60c72699d11712a52cae19e8b2a9a53064c1584d2580e24622595c33b1655348629585270d791a96352829e9a3f0c7486081d70a811d161c287449a332b4488b4be397c63f2268ad09b06c93426199828d1c81006e00d812e9a0b01ac0d14d0383a60ccc57c90b50411077617d8222811f023c0ee4cfb8302083267ac28d063933be355854087f7075c1fd4ceb8f6e0da2671c33f029d337e1ac831c99b7046427a814c99af17449134cd38a821a6c0d082cc8d4b0c44108469b8d361a942a04ccb89fe10ca21ac6ed0869331e27d8c80980f15d46034cc3864a49ba071c3cb01c50e461e58390997f0d2c8e14c8b87f2322a60fc56f183d300e2a38c0297ff154c5ff43d9805a0f62381c3290e05052e27a814a97a7098c7d14153837a2f4a037c06f02a5211e0198e7e8ddf017442345c38dde170a227c37f089d09b60b4826c993f13dc64f4c9d868e327265ec4fb234532de27d8c8698af0cd462b4c518a0a3142659c4e523b132be01d8e80995713848f84ca9809a3c1a653c1b523e9324e2838c928f8f013c3e34ca587ce3e0a41ac07910690646027819089230d3484c886309ee327c0a6867f02121242651c4db087a144a650c4f710aa218484c88630f6e053c917821d21d1327e1a68718993b13cc7c24c9b89e60d04342924306d9325e27e8eb899270d740648158991b13bc2884c8ba3d2107a618cc3318621352426c1251099321e272851c990b44140a642a590c61c6c38b84b5054a1e92640c433097a147263dc4f50226053263cc24510ad31de27885131012426488480ad029d31c628890fd0e3131b628483610e4d319e886851298af19b4385408d845e08cc04690f498ab0c947c84c518d3a1c7a61ec04d236130d62fe870e8e831d040a74c2b8d3a466220cc36119410ace20b841909a90ac615982f30561307e2a291e094ef044c08b8a76980715c436285a497ff0a0c0be4779a19a1de2473c07711cd06668eb819897b700ec2aa912295f32be426984c917b6001c039843297cf03340034bdf818608b25edc4d3099221425d6c5ff01521802428c0cd0865201602b881c8ef315241c9418ba1ae1c02099cd890266062c2948bac8bbb0b640964529808e30f20c5c851181e32ac0dc8cfa8267362409985290ef2177431983050982309c1018047099e062c38688048317155c1018c27099e011c319818b0a624494301418b8aae080c0c58c27099e011c31985b50cda201689286048a5321442948bfa899f013c61341339b1214a4428813317f635840db8cbe826736245ff88050a52309c025885102662fec642813518cd04ce0a184c9099e050403a90dd057e432c2468132900b340c294c85109a60c1426083130a5220142b18c270406012c023804f0316107c14d8bdf0ef22f6a5efc633186a1b648dd4bdb97be2f9a402c52910a22f9c4288529100a300c26984c918aa31041ee842e900b315c5f345298a52155c7238af88a5314a40058c2710a2134c2648c1f17b5177665581af19a514a62948c27008e1d0a294c52910a20c142608bff0c661b7c2dd85b507c614cc29885dd18da180c2ff820500a220143864bff90a22f6c3bcc4c909a6300c219452990a2149c29485610aae158c3bc8c6d17b6069c12e825518552f6e6288bdb17fd31b626984c1014a107a62ec6b305a9315e65981af1935315668281bd193531466288cc3035e3292628c1b7037a324a5efcd05036e32ca5edcbdf03622f6a620c6330b0e219261ec563040e063261cc6d5234d30d631985570c0530be31985571cf91de60a181450ef130ae18284c10c0a180c2af870c90a3037442880d7000d214626984c900ce2142613c2032451308e2c280af8ab602ba3b6c55500761db48914c1f80e2307a601c22b1805307e03c842e983713dc0a74c19a40a0e4a609c5890775301e2a281b70b45300e26984c9155210b23a1cbad01aa1d0a5f1c1b11f2d2eb63a1800700e62be2568d09b06d12aa603c8e4294df0f148c6485180da10ba418c4f71efe425c88b478d84364704743477b8c4624923b7c03b0aaa1dbc5d647798a5a14bc012476fa18e0e4a3a9caaf1dfe1dba3a2c38308591c0e07f8702800f001c3a1c4d3099210ca003c0d1000d17b61f485b88b7f030c06f4007800e2be22bdc135190d0f661e68c0715a1025e3a28775012d0c5e27b8f9a800f001c26484d30ea610ca05bc1351901001e18b80b7000e155c5f38e4717f50c5e00380b70aae33ec18b81b31966391c65f431799f60c5c60d805707b216fc601857a8b7f0f6418b8c1b00ae33ec0a1814521ce2f8c2bdcc3d0106452474343d9862e30bc05b83cd184e30c48c3916d15510c5e05b858507b216fc18b8cbf230e45b462a813518ed0c5e1ec80b70b0a16fc0038557062e35a48c3916d0bd90c5e02b8305062e05140a190e70412)) (q (ReplayFast.packedGroup 6 0x3db294ec61126a540ae50d929d065e40aa94eca1b25ea0d3c0ad930f26a228844a9896f143e2874194935503a64c4c42a929ca6ab28844d0928b26a7090c8025351a056286a9a7c3b5092d4bde0d08230a05740ac50f52f59442096412f823902b6286c4a989a1131225bc27b81c902ea0c9c8158a1f06624bd40f692f70f0140ae4b7898902ea1e5c81582db143940ae2e9902aa69b044c9588c7aa64f0d1c9938a1ca65f193c38642239396262411189a08f1342643cf87a50292087c15542238c2213dc09f826b068e1bb411f93210392219c3b082228e3b08fc4d042238f121c749978222a697041476c534983a60ad618e82b5045929ce5498a72a64b0d1499253478ace19d29a2c35b21a94d0e2b3867aa683189c7fc52bd86c2475c11a812ea1570cec85551578bf219ac385415182120542157c345055d0ab61a38693257a455c15641dd832a0774156533f827e254a99ec51719394cee85688569f17470434285991f161b2a979c11125e54ce60db8fb4a6371d8c0c9931aa66f06c47015335934206544e542f586ae0bd2815d02b241a3de27b8cf71241a1c2a999c331261f0d3c987533184423ed2144c32105114cbe154814ca65b0494649532b86420daa994c3250e01192e2c4864a88c703fc2315327a33e1a1c992c7630f42469a991c345069a2e1a990c1c9064e1cc28d3c26b234d4a7e1a6929ea63f31ec26f80ff24121d8298ed09d19ad09fe3c1873104fe07b261ac33718694c6e3d082aa8e8f0cdc3a35319866e0c722ffc5630bfd4b3e1a692cea3c712e48f152c186824b0298bc4550c9949b6135926ca4d30d740649268a62b165c1c583d2a6274264740483b8cbe138407f883aa6230c8498652bd89e64af2987c2db06ed456608b9158a5d74bac3d6530d86820da2985c5f10e114c263d6886322814c1e19d8341170d4c062749300a60b172c91c53038f3e1e9415581c7032608b2980c5f725ff19ac38452fd8cb60a2297dc5850a814be627485f123b14bde4318cbea5eb172c2ea870f13f54bce1a2879f21320aac0a48193015a08b2978c193044545661a3869322b232723adc75b0f354bbe19f8364a5db08242b192e8a5d7426460d52e98082063a17ad0991d1a0c44740422981fe281a112c22905ea0892973c55d041949ae32786e4a15742ac93583649d030d347404cdb868a336a972c8550f714b8e0de9028907b013c41e42af823213d4157917d02994b8612d835106ed4b7e1a8825306ed2f16107820b008e2dd25e1cbc317961a245e24bc38d0e1a4c5e152dd864607b296dc32303e14aae88e92aaa5b30cd4008926125af0a6c0258298a5ab13dc1a6814c98370d3460d52d387620fba968ce8d0f594b362cc92cd1f214b3e1b4909b233d4b3632b8f6ea5970ebc247c4ff091d4b2606482309527045c0888a92a58f02b41185233a46608c2962c5390a621af2961c55f0c014b0677d871aa4cb05bc0b6822e818b0314932462f8e7a18ba95fd17d05554aae14b92ab03194af6349871ca2871bdc8a152bb8a62180295cc1210236009295bc29900964472932c23124ca067c01242a7868e13dc64f82a702991cae19a91fa8e4f1424393848b8832122c21846518ca21caa7c0c6891f014ad622984d4a5670c8c1b552b18ec61d6409c50f7886610c41fe90f69eef193c7bb52af90aa1c02746c4f7069a3a32956c8551f213a3684c88631d19482e1ad920aa5570a5c2b3829aa55319fc24b4cdf84de337a953c76705f94a9614c85631a954a8e1958f90a54303c4081529fa28221b43b38c7a854b0d2c3c382a4a53b3e44503529b86820daa94cc50302b14286308834b214232fa94bc5970c614a565548430a527141c8d15291876a10b27d8c35506ed3da62af85590c693d3e3448dd5889a321627a8c849b7736ec7b48fb11ba936ee6dd81b7037a3d3a85cc343217149ee06b8dc39bae3ed40d78f6c851b0ccc146927a9b7736ec0d88dc2a51f042464951f7866606048fb528d866619c42fc870aa4df161c937528b943618444d05289837e06cc7dc52879a761d8a942c3b10861199e22886990cce09ca941c5e31a7e150275bc34d09ee3adc9175281878237e293fcdcd1bae06d470d527d9bae3b2676481351e3949ee0fd831ca4df16d4199926ea4eb0ebc939c4ff085949c61888208a23f447c6e6526f8306156414c524382060a5a913c5b50b061c8290ec4f5069a327408c8eb6a4270d2c8a052098fd6118a902c069025d47de01e8208a3eb490439051f180d646228f4d097197d478607c829ea3af1a8463651c39bae34147da51c189e632fa8ddc257236b074c86d50af86ba42ba86dc35d21b5469e08882aea1cf0d6c873519f89ee445a8ccc4e3081e1c028c6d1d10356068c91b914980ea474a247d0c3091d4496088813aa23f37040d88e1aa2130cec1b45105822e1a4c15850f5864a1bfa873c6b30e4d43763d6836ca1af0c8c4c450c78be6315a85cc687241142d62d883f082631a84098870c9f9317d410643ed87620fb27d1c5970d993e6e33f87269f0b0ebc1f64f83a172041a7bbc17305313d9618582109ebb14148d14f078be21c3a780c67f18d93bfe05691a29df733ac4374eb9875e10c275bd09702993a3664f8f6502993a2e28380c923453a1e12b81d306be47ac692858b0b793a0690e8c1a9cff) (ReplayFast.packedGroup 6 0x12fc2678201084546466a683bd07a24f5a696c6c30d8a33fc8c88d2ca7bf3ad469553d79d6a346a60ccd4d077a30626a6cd4d07960f3c1de917317ed4e3e1658c7c9a9b4d1c6a68c01077a45ca9a3c16b0aba4bea63ec6f50de616249eb4c5f8c4e168c41190cd11ae317c09a8c7c91af00bc46b48198dee1bd41c1938e800b173c00288189ab31bd437986d71ab138fe6668623098e0e040b58569097e1bdc268831b0c9633441e88cc1268e0f5c66790e31806100471f8824a3231bd437893de9ab3162424086b69aaf15a41c0816b19ca151c6b64d558a920f3c8c84ce599ca0f442d18bdb8c5a2f6a672c6f709a20c6c26384bf19ca34d46ab864b1ab2355436286230b414d1e37a86f105261b749a353438dea1bc41499342a38f168c8e3882ca7bf0a4c9a34c6b826a31aa6a6c3cd1a994f7630f878ca7b735ec0ef805719da1e343128d4ca5f71bdc37a838325f54f6637b84d10636131c25f8d2f1a2e0e0c3254c15805200ac60a53d789021b0260cceb517dd2f6e3108cf28a9b1bdc37a816b070215a42a0444b8812153460c844a8ddf16040d686ef214e2f6a0ccc3310e19017602e81b5043206629eac2dd25c1062e21e85d1031516962ba85a4a7a71b3c84f41998aea06629e8c33f064209ac1b287890f594436646910d22114f3e1a084dd276d4f363088434a7970cac2e9818aa3f70cd427391fa86270c4c18682caa793415c9e490429d333f8410c8e98840308043e3482d80ae06cc0414807882200d44168806a7930efc83253c7849a259a77dcefb23f14f16278851321fa327a9e1c1751ec14f06261851ca77f0cb49c48376a77b036c21046d58daa1b4c81253bb82220d140fa515984d64562975d2eb06d94ee612592b2a76f0c946468ceb99d620528c2c3250496174c8c292b2a76b4ec41b453b386623c1a9d8d28b0f694ebe1a69140a75b0c841b453ab89da14422f7ccab0cbe17ba038c07121dd3f1e7e38430a7530d2c6384a6f80be29ba1c8c1b50721455e19b91569a8f13746a34bff806e2ffa98bc279262d31de1a68c76a407090c901408da4ca023292cc4f724b10a1e1938286831713740c551138682444a9d3c4d922b9328619e8ca0a2bb13bc8ae8510a74b120c9c85381a70214429d1c341067a0cec597532389de4c8a94bc341252d4e86283939f8182468a6f6cded079638329cec32b0dfd3eb68ff897e8027004c00580aa9ba337440d78faca73713bc27884ed15354e66263842ea72f0cfc63d5395906a10c29c9c4c709a210ca9c8c07707751d7e3af8512a71f16342a04fc799960eea337c1bd035e3f1a2b5c66f0ad51a96352839c8ad7060c2b552838a82075c941538d8a4e0eea9c5c3350e2145768ae8808a7130c2417f8298a70f06ac4268834a70b13bc1a09110a70714549c0d10d06d94dfe0d681b91b912e460b58b90a6fb204c1f7428f9b760a3c6768be5036e32c29bdc3410869341e6838cd8a6f3131c268842ca6ef020409d5349879e40ca66fc14119bd341e5f481bf1a0d4a4627f9290a5134a249a45375809246aa773ce011e7204d47734b9182de082a5c7c4db09b22e425b7cb8d16de497c5c7493589ba136449a529b864a4a6a9b9c5630c0d4dc675a8420a6df438c1cd872f0aca0a72897c55f225e181a9b6c5590aba0a62633c4ef18cd4dae3ed87b4a6d3136c26c89f68d4b013c35253678d0e2722493c4db09b2249a9b2c4db24bd4d8e19a92610e2142ee25c90ba98e313bc6385289a5124d8c0da8dc4a6c74a246f0536189d210723e2c52b0f894d7e1a481f4a6bb02940124ab386922aca0c3c527030d347e1998d1ea6b7137426c8a0ca09b413482f83c91c0149de93b8d88a6b315841cd535786120bfc14f4a35807e0a7a517ca2f14692c362088b0c99eb0c8c192898e8ebf1d7c0a641f589e207d40a6428f851e33d22a8c6f304de15427bacf7526ae06c40de8dc4a6af36f40db8f509eeb3dd47dc81af1bc11a961998049009a1a929aac56f0b454d4e1888303053d4d267d58dcf036e3f7a99ac3bb0a66115a894c65722514c8e21c8802a637137487a4b9389ba136c5c95305a132445a981d0ad06d94a7629985270ce529360b58171149942ee25e842c9af30c9485d4a59a1324372526c53f0a5e35e251aca3514b208ec526529786460da285ecc55064a42f25dad09d23fd29261a488f09463137426d84d9176928be5248a31047a28ba524c241048e2922176c4f1067e0bb278ccf191ba604d4763528b8fde145200dc01300353a0684c81d304aa0d5c7404789869204fc3c4523588764a5a28bc3410a2e45028c6c517197d40ae1a0833f1541088e90d82228c5f18bc4354ebd832616f2699cf7126a1088e11189b6855b0924308923484472884111902b139609ac0ad895309ee4c8c50d929d02220ab41a880c303a608b498d8d32855b272c135896f13424a2c99a8243055a284408282291d86463475e4223a0561bb450d929d13120c9c4b78175139609ac0ad895326464cfc111835101860444981879304520a1297ac17504923aca94ed02b02b6097c12c8a1b044728841118952a05740ac4db51618f8e48348b08420a0574bd41a78a1b20561bc4198837726a628844b784c1260a4a744d0530581864d22260c4c1260a04ca9a9d2f520560cc450d8f71131225bc9a8c1750492)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c1ca805d0a9a15b43e381df0702019c0b580291a7a350c63084cf0a8e00ac67081bf0c5a033c6728cbb104a1e3c6a0824f155a04d410a8c4b18fe0afc91b4029800a038c0b580050ad220642c880471a2220f404680291c7e32c2014c0050a9a2f6c41e804702d615a440c8591011a3444149839500ba15b43e381df0712019c02b802901061d244138d570b460f5c2a393df0f1a33da023c005107a3444149839500ba1f1c0ef856900ce05ac6028bf31816133c9a3881917ca30045f08bdb1812011c0da8c4d0b4d00a60028569005600a42948c6f1a36342a014c0050ad200a460a8d1b1849038e1008812811b01ec18c831b061e341c0df828e80bb00143e3881309a212fc2e580a70845001602e80e3155215140b5805d01c620642a1808d268e00146af80670312348c676802f08120e4c3158728831305ac02e80e31032159c2a18aa9042a46cc0469347000a01ec6af885900ce1bc437986270312102446b90cd1046094467b838f1a0e0b0467c85710d8a167a1c7cacb18060fcc67c8d5919b1094646b87bf0f1e10240178627037e09445718ae1279e112a0c4ccff1abe001466e81bf011a189c0b5805d01c620642a18aa9042a46cc03390cb058234bc69685710b4e317c0ef818881c701749a38d7f1a62357c046862700ba001403388d7219a208c6038cb52686333c1c7839f0d8a038a1c7c57101c733446ac8cc0811b038c0468d82819f06dc2ba862d238d0236071805d06320c3c0468cc91552153c071805d011a33242a28aa8811b038c6af808d1a4e102c61d805d268e35dc2a48005005e019c0db80571c96207462780cf19e1038e046805d268e00146af885900ce05ac294856318322064071840b186e30fc6108c1d0a922012071c16b00ba158c40c885918324d1c002839500ce348c69593d919ba32e469680571035023602e885906320c3c0b580e31a4e34ac2b18c1910323374046822f1972086c55a40e380ba4d1c1c1800510b2019c37a816b005e038c6bb8563183217fc62385e3103233b42b68cc51af6066e10d882c81c70014017807b00ba4d1c6af80e307e6216403386f30a9244843dd90cd214a208c1c78ae3033617fc222861926a9066e2a4838f00ba001403384cd199215d402b85a503360a8c3438c7d211913362a4838f00ba019c0b588190ace361c601908d1ab2342a1c7c05d1abe2164033808d1832342c9a18d591b0e42346c185710d8a18842cf40e380ba4d1c002885900ce1344565808d183235dc0db8cc91552163403c822b1f8d0236046805d268e00140b58ced19e206dc2b188191961023602e93470706001442c86f502d606fc0d98d77198a17fc623858d0bc50176002807b1abe21641ca80671a2e023469c83ef00ba34f42948c19185a338420581bf159501761ca8d17011a34e42a48d5f000a01ec1f7837910b2019c378840911ae2e9c48e87bb219a208c68093431a8635042e0856f0ca2307a002c39500ba0012046c39500bb4d1c6a24005a6f2357c42c816b000a01740468c0517de14a42b18c190bfe11145ea881917ca18642b780e317c102361c78d2b011a359c222c3831abe216437b86f502d614a42b18c190bfe20642a086190ada30fc6798ccd01c706d4071438f9abe21641ca806702d618841c78d270ac63064623881927b233740ef8cb91a5a06d410d85a6871f15bc6af862100ce1524046838f0b3e208c8668ac109a2131c25f84cd10810e3e361838f07061bdc268831b098e12fc0b58d671ada158c362864b1add02360368041011901760028d5f10b2019c18c830f02d635dc6918c010a52158c60c8c37103233b42058cc51af608bc10d8d3516650016002805d008211146b5454584564e4a222c06d011b0f7c044405d800a3022023c6c5181a2ff46ac8be8800b357c033805d18022fbc0028be5008e2f5456087bf0fc218742224047819e4e4a002cd5f00ba2fbc2048379180215bc2a2861d0b960e0c42c806706320c3c3788315099a08e462688070c722cfc5ea8add17722c5411780471a0e01cc86581a9011a4d0c07b8c0d18160a44002865f16c901766af861d0b9621640338d4d0a8a355411c863900ba10244038ba507be2c540658c32962b2b7411c8319061e08cc5548b3f043a311202ec2390a8a187418c830f162a032c1198c491552017465c4b158472172c18c8307041e30a420781e7162935560338d5f10b2037430e85cb19ba18e42048ba507be33a26a6c5cb1abe187469184091a9a33b4036804107060c6418a84cd02d6358c1ef9191004a036405c4d4d90b2019c11c8639174a34d61ef8d6283130a440c44c4d842a086c5548be0905b06cc02b8e491059311e37b86f126e531166268c47036a31122ffc6f70de217fa618c4d127311116207844498331bdc37885630406181a420cd670a5230c21cac3a526f10e3e2b38c18800b152432086c50b3e208c86688411aaa0e541c78661000a301268dc04b1d05306637a86f10ce5019e1de80671a9a438c60c8d35078e0f0c68d4d3597ee0efc5f74c1980ce0ef46a690e318322fcc68b83cd1a6935361de8eb510b3134425f841f0a521072033c85900ce131c60c84d1085d30661de8d4d22e630628c8d179237e03da6a6cd4d268e0ef48c88eb51a454f5e9a3816b0ad2206466287c719da06cc9ed420189a2) (ReplayFast.packedGroup 6 0x364414f8283006e34c422e8b691ae645b436f8b670d0e2d5c16a807923fa43ba01bc0af1ae500b66888d7300aa00b46118d7e805b01540168d5f07a2485c608402d800a32b42a580551ae622f46c98d1109a212fc02e8c91019e00dc63a8ca90ac21cbc21180d7182204140168f58819f1dac3ba90a510460a846018cd51b2205b42b28818806f001465680370dea1bc40be8bff04fa364436e882880bb35cc02a88bd1b2634440028cad274a120c29391cb1952364463a8c0321ca2ffa02ac05d18221f040028cad1a6235cc06c8cfd019e35fc8b68c9100aa1db40f28d8b1ae63444074c5571c8d033e02e8c111abe036467e87c1000a32b46988555007635cc45e8d930ae2033c31691f319aa209c41a87490906020c02a8c9081b3357c3e08d311ae622f46c98bd10dee1ba437886f301b2310c56a8ad7083a2b2c20384090806362c10281870c0e30bc55593a50abe35fc8ff8c911b22363c42f864118061c543d3882101d21164235844e883b1f0406c8c43000a32b46988555007622f46c986f709a212fc3788401083a32bc1028c2f219a35fc41185711c4a300c30c92c31b2103666af8d3109a212fc049841e80bb1f0469884d1097e357c02e8cfd01b2310c20fc41f1c6101760028cad00ba22ba3e0cd310f8235fc1e58d5e8f8334c43e08c11079a357a3e0c5851a6235cc0028cad060e0c5403691bf22ee31d414f87c11b2122f66888d591ae522be06b8c428d6f149c35b44258022001465686f70dea22bc67e80dd182206f40d78d7f19aa05b42c38c410a82156c6988d5f079a036c21248af800a32b40dc81ad182201ac66a44259a62362c0028cad0632134418384bf1886084421281e9161922a657c90b291270ed48e9488386220c0c14b47538376078c3a941ef82ea07ba050c01101424d72071c0e312c121d600691689083210443a8e630812396a43ac40f082240ca420d0611cd6102c820477b817e058233ec24706d9180e19091c48b4f1a14889456d8d0a47e22a6c26f1d19151684c939689d70d0427784dd15c50c6e05f835d0337074c12a823280230c6c0cd801102c10e16176867d043a45721c1c4fd0e3d004600888af070610c406180ad070a10b428284eb02b621d445e888323d2306a15cc34f057114ee2778cbe8a6b0d2c9e6452d86aa2cca253ce97266240121c7c111071d0e7e2b68f7c80230c6c454801110820e0c45e84ef126a144440490990862066c0568c008023004413083818be618ea15cc2d71cf109461a68c7a831b447c0d781bd1fa105969078bdb037606b47dc402386aa1c8200cc0c3046100460088383070200640b2401f8b6218f200cc38304a1004618d88a90a7614b41c18385119a004421690bb09fe006448f801f0c0e0cc4386854d0db2129a00fc31b115223340088bf3003324a42d34011919a14d4296801100322fcc2db4019919a004429d852d0c0e224c15c83310a6a0e0c8bb90bb0e19004629d852d0022247c3014011873e23341c1838120a241bc81b90670782004431e877b1fe900461c19051070240dc1e0852d00460064008801f04b2479c0c68be311b10e7e2a288cd0b9618d4477839f155915162e589250c76172c1c18545217648e2492c8cd0a6a14b413285b6923f099431e48ef91de247c2ea8924919b0e0c21880ad070a10b4283850509d649d418d88a9124e14444049099119a300660d88748e731ce43804ba586322e925f9c2650c7524e61e283d11bd12336466814b12712fbe7cb937f1ba12fa6270844d01fe17ba5f3cf511ec206cc6de4bdb9f5606c47ef4bd59c52102c7554bb9a07a414c1e18e0a974f08e41b64751865a1d4249dcf6d036b3e940da8f5e925703545f348fb867e4ee22a2c545127623ec2ea892a974b00141054b65a07a414c1e0906c925310fc21c8928967f494c9284b3386620dda58ac32519ad2b8e192910e95c313749dd4add865a2112560d31d0f5d2ab61c18381155a495c1e08ab5879237aa556c383070240b4147904e923b0d8c0b048f7822607d2479c2472565235e1b0823490b33e64405484585ba0dda420c383070a1414216482d800a2112412c3370be61c2a40ec3372189206e0ba82471ec1201e040813c900b04f43ac87b106d11f869cb811325611eee33f8e788f1f17cc91c478da15a49e23b7d14f0d9917fe1a085fe8ea30b5c3a8475f864a35923a2c40b1e451ca63368651866a0a6a325c6571af117fe1909309261917061929108859709bc16b834f0595169e48f843d12491696646834119d5167e1a5915c8aeb0d04638456da1fa14322b3c4e70a9f13f428e454d8572224a2a2c5451252176c47b45458ba2174c47944cf837606b47e644cd89ce111627c851c873f00640088088872b4a2c42f438f89e20d143af431b89f61d1215cc38307024f22147c3cf250109460668430849f059c0b4873084030cb49ea419b87060e1428380c1085d066615c913c8313149c298860281c703fc4b5406b80d646fa046c54b0b45019e19585d309ba1c0202ec40b0edd015e0f393dc808f433c27381608053139c0cc40059abe00a400280d11861001600283db22e500a602e80050ad20e546888d1b008e00a402b934727ae133c6bb4057800a15342b680671a7a34e463084cf0b0e00ac6708d41033632ea014c047000a15a46888d1b107a)) (q (ReplayFast.packedGroup 6 0x243e0b6825d113224363d6909911c1226619292788a7f3594571435391324594571867f1051087e45a821f042e14fc1b687af213a0d4c599932909c222621a9c3250a7e0db43d7909d19ae22543d68863213205bc0b58333014e2b44104821105b209542e5888910fe4ca42558cbf222e22e41a988708a7f093443b421f916a0c940b588a5043e08e412282f310fe49a4438833f09e2062c44a80a70a7e083210fc8b5121a221410f8898921b22d445284dd064a05bc0b5836d0f5e427466b9329112a172c59980a706660842179c2f310f524262788928907743249d542f3848e21da10fc21f05e620ea483c4f1222d23fe34486c686a705041a948e382223d3a470d2c71835237e47588c3106223f246ec871111220c445c48d59c263d1409a8ef091a70c8c43d48d18ed61eb2464c0c11099231e1ac816d02e2049462e48c589d24c2a460c4f1108b137428846e9913242f445a46b98dda072430882a48a7f172c66144938d8e453c1b643538de60d8486041e186be49920b2d28725a904a6195818a811b05941a781e1011a0bfc16e80d909250236249816506a20d3c1aa8353002e008404688fd11922424374812902da2314471408d8a7e05941aa834f0a6e1ae4249835106a60ce40b68017004204a4422808d09ee230446888df0d0e044478a82190436487a460c16d02d6230434381111e1206b478a48c191f208ec483484582da21144608687118e241c462c19502223c32460c16d1f663c6c0ca81111189211646088df0d0e044478d449383c205941a788eb11aa0d3c1a889010476124c16e8fe089270d3c1a8890104760bfc0b8816b108a124c1b88298908b05ac7b64493869e244c29f83550a6e1ae41a88901047624541a9816d002e00840b588450362370c7f0900720021a148ba812912220f841f48492908b05b47da46e98476238a33ac4a7043a086c74a41e182ca0d441a7835506a60ce443d88b9110a21c4444887f04d604fc37693210ec2467a0b2c165108a0784297853f0de219d447f8d9083c305940f0890f119d07860b28845042e243416d890f0dd21bc4379816b11a6238447188dd11aa0ca426e826b068e2f446568cfd03c207943d292ae921b05941838376908b0594183884502ca0c1c3788a4d02ca24340b2890f82da05ac67e8cd5035a32b2486c2d711be235429f86f30a6e1ae447186871b251c6e38d861d0a25242e6e081b31ebd23fe47f893d121e196c49948ff925e242c32b890c82cb2be40b290c091d305b40b5893a82cb0cb40b6800f002e05ac43b837502ca23a45b4808907d223fc0b58f7296d30cb443b837511d20dd45b44bdb97ce2ed66e781af1f552da60b6816b17ce23fe0ba887a91d305ac0b688e911fe370c0b5816d02ca003c00b808907d23f7247fc16d02de08ec11788fe925f196432f892e96cf05bc0b8832f15f20c725abc5fd066e2e42599c8b50ba621ea586c43b071640d2571d249113d2b5e19f8341119119ee92291f886e709ac41d42818682087e56b8caa842f087c10b8898843f2264297853f043e19ec010800f0202221445a865f1ded087e466849b1132057c0ae8217113e22343f08870842f03fc442415782ae085c77183cd1db5085e1e183c71db9055e6d18da1077e369206ccad1110a00840078ad10202343406c888d02ae3444860415784d605b400b802102d60ce41a9835106aa04a4438887f117204fc088919f0dda3aa47878efd0ec20a041b98731042e3c5a06cc021001e2b440808d0d02da05bc00b81711a220c7406c88b906c20d7c094887110fe0444787819510ed036619092cf10e20cec190826b02da0d741b0815710fe22e4376889901fe316475f8e75043e086406c4ad790c21edc9d64ad1801e00840b8816b248517262ef8ad10e4a12e426290cf06061722568c2ff0616433c25e85c88d5f1abc46c4acb9e463b3c09a8ddc955b06fc6de4aab86a20cb41bb493589fe0ebc33b492995a20532493c6eb09c21e4242bc23d10ad105626f838b08292496276876c8d531abc354841a8917122c8f5491f864a4652477c38b08252366280871e919b139c8dc48bda5620532457c3350e19211e27e87249053044c6ea4213879a084a410c2bf1a092066861916683cf0f142209139239102660f3809888d714c416c826f0a66149c2354747866e1d1c8ab90cf0bce106a3e0c6a1192d06460c88f968f7b0c9412692ee8edb1364288476ba132306c0568cbc8e930c947c890ad0b811ce622684ed08e11c5628283fd08651bde2b287108023004468f469b80224a0a2f7c01126c5178e00892b8818b004406245e1802243da0edc01103b515060088cee898f004461544bf8022178a235c01119a51176008869a88b30044933444f8022498a212c0110bc1108e0089260883f00448de441d80224542083c011020d106e0088540804b0044012440789ba13bc39c440389c217ba1cbc04307390a861cb82cf03450a0e29391aa8427211c3de8e8e81b344b41b340cf89061292057cbb50f5d023646088c50476230a03cc573011901760028319060e082420d8ba480ab06b40dc8be0806f00146588c99035e2f92016d379000a32b4268802d006e35fc0dd81b1037a33f466a8c11106a16341098cca806f00b42128c75117a364c6888005195a134418384c7061e1bcc18a858522ea) (ReplayFast.packedGroup 6 0x109600785e28847003c2f0441f801e150220dc00f11850dc600784c6858f003c25f4217801e11720f0c00f08b105be007844e82db003c212416b801e108a083c00f083d0236007810680c3003c20d4025801e0092010c061231d00768cb870c802f16c48d5400f8bda008429b800f10ee14bc00e88e90b6a085c046801701a2246c0b6816124d2240c12184a6802f005c00e8877001e14dc29785b511d1005e007808d1236008443b801d02da05ac10b801711da09246e1408d80421bc443b801d02de231c1b880d7058d005e010800f10ee00740b6816b16ae24145f7400f801e007401081e1011a17b44768877002e08ec59f8ba4802f007400b8ffe8bdb2dd45714017801e227c00e887711d214dc29785ec801f007444f8877001e005c04485b111d1227e00e887702da05ac6e1887702da227c0d6890b8372373244fc87702da05ac48540d983663702010c01d004202340ef816f10ee036444f4ba590ee05b40b58f79035a3ef25bac877048e036259fc903003a0b941ab926495c721dc00e88e91fc22b8c36f8ffe95c721dc0b6801d02d6370c47485370a5e16e41f48ffe844f0d2c1134ad186424b3a0b7c01d02de05ac8d6808c89931edc9dc42f386420bca186c30d09921c9248ac08b122924669288b3f20da0f3c70549178676461200ec01d10ed241648d8919087a245a0d7cfbd1ef206bc6f3401d81ba007429b852f02da05ac0c685b515a224147bc4ad195a214dc00e852f02d605b40c685b5035e24147de4ad18a6e0074297816b02da06342da8de7120b1b7c5d2487fa0523ef40d88f78803b036c00e887701aa037457191e323b1007600e8263001e02ac12e887f10ee035412e852f02da05ac06e8ae3031a2b442188b75120a06bc5d28e471f792cce1328160920b05b40b58e911ebe2ccc1108904974b05b40b58fcf1f3e06bc7094b9189c6247a5bac16d02d63f4c7d481af1c3d2da619591ff0bb63e825b3cd9d03d23872599cf971c9e103c7d34ae382da05ac319818d831a447c7af81b71f492b5e27c849b190d2b460b68dcd1b3e088470f431d90c6426427b831d0299154619985509567042495448fd89ba247a18ed1a1193d0b1e0b6816b17ce23f45da42c5a4821c7a02dc2c7058a0c72004c05b0116002246fc275247916de46f8f630aba05ac726858507c216dc2dc86670d3501e61e48078949b0f1c89b493d84ae42fa2acc5590aae1c2249dc29316e904be006800b025d24ce0208f9292270cac12593030e0120f641e8420921f178c649490d86ae066a247c0ad0212123a480ced1026a377a062c357018923f611c890e91c70d1447148f9864235922b6c4ef0ad923d60a090ae851f0f2c14740c7847e031a0b8c26302e123ae19792de80d70fa403548e58ab24f4a46fc55d25d10c1e1838ba487f717a41fd4005800a325246ec00517b9234e0028c9884ff0c9c13f48c38de23e0a15ac357056907761a181dc854b1bb415240c5a4ca03122f0c4ff0bc11a969ac86a4855b0d0c15648b9864242aa45ac32124d908ae11591a29163003c96c428d800a0a32455c0051a11031e19580c6914b0d148d3489585ea1eb2446c35504692226675851090e30cfc55941e1866e22e20b8c0a71f9103660f0816d02de05c40b5823911122234197820915f221c44678371069e03640668885847219d475282191fa5036619780d9120121c6438832f04722be444a88850ea222c40ad88dc912b05bc0b886f306aa0c72442c32f05ba2b42438c8b5047205bc0b5832f04122e442e588850652029c44a84e30e02217c3f7815f114a056c4608870911b078411c88ab17220cdc010c021111922ae44481e1111a230c455887e919f1bc498c48c38be60082444c2150472244a0f0c239011a23b4467824111ca49a40f0422f921a49e20f0c08d11da078456b88fd118605b40b7888911f2237c1ab822e911324cc47a84f702da05c446992cf125223ac08486a7111124ce4698d64925f306c10e922e922b00cc5f69122922705b400c887e9157091445548e982da23a44888fb503624002488c1ad03763f42487c16d02d624265f381ad03723712463cb6701190bce19f82f28dd30914374428984d60a2245cc5f31721227e0b6816b24f520661d788188cf31c2486783350cf122261ab82d4842f47ec10b46e989ee428c65f465d8c223ada317c62f245d195632e86550a491b4614f86dd052d13ae36b86d105390bce68a8cda843f05740954021843e22e41a08020843f0bcc44f84eb118e087c444402180421ba4458487b89fa321a275c021116221c419f86e885e722d419282f31aca21c2179c15d05e50d4e27e885c85e722d419288a509ba0bcc44f8d65275621c440a87b706da0da411c833d24d221fa179c8b5114a4f3c45c832502da05c410f8889118e0d6c359887105aa0cfc0848908843f0084458833b0dd1008645a821f11560d4c452802111720d0426e832502de05ac64684eb080e205411c82f30b961edc84a93ad1109008600b80210a7e21c41b08c6d257a475c11a8889113e045c79486d71e8914fe1b180b486a714fc0ae8871067e21ec1a988b890f70574438833f09ca0c94297800f23721dac24f87ad23560dac87080a705e514fe10b832502de05ac44a84e302ba21c429f88b9121e21fc65091ff265221ec2e582632129))) (q (q (ReplayFast.packedGroup 6 0x2302443c5990c611fb62cc87ed24552206992911688af003422b487d868209148c648799f2243243b6487385ba2aaa422c5b1105520ee62884be9067459434b8c51058e11642d78634854f0d34376813f2132218c15387a4902319b49df47f58776005422b47e986064c3a2f6c5ed25351f9e3b08867193e4b5433f810905711f56130930e8fa70b5c2a646b38d660ae23e7c337186a0e6c9ac85650e151eae3958c57097217ac2ef83710e3d1a66351869900c11e9e2cc81750385106e3798725061a0bfc20d84d50b8a433a3c8c3fd0bce20423a4c5d1048a247a2d4c3af07f249ca233c50303c20562230cf752512098c3e3445fa4b6332a209c3af0e3219fc481437f8ba6244a1bec8330d290de606d863c86d710ac24b42f78642196c209836885e702b449a42f1a3fe08f499d42ef85e6229c23382f3114e0bc427786ed06fe0df417782f702b6223a177c2f3114e0bc427782ee85ef0de443942f185ee228445d850105e2441c44742f185e6229c45d911b10e613c417888ad06d622dc86a82ff1e0e4da4177436b89e21182178c8bb05e6229c2d48515102a1edc88d887305e6229c47d887d067e13c48ed8881048a0dac178846708bd16a645d911b10e60bdc45082f3114e10f421f8897112224d405682ed08cf136444d4461827e0df41bf86eb09ba1e44405884488bf0dfc1be8379827e16a217bc37911350bbe1bf837d0a220bdc40482f105de1ea217cc4dd10761ee217bc37f06fa222417b82f90b510dee36e870c86f30de417988a686f3117c279846905e60de41bd84d908ce1d2468e8d1309420f7c2308bea8e93117c23384d909e611a4179837b0e92128469b849508c22fe23a4c45f08ce1364279837b0e921186288837906fe0dec404880b0fe61fac238813508c11d263a48d3707ca2fc23a4c3d707b62fe224ac06d271a1252328c2d90ca1119e26c84f30dda0dfc1be85a888bf117c179837f06f6229c45d887309da249440487f308e20424060841887a703fc1e9445f85e60dfc1be813f09ea044c23387fb0fee1da40a682f90fce136445342f385e6057c4474413a6d611921e9c65b08c90bce17987f511210bce49782f3112e117c45683d30fea226c20988e9116d117e1e986c305e618642cb874908be225a3a4c2f3112e1d2444f88788e930f4c3d687af0ed6427445d8567116e0c947c8889a88bf17841fc851b0fea0de422f86bf208e155c2c285b288bf146c3fa802d232635f491143d391660bcc44b84e5125e11141e9441387f213942f892f926c21c24024917a85e7104c179845f0ace49243d5889a88bf104c17987f509fa4594640851d21761624923441382ba226c45d841309be0dfc1bc86ed06fa21cc09f84f70f521fa422f864f08c21e443b0834105e6243c08888c701fe222c44386a708df0b643724413916623a445d82f310e611bc45b42f385e6104c3a489370f4e0574465474985e622843d3911b10e50bce17988ad0936104c44d84df117613e41bc837f22322174445888111660cec3a488b709ce45bc43e8323047a0d943d787eb08be193c8af870c8f5722dc47488b28e8f0e741cd800b2719104e49783d3093613dc09f83410dda0bcc1bf837d115a226c26f88c30f5222dc3d6916f06d20c8c43e43d38f4e2282179c2f309be104c49787f506f20dec490843b0f4e24b424d89310b2e0f4c3e987b7113e236a209c401082624ba179c2f30dda0df41bf892f09ee04fc3d487d50e8e219c917891b21b91e9e27a846722064e5a179c8bb05e60914125888123b621f2179c92f0fea224421d840108260cfc17985e3116d0bce27e87f511220de41bd84e70f4e0f4c2cb88b30e56482c24d888711160bcc45047a7867e1f3c3e990990f6e31ec45091192126222a209c7ab112e104c27b88b70ace22ea209c4130ace22da209c13f0fea0de41bf837b06fa224444d88bb0876137c37687a70f5221b43e787d5245e104c30d83d28f5723b419287f506f20df4448889719ae174421d87aa8feb1fd4497c15d10e524a61ff83eb07e2010c0f048c798f622823fac8c7119a1fd2237c4e70a3a13e40af846f0e56228444788f9110d246e1bc837d0c3e1894209446f91421bb423788b28feb246c45b88a1113613d409f837f06fa249c3fa491b918e13e428e84bd24e9230e46188b2921f04fc1bf837d096e1da40a643179d7202b418b867f075e240e8d2927488df0dec2378902920b0cfc4944903827e0dfc1be84f50f221fd63fa846691db138c44b48e986f20dfc32b84e1226a31523fcc689068a0464642446f88de1fe49d748c78932228427a84670ff61da49cb88c71176442c44748c789ea119c3fd876904a1230e1bc837f06fa1bac32b8f870fcd119e1bf837b022611c2232c465095a119a098c3350cda04c2267c4cf1df1227e126836c888b126c2224877a132218c497465184de194212bc1d304ae2f123a3c37d06fe1e42237c4ad09561a1423744039956100c42f84b10fde1db238dc4e70dba1b5c38682ff1eb51aa6039882a8d37139c38845ef825e45e22f6c7b50fde1eb4431834109de137438d88fc8bc717445c845e189f6473a2a0c9af01fe27a229bc55f0b8a0182297c1bb02f9003e007890e898f003c35444bf801e1d1a235c00f08d5028600780a088bb003c97d4459801e1a6a227c00f0bdd) (ReplayFast.packedGroup 6 0x426446d814e9253236c478469593ae1a5421a8439164603044ea8503075e12742d8842f12524b2a591c435117e10e426d80c1109a2dbc49ec0c11d7123f619a816b0e19236e0568eb8917f446c4914695886a277c21e89d68ca70e2c1e945d79472291451d88bf265243d42e086530bae1a5240ed1d305b22aa48d74791902a1edc6188976871b19fc49e403b864e196c07f83d30d8e1b34145813d245600ec1c6838b0ae21d2a338c6710e4319a421146179ff218f410e821b1d3e01c47e5444f867a23f221ac923086a03044268617089e2d043938c3318ce26a230bc4350c2e1c843c880c1109a0c9426e8c2913220bc450147918e42185c21a80c1109a113c5188cf5185228b2393c36101821c9a30bc435067a185c19293b48c2f1c842278a31086a030430b82631d3e3fe410e937b1459185e390844f146210d4060884d144a091429a8617171115ae060866708623ae41da856a886b265c2278791086a278c4f284ef12fe200c4eb42199d3e3f2c10c8ff8886b20741318791018221342278b9313ca0d2c21881ab086915ae352856a903b1e442278bd08f23235c22780c1109a1c845c98b228e4303041b084190e4212146128ea0889f113c88d8b8f0f22030442693a3135213bc4cd84db103a25e4289832319d52076060884d132a20744d18ca3102a1edc849824d12bd1e46227911b018221344d489a513364d944ca444fa2362e3c060884d089e1e446109369020a3bb446d8c2906460c844bd48db974a03fc4df4791971e446c22780c1109a20743c8936909de207429a8513102a1edc61889708f23274c51382450c2f4ec4849444f818221345c7833d2236113c3c88a2b131a27fc2778323047a185a3c8d383047a26444c1897d09b60e7a227c0c1109a140c88d8b8f11b617cc6168a2b13fe136c61483211376478c218872d0f220ed42274c2da706090428a880910c630b47be8c2e985b21344b148db985a28ac51188db13fd30b69c18c2d048a136c513925f139930a69bd93850436087421881ab1d252e3e4cb8b8f223603044268c2913ae27044f2897f135a136c1a186ed09de0724193826b0a2620246ad87a498530304426911b13ae136c6108b22971f446c060884d185220745c74c299876275a5c7cb8f185130ee26d8b22986f17cc131863a905f1064084882f02752b8e1a18ae291fb08f42ed88fc9867269c2e08994986309041b64c2fa70609044bb4c2da70609144fe4c2b9f5a278a614c9df0a6a2792591cb2313c9309663680ad0832121483248578646215a178c32505e1308e3db8c789843478c3954b23938227841cfc4ef073d2c8659085d11645307e0d58430983b086c7e5431d95520c72441c041007e220c8fb4c199ffe3f3c0d68f9e982b3f847de81b31bcd30462808c09a2320b12149cbe709fe2aa48e882bf092d0a3614682930e151ace08486b28b3f18442cf4c078952419255ac06111da2ad22f4c1bf03663f420ccc1d3034217a40cc44a7910a129a5f1c63d0c7610c42ab83af076a16e2356c6ad0d6a2f8a602ceed1e7e04d470548c3869e230a13dc00d04f52f8e15b8be28123067408e846707fe0242601c55725cd300622882b297f326944d387b91325237e1d7881e823f047c46f44cf899e3d9c7d781b11ff52fc67da900103623db22f4c6f50bd20c1a5f7c3eb07e2010c7814beda052379c0db8fbc926324c4794451f8a4e147a5f5cff70c52419c311906e8c53187c314906881df050c0774be7835648dc0d19241229110d633a843497cb14cc21144d189a249d40164b4189ba136c5a04be39cfa018239fc5c9098e2362287c0ff0a1e0a1439f881497bb195c4f04bd1a6b627944ef8535132d1ca633692b70e512f161f5804307e12ed64768c568d4b0e6c2b286a4974b235c5074b9189b22762412ceb5041920768dd84ff103a455c41284bb0cca116435185ab076a163c24b8075024a068a1fdc32514590e6684c8eff183502a62f480a908420fec1cc80609707050c95a4ab583ae083a3a0c4f10e8109e613c923c824f049c08f802484f709ec29991888bf709bc16a45e98bf617a4030401184de1ad400841e1a4ae0a3c55a902c8123048c0f0841d0121100e07f840296eb075c1084b5788a2193249ec43122fe117a2e7c5f3127915de333856b0d46224a2b5c2c708b216bc2b5437d8aee4ca498d85c10b9e194c1be4b3f893a104a0eec68703b92b8e1358a9b832a0aaa485c90b1ebd298620f91ea926f3a34404493589464092498c1351db124be32d86cc925b42641908f5684af0cdc2f982571049248607f82f68d3b172442e84b923d61a7434b892102de4bfa492d15706e124861b891ea92370c844da4913897e1a748f5490f81fe04e2476c5f90bce0182474c64f1e021b1a46dc4db0a69185e26d911086fb0df430b47ff9426019c4c347338e661ffa465ca1526ce2862463c4e12651230e37a90ec90030d0419f8a9a8d2b1a5440087fc88af107c63642ef88ae46aa004c2ef0011195617786548e6b0bbc39a47ff85de1ffa292c2ef0a491ff617787fc8e670bbc39948bb867e0cf453048b7996646c487047d5865e1f52459c02d085522b688b89c8914f139424f854e914341849ac90329137127c8dc487384a621ca44bc329031522463b68a04911f098456e488b82222e0a42cc4dd10b2)) (q (ReplayFast.packedGroup 6 0x13c426d8b890a25023e0478221063a18a2047c221011e0c7444689a9063a134c26d84f10a2612a440444d389b613c4289880910c6327c33f909925aa04241108071011e0c7426982b90ccb13c44d189a7112e264a269c4d30c53056c4a144d3911a136c27885131012202c84c909d09a62d448ff911715fa1f5459744d389b6099427885131012117c254d099233e265222fc34f05b64c3c1808e8c863b0884047845f063a2234332431d8442117c18e862888bf0c7422f8221011e223426d85d709b614d40a384d2863b088404784db0952223418e866582b6256a18ec265063912a626d83490e8202b411082650cca117e1108071011e1a9c0ad87d308be056c44684a888bf023c11086a705b6136c9af8109235e0d243a080ad08bd1f4e16d834f0a2a202c84e84db04ca1f541bb8301059e04249af87d285c7427417147d392b247fc4a0469589b60d243a080ad04ca19965f382188c2f056c4ac437d89b60df230ad3bb1659175e9dd89d28b9f1454405909d10120d3c25482e30fa626a22bbc9311bcd12a630b895a886b0ca44a242e389b62fe2069c3310cda315c8638add05ba0c2495240718442034c1718071086a136c25484390662056c132930f0aee2a249dd8b788aef09940ad83311f3a31c433f863d0c7616ac0b786670cca04142a08b571de20c2436f83768953034c11082e3086a12a42e7857680c3199403045cf84ca136c18ec34b063a4572254c9a906620994987815b0a2a202484c8b41020a3bb42e780ff1325034e11082e300e210d40698439133227d413284db0a160d2c8ae863d0952099410e431d8c7a44cc7fc90ef18390b8e038890304420b8c21a831d135215de0ad85151012426426d895b09e20d249dd8741029a02b408489d30d4e0b6c168845f9552474a18ec45f09b614d41a5815b0a2a202430b84d3063a18aa269c4db0c2e4eec4e6445f82b6145440484db0c2e117c1a68695063b0b6c18e445f89b6185c1bed3bb13290b8e03884db0442056c171837d087210f459b838d15090df6038850b0952136c17184ef0a22202484c822102b613fc30b93c50d2a306c248867f090e02b422f42e3886a01c40698439087a2eba069c071011f142c603407180e2034c30a40718442136c21a861506fa20441d785d709de1444404862b0aee13bc28883af101218ac431826509fe0cc42098eb924ea42ec847863d0c76023c26985ad00e20fa40b788fd11863c4417181af127d20461d790bb0f1d18ae431909909fe496496a862b193d1a5627785131012426427f9259278a4b54315c4cb1565185611086150c5613bc0ad84db0a26202459186168c5710f4277815b09b614444048b2312a918a60ad861789b6255429a89428c2b088421a815b0baf136c4d4895b069224a210ecfff043a086c75080711f9d173e52f919f164d170630b90728aef0d2c4a14435a45a08821bec15b0443088434a837d086a28049e78a02886b142c393816086fb0884285899b02c2088434a843506fa49245a18b4101a6280c9b48c8d018220542189387110a21343db9093275a2d5213dc00b04f5088620082208ad718ac314454b85ba2042297c54b0a5d01e60de8078892b0cdc2e74257a18e095a247c3db0929094e1298aaa88d70d5c235444f8c224e9a1bec923044227fc110837d2236142c25493691336280c9d4925f0cfe2714060812508bd10d621a822106fa0e164f3843f13f90df649e892285db0cf419f8a5c844310d434a8c2d091e08842b5881d05da13bc21c9249185e1b0c26d843d08d20e1452d8b39166a212c3b6909d22ba15d440a87b706f90e1621c84db191a20543db8c31101642748ae86130c2a15d4234844f070a0c9456a444f8d86175a176d249185e136c21c8bb31676113c58992491512170417681f50d4a15da40ec695044230b421a848f0ad6492461784db08722d042e08c8d102a1edc9d68b25191a20543db93ad10ae30dc57f45c195122d8c2788b928ad7136c21e843914ca2a1459b9249175e0bb49dd81f5070a15d40568b7702120c8433f881d16bd08862478c2d086a1a5451d911b044229541a0911b14aa10e4277856b1622136c444456b81822134277856b0b821ed43f7876d13d117069d68b610b822d4a110d11b09b610e45a08a55068203044268541020a45744cc8e770442307c7604a55887227d251dc48f086a240e21e843913dd123e61684db086a1a541d7849d127a240c6178a8f0b620fac5e283a30ad2149c0698a3b05da123c0fa4a3b893a0ebc85a85b1185e29542778b3f10da21bc3f787b70eda297c6188a3a94ab2a9c533844f010a29540d38b8f148d034e24e83af0b620fac5e283a30ac22fbc85a87090c7e034c46f4a8f985e136c21e8eb9015a23c424e8aa309de104c43687ef0eda2a3a617c33d06820cfc5334c2d985a248a532c33d067e2992616c435087224f488d80c1109a27c426d89f524be270a614c33b1399309626e8ba4898f17242634c21867e2222263c33511fa05ac25d870b0bd605bc263827297a30c945004ba5864a22225a1c33d06822d0a5c9c321111115de05681090aed212e278884a971f098c2674b8996462022481c3af093a1a7c4814b23869a2c8a5b7c43d13bd0e361a5850b11e207d49d480ad02120e3234ac69512452d063338c570e5605bc25e92909647) (ReplayFast.packedGroup 6 0x252a143c88d09b6104c278835109b61f4c1888495266614441438808892b13c45128ca31012426434a911713a10a1e84c886318364b5464f88e1015a042433f91b323a5080613f812900e20a1c1008959128a0cc412b8941020a253c49f8f71087303fc0ba8eba882728b499985d6850f09fc038812904b210e426d8413050d10e6999839f818648ca13fc071087209fc4aa8957071e2c0c4ad438f887a136c277839f0a1a251c407873d018624344a085d50cca24fa13fc43909b613c413f8495103a0e3c9dd851112fa273440785d5087a1cf43328962903b13c488c8991144e28ac2ea843d1946203c39e881192ee19961248886892b136c0388665245a175a1c7c4db1446273c21e838e850f4eec4e8427f89e210e4038825906a21f4c24a88091016203c40690990fa21cf43ac873b222e306c056827f139e273421e862b1d720e944e39315138509fe4318c9f0cfe426496a810f0212306c05687eb0f2a074c0e3834d0dda04fc15c8287102220742ea827f12c23ae41249235135d09fe2ea87eb069a1bb409f827f1d7225ac329896684ff1e543c1827e903b25744bd85990d9a196c4c2481183a6262c4dc803b14110a1e3ca8783144626344dd89730baa09fe124827f050d02ee6c68d03020e02ec11946658186243224ac4f108bf136c288443980e21994094825909b6117c4ad895712b2497c19889470ea208644a28941127e3dc40ba8f97087210d44a5445f80e21994094825909b6117c51683310bae1d4410c89bf132225dc7b881751f2e10e421a89f488bf13c426d851100e209644049099183602b45f1443581863ae210cc90d019a1252094c45f043201c444682590252256c4aa84ef087a062c9e5843510e62502094c88d09e2204440e9099222e212c16d82f5144e04a44c8484b939a04a44be481d9012215465191ff13152046278888d06a2074c43987d3144e225c4df47d389e2136c98987419012144234ac2db1d19117e10c8071040209641b5845f0c2b2514269c403129d117e44684db09e21444404880b2132427488b91ff12fa117c4c8441384b20d4498783032495086603884d30826476c30a8955128210f410c461589b623049dd880b213a47fc88c897c8827134c038825909b61a542098809101642743a091ff0c2a25023a0d09d247e173c4ad894524be1d444a3441389b6144428a84ef08251a5634a8a2b09de288c094898c8d2b136c5158a2312ae10f463b44d380e2134c332c50110b918a60618be289a701c412c84d306d6030c75c861512b62504991894a8c2b136c46093bb1012202c84e91ff247e26444be897b05ae0bd22e7c1d306a24c4c2eb89bf0b830b5c12944d380e20dac51584d313190e5698992e486d70d440e9924a82a313fc1d792751d7242ec26580ad02a20daa1c6c5d51f1d0df62ed8bcc863b1cac25c84bb05ba199c336833104be2ed456e86a306121b8c3948585092d0b8e0ba8eb2844348b45014219872a019a038c071133601c410c82212436280a10cc21909b201c44fb4219869608840ad821900e20b8c18e8a8c85c7086403889fd0a7621b43f782e2863b18448ae421980e2266c110921b00e2280c9b4837d044201c418e822104320df6110807126d2056c1c6894c863b0d2c0ad826522ba44cc31e821d21de28e436f867501a2305210cc265011f0d2c2778a4922ba144405688090cea10c422f81aa80e3088403885c100e20c74110407184420864038808f24360df40ad84db23fe217c3f7895b05c713c4288408f84420864047843900e2056c26d82e309a70cac2ed84068433086411084d30b83486c4d4431d863a023a269c221011e086418ec6290872136c1a689291331086610c808f04420c740ad843d0826255421e84db277644644e64413887a289a18ec219011e08840ad834b087a10e426d8955125227ba10cc08f00e2088410c831d04ca223421c801f13e90c76110815b044201c404782190442023c27782650872136c28888092132007c4c0894b0faa467c4e142198872136c10c831d06fb486c516431d82b60b8e4ac834b125227ca10cc21902b60b8c90d895b2436099426d84f10a22202c84e923f0bae1d444df42e3a43628aa10cc43902b6136c277851110164274404886304ca08647be923f05c6251c3a8894485c713bc288880921324ea433f935f183604240568eb913860ae44d7421993e22c8c4ab408f811e0b8c3148220811f088410c888d05c6023c0ad849d09b60c7428984ef12b50c76404886312b613bc1a5841284330b8c10c80710442056c28a880b213a25644aa85d112ae44a44a742e3863a088444682e309b613c4289880921320864038837d05b60d3c26d84f10a26202433284a984de3a344d4431d85c6136c2788513101642740388221063a097c254861523fe4eec57b44a9a2320884038821905c6051c2e7431d85c6136c27885131012426418e837d89e2445c4ca431d85c6086403882210ea21992171c08f09b60d2446d87408433023c038822105c6086431442e3844209942e04219863a086417189a922320df2171c21906fa136c27885131012218c64f867f21324b54084821910160ae4171421984320c7624e90648433136c1a48741015a099418e85011812086218ec31d09b61a542788513101609943a8909d145628b43dc89be863b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc646421d83de003c038821d04b6136c2ba8693068213bc5d289d084b7136c10e85750d0a143413184db191a20543db825b04f70d041b48325134e46d44ac425b89b6323440a87b70aea19fc10a8c31043228a416c8a4506b2030494a90ea843b13bc10e82578f6a09263f78890843b0d041b48325142d07be00780710492096c0f7821d09b6323440a87b71372227c4b0421d89b615d4342834122ba142c4dd821d09b6323440a87b706820a1c1b4421d8be6098c12b91150c6e128410e899284b713bc1a084db1725092600784db191a20543db9311137a088626d821986824eda100c321048e05d496e82fb050907be26d891b0b49076666f82d90b8e437c5bf41a98cda19420cfc40f1b31062e34991ee811f315c33692a4807709240f7400f8076003c04789e482970b643368e4325ae085c2128e78811f136c038815b273628642888809101e426439e8a2712b610f447b811d0296175c17489a9015a062c12c8a2d2666243451589910baa2042007c03b09b601c428584ef011e05844ed85111012218c64e89c109b613bc288880f0e7a05041ac89df087a14d44cb80bf033e25fc13d85d513c61bc40d489e104020cd41378cdf05b211ac8a181d91162003a100c97f0a22202c3c189ad040208e44b2845f13b1080686d81c712fe0c9c4b28201109506a63328964833f10f426d85350336265a047c4ef09b6056c04785111012218c37384db09de14344aa843d0a6a250c12c80c3121a25044018959071e4ccc4ab408f82b613bc26d8a1312a210f46518535278a2024405899f0cfe426484e835104b231dc96a91172626261c3ff810913920c0c50b82b912da34cc4da403b89b601c4047825d0076096c5cb89e513b619d405f85111012218c64e89c1192610c497b801f272100ee047825d09b601c401d8b9713ca276c4f086750a221a1492f835d017e202c40689c1213a1cec0cd90db259230ac18883030342067c36586c70b22193c31c816f04324a9415f81a902b2130c326421992ca25fc4d682e7241a05d49e18031155900ee0ad825d0c32136c1108a1912b628ac9d585d7101620343ca87eb0eb21cec10c89910ea226fc01d8a0e84334eac40485d704ba08642e782f9145908869cd825d09b60dac110850d0a22255c40686850e76305c3654221a736186426d8951142a261c41889c90a22202c40687510f2a1fac3ac873b136a00ec502408f89b601c4110808f02b62e5c4f289db132e4ea42888693101227043f983590a0e03040ac843102120e9439c89d8811f136c9cd8675011e0dbc24585111012218c28986e78a1a32744a3467593ca276c286894886df4e6c26d808f0a2220244058863213a0dbc26d8c9d0a1a25644a391ff0faa2502286c34d11ed023e13284db12a22864047899e8917099499943858dce0b3c16685ab1ae9088626d807109160e140ad89e50442276a1c2c48b070a4e6c288880910c6143494f9213128514369cd85111012218c4a889db133e29249178265015a4a5433a448b89161432289c5d712b514364d28a15023a255a110c221132d122e0ad89e0870b28641b7c9a9023a256a110c685275104761a488f682030cfc68c407186de04741c2807111ae280a038c11d00e2122c1c280bf109a08841ae819b0fd2144c3da87ef09de1e9a077c6f106ae074c12a8337115203bc0804221823a08844eb448b86de01c408e822126d249342458257070a02fc42689d70fd2280c88689c4891701c41b7924d023a0884501936909de275c1a08bd111110dbe038811d04420e141b7848b0a191fa619189828a2744240948b048a1b0474501436f817e213418d836e82530da4094836c86df275c4ff89c513060c8c7be836f26190e16491822182b604741108385111a280a1c2c11d129a01c408e850d04b2088428984350709144e3f4936909de144c4049099222e27123f4c4ef05b60bd440487a78eda27da110c7a7023a08823d3c0710a1a04743d3894d0a1a04741c289f709b222123d3c94d0f4e27fc41889c48f4f09644ff85151012203c84c82f5103a1dfc47082d7032627f44d8898312d209243d3425b84b60d4492587e9092914360388495110e01c412d93330faa1432443c41300e122161a68928909705d40f6481d9d022532064c0c924651f4e2ea8b9e8253092c614411d823a04a4038848b817e122a21bc50301920ed421b4695864e09ac07f92fc823b04a403880bf109a1a54425831b023a10f451384db13160c8c88689cc823b01c4094869510960c6c05f884d103a0d7405f92990212213426d84ef0682144c40488150f3e1edc08e89cd277225f208ec7d32126064c11c92c881234a6408e8123020e21340a0809090971a54094815b16de04a40ad89e500e204a40ad84db09de144c4068759086a27541ae80bf253204240ad813b0102259213dc80312fd0246467827b012120764c8832313a60cec9da47d386820aac175930c8d2b04a403880bf109a1252314c3411111143e1ab914c8a1b097427f91fd0c7a18ec1fe85af0c0d125612e839e88bf0c9c0ba81ed05f6143a209c25d0c5100ee07f803b021e04e2094c12912450a1e191897a84ff0c944ac420192fe259412489de825309fc446812900e20964100828712b60964143835109de2b74082894f08be24fc4a280ff101a3bc43ac849d100e) (ReplayFast.packedGroup 6 0x254c9dc88a3144226dc3d784f70b9a1e0c3ca890525d6042c4b78201007603f40044129a2362472055c33f136e1fbc508401b943626243ff83230baa092c00d930706ce1ecc39e8a1d246a4c1c1b387ad10c6272c51089ed21721e3c4d084351421006e50e84010a7e1ffc4a983230252272c3d687af0f620cec3cf87950eb21cec4e583610182067440889b7066a1c9c508801b025e3e046b080ab11d220bc13480f923c64e2c613829e90231a5450347ff9312286c50e824b0ffe14fc51089531936203e4648a108fff286c4c4853f143a092c2ea832306b61bc41b687af0f621e0c3ac873b0ffe0cd413789530182067466f8109038e07b40b988e923c204e23ffc9b706b61ffa401c8c912a51ffe125836d0f621d644a980c1033a042411481388fdf24b463d47e98d0a3e3490947bb912a0da23dac50522ca1cb48f184310b12106a39fc73f1ed217ac38547a792a6272c50e8a0711c62842263c6af098d1e4605e80248f1f0d0499e47058c220914802460d9342286c2e6d0d710fa13dc4a941d783ae34fa2e1c91309722172157c24d048a2ada05cc1d5017101868ab833718a2435441d8309055e4404030870a855f12ec2f388ed0e0a249432641d187ee18342e681d10b8505a627a81190d120abc175890482cf059c0b487a483bb18440ee4739874a493a373d23106421b9a0eec86b0f1621a43d081dc8dcf308c437467d8d5210ca33ac66902dd19469ac90f90c7d187e27388fc8b9f095485f45c784de0a7a2e0c335265d169624c8f848423204c10845759fd239542058ff88ab33f647ed840b1ca506a68098e590816407a098c8610f6e2262007c00f223606a2007d369001e04c42ac456d822e044c5384559929a4eec4e241318352446c09842c9936203fc4fb41318592142c2ac8161035204c4038850b05ae24d22acc1a9001e01c44fc894d136223e490d89d6895b486c0d442c9801e06a403884ad13f2275c51893ab101242649cb894d140213b46129381067a08e4164899a895b056c5188071001e27e49d5880b213a12b416b855914022534033811d130617044cd4559865a28c44fe894d25c204744cd44ad80e2003c0d489f90b8e458c4ff41a98352003c50141a98352003c03889f9001e27140c5c4ef068e1a4c0c584ad18e114d633f90b6835314d42b685590b4a003c0d483590b9e0cd413782d913ae4da439487bb0ae9173e0079369275620543db89d7262226c20d4c4ef0b9e06a407c894d02260d3445e45cf929a275c47c89b08adb156400793692756202443189ff0ada275a2acc15b0ab116965188071001e173c4fc93ab10161694500909d13fa187c4eb45a582b6169230fc3410bda4ca430f915c8317327408b818a8baf1edc98845cfa6d2173c00780710bae27e450193ab068215d440a86850d261edc4ff89c5275a26c4314d0c70879175e5e889f9140613b431445cf801e15640ad89d68b8f280417c89b08ab314d400793690ab1169629a800f146215669d58809213225341288a028a6b01c400789f88a27097405f92c9003e4e5226dc117022629b2235c5c910ba097453084b90bd6156431b445f822e1a4c85b443d866a19b462b82d904de4a92069c26501a510661328750871f197c231436f94a6091c520436b848a262a183c4f118410b2628490fb017e4b24164841885f7458c7434299865a04b443a826f05ae4aaa143c1170226251a13dc9b501fe281212bc3431535003e12b88bf001d096e3c784b9220d095e90d800e843b056c4a841ef8cb6118a077c80d0e7616647cd86ca801f01c400780ef09b607bc50c84ed0a2220543db89910cfa25da0f7c4db03de286427685111012205484c879f0f6e4e5c10e895b1352274c0e9835d017e095419d8117045a44240c99218843b13b410e41ef89b607bc1378a1909da14444049099272e087412b86f112b623d44d4425789b613b4288880921324e5c10e880b213a09bc4ad89a9145a095447a83250e02172c183421d8f2214420a5c26f06b2050446781d5066639f40a541ef943207bc26d84ed0a2226a44049099272e20543db895b12ee227c8dd8a2683df136c19e8a1909da144440a87b7275a26fa077c00f043a03bc0f784db191a20543db85750d26095c94b897c84af136c64688150f6e4a5c13784db0aea19fc12b84db191a20543db8cf52619095e19a825705b219b496b829910a61b8a12bc4db0aea1a144c6422184da1ff210ec0ef001e01c427782570682261c10cc8f312d903be0f7800f00e20864077821d09b615d43498c8d1012218c110899503a6095486d86e68443136c2ba86850d263234110880910c614ec4e64221a18e273a10ec4db043a13bc26d8a13087a328c29a8809133e426412a91b5115a254210ed0c7119615d2077c21903de003c0388221043a136c1108c8d102a1edc40488630aea1a1413786f10666096c4b8853b04f619b416c81a925ae03bc4af427b8de2142c2518d712166269212dcc31113e0db411c88a91345087686384db191a20543db85750d0a098c10e897318622692110c4db0442096c4b6889f142508861318c8d102a1edc10e896d1862267a10ec6f111510866007821d00e2086426d8c8d102a1edc1108ba709b6323440a87b70a1a09ec646880910c614ec512421989b6096c10c8bc7113e2bb212dc4db0f6a)) (q (ReplayFast.packedGroup 6 0x97c19b852d06aa48b412d830d23ea489c14684a3039e133c51f8aef15ca238c57541cf8946133c56241299396073c5318aa1153e28fc0948a9c839f28744188a208273006c048816104be1d4208acbb7167a090c56d40b582722cc45cc8243158d024600d809104be0e0411140ab943a286c4d08a2112de3e2c50840918156073c5ad801b04aa074c08a8b73016a2e6c0b09159017e0d745ca80910459073e4db801b015604544e5825503a6058405f835d045a064c94788b4822b006c3bd890c816b476c00d40b3a6b20842055c9dd136e006c19b81eb015617cc131870b222a041411487cf03b902ae0f580ab016a006c0308a210dda1b0c1908b2b143626849d6887d0c2209143d687af0f6212d443187870f2a093c3ac8717139627ec152868d0d2207440e7822904d60c8437c8289050a154c29287fd0eae210c330890f022a0aa4059822483d702ac170810504523b620eec9fb140e27b41c58edf0dba3b2a055c0ab016a006c2f9833712a60d6413180c1033a048408d8107041a083c06f8041083902ae4ee80b50156286c4d08713048a0db43d688632382077453588c916d50776190826912a502ae0559163144102ae4ee80ab100626dc251810504520b9c76840ab815613fc8738a20815702ac09cc2af143504a685c824303b9034e3428f8d2281006e4c48129003604e406981ea83e713cc22f41eb827207cc0b089dd0646006c09c8129140e07ac1a3872b097212ec62b85eb0bbe19b41008a110cce1a640b785ab0dc212744b789ed048e02041b287b10eb204ec084934e84030c8c1a384f30d26045c85b87fb0f6e1e8c1b28857220a08e44d08193259107ce094843d139507ae00d813902521eac5104139943a04a400d81eb02b604e44a9841913961a1c08892d50ec61e841588193014a4b543b187a11b020ac209cc129003604e400d812903d610640ad87a683d7277450e81eb07fe05841a0812906460cd41b489cb0f621a1c39d80c10d8e478c99741eb87fe058450e871303d608dc42680bf134107ae1a0832306d21eb44319141142106461a68685105104e62638a20814b097400c40178be213a498092f90d7e029400b8634825f13fc5c180a0825326244db801b02520644132815b03e604bc100810514420d1c376822904d64cfc198895302224b543b08f7112de04e40f54201820a1a741aa888d23ea2a4c09689b704523604753412f83e60644094815b040204bc4db932712a504be0978b6c8403056c91687a683e704a44e54191931226dc4ee801b0252272c13582df020a08a40c889a104ba3b0c123896e83230c9c42b87af0f2a0a140ba896e82730c9c3ca92250e6104be5e08aa117962e1c07f81110d2a1d6c09c4129803604a41988f71025e26244db896f02ea1304235826506620d3c1bb93b302b6122c3788229064e28844a98a0713f6287432d828b0f261e643cd90990f0a1f6c60d83d31f2e02b4204840b056a071c0f9412f803604a41988f71131226dc132896f020a07ac11d89a08253277400d812908d604bc58e825d03220d04580832105ce0d843dd932d14a107ae11482e2825f006c094812f0323058405f884d0a2504be00d812908d6058405f884d12de091c097412993ba2624156841f0036458c4db81eb04020644094420189d217c4384863f020a08a436d8ec283d7107c8b181eb02534cac42b812883d7435c00d87af0f2a1fac0c884e90be21c24114864f05164ef40ba838908ca2b920c8c41f12de05d43d787950f06435c0828229134227ec10081c903d6103c20881911db9107e123823d156d0ab615683ff82c2446c510436196022c6c2ff8b18833b03040ce42ad943a0d0486b816106d21eb44319141055a232458c42ad82c226843898237847a2324097401b8036286a113c3f926c107660618426811f19a429b401b811e056c00d41c19fbe3c447b0408f9312254c0b081d9011e09641a88add044d023e0e0808f1442272c8cf87650f162684156896e844f023c11b8a1d1062272a047c16103b2023c091c2590ea1023e0b081d9038208dc1b0826f05ae023c091871d044d048e128929f212e048a113c4f7134228440e486111c82089a165c10910d60b2c3c592f086c305840ec823704de0b5c04783611439023e198808e86c30b5c137834f253e3a3441c89a1047e13dc4d089fb1422072430885d5246a089c46d89ec846f070451041d9844605820e0d21b0037006c4ee412f9442284464d8a1c8037247400d93a113f504a61a08b4c82472f2c8e08b48812b030c8d1403b8bca17dc20f401b9436262400d83230baa092c094803b260e04bc51089cb0182141c1b3878f0f5a1ebc50887d70d7226841ae8a07012a0ebc0e0842f07fe119a04ac4df1926048c06089ed012a0fd421b8fc6838312741d7808710321b541f8412f864628844a992cf1395025621d88ee80fb1eb42599304807704bc1ac8129003610043788361017e213401d833504de19b416c81d90e221ca425c81588077092c2ea8323114628844db8a1106824cac27992c10f5a1ebc3d9860b0c1e218c3c187950efe1c64345896f040200ec0ba80fd01f6025496e81c7046e064c0e081c300fa16543994361864609a64d08a2110fa13cc407412f8252006c815812f04de0b6451089530c1a4ee41ab92d0825f40ac12585d50646) (ReplayFast.packedGroup 6 0x255a0bfc4ed02fe279419082e311120c4626c8a0e82ff11a4188834b02fe056426c85ff13b105fe276851102fe20542eb89e086230c444cb43ff802e003a1cfc09f0f2102ce7a980b2871f04e48b0422589c20e3a073c0a301cd02e605e822480cf09f4033409f813e02e215ec2bd0d590276270864a8137106c38f401d8dea0072001c09d0006026a1c0c5db0fa50dae1e781bd0e950d861938175240d0d762e98bbc868f435417f873e83eb49240fa431d84d64a9c66d43118076267c2ff89a485c70cf41a089a8842308f4120895c83a3074410842cb831244fa102c69304090ad657c82b285632c8458b42af97ba2762156d1a524e50a966f392e31ef10a7e26e8a28834306842fd4299a13623ea146c27d00ce073c285828d02460582146c50b039e058413e806704b20e7a0dacbf1036a24445f84269878e4152129c6d9053908de0208a34844349fc2f4933920010806188830325ad07ee9b68d4a828301047aa40e784aa074c19987ca80cf019c110803b039e003c0fd814101ce08840e7803b00ce07ec100841922c6003c0a0823727562024431895b23822552100c00f0442073c01d806703f6050416e921b04d20804129832d111e0c2c5e9425389ba4eac405909d08d204b42858d53149629ec9ce93a90c9e19fc129426994f2062c553420184d208dc2cf895a83f7003c0fd834918f604743b3886d09b24d6c9d9921b0402283a134ca7503162a8a0fdc00f03f64ecc11b93ab1012218c90d89572426256a0fdd21b04b607ea129c6e30dca16c425040e7a6b60472038c7ad113d019e03881cf0442019c073921b0296254400780a70bea285c50c8e7f118209261cc880881cf00ec110807100ce073c0a589512436094c132832d130e227450b8a1901ce285416e930f025a27240888f2880cf073c110807100ce09244a8825304be4eec3a889c8849330d40074067839e00ec110807112a2003c27882691426261c50b80670492217a134c349028228545098987039208fc90d8a191062184429d89c905963ada077d1f51f6901c60778221051a00ec1a48071276609a2146c03b245a01c40a7ce41069213c40a788f10ece13644368a0f24622822134d35b0381039e19580e681df088401d81cf01de09a413280710cce0a2631d863d0b5605b2134c88d00e2050411b81fb92b6167c4aa40ef844200ec0e7895700e203bc90d826912b613bc2d481fb12820cac43c894e84d301c49d98237154e497c20c8a7881df25541348071046e255c2cf895b06aa1404144859f12b61454077893e851310fc2d4894a84d309a403884e90de213fc1fc8427170602f405091d90bfa2502134d22d12aa0724038823f084e02b44ad84ef214107d61fc8f5d0a0a459462880bd085a1a5c422826881cf0724375834909e204fc28881f524be31c48ae840710121a0c34086130bb21e943fe80e704d909a60b6863484b713644a7425389ba285a11bc4dd09b22a42054c0a701720fe48999273004a0ed4054422d814e0832114c4d91411089627f923a83d713644ce414ba76612b201dc993039e00ec11084ad028208944a182dd02961374278851103d6202416e834f0951052e2788b51029642644838b2d069e1532112c4ad0282458c0f5c943134e2b844ca403b839e00ec11041c19c8223c201dc9a5128600ec0e0834f04de0b5c278899d135224dc3b641c1932a20c44d4403b895a250c285803b09e207049dd89a7132a07ac17488f703ea1acc4cf403b865a30d4916870f0532128c7a2811302222ca401d82b8829720240a541c189ba0702110c1cf124508464bc824b134507ae0f589a483ab0754007420f822e1a2423942058d0a273a100c34b0a76450451140e581ca08820fdc0a70bea4dc40b841eb90f226720eec245048225c20eac509273d074611e836a839f4e8400741c189b22d120d1c4dd137905fe3428c7082b31364505414b8eda2d120a0c4e90e5504e605385f5107a05c2094c5930c1e18ba092c8e5213e157c31b4119a41a3c4431b411583823d842c887551b8e4a2205dc26b032a336c08c92be816b0c048d440919bda3802019c1351dd5006e04380850049004600d8c35003602ec18d80bb02b604a400d80bb01220044863814b139602d44d0896f032a00cc8e18fb5242a3b22019c72b0972315c336814b04fa0cdc1018125053e00cc18481148253006c04880bb0022052c8c181a3218e272c62b80b50cda09f44d0896f032a3ef47da80338406081436181df0df23f547288f5f0aa600cc0bf87711086198c3208fd70dae3f3a092cfbd271204560d1807502b1004600d8c37002102ae0518cfa802302ec00882e50156272c09481391f7a140c0d592410346341403a84970016379c95089308157446c05d4011816a024400d928d0176050419b86f104de0d6473e8457022a19a40558011109a049406a80d1059e0a5493e415981aa056208ac0bb00360244946826f066e0d643788cdf03aa02d438581f903f63f8414f896f022a0afc0ce411586b22fc46e18c39007e045209cc6bb1786128c81141299b02272a08ac4250bf502ee048801b0de2058412f811503a6094c1a880ba822b006c0b0825f0272024409490c718ae152c18e82dd1026081c0968a731e3e38d478b8745022904a6048813902c2073c00d825f070204a20e7c01b251a))) (q (q (ReplayFast.packedGroup 6 0x3c4e1929f1392272c3d687af0ed618ac3f589c5076e0ed43298fc713560ff430f4311801e272c94f89c909f2139c37489cd017245bc8dc89c512fa12644e3823d10ae270c97587ad0f5e0e2c056862b0fd60f4c21983b513560ff447e4061828e0d8c0b0806112fa215c3d687b121321cec9cb89c9063a274418882f1139e2b5c4e2431d89ce0d1c2b389cd093612644e389cf1386165c49786cd0b8226aa030c307132a051c1b18161063a274419b916f008e273461a85cb048a27140308567139e0db43d687b321321cf49cb9235139212644e1431d8622273c19292791aca1ebc4e4909d093620cc65b89cd162a2712188c33f217a271a183c14706c60d4c0b042fd92b64e5c50c42f99dba3ba41e08ee285ef041408f84a485c71cbc02688b6853f139c28e428da4d643d212dcf0f1e2e06cc6d64249864a0904977422789ce12fa10ec35f1eb507ae17f87c883ab01b41dd41c188523a220ddc7350fc9068e00789ec831742f44f4417f9d021eb2048c09102fe417c1e6903e82ff0f449a4415982b22ba432c8aba82b3195c32d8abe829713ec26a40678682450201dc4f30b4d005e2e985d1160d003e1468067002e052c01d800e8297019c4dc8159135a052c0ad89448297019c0a581a3071e26fc286817e82b3019c0a589bd071e26fc2f6824d12c1052e033800f002e052c4dc803b807607644da414b80ce052c4d6815b00ce052c4d6894502b205fe4da838f00ce26fc1a6800f05f207020acc01704b2019c1c789bf0316075499989aa8297019c00b800f02fe25ec1c789bf06824ee43d680c31d1642644a28c7b084e26d2033c06702b2052c0dd801703d6062c00781d9043907ae0ad8946837706ec00780171d16096a0ddc00f002e13bc28888150f6e4c44745894882b3052c0078017071e089a0a5c067029605649ad93bb0a1a0bdc4e44159801e13a400b817f0296019c5418351066209640ac81051ee20ddc386837b0db63e7c7ff8ef120f606ec071415989e20e3c12481eb05ee13644e3883102b109268ac929f139d08a611489c915a2276a114d15911f227020f5c9c9119622020a5c06702960e3c4e98ae11459052e00b800f02fe13c409f838f13a6264413593bb120e0d140888327095e1d8c3b382fd120a1e840e389e505560d4412c819317bd019e033814b03d6056c269895883d7005c0a5825900ce07ac277824900ce051c0f5814b04520c749ad82f68453005c12c84ef0452092616d82f510124d6c28842298a1a4a7c14f414b80ce07ac277935b02961442033c017001e05fc033825927664ccc114815b129e25044ab895501fe196c3f6893e8453019c00b8259001e4ecc1988249020a13a40bf81eb24020b8c17b84d9045226149a8896a85ef0d340e0800e85c7261c13d8a1325ea25b2033c24903d613bc00b8923265a276c1a08a0500ce276a124c01703d6092412c933305c6056c1ff895685c7143494f81588493003c00b8e8b071e0b8c5c888f904b507ae0f5838f002e003c0bf8991141e047412489e504b24ecc9998a271456196c3f6897684930e3c1888017001e05fc4c88327060e089e745895a83d70e3c50784031459073e1fc919c829f0dec168414b902a1edc9888406823b03fc5074017839e005a033c4d91725005e00b8943002e019c30a811d002e019c12d834b09de25145c9859f1292052c4aa411d802e0e3c4ad4017802e04740f5834d029e003c0e0899e829f07ac47b411d802e0e3c4d44017823a005c03384dd0a1a13c4007814f136609244da414f89ba14342788403140a13fc1cc8740823b005c033838f137e100c507401780ce04740a7800f007613c400b8a0d0492285a00bc349001e17c49d9803b0172005c113827b140a26d44ed8a1507120bda0a7c11d0692102420c800f071e053a20cca13089e2812204c50d02261974114411d871e0d240078311023a23c47208a188297052c4ac42498eda13fc1244311871e0c42203c9e3080627621c7c1cf071d0ffe20c894e871f486c491431d942e285442c8950840b081446541db827e0c72097c1db0c76155c31e403181a200c205cc4e90de24be41fc80b9025d02ee1a480ba85d303fc4ec4205840a28ac34489d282ff029c2fe83370b9d00ee203817f039e13b41c784dd0a22202c84e83ff051a102447b811d05d200ec380825d0b9618ea204d21b14d1101e0bf81cf09da0e3c26e851110124264146939712890e3e1ff838f02fe0a344de43ff82fe073c1468945137e143417cc4d9136507564a289bf253e26ea0bfc17f0652137427685111016427438085cb17e6248c88d817f0652137427685111016427438085cb101a1d64404909905f22fa40ea82e304ca0ffc88a840712b627d44bb811326ed101e286894e87ff255c1288a2a85c710742768511102a1edc2869311129107560ad817f09ba13b428888150f6e2fa40078e8b03aa279417193ac83ab4c444ec417f82fe0e3c0ea895911f2486c4f141d583aa05fa1c7c00f276622fa0bfc00f02fe0e3c0a58a2d02b625641a6935b11ed05fe0bf800f11f20ffc9d08958871f09f44f18c3512fe04144ec838f087225920bfc40902fe106c203841d93ca23e44ad441b9d16003a20cc4ed0eda136432d91cd08c505fe0bf8409829628a4516929f0c2d101e203929f11f22782203c9490bfe) (ReplayFast.packedGroup 6 0x427458a89a68893257c19e85e312e905ce4b48bd105da05cc1b287ad0f66218c3bf84490386266c0ca89c50f82280c918894c8893164426c861b08911366838862121150a460fb831d02ba07fc12f8203008e142c06e89e312ca0a4424f89d50102275c2e8843b1c090a46285825f13ae142c409820301b621020fbc1f701aa331c18e41f781aa098c26c81f70aba112a0fbc25501ba0c7428584d926fa2aa411c825f02ba07fc1018047093213b440981f701b62fb417382e5052216644f0889f0f5a1ebc431909d0a490a46148852c8a4b27fc93b8b150a0a2d3c5529231179d13b6276896489b30c74285881302ba07fc12f8203008e037406a826304aa08e42dd852512ca246426c45258b762464292929517d91496173829105ca14942cc852d8a2a35f415d88aa8a4b27fc5c68bb109ba2a1a28acf491c3604d477a4513878a3832288d1e5058914367cb866f266e3722134c3d104d1142e18e844f81aa32f218ec31d04be4e840b0431d84c6095412f800f047210741b687af213a125c19e844f1a8e0c7499444dd864a1372284c3330b8d1416172855105cd134e17f8f64851f21d48bc41e189a60784147893887670edc1d984a48a0712041eb8c128a03044c4ed44f19b4236941e58da689b3136456944ed92da25d4276893e89df3a2499a44ed864a35a2274c56d02222a2a14bc2970da20b9226ecac10f7913665668a3715aa21c404e44d383c2134c1e683bf1bf9134e6f783c7205d112684590870c4e41ca152c2a524de06ba21ac3370bce2dd2214c9df1446284c0b4c6c3085205a400784350ebe11220b4c42909a62734511816912a9134e2148a2312aa0cfc9cb876710da45048f68a2688bf26e407f8a0888530574114436b8d0a0a2e1a08efa821f03fc32d833f064213dc9889113117a1ebc3d88921100a1a0c08787950e7600bc145892f0aaa0daa183c4e7115d08fe11f8429048a117a11fc23f04960c1a267d0032682400220fc15d034508469ac8824828f01c44a0815d083d040624c831680e3107c038815f12fd01c64c2841f028e2634108899100e225ec14088f9131e261c05cc4e7088901c605c898b09ee107c8fd8cf510fa04044bc897d06ae0b64137895d1d1a01c2108c147131a02e44c5833f083e13f490584d312fa261c24d924d12f2074403e897b23f6263c270891f0ba232dc257407d82220db403e93d0828f0cfc0a3867f09b2264410884cf130d136619f841f0322261c26c897b020a0c8407f89211de2201424c8eed079a260226cc41f067e42f44c784e7066a1c3432780b91316257426ac5990ede227a0a3c41f067e42f44c784e70d8620a44c38147132213dc88984d52441051e19f898d130a42f44c78363223225f408884cf0cfe13640a384c7090a25ec08282e101fe3aa226cc4d91606074226cc41f09ce124c45c84d58c9e22bc4bd44cf883e13e438f4211883e20a4471867f192e25f205cc0b9028f2614267897f067e107c0a384f90422263485e829f131d08460a384cf12fe107c22284bb09ae139c4c78cf5042249244c84211883e13e427b8281092204044bd885512fa0b6487a86a724d5051e267897f067e107c4c3939710521d843b1867f0fd642743fb814722ca26440f9897d042247ec4bd846f81fe1f82108c98f19ea138411286ff12f6193c2374147899e25fc4c393970ec2427420f898d032231544c88567131d02e64c2841f099e25fc19f80b9130e20a433f9165132206444c6849f1302044c267897f272e1d8c3ac813b0102257205cc41f0a36051c267897f067e126c24c898d130242f44c780b913060e2c490897b08260cd44bc80470e1a177c2f593590cd205ac1da842306ba035406882111bad134e20f84fd241625f41a284f5272e42643d68899131e47ec4bd8881265619fc10e81d0899f057c20f44c189c2100a25fc3ff04521e5c20344b584b20d1a259c52725750df627286be86bb01ec5dc83c7079a40c2158c2b106fa17541ae437d86fa2eea257c9830ba628021c6c98b071a27f2256c113022e29d205bc0b718c512a67b786fa893b111c20f834705e2107224bc44708120d1c1148d470e9111ce94e9174869715ac5f586250c5a421218ec31d0ba20d2a225d2850b6910861809270845b029c2108eb5045906861e6844a80230d5c35a81a0801f003c00841e7801e079a225c00f0895088e007822288d7003c8154465801e4cfa231c00f14dd117e0078afa88af003c531444f801e2d2a221c00f088511260078bc8888f003c50f4441801e112221fc00f139510f60078a108873003c4a94437801e29fa21ac00f153910be0078a508853003c5844427801e28fa20fc00f1311107600789dc8837003c5104419801e228a204c00f13f5101e00789b68807003c50343ff801e28721e9c00f15e10e3e007896e86ef003c223435f801e11021a5c00f16790d1e00789a0863b003c5a34307801e2cc2114c00f1435018600789cb02be057411489c1128e0c1c03089948623382c06e8ff88453003c4e989cb02be05744a38311045227244d5929f23f6273a188c00f139613e414f800f1396274c24d89c7001e272c0af89c1139e05744a38311132a030c94f89c909f2139c28e800f128e4a7c4e489cb09ce0d041b18499063a4eb493c89ab063e0c8c023870d12fa0c9e2fc8720863b)) (q (ReplayFast.packedGroup 6 0xd4c4cc8291249227aa148cd690482259a133c1a313ea099c134c15d1295099e37c90b1259d0966335847e815f0d0405741f7a1e607dc2c6858b055907de865918b04b20fc40fb82bf083e04b212cd18b057e48148f88821025a17bc0a180f5063605741f581af001e08a412e90db0c720c640c38155056507de8c582bf077a17bc0ac41eda436106a0cac43f032a0d1a0d9c345027e1e940e392f283330cac0bc85d903d9056682682690a2637ea097c15903322bca092c4e90ada2dea011c15f0045046629586b68047099c0ad84390232106c0d880230cfe327c091c867213a0a4208cc1b10046048c350812f11d60464162838e8233096409788eb00461a840d8800f0246049408c838f028e101c1ff8175242104be1a8825900461ac435586f3056e06cc1ba830d025d06ce01182c103660964350812305820e3c0fb8755036a16ec1f48c18858b12fc0a341b386a209642de4005800a234c0d988dc8047057c0078023088d0886273800e83ef088478880d983ee370c0d680d883331be40ac8ae70cbe2af2011c15f058a008c8f5841b05b60ffc0ad8439253e104c21e4023858a0b6c1ff8123080e0e3c12c8357097e056c0a3843903a60cbc57c8023083616f41ca81991a8d0b16091815f080e057c162802308350b1612c815f02b610e4007844705ea2154148ccab0805099e091840684c72d5c98b812a829713941fc814a84bf0184133425785d226b2109cf29202e404c72c8f791bce018c109425593e627544f4828113e908fe1cd93590ded08d61ae8bb91bee0efc6ff420ba01640541e18ddc8307003c22380c1109a060c203843f06e6100a101c1af0451060e0d78229018208d48dd884d02b62f9c1018667030616ac1da86a30b1d060e04f80610666030422c82c70306082c055830b08cd080e030834704060b9474c4235835e08a411a80c1109a12541a3423582b60854007822da742127420441f9801e07e4223420385ca3ef20fcc14705e24e8420441f792163ed2057c323015e0da20d7c15b083a07e41a381b103ee0cf42e9815b03f206bc11f84c1123d07de0a381af835e003c30c81f703f20d1c19e8496835f056c20e81b1064a07e41a3824521d21ebc84e80c10a0e06bc20185cb1a9d07e618d814703ee2c0c05f81b108360d048c292931a8d07de0ad841c8363003c22341af80c2029c33b80df159e0f6c1164173820a0b9c769407d8672211c61740618362142c18e815d04aa097c11c806100fa25944b4895f12ea24fc1a485e280fb01840d8807d0a160c740ae80dd01aa036c131825504be08e40d78173132e275c4f18949069204fc27d81f70f82492416289c1025a276c4ec8195022238cc63d84f5089a3c4c3b08405124d07de0fb89e482e707e4101817309ba269c37492491459080e24d894d13361ba450182350d3e304435784d3103221940c641f983f225344fc8bd11ad107e60fc817382e6250a0fcc33f09ba269c50b86e918f6044c6b48a2d0ec60bac3e087a104ae27420d7c061036201f4285831d02ba037406a826304aa08e40d7836d0f5a1ebc84c909d03f207fc58a8959272e285a0ffc94d272e27e20fcc36d0f621cec3d7909d03f22c5417689ff013a27da0fcc9a712b228a43748599145a1b2c33f81f9093230442dd818c83f320644f985bb1ed506be03081b10a16097c4eb89e313c217442718599055e12a2059c96512be24fc374897680c30cdc18e84e70362057412a825f04721c34030896512be24fc27d851d016625cc8fd849b12c225ac237896c8167193c24986e90cfe0e0c4bb4061866e0c74273870d0c9e057412f804703f206c428580dd04c6018427c851d093612642dd80b3035e13544ff8a0b13e202042cd81fe835f275c4f089d913aa16645864061866e0c74273870d0c9e06c40ae825504be018410181af132e276c4f0834918f6166494f876313ca1cec9a286c90d1227020d7c25f063a05740d8833709ce1c3432780610406011c2e5813303f201f406e825504720a444cf86e9143213ec9a28505058a06ba148c33f14b231ea101c94909aa255a030c337063a139c386864f02ba097c0d8850b04aa08e48fd822700c225244a6894312a225144a7833d0c0603fc26f92090f5d0186030899713ae26b44ed89d906924c7a030c061133e1ba46288a1880c30cfc63d84f5022635a43b182eb06421e843fb8993136642dc37482570cfe26fc87880608363142c18e815d01ba098c12f82390362139c19b895513be011c0fc82030852284c8fd8d69064226e2101c97113fa13e428e8a090936126451189ef0b7602cc040859d03ff0e2c6f741b184c60c740ae89550472097c12a8263063a142c4d189fd00fa037406a8349144a25c44ef8325049235a43d98a130fa213e44b88a09013a288c24d851d103e237c1d28aa913de02041c58dcb07aa06c46df407d863a097c12a826301b603740ae850b040607fc03e89df008e08e4532829113fa204c420429190262554512832505220274511849b1ad2284a148c3251ad22efc24d84990b7624645d541f78c22174475b862f0226166c4ea810113b5075e813901b081e395a0b9c33d0bc6256203ec1ff0406142c18e815d04aa097c11c804703ee0a440b9844909b20cf42f189590dd228b43e089d103ae01f44de818306e20e0a26cc89f0f5e) (ReplayFast.packedGroup 6 0xee40d84201801e45bc04f81090bf20e7c27d82210a3a0cdc38681570037006c1db82110361055e007916f02be10a2081c1030212080203ac07100ea20ac0ab420b884610c429e82788403018457c81fd0bf2179c00784fb22de088419b851d0e1a057406b80cd040201c41058211036201d41da88fd08bd08465f2883684170054105882b0861082e007815f22de01840d888350e5a084413a827105be082a108c061001e45bc07b88cf025a0aec105d28912e10806007822122de057c2d2889b0851079e2fc800f22de112a081c5e7001e088408180cd03ce041494288fc83cf13ec092c51d024a1292081c0f90212003c27d82210de2040c5c183f5001e30d48b789fd0b96282404980d70b4a01c420a87d90eb2201c4b84109986a04242fc83a283c33ee47dd86231f55042619b800f186a3c0c34d4047801e13ec61a8061001a002c051815d0256011c1088499234a10b2023c00f013e0034005813b021205740af916f04421b0c19b80470e1a17e492e85b3086203440d841658016003410f413b8036087a084c00f066e01840518181084245bc08486c300e2078403d82370c9e04ec3ae884f1f46003c8b7833700c2028c0c082090616211c0b28a268037006c2d24165801e45bc08486c303c201ec0ae816512a9078603885bb03c105b60389179046905662b0913080030d7c0f387df00021de204ac4fb012904be30480e3025e3b5a0aacddb1e4204d476640c9980205b2062c20b24aa37641e39008814b05740c180a5192502060408070817f0fc40ac8070814b03240ae80a5094206bc11484a30b6205540ad825d001e02fc08d8e8b236a18e486d80c508664b2497b838f0f8a14dc0a082bf04021074203881b028d03260ae81af0452097406440a582ba06bc114902503ee02920d8c3ef03c201c20d2c38b00e1068e23b84b108e902ae03080aa8317420483d86c5210505fe25d93c0816b0e6c9ac825880eb13c403a8edd07a23b8203ac3cf079a3ba2009c6f90362139c8dc86f900ea06c48fd84e700260dec19882de80271be403a81b1093e02e40ae812d22de47ec2738013219e3c1c386823f0db218f4132825d241a05bc05a80dd01b63dd40d5818b02fe1504290823c82df1be40d88125a3f6041205ac6f90362057409680e3016a0de40d140b5824a3aa2009c6f900ea06c424f80b902ba04b48b791fb063e0cc408280130c6a18f42f893590e0e08e412e86e32482483406e8f7501b6068c15640138df201d40d891fb020a0cc418182ff093e02e40ae812d22de16bc2d58f110db2231423f839b0c6634940d2816f002602d20d1c0e3047a068c51981171479068e0898111158502d605a8559145e085c0d180e31c56102c76541a3848e1484089811116e2068c5ac40b5824a3c5c77e8ea9016a3c3a0b7c6f903621b4c18086d90b5611fc0b7864d0986132c05c88450859091e77e81ad1e1d08f65ea8eac842f3b3c7cb8fb7016b06b40714075847a17ac2ef8217001e139c1238267016a16ac36c86df02de1c3413b82ff059a0b3c03a8262816b08f400785f104ce127c9ac86290be6483405c848b048e139c8b1863d0472097405a810910ea45e413481e105220dec18f82c112920a34040816513c90b066178365051a1ec40408d3a855b275c4a68d6913f10a465548f75051b24fc07189650fc225b2134c00f04ce127c03840b5847a003c31e825d0bd6177c10b84e704ce02d455485f1093e4d64038818b81ba07820a7c18b05f102d605a814e84cf233400740f395520b44166807701e604aa123c15d001d08f631d825d001e088423f90cf0c6a1b6c36c86cf06020bfc1c2418b83163b941df8ee083170f140c541a3828e26544e289c7047a0e2c07f8ec483170f2c76d417f97162e845ae8a8108de2e8a0b9c47f001d01c620f894b031627cc0d1817f13ea13f488589d504ce05cc4f7916f00e2217411e899882e7062c4f981a3221627540b989f1049609144c085c3133105fe20f894b031627cc0d1817313e247ec4d7834d04ce0a344ea82691386091c4f786e904964eb44cc817f130109a60c589f3034605cc4f891fb135e0a344ea8321083e4b3c4a542678346099c20f894b031627cc0d1817313e247ec4d783211ad202e44f54173834609a40b989eb05224a7c4fa41738346057c14889f5083e252c16089ef055a13dc09f81a309f21bb4361818b13e627541b692eb0f5a02b484c886325aa327c084867f0ed6224c21989e912ce16ec4f383f507fa166426a84df0f52187c22d81728583107c4a582ad052227d40c589f30346186414689d525d602b44f4810f135e0ade3388306855b068c1338247278e27ba123c18b13e6068c8b78147048e259a148c1a304d2068c88589d50d860cfc14889af06424eb447c87ad13d61e7c88c89c305c209ac08888a51a1e19fc3c4821d13310a460c589f30346442c4ea830723da0d4c32789e91386266447189eb098e27bc12284930cfe2362146c15f0345062e0d1818b04cf057c4ea418b831627ac37c90b103463594134425589e60daa0c5c1a3031627c424d826713861a9c0ae894b09f20a444fa83630df2111412a84bb09ae26bc24882d910aa0a320c5c29113ea0d040c542918346099c4e187c113e205744a5833f0315099e133833b0df242c420f8291031627c2148c94b0346)))) (q (q (q (ReplayFast.packedGroup 6 0x85c0338219026623cc2cc81290cca143c3d687af0c5e071c43181670f06182c96e87a525b6327c0bc8643081a10143fe87a901d609b210ccd6512d9019e1a08839107e218c3db80670431085e11c823706821754191823d102e085a11ec101035d085e04d8216846f0d042ea8323014a08e449f88f301861ecc28b873d12a23ae410f42358f5a4bba10fc09b043d07e611c85e2835f003c22381af0452099420e81af045209741a3823500c207e211ac1af166608a20d7c061035e089e2e98146835f01840a38227035e08d41a48438846b089c0308213046a100c2708701083a06bc90d885510c608dc9018611083508de213923107a508d6113840309c2018419e8234844f06bc20184e100c208e425a822708ae06bc21785d3086e247c581846a844f018420184e1044e0cfc11ad185028d089e25a841c843f01c4318421782c618c2109c32b028d08461918d6883d70c2c97681ea8417090404e4083877a020a104c3bd0b45081e1de844284070ef42204201877a0e4a0fec3bd0751079e1de83a683c30ef41af40718b3601c20eec3cf00e1076e1e6807083a70f2c038407f80fe01c20e0c3c900e106a61e3807083430f140384185878201c20c0c3bf00e105b61e8807082d7167403841638b2e01c20abc34503b500061e28000829f1b6c239413b805e0682092c85d0a21047e11088fc823b0c1c0074103908e003a07ac06115f103168fd800e80131ba400492ea816710f40ae895081470d1c120841c8123057410140658696133a028c48709120aca027c1c10775011e032816280832404792403f9bca3c9c09a8ed4803702441f98070802b003c0238105002a0a54183401580c2003c00a80a3008e45bc0af801b0d860104082804d007e10d4210800b001a027c45880c5076204ec80f82a50425012e22f8257049a038a023c061002a011c021800f186a006c361833702ba13ec110823f0a3a0f8c24c887502ae49f428a862d0c4641ca023c00f066e018400a80a322de057c00d86c300820824185820d0bf210d421080b30016001c27d822100a2021c06282e705ca08dc0b5851d01a2129439682bd076a0a4c02385fa8083057404f81810082012c0c2804f05ce040c07a810980e216ec0484103801600342bb8de7027621d4241835d00e1006e19b80150166006a07ac3f307da16d2062c0710b76407c80983cb205102ce051806101ce42fc0e992ed0b7d006e007801502ba13ec11083370036010402580b301720a7c1bd88750aed02ce00a801b186a204c0c08061001e028c0af89ff05ce1564007916f016607744d2401b80c2003c00a80a302ba45bc19b82090616211c059801b134a288c4ab86e91455006e19b8061002a028c104830b0842003c0ae800b09f608848fd918101720a7c1bd801b0db221d4150887f01c502ce00784fb02be45bc1108061066e27844b289df132e0a7c1bd82431fc1026e21d8070803747ec14f837b2695005600788cd00c2005400d80df01360f7c218409b80c2005400d80df001e13ec8b78221066e026c601851d0e1a084472684308137003c27d829f0166088419b800f002a018400d90cf0bf201c406f8109013e30d48b784a501ea04140628105013503d6110801b0166129419b870d064e433a062c06d04160092059c00f002a018400d8071186a037c084916f23f604148b8809b829e0b2422f843b16c9006e0308af90212003c27d8c3504420cdc37880bd073e0344062801b23f6460405c829f093e0dec08286d900e201d40d882c9085610ec07a8aca803703441cf806115f2042411083370de2006c0d8842b08a6115404d83b111da433a04dc071094a024200dc3370442003c38684fb0036160c38f8587018a0344061806102ba057c05980d91276305202dc23500e1006e00a80611806031400780d1073e030c0ae810909f6057c8b78221066e2ad42d9853908aa169438688fd0136193c00d805b04ae09ec382899311f2250a00dc00f02be040c00d89db1292279403ec19113b1006e007807d0035040e50a89e10fc2255a062c00f01a202f408484fb22de03148fd80b9053e127c082845f00e9031600780d1073e018457c810909f6057c11083370de21474386810302ae16940e080c504e20a540b6923c8207003c61a916f13fa005408481a881ef429c010401584420cdc00a90ce80b704744df401b8036250c4a887e912b5006e9a689b5133e1b9c50c4015802a17e42f3800f09f6088419b870d019a041447e8669250a108c0924015840e040c0fe810901ae033400a801a803b24640384015802a003c19b82210e1a13ec28e8061003a016c8fd86d90dba126c24f81b100ea20d494480e280b7003c0af833724ba016c25281e725a5016e138811f052d0076007815d066e088438684fb0a3a018457c85f90bce45bc47688fd044e191c324801d01ee016c24c8211090606c202dc6470c9203dc0308af9066e1bc4252812d03ce016c15d928901c6078473a8ed31d963b0c1c88ece8037088400780cd01ae0cdc38684fb0a3a17e404f916f020e006c10b82270401085e1dc84308403179c19b82210e1a080400784fb0a3a17e48b783b324ba16d40d84201801e13ec110851d23f623f494284a4818b01c425282f703820b8406241038212003c27d8221066e040c083851d0e1a035c10082270db2) (ReplayFast.packedGroup 6 0x3746db8f3d027205b40d4874721f23cd209ccf2f01ba3cf40ed8db6824f08e403082190176049c09c82131ad2051c4d68965042e2762093c127028202ec10c8257069a4d32093c14108d204840d780bb022603d410c81490f8204b40828257024d05260a0821913c9050605d80610472046e9cb80c1023504e64f187231ad102ee0908139028211a407a81af12b205244ad87c1025a251c08280bb022e049a0a4c21901ea25240d784e700c203041a0889b01762014040893e828304e407a806112aa051c4a285d30e06253a09cc0f50432252409080c501ea08640d78139028209bc3e08149064a25544ad84f3029e253412f8341035e08e41ab83670f5a218c27d822b0cf5053e1a081f8829303d44ac414181ea04e4234812d0277354c4a3413985b204e407a8061129e13844aa8147122e251a09cc0f5018a2562093ceaf0e363aa2090c0f512ae0484091c21913c104869cb90990f5a048403088fb028d048610c806104722e741088b1e8237426411a4115889e06ba084c109030206a46fb41099bfe076c818410783a6077470340fda03a378c0ed900e81f714cc29381890cf103d60ae81ae81df36747338e7102763972063c38d028e17542574017843201844f180171616174c1c089fc81830c8c0a340bb929e03fc4a240a585924d641cb839b0a4e029405d845f21f218d205dc09b1c1604d40e08f3f20ca4e9482940aba0c241449d28f3c814b0e5c7a9935921f20b2404f808101c5028e7349077081e417a04fc1791c290246700819f1c1d0156821906503b6384a01bc221001e139428d805505b200dc048806d161e46fc06b80dd20ca410c7cf8fff1cda074c0f1840b20f6260c0a785088123006c08485850c3216e42ab8e1320ca410c09d907c80ab003c88c851b02be139411084b9097643e41cd85690d4a1cbc1cb936f0aca02fc16c8055031a432c8aa405580aa062c16188d480ab2b7c5798af5156202bc5644037897212ec8a9848c801f008c20e800f088e0c9402a843f221200dc3d681830182218c3f9843d193a045c20d8c6d086219fc1d281a280ab008c0b08055028e027c0078447035e008c20e80a506b203040488347033a0cf4090811b084a041c0a08171041a351c2e5838f0146247a02ac023001e077c01b80a5045900de0b08023804610fc00781af088e00dc0a380ab068e029421c80bb07fe0444418841b018e0d1484c879f029202b48f58055046102ee05583470176101c1a881af15b902ee0558347014a10e4581841b09ee008c21f826b01560d1c0528439068a11941a8800f088e00dc10981470dd606bc20c81111102445c0d987610ec61e4c39887a1039a072c155857f071e09ac0ba8361032e0a1432a80fd01f61cd2055c023087e02ac203826b006e051c1a1800f088e1bac05d83ff02b6119421c932110ce3dfc0f640bb8156101c0078447006e084c0a386eb004610fc05d815b087102ee13581c9068604fc0ab9321087a1d84924919f083502ae0d780bb07fe2b741aa841b061202ec1ff82dd02b610e41968037028e07240078447042606bc011843f243a0a9c21e88550156199c8ff82290512102205dc15b087200dc0a381c9001e111c1098023087e02ec1aa841b054e031e42a92a3080502ee0ad8439042a00dc0a381af004610fc1c78831032a08ec077841a806f056c01b8023049a10e202ac67f1a5100de19781af0046056c21c803700aa059c43982dd04520d1c32e8fb108350156011815b080e01541a380bb08360e3c21f8439006e467c8be8ae2817701541a38407004610fc924815b071e10f405d843880ab015420d82fb04450156011843f014a10e41a2803706a2101c13581af233e1d8c3d08ebd0555008e007805500460d1a02ac1af00aa1d442034055871e056c223805504520ca4063916307fe4b3420140c782b6111c02a82290872106c09192308157174c3c08855018e3ddc37e4055822a0ffc0558055028d02ae90d8439083613dc08a83ff00460d1c1a4834f01ea09bc16b929f1d1a10f442a8127098202aa093c11507fe195c20140ab813e1bec2e580ab024e0ae433f922081eb0e3c27b8349080e04e432c8d470fd21ee421e885510b64264431873b193e19fc26880f502a205ac3664115869e099456e84070faa051c16d8023068e0e3c0ba823b022909361ff843f106207b202ac0550812003c223832b02b610e40f6800f088e4a7c21e84ff08060e64956405580460d1c0e4800f088e056c21c921b083647fc42a909d0fce21dc2038b6902ea0e3a01bc43f022210e2002c00500aa00da123c4e501b603546598c8b0e2a1802121c5790c4a08f2097c105025d090633a811c82ff05fc27c82b326b108f611e81fc83cf017c10f81e6808f1604023423f8b0619148db93450d7908f689c8202846f074c7cb422580420aa4424421fa272081a10cc15f035d085e195817501fe197c3f8822482f3380c2078d9a81631f1c05885290f39059e130801f05ba09840b3815f02f20344441808900da10c20bcc38f0102377a0b3c32f04c22b7416e83090c7618f436c86d30b560a6c96b82c7254209ca094c4990999027650a809d140903ae46892ee80cf08e42ea83230682019c4b980eb043e132441f40eb818602944ab8eb91ad22852033c3410dda08e42ea832304fa0a8c11b813f09ee)) (q (ReplayFast.packedGroup 6 0x3a0b8c54f001d05ae2f0800e82d321ec0074167998e003a0b1c76b001d05862b3800e805300a4007415f997a003a0aecc87001d056e65b800e82af32cc0074151a302003a0a7d15b001d053627c800e8293126c007413d8932003a09dc4fb001d04e624f800e824f13f400741218a3a003a08ac51b001d040e272800e81fb062400a851e81eb4b1438f40ef8a32003a04ac095001d03ae2bc809c81b7036c0758e0903a63862075c1dd03b641aa06dd0451bea05b481d40d582ba003a063d0e1001d02be4848bda8157387483881a920b5027610f81fc811f0cfc14c814c811b13941f383e90a3a035c262879c810717240464067802618f2030c57f044900ce01980aa804f11f48cd402382be008a00bca7d02222dc2009c0c7002e03d40138951067e004c5098a0500c2051c0608219010606bc11c825f12da026c1b28a170f621bc43ac873b011e127c50a85990d9624bc33f89b5043a0cd450c820500ce03ac4fc408f894a0204062827b0279004e0638017004e020c0d7825d011e127c009809d12da267c50b8081049202bc3d887c10eb244944e4409d804e005c07a8950811f03d4013801712a2031c07a8027002e097445d8239010612940d78619142a281404e8a1709f603543da8a19021e26d408e90d108664a1404740af804e005c0308147022a28644fc80af142d031e01380170432276a03cc16d00f1009e0138083835e0354663405380a6020a05dd0f920ed026e270837e80f33bbc09a8f40806f15ec6344027822a06bc0308079006e181427381890932126c1658219005a009c09080dd05ce06c4241811d023e0a542e28e89181e02dc0b68102806f01e40138121035e126c24c821904ba18cc17282e7006e09bc06a80dd01b606c43a1848109062aa416a830f1d12171415b826f04ba18cc0d88aa905aa0ce4030912f0c0e158c9ab80f90136027e81e8e0b03ba41b204dc061031a02ec060880502da076c8234079824201e40d7849b043206bc86882e680f3037403c80270242026c0d7849b0932086406d82e52232027c4ec81a501de4124207903c813f036c07a806104720304063825d185e0d943d7909d013e06940a391ff12ea02046fb409f8472018406083650f5e427450684e3123e03bc8cc8411207901e606e81af013627f410c849904ba03d4030823900f2164406d89d705da051c060836512d21ecc040877f16ce071203cc1af093612644b489ff010203f2013c09b035e126487c83971d6a0e741cd800b0a4e009c4fe825d034e06344b44027835e12641cd93590242049c75a872f04fa149c2a1839d004e3d4c1cb90f90136018411c8139013e3e5c1888081026a05f43ba8823029201e4732813b20cd0526055813b1c6e120c72f413b83d2051a04fc1af0932027c0b68d9d081e387204fc1af0932027c0d481350276120c82c413b9c76103c7a34139835e1264776813902da38bc2078ef2827336542078da8826f369c0d08da2824f06bc24d821905cd048604d81af0936126409b90f9072e4dbc397839d07364d647a9800b0a4e159409381d70272377456581c1024104e60b68d97081e378a093c9fd04ba069c230897315b22ae407f865b1dad048e093812303b6074c6f04137835e126406e811a824f402c6ee81dd2035048e6ec816d2019048624190148137086430c809b04bd046e6f3901303b6407a081c07b0362120c07281351dc2076c77440e59e76076c796409b8c3206bc24d84990b76039404d81af093625cc24c81630c3216ec836409b835e126404d81d912d103960d7849901ba0392063c5bb01ba031c4b88081144603f60b58e1a818f037404d8071018e25ca038c08100e2380a072c08100e2386a063c6190b76026c0b1906c817708644b2407d9486145c523401780fa005c12e80f500c208e408a80bb0026046c0a3894d12860bc44ac40bb80c201f406082391ad208e4030821901ea01f423480bb268a04b4172813a8177255c05d895a80fb048408984f5035e086403e80c725aa1d8c3fb80d513b21ce41d5407d80fa031e090801704ba08640898997069227948b2867f1baa276203ec12102264b543b187f70eb21d843c1834d0dda13d409f801704ba086403081af047201f40918013093e278c109824f028e265c4b289d9039204540408199089a20a449381f3042e1cc44eb81370d1e1a2c1fb80e480fb048410c807c8177030428b401781ea08640638949018e03d405d8959002e01840a3837f09c2253a00bc169002d031e03082390236018405d821913c6084c00b86c308d210a44ec92cd12c902ee10c80bb018e279408180fc824303d410c894882074a7c00b40c781fa02ec00b821913b211343fc80c7138103f610c80bb01ea252205dc01701ea01840d78239018235a428b895b129e11341b687ad01761fcc255820f128e031e1ad810281771ebc3d887eb0e7607bc4a2811d23da193c47f8946802f031c06e8121035e005c24f8061024e031408a86050176044c23480f5027221d42ee839d01f9005e234812101ea049c05d8113018a005c08a80db0292177403086052042031e08a8121024e031403080c6829301843028e391e723d0c20782b113fa187475b41418dbe094a00bc121024e031403081af048e11a407a81af02421f0409680bb0226018409380c50c0a050400b8f4a8273) (ReplayFast.packedGroup 6 0xc601986df02720524016806b006205fc8368d5d1c16077481e80c90e8d05fe016813702461d1c0648c0f02da35f209bc1db0395048e6fb816d208d00c601986df0272052406e848f00da01940b280d7161e27f41068575028e00c40f281e31ce101ae01981390dbe01cc04880a4806701ac09c814900660fe409d867d02d500ce09c8033026e048a0b2c0d102bd04de06b8033018e01aa052c19f02fd01ae0b281cd02ca04e40198123027205240358835034a0b4409b8165014a03540e7801303aa03f403241cf895a2e040888a94839b01ac01981390292073209bc165027205240358033026d073616981228397074c70d4137826e048a0b2c139029201ac0b281a5827201ac0cad16d0031029609c814900d602940b2c82b1c9a460c2bb40a5814a04e40a0cf3f03a63d22052c0331e3d01ae0198139014a063c0ca86d3014a05240d280d5039601ac168805480d704e4019814900b624cc035814104f605920e5c6d30066072a0d2c149039a04e450281a513f1073608980d50272253c0d2894c839740442369008832b00cc09c817f006604e40cf41659d9e3b2c0c08ecc814b00cc09c805b029204e40ca4033827200cc0b2839721f24dbc39780a500f1028e0518db08383070479a816d1e650596019816a81bf004c06f40338066052409c874702ca002c8d8802d019105960a481390e8e040c1dd85330a4e057c17788b28067052409c8747006624ac0af4033827200cc00590a921221b8a019c14902721d1c41a848f1d6a43fc2818589001646ac8d881750a564c04019918309d6072c06483130d82029c62d81f502c9072e18a830f271d06c66d081d31b4d063e0e58f3682cb117c11389bd01fe28320a6c14d027a0482079c46d014736d40d08db280f3028c03c8ee503523ba2076c13b0859033e16c829c80f3028c03c816d1dc501de20b9358803300648ea806f00e501d601681ce80df120c025d3910e8e149c0af91ab001a01ba00cc013039a06c424190ff272214f403b883501aa239c29383870032074406780ed02ca01d407985dd05b6063c31e804b1b76038a079c01301aa20d494480f3061e052c009863d01fa01944b840cf839a033c0d841d1839a06c424180d50259073606a828f0906069e0688430833f07340c081d320b105fe81e817f20d902a6054819e81cb069c07281dd02da3caa0e0c1a903823cea039c1d900e607440d48e1a83b341b482981c11c15075e0c68e1b1c1620d40e8c1a100e5073681e81afa062068482340bb817610a203fc01300fe06bc0c081d31fd9068e2368df882ff061482941378026393431e40bf84ae117c05dc24b028d02ae3168772806702ac70e803303b641c2019cd89006602fc05d81570332012409b909120ed04de0cc83f902063a2406440bf9aee349c2ad845c817741243a380bf00660ed405d93a50e5e43e477981351e8d02fe0198df11c2a156c1cd855b26ea055a019c0331c3901863628060806705b405f817f00661d1c6c48136806705b41d28d8908f200cc6a8814a80671cbc1cd8527006505fe0b6906082fb11e40a541379aa203260ab814b009246ac29585270fe902fe0b690368087010c78240a9815206840e98eda81533b940c08ee0814704dc6d2409187ca015a046d08920ba068483a407f8026068c7f94079838206846d24073a0b205b46ff4055839a2722028c05100aa015e021839701ae05d2028c0550026014406f815f1ea5014602a805100fe02fa028c01300a2374c70080cd00aa38443128073106a1aa402b4073802601446e98e011c221894066805500e601e40ab814d00aa033402880131ba63804708862500e601e46cc8bfd17f6008c159845108a63ad46df81e3018602a40e88b0a80f32ff45fd89fd02fe0242039c051019a01540098651029a004c6e98e011c2218945fe8bfb00aa023431c80c90b1a015e6e58eb50436075a028c05100e603340f680d500aa028c02b80d5019a07b403980a300260154328808d0c7230f403c408d820602348ec40a380aa028c033808d03b1028e051805480e707b406a805500a205b40be807301474e4443a828280e703340098073000e015424380a30ab611740a590f8814703340098073000e01547fd90791ac61894215814b18a6028c4fe417d80a2033402a817d00f201fe0ad90f880af01cc35483bb00f2149c1d04051810201fc066801303da01547f88e6320c607bc7e2805720c2158402883a11dcd0146066801300e6001c06a805520c235241c488a12362014443a41ef82fa3b9c0fb901880071d3400141eda0ae06a483241e98c4a1dda0ecc15721f101560ec805501a23a82030c64100c107660568166833b15540f1819c83af36646df87531c19073608b811112a1072e79881811e7d072603d8c0502da14520e2c073125610aa0d9cee102da36820d7cfe51fce06847f1419f833e3ba20d3cdb31b5e074c6da41079c2e041c6f941a39fd606147f2404f80e6013a0cfcee3030a3b720cec40b1229065606a828e82c703440ca415d82c61eb2046c14d0c660574328400f811a003a0ccc37d001d065e868800e82ff05fc00740b18162003a094c129001d06561d5800e82cb0594007418ba28a003a0a5c14b001d02d605a800e8203040400740b98172003a0c1c29f001d05f6171800e82f3229c0074175916e))) (q (q (ReplayFast.packedGroup 6 0x3c2c1ec8555037238f40668e7b012e014a001c00102760484652855b009a053a000c001000636e40b681db1e9243e479840038002027c0218f310282025406e85b71e3a3c2c00180d71c79000e20581e306ee000c3ef409f9e6e063c0d08ca51e9100060158f31013e0fa41ef8f491e6e0234000840b1c7a004c78e8463019639ea04fc02b1e62027c1ee8f4901420236316808c814315246dc80131e3a06fc10187e3104e08242b78f4c813f02346dc8f3700b2090c7a64095812a0232026c04d11a902563128f4c805700ac1eb83e507c610046dc8f3700b2027a015c3e51b720254758802b07ae3cdc1f18f490ae63cfc4098f0b037a293204acf3f07ae3cdc1f18f49009a025420083d71e6e01641f1809f9e9215cc04e8f3e812b204c1d18f0b0ac2054c3138f4a811b004c78e4081824e477438f40798032099a03ac5011291011e0239146809701d419289570102254201dc04b12a2256c040834101a600ec03c864f023a2512033c07500cd020e4ad8255016501ee133807a81031a146c2407b804625244ac8081129e01ec1a090bc8103014401f895a80f7255c03ac019003e0142025c0c1186e09fa024c04b009101c602880190949005e26d80168097285440090bd142d01264ed89e513c206444a44025842633d44f1400d80da477a002c3f90206056c00c8005028a050c09985cb23b2066402480250766012a002c16b0026056c03d83f9000a003403880d7014e02c406c4071818e0f5c0ba400580320ecc03d83f90276040c05091d9018e05641eb800500e213bc03a407f8032391203dc16b012a2aa2022c0f12542452c02280c680df4a840a54067894a014202ed07120b60604824404b817a062a020c3d700dd00fe025921b00d6049c00f801300ce16b417391650e4a049417f807b007e17d48b0800f015e04ba01fc01f024e012c90d806705ce16b403591650e4a0bfc03d8105223600fc25e811524ea0bfc09391e5002604b402e804101ae07aa01fc12700ce0494025801f24360b9c8f28105223618640a68121025a0fa41ee803f159605546d58579047901ee11080828097446c02540799aca256202ec12723ca1f140c386bd22c9012e046813d24362c0c00f90d522ca4d1418482ff025a017403c82e524823c8c009806700960fa40fd81df01010176046813d268a04b400f916500ba435419c82ff0612486c0358b030026019c03f85ad1ef6012c1f482e50482352c0ef807b01023c8a03fd0d506720bfc1849345011a04f490d806b1606007c03385ad00960b94120829b01f201fa046d21b00d6049c581801f02d2058409084bd223643548b29345217649d48f1830905fe0ce402e90d30356004c09692c501a2181c17281df0536406407c808100f201ec03f40819e1e3c9c6d68f1704b607a203fc07f269a2dc45be90bd170901fe4a78a5714da28cc1058a7880f7045c0888017129e42f454c407994ee222c54b406b802618ea00fc013003d017608c93451a41012e11f9164806f417483a81a91c4500ce1208196806300640c14029a0a641640e99030803300cc36e86d70dbe04e40a486c30052186400c806b106a00c406d80370096057c072805d02da07747df81b7004101760d28e0a809715242a3810702da40e2010c5710b4244ec0104037803200cc36f9047005200cc36f8139006204dc01986df20d900c606e863c803300cc09c86df005200c40398079003204e401986df005200c436e86d70292012c02e874700f605b4077807f006e01c203fcc6b191101ee41a807b02761d1c607807080f7302c5ec8be117ae237460680f717fd01e609c80330dbe00a401881491d6a02040eb40718206032415991b100ee0186006800b09dd017609c81491952149c8c183ba803304e401986df005200c400c804d236218d2018c0dd02b218fa00cc0330dbe04e40a4801900f2319463181150e8e01ec0644019805200cc36f8019002618fa00cc15f0062006405b8bf480632fdc09a8c82803304e48d8815f001600349ac8c5300ee00cc36b86df0292006413d803109de052a018c08d014604d40d14019827246c4005800d26b2314c2b080771d6a00cc36e86d70dbe0524067801901de0acc17784ef0a6602340519189026a37247038e031bf203cc2868060805300cc36e86df027200c4378822106f603140b9816f060a017405a8561226201ec22f802900e2038a03dd1b1001600342b0913100ee01e407784ef056500a601986dd02de054406280290dbe04e404f816d02be145202ec0330dba00c40b7817302a2031401486df0272052402e807b014a02a405f807e814b07540b2818880f701ec0d8809f817e004c6eb407b80f6076c0b681b3017e004c7f3405d806600c40b786df0272017403d817f02be039202ec0330dba00c40b78151018a00a477680bf062100c601880a5038200cc0a4813900ba46c40cf86df013d070609c81490062029402e91b1033e00cc36f81c103b6048a0e0c1c10272052401880a5033e00cc36f8e1a838304e40a48031014a01748d8819f00661b7c0d2c1d30245067e0ea81650a3d057e01986df0272006202ec1390292003400593350776149c29884b30a3e057c5d6810321b2004c02e81c4814b029409c80330dbe01ca051c1c10145029601880330dbe04e40ac80a482ff04d477481dd1db9) (ReplayFast.packedGroup 6 0x289c01a8101142500d69cb846f0ec226e484e80c5118e2892017c01b0be2008c001817902c204f4214402d86da09148ed89a6805303545148959032228b2012c029004a006c2e5800501aa25d449f8131118d00ae06a89568053040c30c8003005201e406a814d005603bc01691e5025a0154000402d802a00a406080d510020da44a8815d143100ae00a8023002602ec7ff4029804a002e00a80290032002a014c015018200a46b280d512ae11a406080d5010500a623480d5024e479409682870001009606a8029004a00544a78007028d009601480d5004a253a014c0d5129e00a40018a05141a04f40b08317141d00a606a894f064a000c00d85cb140a22643d687af2132427438084ab05e6338a013c02301aa253c4ec8a05004b1d7c506402180060c5c513401d87f60054060400b8016051a00dc10302760fe442891d88017004c125861903be03540058007129a17547fe82670c09001e27a800680170354125832308d2004c0058875223a3b1c07f8fdd1ad2026c4a289590bba0584002807c8017092c009800b001a3c62005c24b0026339c67480450295001e089808e80070034028800b0006001c00e4003a2da000a005c00d00b6001e0058007001a01ca005c0510082000a003ce7321f2055c73980132122002c0038051022a00642528077005a11ec001400f855e278a006c00d01a2059a006c00f0042006c02f800d07d2003c836857307ca40f46ae8087010a035c0178e66801f035c015801b001a0f9409e83e9010a004c06a80d102560094070805f004e411c73780350816022c0078029040d00ae068801b0002018c00683e507d2021c042801301ae001c015906d207a3a7c7338573005f00bc200841120e200dc3e681fc806f41b40098ff90efa1cdc6538aaf1f963e5c2b1882d0c7a03f2017c08b006a15240098ff904021efc3e1874f0e6e293c04c8aaf03be41c49148f968057018c0098025004e411c73780350816022c0f3800f040e0434014c5230375009e009857308c615d400740259d463a5c71380ab1d35006e00683df07ca0fa400990531fde40c482c80ab01ae3982006c027000606540068389004a0604014803d00363982013d179000500360128003032a003404881ae801b000c0ca800d02d63292006c003032a009400680d1003240c474d805f004e0ddc3ee91270b76019c2348485075a15f482540278c3216ea006c003004a06542008ca5001a006400181950802329481884a508d22ea47c480131fd201a4044918b1f8203540d68047054645aa012c025012240f2012c003032a414c0098ff9003200940c2906d17523e5c06b8e670042414c0c2906d0712078c20886ef00ba3f2c2ab817a804b414c0098ff9000601a40c2906d17523e5c2aa901f0112462c01e8fcb1cce06b40f189150043034474f401b8126004c1c4816307d2000c00681811752462c7f78fc31f2a06b40688020802301440098e1320ca415c7ff8059048641fa006d0170302404a001c00301a2000c06b801b00a2004c006863d0c7616142ab807e801b000c00d806d161e014400c85bb001a00447c482371f49004602880190b760034008901f2052074c8094011801a0144001801b00da46fc7168089003216ec0168013000e04540388e890102008c06a80ef00020b9c172827d0546009c073801106ae468c1fe811f0466181401281c726a6019432789fd13be15d41b7813f02160cfc93c8a2714461eb43d886ed09ee1cec3d2828b0d9a190c297826d0ee1009e55481b5094e257a010c0132062414c7f78e9d033a398200dc1a70005003602b800380a200b4001859100e6006c0068e0b181e074c6fb8021022a013c7a980de8043303c2c8802700e5003600c8591005a07740b6903d1aba00840064027803200b4010c17d0949006e001859100e601440008527003607740b6903d1952072200dc59100e616242c6802d1c16303c70f8dcd1c46074c3108df7003638842a386c500420014871818c8037149c299801924ba19cc252839b0442065c20b8e88800700040018e0b1c3600ac2c2801b004d00ae02880190006386c01585570b7100ae02880031c36006403585ba804f43e4084401b8b0e16142c180051b9a37fc01b82a908da011a001c051000641b400d91871809006e013805080070144001801b004f016c00c85bb023603a4035401b80a2000487c816b21f204d400c80270b76040c8c3802d18e600bc3198e7323b1000e0ed81230006003639781c88007014400c84a51afa01cc016817c80033cfc00180011e6200ac7a24003801a000479880031e9205b40d08db91e6e010c7a24003801a00040018f30801b0004798801b001a156c01c8f3703523d148988db8807300342c280011e62156c03f8f44805f040c31d91b1082e018415a400d803600047988f4902da06846dc800d1e6d006e0008f310056056a007c05f01390006007800103b605946dc400f8036003c6dc802f07ba3cdc7a6805900021004075402f82b60002007c001001e006e0008039005e006a01cc389018d00be0468f488037000400d803d1e9215240a08c8f192210040f087df219a080401c806f1d61006e0a080a11e91000600d80131e3a000402880d71c7a00bc1f080ab1e9100be00d800102c5006e00080131e3a36e401781db0712006c46a90251d0a)) (q (ReplayFast.packedGroup 5 0x43c00580030002007c01f802301aa004c0808049136a00cc2d6863c800b000c000801f007e00144ff8a2b141600240128a148013137c00584f70dda001c09f9397022611343b18769096e1fdc1fa8471074a03b2003c0030002007c01f800b004627944f0929f004a276a000c0050046001c4eb801700160354001800113ca04044ed807504a24a7c90e865d0ec227844e08997213a006413383570186278c0cd91ff028d00060038011000a008c4eb80170016035400689db00ea006c27a89e309c617444ec800f00021bec096885521e21fcc29a4007802e002c0028009000e492400a8021140613744bb4021804a001a00ac009000e02e492480251459001e00b800b0042009c0039397028e426400a87ad113e25d2013c021001200641338a16801300340108017004e002c00488fb028e00545148a2d253e003450b4009801a002c00287ad21324e5c3d9877f0f5e1e0c4318017004e008c06a8013142e07fc17e8a15113a005441892d5183648c406081470176272408580ad133e17541ab822f046625b40c981c70b32070c0f881770011009e00b800b001a006c0138a171aca4e5c06090990f5a00b2013c00d0043005c00280d500421eb43d79099213a2c540ff40219132002a00bc00b0046000c4ef833f002e288c214813d0042058451290bd141100860018023002e10a409e80210015005e01189df004e26e40148a27002e02e451282811411005e01189df004e26e419080168053009c4dc802313be002c9248a1308de2822013c0270032002c9248020804f008c4ef80c5144a0c9400bc00b1aca284a008c02301aa49248b18017025a0002006c003027a0ebc0068010804b002c08080028037049c00280d50442005401880fb268a04b400d80f5023d006e0068023020a0b842bb400b81aa00944aa801b028e008c4a4800b0496004c7ff400b8036051c01180d5129200944aa894f000604f44a8809b00162562012c02301aa25244a78003007e007c03d8957027a00ea00dc02301aa25244a78003002a256400d8955007e01ec01a895a8037035400a89590046252413f8005129a335c43087b7113e24fa002c01b004600144b2401b805e006c01285f10006007c01f85cb006e009c0148657007200aa014c029142d00e6463865710aa151450a40378b52000a017c01b0006009401f85f101aa00bc03d894f12b6256401ac13d009500be00d85cb0006009401f801f0be217d4060802301aa00bc5148a0d145a06440808048805f1e348954025804a03544aa833f0046000c50480350852288c09e90bd144a00bc0104035804a03544aa801b0b96040c001801902e2) (q (ReplayFast.packedGroup 1 0x2c00280091aca4a7c00e4009800a000c000803f001228140128a0e8013001c005833f0006000401f90bd001228b40948a188013001c00580010c32) (ReplayFast.packedGroup 0 0x1c0018001007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29514 : (runProg 6 (evenMask 217) (s29514,get4 s29514 0) p29514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106 h119 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R (R Z7677 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1133,(R (R Z5163 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨Z2782,(R (R Z6856 u44 44) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4135 u14 14) u78 78),(R (R (R Z7831 u44 44) u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1324,Z5268,Z1324,Z1324⟩,⟨Z2223,(R Z6262 u104 104),Z2223,Z2223⟩,⟨Z3000,(R Z7084 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4374,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R Z6500 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3182 u64 64),Z7311,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z926,(R (R Z5092 u14 14) u78 78),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5694,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6674 u119 119),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3527,Z7526,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R (R Z7713 u28 28) u44 44),(R u65 Z31 65)⟩,⟨Z1167,(R (R Z5186 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1973 u104 104),Z6056,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2846,(R (R Z6882 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4167 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1359,Z5306,Z1359,Z1359⟩,⟨(R (R Z2290 u76 76) u106 106),Z6368,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3032,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z555,(R Z4563 u106 106),Z555,Z555⟩,⟨(R u29 Z1501 29),Z5505,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),Z6546,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7344 u28 28),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z980,(R (R Z5110 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1762 u106 106),(R Z5754 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2650,Z6754,Z2650,Z2650⟩,⟨Z3575,(R Z7553 u119 119),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3843,(R Z7749 u44 44),(R u65 Z64 65)⟩,⟨Z1206,(R Z5204 u84 84),Z1206,Z1206⟩,⟨(R Z2051 u39 39),Z6090,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u49 Z2895 49),Z6947,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z4190 u84 84),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1395,(R Z5353 u84 84),Z1395,Z1395⟩,⟨(R u109 Z2317 109),(R Z6424 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,(R (R Z7226 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5058 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),Z5557,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),(R Z6588 u119 119),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3341,(R Z7377 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R Z1010 u28 28),(R (R Z5127 u14 14) u78 78),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1821,(R Z5846 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3639,(R (R Z7596 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R (R Z7798 u44 44) u104 104),(R u1 Z102 1)⟩,⟨Z1242,Z5229,Z1242,Z1242⟩,⟨(R Z2158 u44 44),Z6200,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2967,(R (R Z7008 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨Z406,(R Z4306 u84 84),Z406,Z406⟩,⟨(R Z1462 u76 76),(R Z5388 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2335 45),Z6460,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3099 u128 128),Z7251,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1595 93),Z5615,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),(R Z6630 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,(R Z7501 u28 28),Z3462,Z3462⟩⟩,⟨⟨Z1096,(R (R Z5145 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1854,Z5980,Z1854,Z1854⟩,⟨Z2763,(R Z6833 u28 28),Z2763,Z2763⟩,⟨Z3691,(R (R (R Z7642 u28 28) u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7688 u28 28),(R u1 Z18 1)⟩,⟨Z1142,(R (R (R Z5174 u14 14) u78 78) u106 106),Z1142,Z1142⟩,⟨Z1936,(R Z6016 u119 119),Z1936,Z1936⟩,⟨Z2786,(R Z6861 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4142 u14 14) u78 78),(R (R Z7842 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1330 u28 28),Z5276,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2233,Z6272,Z2233,Z2233⟩,⟨Z3009,Z7089,Z3009,Z3009⟩⟩,⟨⟨Z512,Z4418,Z512,Z512⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R Z6514 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3205 u128 128),Z7318,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5097 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3538,(R (R Z7530 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1173,(R (R Z5190 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u103 Z2016 103),Z6064,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2853,Z6901,Z2853,Z2853⟩⟩,⟨⟨Z292,(R (R Z4172 u14 14) u78 78),Z292,Z292⟩,⟨Z1380,(R Z5313 u84 84),Z1380,Z1380⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6386 u119 119),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3037,(R Z7177 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R Z559 u76 76),Z4608,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z6554 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5114 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1788 u39 39),(R Z5768 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2654,Z6759,Z2654,Z2654⟩,⟨Z3595,(R (R (R Z7563 u64 64) u119 119) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3857,(R (R Z7762 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1214,Z5208,Z1214,Z1214⟩,⟨(R (R Z2055 u8 8) u39 39),Z6132,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u113 Z2928 113),(R Z6952 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4250,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1406,(R Z5370 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6432,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R Z7237 u64 64) u128 128),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5062 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z5578,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R (R Z6604 u44 44) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R (R Z7387 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5864,Z1828,Z1828⟩,⟨(R Z2731 u119 119),(R Z6810 u104 104),(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3645,(R Z7607 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R (R Z7804 u104 104) u119 119),(R u65 Z116 65)⟩,⟨Z1254,Z5236,Z1254,Z1254⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨Z2979,(R Z7016 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z421 1),Z4318,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1468 29),(R (R Z5401 u84 84) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R Z6468 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,(R Z7266 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5637 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z6638 u44 44) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3467,Z7506,Z3467,Z3467⟩⟩,⟨⟨Z1114,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1114,Z1114⟩,⟨Z1864,(R Z5988 u28 28),Z1864,Z1864⟩,⟨Z2770,Z6839,Z2770,Z2770⟩,⟨Z3707,(R (R Z7651 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7695 u28 28),(R u65 Z23 65)⟩,⟨Z1146,(R (R Z5178 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1943,(R (R Z6028 u64 64) u128 128),Z1943,Z1943⟩,⟨Z2796,(R (R Z6865 u44 44) u119 119),Z2796,Z2796⟩⟩,⟨⟨Z244,(R (R Z4151 u14 14) u78 78),Z244,Z244⟩,⟨Z1347,(R Z5296 u106 106),Z1347,Z1347⟩,⟨Z2238,(R (R Z6292 u64 64) u128 128),Z2238,Z2238⟩,⟨Z3017,(R (R Z7094 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z518 12),Z4490,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),Z5471,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z6532 u28 28) u64 64) u128 128),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3209,Z7323,Z3209,Z3209⟩⟩,⟨⟨Z934,(R (R Z5101 u14 14) u78 78),Z934,Z934⟩,⟨Z1734,(R Z5718 u106 106),Z1734,Z1734⟩,⟨Z2628,(R (R Z6708 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3559,Z7536,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R (R Z7740 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z1197 u119 119),(R Z5194 u84 84),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R (R (R u103 Z2026 103) u104 104) u119 119),(R Z6074 u44 44),(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R (R u103 Z2026 103) u104 104) u119 119)⟩,⟨(R Z2866 u64 64),Z6918,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4178 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1384 u28 28),(R Z5324 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2302 45),Z6404,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,(R (R Z7187 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R Z563 u76 76),(R Z4663 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),Z5537,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R (R Z7361 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z993,(R (R Z5118 u14 14) u78 78),Z993,Z993⟩,⟨(R u103 Z1797 103),Z5786,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2671,Z6770,Z2671,Z2671⟩,⟨Z3616,Z7572,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z87,Z3866,(R Z7771 u104 104),Z87⟩,⟨(R Z1226 u8 8),Z5217,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u109 Z2121 109),(R Z6154 u119 119),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2947,(R (R Z6970 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4258 u84 84),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1410,(R Z5378 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6444,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3081,(R (R Z7241 u28 28) u44 44),Z3081,Z3081⟩⟩,⟨⟨Z750,(R (R Z5067 u14 14) u78 78),Z750,Z750⟩,⟨(R u93 Z1581 93),Z5586,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z6612 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3382,(R Z7490 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,(R (R Z5950 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2748,(R Z6821 u104 104),Z2748,Z2748⟩,⟨Z3656,(R (R Z7622 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4122 u14 14) u78 78),(R (R (R Z7811 u64 64) u104 104) u128 128),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z5249,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2211 u44 44),(R Z6218 u119 119),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2990,(R (R Z7030 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4334,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),(R Z5411 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),Z6476,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7277 u44 44) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1638 80),Z5657,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2577 49),(R (R (R Z6650 u44 44) u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3493,(R Z7513 u28 28),Z3493,Z3493⟩⟩,⟨⟨Z1119,(R (R Z5154 u14 14) u78 78),Z1119,Z1119⟩,⟨(R Z1869 u104 104),Z5993,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2774,Z6843,Z2774,Z2774⟩,⟨Z3715,(R (R Z7660 u44 44) u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R (R (R Z7705 u28 28) u44 44) u104 104),(R u65 Z27 65)⟩,⟨Z1154,(R (R Z5182 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1967,Z6046,Z1967,Z1967⟩,⟨Z2840,Z6872,Z2840,Z2840⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4162 u14 14) u78 78) u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1355,Z5301,Z1355,Z1355⟩,⟨Z2273,Z6356,Z2273,Z2273⟩,⟨Z3028,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z531,Z4534,Z531,Z531⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),(R Z6538 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3234 u64 64),(R Z7336 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z959,(R (R Z5105 u14 14) u78 78),Z959,Z959⟩,⟨Z1757,Z5743,Z1757,Z1757⟩,⟨Z2646,(R Z6724 u44 44),Z2646,Z2646⟩,⟨Z3568,(R Z7546 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7745 u104 104),(R u1 Z44 1)⟩,⟨Z1201,(R Z5199 u84 84),Z1201,Z1201⟩,⟨Z2041,Z6082,Z2041,Z2041⟩,⟨(R (R Z2889 u104 104) u119 119),(R Z6925 u44 44),(R (R Z2889 u104 104) u119 119),(R (R Z2889 u104 104) u119 119)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4186 u14 14) u78 78),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1391,(R Z5343 u84 84),Z1391,Z1391⟩,⟨(R u109 Z2313 109),Z6412,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3047,(R Z7208 u44 44),Z3047,Z3047⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4692,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1553,Z5549,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6580,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,(R (R Z7370 u44 44) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z1001,(R (R Z5123 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u103 Z1810 103),Z5812,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2678 u84 84),(R (R Z6778 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3620,(R Z7582 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R (R Z7786 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u72 Z1235 72),Z5224,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2144,(R Z6189 u28 28),Z2144,Z2144⟩,⟨Z2959,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z391 72),(R Z4276 u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1443,(R (R Z5383 u84 84) u106 106),Z1443,Z1443⟩,⟨(R u45 Z2330 45),(R Z6452 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3092,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z776,(R (R Z5071 u14 14) u78 78),Z776,Z776⟩,⟨(R u93 Z1591 93),Z5592,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),(R Z6624 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3434,Z7495,Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5968,Z1847,Z1847⟩,⟨Z2752,(R Z6829 u28 28),Z2752,Z2752⟩,⟨Z3674,(R Z7633 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4127 u14 14) u78 78) u84 84),(R (R Z7819 u44 44) u119 119),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z5256,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2217,Z6246,Z2217,Z2217⟩,⟨(R Z2996 u106 106),Z7054,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z459,Z4358,Z459,Z459⟩,⟨(R u29 Z1476 29),Z5422,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),Z6488,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3158,Z7307,Z3158,Z3158⟩⟩,⟨⟨Z896,(R (R Z5088 u14 14) u78 78),Z896,Z896⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6658 u119 119),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3501,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z1125,(R (R Z5159 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6001 u44 44),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2778,(R Z6848 u104 104),Z2778,Z2778⟩,⟨Z3722,(R (R (R Z7666 u64 64) u104 104) u128 128),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R (R Z7681 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1134,(R (R Z5164 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨Z2783,(R Z6857 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4136 u14 14) u78 78),(R (R (R Z7832 u44 44) u64 64) u128 128),(R Z164 u8 8)⟩,⟨Z1327,Z5271,Z1327,Z1327⟩,⟨Z2224,(R Z6264 u104 104),Z2224,Z2224⟩,⟨Z3004,Z7085,Z3004,Z3004⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4378,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1486 93),Z5441,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R (R Z6506 u28 28) u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3183,(R Z7313 u44 44),Z3183,Z3183⟩⟩,⟨⟨Z927,(R (R Z5093 u14 14) u78 78),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5695,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6676 u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,(R Z7527 u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R (R Z7716 u28 28) u44 44),(R u65 Z32 65)⟩,⟨Z1170,(R (R Z5187 u14 14) u78 78),Z1170,Z1170⟩,⟨(R Z1974 u104 104),(R Z6058 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2847,(R (R Z6883 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4169 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1360,Z5309,Z1360,Z1360⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6374 u44 44),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3033,(R (R Z7162 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z556,Z4565,Z556,Z556⟩,⟨(R u29 Z1502 29),Z5508,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2498 49),Z6548,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3260 u128 128),(R (R Z7345 u28 28) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5111 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1763 u106 106),Z5755,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2651,Z6755,Z2651,Z2651⟩,⟨Z3579,Z7555,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R (R (R Z7753 u44 44) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1208,(R Z5205 u84 84),Z1208,Z1208⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z6100 u64 64) u128 128),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u49 Z2908 49),(R Z6948 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4194,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1396,(R Z5357 u84 84),Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z6426,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3052,(R Z7227 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5059 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5558,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6592,Z2522,Z2522⟩,⟨Z3351,(R Z7378 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z1011 u28 28),(R (R Z5128 u14 14) u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1822,Z5854,Z1822,Z1822⟩,⟨Z2705,Z6806,Z2705,Z2705⟩,⟨Z3641,(R (R Z7604 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R (R (R Z7799 u44 44) u104 104) u119 119),(R u1 Z103 1)⟩,⟨(R u72 Z1243 72),Z5230,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2159 u44 44),(R Z6202 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2968,(R (R Z7009 u44 44) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z408 1),(R Z4310 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5389 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2337 45),(R Z6462 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3100 u128 128),(R Z7257 u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5616,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z6632 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,Z7502,Z3463,Z3463⟩⟩,⟨⟨Z1107,(R (R Z5146 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1858,Z5982,Z1858,Z1858⟩,⟨Z2764,(R Z6834 u28 28),Z2764,Z2764⟩,⟨Z3694,Z7643,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R (R Z7689 u28 28) u104 104),(R u65 Z19 65)⟩,⟨Z1143,(R (R (R Z5175 u14 14) u78 78) u106 106),Z1143,Z1143⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨Z2789,(R (R (R Z6862 u64 64) u104 104) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4143 u14 14) u78 78),(R (R (R Z7845 u64 64) u119 119) u128 128),(R u1 Z195 1)⟩,⟨(R Z1333 u28 28),Z5279,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2235,Z6274,Z2235,Z2235⟩,⟨Z3011,(R Z7091 u119 119),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z513 12),(R Z4442 u106 106),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1490 93),Z5460,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z6516 u28 28),Z2435,Z2435⟩,⟨(R Z3206 u128 128),(R (R Z7319 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5098 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1723,Z5708,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3540,(R Z7532 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R (R (R Z7726 u28 28) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1180,(R (R Z5191 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u103 Z2021 103),Z6066,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2856,(R Z6906 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4174 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1381 u28 28),(R Z5317 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2297 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,Z7178,Z3038,Z3038⟩⟩,⟨⟨(R Z560 u76 76),Z4616,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1509 29),Z5527,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R Z6556 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R Z7354 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z988,(R (R Z5115 u14 14) u78 78),Z988,Z988⟩,⟨Z1789,(R Z5770 u106 106),Z1789,Z1789⟩,⟨Z2659,Z6766,Z2659,Z2659⟩,⟨Z3613,(R Z7567 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R (R Z7768 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1216,Z5210,Z1216,Z1216⟩,⟨(R Z2056 u8 8),Z6136,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2933 113),Z6953,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4251,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1407,(R Z5373 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R Z6434 u119 119),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7238 u28 28),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5063 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1568 29),Z5579,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6606 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R (R Z7391 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5133 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1830,Z5867,Z1830,Z1830⟩,⟨Z2734,(R Z6811 u44 44),Z2734,Z2734⟩,⟨Z3649,(R (R (R Z7611 u64 64) u104 104) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R Z7806 u104 104),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z5242,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z6212,Z2205,Z2205⟩,⟨Z2983,(R Z7017 u44 44),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z426 1),Z4322,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u29 Z1469 29),(R Z5403 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z6470,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7267 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z5081 u14 14) u78 78) u84 84) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5638,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2574,(R (R Z6640 u44 44) u119 119),Z2574,Z2574⟩,⟨Z3488,(R Z7508 u119 119),Z3488,Z3488⟩⟩,⟨⟨Z1116,(R (R Z5151 u14 14) u78 78),Z1116,Z1116⟩,⟨(R Z1865 u104 104),Z5989,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2771,(R Z6840 u104 104),Z2771,Z2771⟩,⟨Z3708,(R Z7652 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1147,(R (R Z5179 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1945,Z6034,Z1945,Z1945⟩,⟨Z2802,(R (R (R Z6868 u44 44) u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z247,(R (R Z4152 u14 14) u78 78),Z247,Z247⟩,⟨Z1348,Z5298,Z1348,Z1348⟩,⟨Z2239,Z6350,Z2239,Z2239⟩,⟨Z3018,(R Z7099 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z519 12),Z4502,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1494 93),Z5472,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6533,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3211,(R Z7324 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z936,(R (R Z5102 u14 14) u78 78),Z936,Z936⟩,⟨Z1735,Z5723,Z1735,Z1735⟩,⟨Z2635,(R (R Z6712 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3563,Z7537,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3822,(R (R Z7741 u44 44) u104 104),(R u1 Z41 1)⟩,⟨(R Z1198 u119 119),(R Z5196 u84 84),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u119 119),(R Z6076 u44 44),(R (R (R u103 Z2027 103) u104 104) u119 119),(R (R (R u103 Z2027 103) u104 104) u119 119)⟩,⟨Z2879,Z6919,Z2879,Z2879⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4179 u14 14) u78 78),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1385 u28 28),(R Z5329 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2304 45),(R Z6406 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3044,Z7203,Z3044,Z3044⟩⟩,⟨⟨Z564,(R Z4666 u106 106),Z564,Z564⟩,⟨(R u93 Z1531 93),Z5542,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R Z6570 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,(R Z7362 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z995,(R (R (R Z5120 u14 14) u78 78) u106 106),Z995,Z995⟩,⟨(R u103 Z1798 103),Z5788,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2675,(R Z6771 u104 104),Z2675,Z2675⟩,⟨Z3617,Z7576,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R (R (R Z7775 u64 64) u104 104) u128 128),(R u1 Z89 1)⟩,⟨Z1229,Z5218,Z1229,Z1229⟩,⟨(R u109 Z2122 109),(R Z6156 u119 119),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2952,(R Z6971 u28 28),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z385 72),(R Z4262 u84 84),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1411,(R Z5379 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2326 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3086,(R Z7242 u28 28),Z3086,Z3086⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5068 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),Z5588,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),(R (R Z6614 u104 104) u119 119),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3384,Z7491,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1839 u44 44),Z5954,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2749,(R Z6822 u44 44),Z2749,Z2749⟩,⟨Z3660,(R (R (R Z7629 u64 64) u119 119) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4123 u14 14) u78 78),(R (R (R (R Z7814 u64 64) u104 104) u119 119) u128 128),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2212 u44 44),(R (R Z6230 u64 64) u128 128),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2993 u106 106),Z7039,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4336,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),(R Z5415 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R Z6480 u119 119),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7278,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z883,(R (R (R Z5085 u14 14) u78 78) u84 84),Z883,Z883⟩,⟨(R u80 Z1640 80),Z5658,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2578 49),(R (R (R Z6652 u44 44) u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,(R (R Z7515 u28 28) u44 44),Z3495,Z3495⟩⟩,⟨⟨Z1120,(R (R Z5155 u14 14) u78 78),Z1120,Z1120⟩,⟨(R Z1870 u104 104),Z5996,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2775,Z6845,Z2775,Z2775⟩,⟨Z3716,(R Z7661 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R (R Z7706 u28 28) u104 104),(R u65 Z28 65)⟩,⟨Z1155,(R (R Z5183 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨Z2841,(R (R Z6873 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R (R Z4163 u14 14) u78 78) u106 106),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1356,Z5302,Z1356,Z1356⟩,⟨Z2274,(R Z6358 u28 28),Z2274,Z2274⟩,⟨Z3029,(R (R Z7136 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z550,Z4538,Z550,Z550⟩,⟨(R u93 Z1498 93),Z5500,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2474 80),(R Z6540 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3235 u64 64),Z7341,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z960,(R (R Z5106 u14 14) u78 78),Z960,Z960⟩,⟨(R Z1759 u106 106),Z5746,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2647,Z6725,Z2647,Z2647⟩,⟨Z3569,(R Z7549 u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R Z7746 u104 104),(R u1 Z45 1)⟩,⟨Z1202,(R (R Z5201 u84 84) u106 106),Z1202,Z1202⟩,⟨Z2042,Z6084,Z2042,Z2042⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),Z6926,(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4187 u14 14) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1392,(R (R Z5345 u84 84) u106 106),Z1392,Z1392⟩,⟨(R u109 Z2314 109),Z6416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3048,(R (R Z7214 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4716,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1554 29),Z5550,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z6582,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,(R Z7371 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1002,(R (R Z5124 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1815,Z5813,Z1815,Z1815⟩,⟨(R Z2679 u84 84),Z6794,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3632,(R (R Z7584 u28 28) u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R (R Z7790 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1236,Z5225,Z1236,Z1236⟩,⟨Z2146,(R Z6190 u28 28),Z2146,Z2146⟩,⟨Z2962,(R Z6994 u44 44),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z4287 u84 84) u106 106),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1446,(R Z5385 u84 84),Z1446,Z1446⟩,⟨(R u45 Z2331 45),Z6454,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3093,Z7248,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5072 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1592 93),Z5603,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z6625 u64 64) u104 104) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3437,Z7496,Z3437,Z3437⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨Z2754,(R Z6830 u28 28),Z2754,Z2754⟩,⟨Z3677,(R (R Z7635 u28 28) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4130 u14 14) u78 78),(R (R (R Z7822 u44 44) u64 64) u128 128),Z141⟩,⟨Z1304,Z5257,Z1304,Z1304⟩,⟨Z2219,Z6254,Z2219,Z2219⟩,⟨(R Z2997 u106 106),(R (R Z7067 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z462 12),Z4364,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6490 u64 64) u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3179 u64 64),Z7308,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z906,(R (R Z5089 u14 14) u78 78),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5674,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6660 u119 119),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,Z7522,Z3505,Z3505⟩⟩,⟨⟨Z1128,(R (R Z5160 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u109 Z1905 109),(R Z6002 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R Z6849 u44 44),Z2779,Z2779⟩,⟨Z3724,(R Z7667 u44 44),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R (R (R Z7684 u64 64) u119 119) u128 128),(R u1 Z6 1)⟩,⟨Z1137,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1137,Z1137⟩,⟨Z1928,Z6012,Z1928,Z1928⟩,⟨Z2784,(R Z6858 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4138 u14 14) u78 78),(R Z7833 u119 119),(R u72 Z174 72)⟩,⟨(R Z1328 u28 28),Z5273,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2225,(R Z6266 u44 44),Z2225,Z2225⟩,⟨Z3005,Z7086,Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4386,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1487 93),Z5445,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6510 u28 28),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3201,Z7314,Z3201,Z3201⟩⟩,⟨⟨Z928,(R (R (R Z5095 u14 14) u78 78) u106 106),Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5696,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z6678,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,Z7528,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1171,(R (R Z5188 u14 14) u78 78),Z1171,Z1171⟩,⟨Z1975,(R Z6060 u28 28),Z1975,Z1975⟩,⟨Z2850,Z6887,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4170 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1375,Z5310,Z1375,Z1375⟩,⟨(R (R Z2292 u76 76) u106 106),Z6378,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3034,(R (R (R Z7169 u64 64) u119 119) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z557,Z4576,Z557,Z557⟩,⟨(R u29 Z1504 29),Z5511,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),Z6550,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3261 u119 119) u128 128),(R (R Z7346 u28 28) u44 44),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5112 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨Z2652,(R Z6756 u104 104),Z2652,Z2652⟩,⟨Z3589,(R (R Z7556 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7757,(R u65 Z66 65)⟩,⟨Z1210,(R Z5206 u84 84),Z1210,Z1210⟩,⟨(R (R Z2053 u8 8) u39 39),Z6120,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u113 Z2921 113),Z6949,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4198,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1400,(R Z5358 u84 84),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z6428,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3054,Z7228,Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5060 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5570 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R (R (R Z7382 u44 44) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z1015 u28 28),(R (R Z5129 u14 14) u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1824,Z5856,Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R Z6807 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3642,(R (R Z7605 u44 44) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u1 Z104 1)⟩,⟨(R u72 Z1247 72),Z5231,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2160 u44 44),(R Z6204 u104 104),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2973,(R Z7010 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u1 Z414 1),Z4314,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5398 u84 84) u106 106),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2357 109),(R Z6464 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3101 u128 128),Z7259,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5621,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2556 113),(R Z6634 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,Z7503,Z3464,Z3464⟩⟩,⟨⟨Z1108,(R (R Z5147 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1859,Z5984,Z1859,Z1859⟩,⟨Z2768,(R (R Z6835 u28 28) u119 119),Z2768,Z2768⟩,⟨Z3696,(R Z7644 u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7691 u28 28),(R u65 Z21 65)⟩,⟨Z1144,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1144,Z1144⟩,⟨Z1939,Z6024,Z1939,Z1939⟩,⟨Z2791,(R Z6863 u44 44),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4146 u14 14) u78 78),(R (R Z7848 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1335,Z5281,Z1335,Z1335⟩,⟨Z2236,(R Z6278 u119 119),Z2236,Z2236⟩,⟨Z3012,Z7092,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z516 12),Z4458,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1491 93),Z5464,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z6530 u28 28) u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3207 u128 128),Z7320,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5099 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1729,Z5714,Z1729,Z1729⟩,⟨(R u113 Z2617 113),(R Z6690 u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3545,Z7533,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R Z7733 u104 104),(R u1 Z38 1)⟩,⟨Z1195,(R (R Z5192 u14 14) u78 78),Z1195,Z1195⟩,⟨(R (R (R u103 Z2024 103) u104 104) u119 119),Z6068,(R (R (R u103 Z2024 103) u104 104) u119 119),(R (R (R u103 Z2024 103) u104 104) u119 119)⟩,⟨Z2859,Z6907,Z2859,Z2859⟩⟩,⟨⟨Z300,(R (R Z4175 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1382 u28 28),(R Z5318 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2298 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3041,(R Z7180 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R Z561 u76 76),(R Z4651 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),Z5530,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),Z6560,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,Z7356,Z3319,Z3319⟩⟩,⟨⟨Z990,(R (R Z5116 u14 14) u78 78),Z990,Z990⟩,⟨(R Z1791 u39 39),Z5775,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2660,(R Z6768 u28 28),Z2660,Z2660⟩,⟨Z3614,(R Z7570 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R (R Z7769 u44 44) u104 104),(R u65 Z70 65)⟩,⟨Z1219,Z5211,Z1219,Z1219⟩,⟨(R u45 Z2084 45),Z6148,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6957,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4252,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1408,(R (R Z5375 u84 84) u106 106),Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R Z6436 u119 119),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z7239 u28 28),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5064 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),Z5580,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),(R Z6608 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,(R (R (R Z7394 u64 64) u119 119) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5134 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1831,Z5871,Z1831,Z1831⟩,⟨Z2737,(R (R Z6817 u64 64) u128 128),Z2737,Z2737⟩,⟨Z3651,(R Z7612 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u65 Z118 65)⟩,⟨Z1278,Z5247,Z1278,Z1278⟩,⟨Z2209,Z6214,Z2209,Z2209⟩,⟨Z2985,(R (R (R Z7021 u44 44) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z434 65),Z4326,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),(R Z5406 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6472,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7271 u64 64) u104 104) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5646,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z6644 u44 44),Z2575,Z2575⟩,⟨Z3489,(R (R Z7511 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1117,(R (R Z5152 u14 14) u78 78),Z1117,Z1117⟩,⟨(R Z1866 u104 104),Z5990,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2772,(R Z6841 u44 44),Z2772,Z2772⟩,⟨Z3710,Z7654,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R (R Z7697 u28 28) u104 104),(R u65 Z25 65)⟩,⟨Z1148,(R (R Z5180 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1949,Z6036,Z1949,Z1949⟩,⟨Z2805,Z6869,Z2805,Z2805⟩⟩,⟨⟨Z257,(R (R Z4154 u14 14) u78 78),Z257,Z257⟩,⟨Z1349,Z5299,Z1349,Z1349⟩,⟨Z2240,Z6352,Z2240,Z2240⟩,⟨Z3023,(R (R Z7106 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u12 Z520 12),Z4510,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1495 93),Z5477,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6534,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3228,Z7330,Z3228,Z3228⟩⟩,⟨⟨Z941,(R (R Z5103 u14 14) u78 78),Z941,Z941⟩,⟨Z1736,Z5738,Z1736,Z1736⟩,⟨Z2641,Z6714,Z2641,Z2641⟩,⟨Z3564,(R (R Z7538 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z7742 u104 104),(R u1 Z42 1)⟩,⟨(R Z1199 u119 119),(R Z5197 u84 84),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u119 119),Z6078,(R (R (R u103 Z2028 103) u104 104) u119 119),(R (R (R u103 Z2028 103) u104 104) u119 119)⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),(R Z6921 u28 28),(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4182 u14 14) u78 78),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1388,(R Z5331 u84 84),Z1388,Z1388⟩,⟨(R u45 Z2305 45),(R Z6408 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3045,(R Z7204 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z567 12),(R Z4668 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1533 93),(R Z5544 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),(R Z6572 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,Z7364,Z3327,Z3327⟩⟩,⟨⟨Z996,(R (R Z5121 u14 14) u78 78),Z996,Z996⟩,⟨(R u103 Z1808 103),(R Z5800 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2676 u84 84),Z6773,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3618,(R (R Z7577 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R Z7776 u44 44),(R u1 Z90 1)⟩,⟨(R u72 Z1230 72),Z5221,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2128 109),Z6182,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2953,(R (R Z6981 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4266 u84 84),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1412,(R Z5380 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3087,(R (R Z7244 u28 28) u119 119),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5069 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1583 93),Z5589,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),(R (R Z6616 u104 104) u119 119),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,Z7492,Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1842 u44 44),Z5956,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2750,Z6823,Z2750,Z2750⟩,⟨Z3671,(R (R Z7631 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4124 u14 14) u78 78),(R (R (R Z7817 u64 64) u104 104) u128 128),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z5254,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2213 u44 44),(R (R Z6232 u64 64) u128 128),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2994,(R Z7042 u28 28),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z447 65),Z4346,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),(R Z5416 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z6482,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7282 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z894,(R (R (R Z5086 u14 14) u78 78) u84 84),Z894,Z894⟩,⟨(R u80 Z1644 80),Z5666,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2579 49),Z6654,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,(R Z7516 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z1121,(R (R Z5156 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1871,(R Z5998 u104 104),Z1871,Z1871⟩,⟨Z2776,Z6846,Z2776,Z2776⟩,⟨Z3718,(R Z7662 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R (R Z7707 u28 28) u104 104),(R u65 Z29 65)⟩,⟨Z1158,(R (R Z5184 u14 14) u78 78),Z1158,Z1158⟩,⟨(R Z1971 u104 104),Z6052,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2843,(R (R Z6877 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4165 u14 14) u78 78),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1357,Z5303,Z1357,Z1357⟩,⟨Z2276,Z6362,Z2276,Z2276⟩,⟨Z3030,(R (R Z7144 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z551,Z4553,Z551,Z551⟩,⟨(R u93 Z1499 93),Z5502,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6541 u44 44),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3237,(R (R Z7342 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z962,(R (R (R Z5108 u14 14) u78 78) u106 106),Z962,Z962⟩,⟨(R Z1760 u106 106),Z5747,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2648,(R (R Z6730 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3570,(R Z7550 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R (R (R Z7747 u64 64) u104 104) u128 128),(R u65 Z62 65)⟩,⟨Z1203,(R Z5202 u84 84),Z1203,Z1203⟩,⟨Z2044,(R Z6086 u119 119),Z2044,Z2044⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R Z6931 u64 64) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4188 u14 14) u78 78),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1393,(R Z5349 u84 84),Z1393,Z1393⟩,⟨(R u109 Z2315 109),(R Z6418 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3049,Z7215,Z3049,Z3049⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4722,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1555 29),Z5554,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z6584,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3335,(R Z7372 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z1005,(R (R Z5125 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨(R Z2680 u84 84),(R Z6795 u28 28),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3633,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R (R Z7796 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u72 Z1237 72),Z5226,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2156,Z6194,Z2156,Z2156⟩,⟨Z2964,(R (R Z7000 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4294 u84 84),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1452,(R Z5386 u84 84),Z1452,Z1452⟩,⟨(R u45 Z2332 45),Z6456,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3094,(R Z7249 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z5073 u14 14) u78 78) u84 84),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1593 93),Z5608,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z6626 u64 64) u104 104) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3439,(R Z7497 u119 119),Z3439,Z3439⟩⟩,⟨⟨Z1091,(R (R Z5143 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1852,Z5976,Z1852,Z1852⟩,⟨Z2757,(R (R Z6831 u28 28) u104 104),Z2757,Z2757⟩,⟨Z3689,(R (R Z7636 u28 28) u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4131 u14 14) u78 78),(R (R (R Z7826 u44 44) u64 64) u128 128),(R u12 Z149 12)⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨Z2220,Z6256,Z2220,Z2220⟩,⟨(R Z2998 u106 106),Z7082,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u12 Z473 12),Z4366,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1483 29),Z5430,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3180 u64 64),(R Z7309 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z907,(R (R Z5090 u14 14) u78 78),Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5687 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6670 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3506,(R Z7524 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z1131,(R (R Z5161 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6004 u44 44),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,Z6850,Z2780,Z2780⟩,⟨Z3733,(R Z7668 u44 44),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R (R Z7687 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1140,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1140,Z1140⟩,⟨Z1935,(R Z6014 u119 119),Z1935,Z1935⟩,⟨Z2785,(R Z6860 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4139 u14 14) u78 78),(R (R (R Z7839 u64 64) u119 119) u128 128),(R u72 Z180 72)⟩,⟨(R Z1329 u28 28),Z5274,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2230,Z6270,Z2230,Z2230⟩,⟨Z3006,(R Z7088 u44 44),Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4410,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1488 93),Z5455,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6512 u28 28),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3202,(R Z7316 u119 119),Z3202,Z3202⟩⟩,⟨⟨Z929,(R (R Z5096 u14 14) u78 78),Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5701,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),Z6680,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3536,Z7529,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R Z7718 u28 28),Z35⟩,⟨Z1172,(R (R Z5189 u14 14) u78 78),Z1172,Z1172⟩,⟨(R Z1976 u104 104),Z6062,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2852,(R (R Z6900 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4171 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1376,Z5312,Z1376,Z1376⟩,⟨(R Z2293 u76 76),Z6382,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3035,Z7175,Z3035,Z3035⟩⟩,⟨⟨Z558,(R Z4596 u106 106),Z558,Z558⟩,⟨(R u29 Z1505 29),(R Z5525 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3263 u119 119),(R (R Z7349 u28 28) u119 119),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5113 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1787 u39 39),Z5759,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2653,Z6758,Z2653,Z2653⟩,⟨Z3591,(R (R Z7560 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3855,(R (R Z7758 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1212,(R Z5207 u84 84),Z1212,Z1212⟩,⟨(R (R Z2054 u8 8) u39 39),Z6124,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u113 Z2927 113),Z6950,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4242,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1403,(R Z5368 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z6430,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7231 u44 44),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z724,(R (R Z5061 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1566 29),Z5577,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R (R Z6602 u44 44) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z7383,Z3353,Z3353⟩⟩,⟨⟨Z1042,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1042,Z1042⟩,⟨Z1825,Z5858,Z1825,Z1825⟩,⟨(R u113 Z2714 113),Z6809,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3644,(R Z7606 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R Z7803 u104 104),(R u65 Z115 65)⟩,⟨(R Z1249 u84 84),Z5234,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2162 u44 44),(R Z6206 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2976,(R (R (R Z7015 u64 64) u104 104) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z420 1),Z4316,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5400 u84 84) u106 106),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2358 109),(R Z6466 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3103 u128 128),(R (R Z7265 u44 44) u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5635 u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6636 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,(R Z7505 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z1111,(R (R Z5148 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1860,(R Z5986 u28 28),Z1860,Z1860⟩,⟨Z2769,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2769,Z2769⟩,⟨Z3697,Z7646,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R Z7692 u28 28),(R u65 Z22 65)⟩,⟨Z1145,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1145,Z1145⟩,⟨Z1940,(R (R Z6026 u64 64) u128 128),Z1940,Z1940⟩,⟨Z2792,(R Z6864 u44 44),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4147 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R Z5294 u106 106),Z1344,Z1344⟩,⟨Z2237,(R (R Z6290 u64 64) u128 128),Z2237,Z2237⟩,⟨Z3016,Z7093,Z3016,Z3016⟩⟩,⟨⟨(R u12 Z517 12),Z4462,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1492 93),Z5467,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z6531 u28 28) u64 64) u128 128),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3208 u128 128),(R Z7321 u28 28),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5100 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1733,Z5716,Z1733,Z1733⟩,⟨(R Z2626 u119 119),(R (R (R Z6700 u64 64) u119 119) u128 128),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3547,(R Z7535 u119 119),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,Z7735,(R u1 Z39 1)⟩,⟨(R Z1196 u119 119),(R Z5193 u84 84),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6070 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2862 u64 64),Z6911,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z314,(R (R Z4176 u14 14) u78 78),Z314,Z314⟩,⟨(R Z1383 u28 28),(R Z5323 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2300 45),Z6402,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3042,(R Z7181 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R Z562 u76 76),(R Z4662 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),Z5531,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),Z6564,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z7357,Z3320,Z3320⟩⟩,⟨⟨Z992,(R (R Z5117 u14 14) u78 78),Z992,Z992⟩,⟨(R u103 Z1796 103),Z5785,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2665,Z6769,Z2665,Z2665⟩,⟨Z3615,(R Z7571 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R Z7770 u104 104),(R u65 Z71 65)⟩,⟨(R Z1224 u8 8),Z5213,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2107,Z6152,Z2107,Z2107⟩,⟨Z2946,(R (R Z6958 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z382 72),(R Z4254 u84 84),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1409,(R Z5376 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2324 109),Z6440,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,(R (R Z7240 u28 28) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5066 u14 14) u78 78) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),Z5584,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R Z6610 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,Z7489,Z3375,Z3375⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z5135 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1834,Z5872,Z1834,Z1834⟩,⟨Z2742,(R Z6818 u28 28),Z2742,Z2742⟩,⟨Z3652,(R (R (R Z7617 u44 44) u64 64) u128 128),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R (R Z7808 u104 104) u119 119),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z5248,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2210 u44 44),Z6216,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2987,(R (R Z7026 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),(R Z5409 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),Z6474,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7272 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5653,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6648 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R Z7512 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z1118,(R (R Z5153 u14 14) u78 78),Z1118,Z1118⟩,⟨(R Z1867 u104 104),Z5992,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2773,Z6842,Z2773,Z2773⟩,⟨Z3713,(R (R Z7659 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1149,(R (R Z5181 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1956,Z6038,Z1956,Z1956⟩,⟨(R Z2810 u39 39),Z6871,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4155 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1354,Z5300,Z1354,Z1354⟩,⟨Z2241,Z6354,Z2241,Z2241⟩,⟨Z3026,(R (R Z7117 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z522 12),Z4518,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),Z5480,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6536,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3233 u64 64),(R Z7332 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z944,(R (R Z5104 u14 14) u78 78),Z944,Z944⟩,⟨Z1737,Z5742,Z1737,Z1737⟩,⟨Z2645,(R Z6720 u28 28),Z2645,Z2645⟩,⟨Z3566,(R (R (R Z7545 u64 64) u104 104) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R Z7743 u104 104),(R u1 Z43 1)⟩,⟨(R Z1200 u119 119),(R Z5198 u84 84),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R (R u103 Z2029 103) u119 119),Z6080,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R (R Z2888 u119 119) u128 128),(R Z6924 u104 104),(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4183 u14 14) u78 78),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1390,(R Z5335 u84 84),Z1390,Z1390⟩,⟨(R u45 Z2312 45),Z6410,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3046,Z7206,Z3046,Z3046⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4691,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1535 93),Z5547,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R Z6573 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R (R Z7369 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z999,(R (R Z5122 u14 14) u78 78),Z999,Z999⟩,⟨(R u103 Z1809 103),Z5807,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u84 84),Z6774,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3619,(R (R Z7580 u28 28) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R (R (R Z7781 u44 44) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1231,Z5223,Z1231,Z1231⟩,⟨(R Z2133 u106 106),Z6186,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2958,(R Z6986 u28 28),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4273 u84 84),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1440,(R Z5381 u84 84),Z1440,Z1440⟩,⟨Z2329,(R Z6450 u28 28),Z2329,Z2329⟩,⟨Z3088,(R Z7245 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5070 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1590 93),(R Z5591 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R Z6620 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3390,(R Z7494 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,Z5964,Z1846,Z1846⟩,⟨Z2751,(R (R Z6828 u64 64) u128 128),Z2751,Z2751⟩,⟨Z3672,(R (R Z7632 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z7818 u44 44),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z5255,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2214 u44 44),Z6242,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2995 u106 106),(R (R Z7052 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z455,Z4356,Z455,Z455⟩,⟨(R u29 Z1475 29),Z5419,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),Z6484,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7291 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z895,(R (R (R Z5087 u14 14) u78 78) u84 84),Z895,Z895⟩,⟨(R Z1654 u128 128),Z5668,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2586 49),Z6656,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,(R Z7519 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z1122,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1122,Z1122⟩,⟨(R u45 Z1879 45),(R Z6000 u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2777,(R (R Z6847 u64 64) u128 128),Z2777,Z2777⟩,⟨Z3719,(R (R Z7663 u104 104) u119 119),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R u65 Z30 65)⟩,⟨Z1160,(R (R Z5185 u14 14) u78 78),Z1160,Z1160⟩,⟨(R Z1972 u104 104),Z6054,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2844,(R (R (R Z6880 u64 64) u119 119) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4166 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1358,Z5304,Z1358,Z1358⟩,⟨Z2285,Z6366,Z2285,Z2285⟩,⟨Z3031,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z554,Z4556,Z554,Z554⟩,⟨Z1500,Z5503,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z6542 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7343 u28 28),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z979,(R (R Z5109 u14 14) u78 78),Z979,Z979⟩,⟨Z1761,Z5748,Z1761,Z1761⟩,⟨Z2649,(R (R Z6747 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3572,(R (R (R Z7551 u44 44) u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R Z7748 u44 44),(R u65 Z63 65)⟩,⟨Z1205,(R Z5203 u84 84),Z1205,Z1205⟩,⟨Z2047,(R Z6088 u119 119),Z2047,Z2047⟩,⟨(R (R Z2892 u104 104) u128 128),Z6946,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4189 u84 84),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1394,(R Z5350 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R Z6422 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3050,(R Z7216 u28 28),Z3050,Z3050⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5555,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R Z6586 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,(R (R (R Z7376 u64 64) u104 104) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1008,(R (R Z5126 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1819,(R Z5839 u106 106),Z1819,Z1819⟩,⟨Z2681,(R Z6799 u44 44),Z2681,Z2681⟩,⟨Z3635,(R Z7589 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R (R Z7797 u44 44) u104 104),(R u1 Z101 1)⟩,⟨(R u72 Z1241 72),(R Z5228 u106 106),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2157 u44 44),Z6196,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2965,(R Z7001 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4302 u84 84),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5387 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2334 45),Z6458,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3098,(R Z7250 u44 44),Z3098,Z3098⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1594 93),Z5613,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R (R Z7500 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z1095,(R (R Z5144 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨Z2762,(R (R Z6832 u28 28) u44 44),Z2762,Z2762⟩,⟨Z3690,(R Z7637 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4134 u14 14) u78 78),(R (R (R (R Z7829 u44 44) u64 64) u119 119) u128 128),(R u12 Z150 12)⟩,⟨Z1316,Z5263,Z1316,Z1316⟩,⟨Z2222,Z6260,Z2222,Z2222⟩,⟨Z2999,Z7083,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z475 12),Z4370,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6496 u28 28),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3181 u64 64),Z7310,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z908,(R (R Z5091 u14 14) u78 78),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3512,Z7525,Z3512,Z3512⟩⟩,⟨⟨Z1132,(R (R Z5162 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6006,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2781,(R (R Z6855 u64 64) u128 128),Z2781,Z2781⟩,⟨Z3735,(R (R (R Z7672 u44 44) u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29514 ok29514)
