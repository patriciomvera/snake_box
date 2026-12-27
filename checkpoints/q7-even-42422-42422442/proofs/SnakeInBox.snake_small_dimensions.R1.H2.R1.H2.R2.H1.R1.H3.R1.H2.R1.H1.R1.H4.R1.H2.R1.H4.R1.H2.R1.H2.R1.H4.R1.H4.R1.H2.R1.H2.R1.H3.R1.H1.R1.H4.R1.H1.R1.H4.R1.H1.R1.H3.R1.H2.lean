import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s26543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296496611885096) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 6715425577628246376478) (lf 15772000427) (lf 15772000427)) (node (lf 1062962225558880396) (lf 140747891343368) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9372063017957968363734) (lf 140747420860436) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11342520455) (lf 1144013272338382900) (lf 11342520455) (lf 11342520455)) (node (lf 11363716799950764785700) (lf 9371954888128416448552) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1728715) (lf 891802894427799588) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 8560172045895129923620) (lf 3293443) (lf 3293443))) (node (node (lf 10537312403) (lf 1117004865827602499) (lf 10537312403) (lf 10537312403)) (node (lf 4362575917) (lf 918829986730311726) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 140753864188020) (lf 15906676933) (lf 15906676933)) (node (lf 3473723) (lf 140753059119208) (lf 3473723) (lf 3473723))) (node (node (lf 12953313437) (lf 7379508363183486566428) (lf 12953313437) (lf 12953313437)) (node (lf 13758931077) (lf 918839882334961728) (lf 13758931077) (lf 13758931077)) (node (lf 69826438291503) (lf 76971183046668) (lf 69826438291503) (lf 69826438291503)) (lf 3408255))) (node (node (node (lf 1597575) (lf 810742501865848876) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 8265006123018195828766) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513254010252525640) (lf 698140415144149006) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 141303956283625) (lf 82466593619990) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 42333143932939) (lf 900825489529700416) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424633258007) (lf 7896026213243641315372) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523603999) (lf 130852286480422) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 9076861023945032040484) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 1117010366271782998) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 7527136372163099492404) (lf 4362592303) (lf 4362592303)) (node (lf 16040927463) (lf 738665108900970504) (lf 16040927463) (lf 16040927463)) (node (lf 3227975) (lf 140750776565830) (lf 3227975) (lf 3227975))) (node (node (lf 29140078370853) (lf 7896071240443822080028) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 7896125307828606435400) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973843176) (lf 828744804337893390) (lf 15973843176) (lf 15973843176)) (lf 900809546141335580))) (node (node (node (lf 4630814725) (lf 1144021519279570988) (lf 4630814725) (lf 4630814725)) (node (lf 34637770711055) (lf 9150548917749667250206) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761367) (lf 81372115238932) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529118) (lf 1153030366324899862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1171471) (lf 1116998271643877440) (lf 1171471) (lf 1171471)) (node (lf 106115288719529) (lf 9371864818334892130348) (lf 106115288719529) (lf 106115288719529)) (node (lf 843811) (lf 107764488822852) (lf 843811) (lf 843811)) (node (lf 3522847) (lf 140753058463782) (lf 3522847) (lf 3522847))) (node (node (lf 188425) (lf 6641539521041959993372) (lf 188425) (lf 188425)) (node (lf 12819226783) (lf 9150548929844295155764) (lf 12819226783) (lf 12819226783)) (node (lf 128108608430249) (lf 101164197216264) (lf 128108608430249) (lf 128108608430249)) (lf 3375457)) (node (node (lf 8412526037914533249156) (lf 1008892084881047580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 8265105227498765598796) (lf 7047094345) (lf 7047094345)) (node (lf 16712114405) (lf 101164599607310) (lf 16712114405) (lf 16712114405)) (lf 1144021518205829148))) (node (node (node (lf 4764803079) (lf 1144009973803499566) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381414440) (lf 8264952085320225423400) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 794711) (lf 101165137092630) (lf 794711) (lf 794711)) (node (lf 141304358969569) (lf 882795691481890852) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1171597) (lf 1008916274136809539) (lf 1171597) (lf 1171597)) (node (lf 1007679) (lf 7084369475098456277038) (lf 1007679) (lf 1007679)) (node (lf 1876069) (lf 108862053679174) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 1062958370958917680) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663780156267462668) (lf 6641602571436743295004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 7896125297933001785398) (lf 581699) (lf 581699)) (node (lf 1941739) (lf 1152999579327774732) (lf 1941739) (lf 1941739)) (lf 3244399)) (node (node (lf 57727112224777) (lf 7379472335485979164702) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 129752774959212) (lf 15772262603) (lf 15772262603)) (node (lf 140204444672243) (lf 1153056754067488782) (lf 140204444672243) (lf 140204444672243)) (lf 918821190502998046)))) (node (node (node (node (lf 548869) (lf 819747502097350696) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 9150395795362336374814) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 738675560435449868) (lf 44535523106831) (lf 44535523106831)) (node (lf 9372063017957162926262) (lf 1153030366190682132) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 13490266249) (lf 878307492667850806) (lf 13490266249) (lf 13490266249)) (node (lf 134702322573461) (lf 7895990184446622285868) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321741) (lf 1071946881670430756) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 8781541981979301953572) (lf 3449251) (lf 3449251))) (node (node (lf 12147925125) (lf 117658683621454) (lf 12147925125) (lf 12147925125)) (node (lf 4094009373) (lf 9371864819434403758126) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 1152999579059339272) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 8707755023276515573828) (lf 3408193) (lf 3408193))) (node (node (lf 1843357) (lf 8264952078723155656732) (lf 1843357) (lf 1843357)) (node (lf 98530627489893313900199942) (lf 9371864829330008408128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718443) (lf 882782498147827724) (lf 17114718443) (lf 17114718443)) (lf 3539327))) (node (node (node (lf 1335443) (lf 900827139401121836) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 7896107270340352737310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1990867) (lf 101165472792590) (lf 1990867) (lf 1990867)) (node (lf 9445854497302812360888) (lf 140747554996246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9887797112474035109892) (lf 918839882200670272) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11437512784544503578646) (lf 7379562415175108132908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114587351) (lf 12348424219) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 127550328537126) (lf 3424537) (lf 3424537))) (node (node (lf 100615985488007) (lf 1117015863829921888) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 7527172400960118521908) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 1153056757825585222) (lf 3457357) (lf 3457357))) (node (node (lf 88255274378863047984037892) (lf 7527172387765978988572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 963880277192065096) (lf 5436416071) (lf 5436416071)) (node (lf 7986913395) (lf 828752500919402510) (lf 7986913395) (lf 7986913395)) (lf 918820090991370268))) (node (node (node (lf 11074084997) (lf 878307492130979886) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943849737030778894) (lf 9372062969021915398174) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426781003847) (lf 85222083919892) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457101795695841518534718) (lf 1153055655092715542) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 43433863667727) (lf 1144019866924638272) (lf 43433863667727) (lf 43433863667727)) (node (lf 136902151184565) (lf 1144008871808450604) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876163) (lf 134152767889524) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 108863999754288) (lf 3309861) (lf 3309861))) (node (node (lf 237595) (lf 711654508266242076) (lf 237595) (lf 237595)) (node (lf 1441187619047702576) (lf 9372062981116543303732) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16712016041) (lf 8560172030501967134728) (lf 16712016041) (lf 16712016041)) (lf 3539297)) (node (node (lf 88859811084653856798556166) (lf 9150548916650155622428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 9371954907919625748556) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007269) (lf 1107986672933322766) (lf 2007269) (lf 2007269)) (lf 783715955963707422))) (node (node (node (lf 2617434119) (lf 864790088998453300) (lf 2617434119) (lf 2617434119)) (node (lf 7717953587) (lf 7527172394363048755240) (lf 7717953587) (lf 7717953587)) (node (lf 794697) (lf 1062934734277804054) (lf 794697) (lf 794697)) (node (lf 141304358772929) (lf 1062939679261065252) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1204243) (lf 1117002671837872200) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 8264961095818015064110) (lf 1564861) (lf 1564861)) (node (lf 7047258149) (lf 1107994370387132486) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 17180524592) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 774704903049543708) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 1008906378532208694) (lf 1630403) (lf 1630403)) (node (lf 15906676941) (lf 1153003977374351372) (lf 15906676941) (lf 15906676941)) (lf 3277173)) (node (node (lf 128105521160357) (lf 8264916051025648255006) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 738675560167014408) (lf 59928820162629) (lf 59928820162629)) (node (lf 140204444672215) (lf 828744804740546580) (lf 140204444672215) (lf 140204444672215)) (lf 963859941058854942)))) (node (node (node (node (lf 1106053) (lf 1008898686447255592) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 7527091324072197799966) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 882790748511567884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147497) (lf 738672804811276310) (lf 8121147497) (lf 8121147497))) (node (node (lf 2885787659) (lf 1008906378532012067) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460757) (lf 7379508371979579588652) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510338135) (lf 3221536795) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 1044925280483409956) (lf 3383707) (lf 3383707))) (node (node (lf 3691175955) (lf 136347495546915) (lf 3691175955) (lf 3691175955)) (node (lf 12685058221) (lf 1144009971320078382) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 8781316786604770230280) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 1071964470836330564) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 7527091322972686172188) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 1144019866924728384) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114718383) (lf 1153030365653811212) (lf 17114718383) (lf 17114718383)) (lf 756694358065217564))) (node (node (node (lf 872488965) (lf 963864884029186092) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 7896125284738862252062) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443400389) (lf 1044920335231418382) (lf 16443400389) (lf 16443400389)) (node (lf 17248985325) (lf 891813891356016662) (lf 17248985325) (lf 17248985325))) (node (node (lf 11610988677) (lf 107215269249088) (lf 11610988677) (lf 11610988677)) (node (lf 1107989974287311026) (lf 7527172396562072010796) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1843297) (lf 108862053597232) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 127555697704998) (lf 3473693) (lf 3473693))) (node (node (lf 819742003734659206) (lf 1144037459110920259) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341855) (lf 8265060178308352278580) (lf 8523341855) (lf 8523341855)) (node (lf 13282196222757368004648) (lf 74772159709192) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211601) (lf 140753461166160) (lf 3211601) (lf 3211601))) (node (node (lf 95119098552453) (lf 9150485866255372320796) (lf 95119098552453) (lf 95119098552453)) (node (lf 4899528713) (lf 9371909869724328706120) (lf 4899528713) (lf 4899528713)) (node (lf 1108019665060905138) (lf 8560027918612425900046) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 963856087936163868))) (node (node (node (lf 13221601413) (lf 95668451000366) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 774711500119310376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122609976533143) (lf 1107970730417373204) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061708849987774) (lf 891802890870767652) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 9961593105864873598982) (lf 109956397858851) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1116998273120780468) (lf 9150593961442522431532) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892547) (lf 891820488761327684) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 130854232637488) (lf 3227943) (lf 3227943))) (node (node (lf 1269907) (lf 9371657643955939688476) (lf 1269907) (lf 1269907)) (node (lf 175926223028272) (lf 7896071254737473241142) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449960491) (lf 8781541966586139164680) (lf 7449960491) (lf 7449960491)) (lf 3211625)) (node (node (lf 26940786663461) (lf 9372062967922403770396) (lf 26940786663461) (lf 26940786663461)) (node (lf 127556839325892) (lf 1144031961552699470) (lf 127556839325892) (lf 127556839325892)) (node (lf 2023543) (lf 891790796914212878) (lf 2023543) (lf 2023543)) (lf 878300893987373086))) (node (node (node (lf 10134560903) (lf 963869287243235380) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 9150485872852442087464) (lf 12282388627) (lf 12282388627)) (node (lf 761931) (lf 140747891458070) (lf 761931) (lf 761931)) (node (lf 2105569) (lf 140748494602276) (lf 2105569) (lf 2105569))) (node (node (lf 3422740499) (lf 112161125417036) (lf 3422740499) (lf 3422740499)) (node (lf 1564851) (lf 7896071250339426730030) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 130852286480464) (lf 7852564549) (lf 7852564549)) (node (lf 3473717) (lf 140753998102576) (lf 3473717) (lf 3473717))) (node (node (lf 10551960982613777399822) (lf 9371720694350722990108) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 55530505150469) (lf 9150548930943806783542) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906480301) (lf 7231862344203410636812) (lf 15906480301) (lf 15906480301)) (lf 3309943)) (node (node (lf 127555698237604) (lf 7084333437505344225310) (lf 127555698237604) (lf 127555698237604)) (node (lf 100344827939109294114947084) (lf 882790748243132424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905775308983) (lf 738671705299648532) (lf 136905775308983) (lf 136905775308983)) (lf 1008913529518686238)))) (node (node (node (node (lf 1597573) (lf 1144006675268616232) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 7379562407478526738462) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523156041) (lf 1062934733606715404) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905775554745) (lf 738672807629848598) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624500363) (lf 1116992774085738550) (lf 13624500363) (lf 13624500363)) (node (lf 9002857884217955877012) (lf 9371756731943835041836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523604055) (lf 108862053597222) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 1107975676206120996) (lf 3293449) (lf 3293449))) (node (node (lf 5838921751) (lf 139646433083459) (lf 5838921751) (lf 5838921751)) (node (lf 1548461) (lf 9150593962542034059310) (lf 1548461) (lf 1548461)) (node (lf 7449927719) (lf 7305586267904576503816) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 1153055658179723332) (lf 3293509) (lf 3293509))) (node (node (lf 1351843) (lf 9371765730346996776988) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 9150593972437638709312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17248936169) (lf 9076861010750892507148) (lf 17248936169) (lf 17248936169)) (lf 810733699330375708))) (node (node (node (lf 1409392645) (lf 1116987276527599660) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060967) (lf 1008893184392675358) (lf 61026184060967) (lf 61026184060967)) (node (lf 14094467220) (lf 738675560972320788) (lf 14094467220) (lf 14094467220)) (node (lf 17181868220) (lf 7305793441184017317910) (lf 17181868220) (lf 17181868220))) (node (node (lf 13758734477) (lf 1008911876090232867) (lf 13758734477) (lf 13758734477)) (node (lf 1107989974220161174) (lf 918828887218683948) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 130852286480432) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 108857020432422) (lf 3408159) (lf 3408159))) (node (node (lf 963870386419851398) (lf 1144050657881211000) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114341567) (lf 1008905279020580916) (lf 17114341567) (lf 17114341567)) (node (lf 13282196222757233557544) (lf 74772159791112) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391835) (lf 1153056760375722092) (lf 3391835) (lf 3391835))) (node (node (lf 125906229502117) (lf 8265060165114212745244) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 963882476215320652) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905641320629) (lf 9076536752677232869390) (lf 136905641320629) (lf 136905641320629)) (lf 1116982328255512604))) (node (node (node (lf 1105927) (lf 1008901984982138926) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 7527055300772736909352) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 82466593529878) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105599) (lf 1071946878649942052) (lf 2105599) (lf 2105599))) (node (node (lf 11745222791) (lf 963880277192015907) (lf 11745222791) (lf 11745222791)) (node (lf 516157) (lf 7527082325669036064814) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 1071964473856475204) (lf 1925283) (lf 1925283)) (node (lf 3457321) (lf 891820483057057840) (lf 3457321) (lf 3457321))) (node (node (lf 51129237020685) (lf 7895963154052764991516) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559295) (lf 7896107283534492270646) (lf 17248559295) (lf 17248559295)) (node (lf 15772246187) (lf 1071931485487497224) (lf 15772246187) (lf 15772246187)) (lf 3244397)) (node (node (lf 57727649128487) (lf 8264898036627138740254) (lf 57727649128487) (lf 57727649128487)) (node (lf 127556839325832) (lf 9150593984532266614870) (lf 127556839325832) (lf 127556839325832)) (node (lf 66528440148023) (lf 1153049057485979662) (lf 66528440148023) (lf 66528440148023)) (lf 864777994370547742))) (node (node (node (lf 13355901063) (lf 1008913530995081268) (lf 13355901063) (lf 13355901063)) (node (lf 29140480991253) (lf 1008898681950814248) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608356753915930) (lf 101166076878884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249018049) (lf 1062950678135930916) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220629) (lf 1008918477656555596) (lf 1220629) (lf 1220629)) (node (lf 1466523) (lf 7527172397661583638574) (lf 1466523) (lf 1466523)) (node (lf 16443580645) (lf 1071984265065775208) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 108863999836230) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 7895990175650529263644) (lf 14966579351) (lf 14966579351)) (node (lf 11953940561512599404548) (lf 7896107289032050409536) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 101164465307660) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 3154485291) (lf 7895990176750040891422) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1062934733338279944) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204310323415) (lf 738671708118220820) (lf 140204310323415) (lf 140204310323415)) (lf 1144003926154002462))))) (node (node (node (node (node (lf 90117) (lf 783718705078321192) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 810734799580200990) (lf 11745452171) (lf 11745452171)) (node (lf 129756131000460) (lf 698136016963354636) (lf 129756131000460) (lf 129756131000460)) (node (lf 9372063017957968363702) (lf 7305793440084505690132) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 13490004103) (lf 1144013269854871604) (lf 13490004103) (lf 13490004103)) (node (lf 11363716799950764785684) (lf 7379481350381815316524) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728667) (lf 90170356006948) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 891802891542118436) (lf 3326211) (lf 3326211))) (node (node (lf 12147925139) (lf 1117004870861127756) (lf 12147925139) (lf 12147925139)) (node (lf 4362575901) (lf 7896125293534955274286) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 140753998405750) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 1108015263054217324) (lf 3506491) (lf 3506491))) (node (node (lf 1581215) (lf 7527082315773431414812) (lf 1581215) (lf 1581215)) (node (lf 8412634141899923931268) (lf 7896125303430559924288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438094895) (lf 140746883989516) (lf 69826438094895) (lf 69826438094895)) (lf 3441023))) (node (node (node (lf 1204363) (lf 819749701120606252) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 9150449838557864919070) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513262256791076936) (lf 738675560569667598) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 136905641238713) (lf 101165136396310) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 24740957888517) (lf 900825483422752832) (lf 24740957888517) (lf 24740957888517)) (node (lf 65424633159703) (lf 8264961094718503436332) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321431) (lf 134150821412902) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 9076870031144286797860) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 1117010363385823299) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 7896071253637961613364) (lf 4362592287) (lf 4362592287)) (node (lf 16577798375) (lf 828752500516749320) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 1153049061244076102) (lf 3260743) (lf 3260743))) (node (node (lf 29140078338053) (lf 8265006121918684200988) (lf 29140078338053) (lf 29140078338053)) (node (lf 4899528773) (lf 8265060189303468556360) (lf 4899528773) (lf 4899528773)) (node (lf 17181819116) (lf 1153003977508569102) (lf 17181819116) (lf 17181819116)) (lf 900805692213452828))) (node (node (node (lf 78582687194285503361908741) (lf 810743601377476654) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 61026049777679) (lf 9371909846634584522782) (lf 61026049777679) (lf 61026049777679)) (node (lf 7986667591) (lf 101165472841748) (lf 7986667591) (lf 7986667591)) (node (lf 14093884496544902529086) (lf 140747555340310) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 25840603750411) (lf 1116998268757762112) (lf 25840603750411) (lf 25840603750411)) (node (lf 136902151184567) (lf 963864884029276204) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 108864000450630) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 1108015258624950310) (lf 3178789) (lf 3178789))) (node (node (lf 172041) (lf 7084261378811794538524) (lf 172041) (lf 172041)) (node (lf 17114325167) (lf 9371909858729212428340) (lf 17114325167) (lf 17114325167)) (node (lf 15638241481) (lf 140749837500424) (lf 15638241481) (lf 15638241481)) (lf 3408225)) (node (node (lf 8412526040113556504708) (lf 1116978477548552220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416009) (lf 9150548943038434689100) (lf 5436416009) (lf 5436416009)) (node (lf 2040053) (lf 78070694674446) (lf 2040053) (lf 2040053)) (lf 756694358199435294))) (node (node (node (lf 1543626759) (lf 1144009971319988270) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 8264961092519480180776) (lf 1466419) (lf 1466419)) (node (lf 712777) (lf 891797948437413910) (lf 712777) (lf 712777)) (node (lf 141304358969537) (lf 891802890870849572) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1171593) (lf 1008916280780783688) (lf 1171593) (lf 1171593)) (node (lf 417835) (lf 7379517380278345973806) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 140750776483888) (lf 3457327) (lf 3457327))) (node (node (lf 10537312397) (lf 6715389547731715719196) (lf 10537312397) (lf 10537312397)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 15906726093) (lf 6051198665889813790732) (lf 15906726093) (lf 15906726093)) (lf 3285391)) (node (node (lf 57727649128457) (lf 7527046288075924013086) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 698134917183275016) (lf 13758980235) (lf 13758980235)) (node (lf 136905775538391) (lf 6051207677487115059220) (lf 136905775538391) (lf 136905775538391)) (lf 918841536971112478)))) (node (node (node (node (lf 90119) (lf 864783498371137576) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 9371756724247253647390) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232238784527) (lf 85221546704908) (lf 52232238784527) (lf 52232238784527)) (node (lf 9372058511608756486326) (lf 140747421122580) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 900812293645844612) (lf 900819991971561526) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973625493) (lf 8264925065921484406828) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321693) (lf 1098968479434702884) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 9002902910864219226148) (lf 3482023) (lf 3482023))) (node (node (lf 810733704834072708) (lf 123156241842254) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559221) (lf 963865983540903982) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1153030369411907652) (lf 3440961) (lf 3440961))) (node (node (lf 1843393) (lf 9150395794262824747036) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 963875879145553984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 1153029266142167052) (lf 16040943791) (lf 16040943791)) (lf 109962102112323))) (node (node (node (lf 1597587) (lf 918828892922937388) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674276) (lf 9150485867354883948574) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728659) (lf 882790748645785614) (lf 1728659) (lf 1728659)) (node (lf 1153058410315186360) (lf 101165136478230) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9887797121270128132100) (lf 918841539252813888) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 7896071249239915102252) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038111) (lf 12349300784) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 134148203610150) (lf 3375389) (lf 3375389))) (node (node (lf 118208171532423) (lf 1117015860944044099) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341879) (lf 8265042163909842763828) (lf 8523341879) (lf 8523341879)) (node (lf 16577781959) (lf 74770012225544) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 140753058463824) (lf 3359055) (lf 3359055))) (node (node (lf 88255274414891845003001860) (lf 900805692616146972) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 1117002666804363336) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986896947) (lf 7231862345302922264590) (lf 7986896947) (lf 7986896947)) (lf 918841536836894748))) (node (node (node (lf 13221568645) (lf 900815593925050414) (lf 13221568645) (lf 13221568645)) (node (lf 104465350082702) (lf 6420241649148895789096) (lf 104465350082702) (lf 104465350082702)) (node (lf 65426780905495) (lf 1044920335634071572) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358953199) (lf 90163175014436) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 9961448981879698046982) (lf 1144021520621748288) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136901614280873) (lf 8265105209906579554348) (lf 136901614280873) (lf 136901614280873)) (node (lf 1876131) (lf 135252279517302) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 12348686384) (lf 3326245) (lf 3326245))) (node (node (lf 253979) (lf 7895918118056491204636) (lf 253979) (lf 253979)) (node (lf 1441187619047702576) (lf 7379562420672666271798) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638012073) (lf 891787498379329544) (lf 15638012073) (lf 15638012073)) (lf 3195235)) (node (node (lf 88859811120682653817520134) (lf 9371909845535072895004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 9372062994310682837068) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547829) (lf 140749837549582) (lf 16443547829) (lf 16443547829)) (lf 783713201077731358))) (node (node (node (lf 4764917767) (lf 900827139937992756) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 900812289685913640) (lf 12282405043) (lf 12282405043)) (node (lf 991329) (lf 1071941933532561430) (lf 991329) (lf 991329)) (node (lf 2105593) (lf 1071946878650023972) (lf 2105593) (lf 2105593))) (node (node (lf 1543675923) (lf 1144024267454660680) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 9150404811357684154414) (lf 1548467) (lf 1548467)) (node (lf 7852630117) (lf 140750777180230) (lf 7852630117) (lf 7852630117)) (node (lf 3375413) (lf 140753058463792) (lf 3375413) (lf 3375413))) (node (node (lf 10551816850382935736334) (lf 7895981168451274506268) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1663171) (lf 1116992771199713334) (lf 1663171) (lf 1663171)) (node (lf 15906676909) (lf 738667307253137420) (lf 15906676909) (lf 15906676909)) (lf 3211639)) (node (node (lf 128104447385737) (lf 9150359766565317345310) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 85221278269448) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204444672183) (lf 7305586274501646270484) (lf 140204444672183) (lf 140204444672183)) (lf 963857187447791646)))) (node (node (node (node (lf 1138821) (lf 1008913530189774888) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 7896026205547059920926) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 891797947766325260) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121131113) (lf 738672805482364950) (lf 8121131113) (lf 8121131113))) (node (node (lf 9597722763) (lf 1008906383028650038) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338127) (lf 10402267174) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 1062939679261327396) (lf 3178761) (lf 3178761))) (node (node (lf 2080563207) (lf 136350381572174) (lf 2080563207) (lf 2080563207)) (node (lf 12685058205) (lf 8265105211006091182126) (lf 12685058205) (lf 12685058205)) (node (lf 7047274535) (lf 1153002877594271752) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 140750642348100) (lf 3178821) (lf 3178821))) (node (node (lf 319523) (lf 819740899323330588) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 8265105220901695832128) (lf 118210990497927) (lf 118210990497927)) (node (lf 1144045712696983726) (lf 1062926485121794060) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 774708756574732316))) (node (node (node (lf 1409359877) (lf 1008900885470511148) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 8265060166213724373022) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 1062934733740933134) (lf 14161584277) (lf 14161584277)) (node (lf 17248985277) (lf 101165136740374) (lf 17248985277) (lf 17248985277))) (node (node (lf 13758472325) (lf 963875884313002048) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 7896107278036934131756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348688) (lf 10402529328) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 17181376550) (lf 3490077) (lf 3490077))) (node (node (lf 963857191810515078) (lf 1144037463741677664) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575607) (lf 9150503893848021368884) (lf 12953575607) (lf 12953575607)) (node (lf 13282128667113555558440) (lf 140746615472136) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244369) (lf 9076861061328427384936) (lf 3244369) (lf 3244369))) (node (node (lf 99517145063557) (lf 9371846795140289593372) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 9150593976835685220424) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007157) (lf 8707601871202370748430) (lf 2007157) (lf 2007157)) (lf 1008895937198424092))) (node (node (node (lf 11074183301) (lf 107214061289518) (lf 11074183301) (lf 11074183301)) (node (lf 130854635823246) (lf 7895981175048344272936) (lf 130854635823246) (lf 130854635823246)) (node (lf 135804116066455) (lf 140747421474836) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708313116862) (lf 90165322498084) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10671480971) (lf 109962102161480) (lf 10671480971) (lf 10671480971)) (node (lf 1116994424628740264) (lf 9371954890327439704108) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1892515) (lf 107762542051396) (lf 1892515) (lf 1892515)) (node (lf 3260711) (lf 134152767569968) (lf 3260711) (lf 3260711))) (node (node (lf 1269899) (lf 6420223628153316507676) (lf 1269899) (lf 1269899)) (node (lf 175926223011888) (lf 8265006136212335362102) (lf 175926223011888) (lf 175926223011888)) (node (lf 16040960235) (lf 1153030365385375752) (lf 16040960235) (lf 16040960235)) (lf 3228009)) (node (node (lf 22542605918217) (lf 7379454321087469649950) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514207752328) (lf 1117015860944044110) (lf 110514207752328) (lf 110514207752328)) (node (lf 69827109511283) (lf 1153030365788028942) (lf 69827109511283) (lf 69827109511283)) (lf 819744752982736926))) (node (node (node (lf 13355786375) (lf 963869282075697204) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 7896125290236420390952) (lf 16308953267) (lf 16308953267)) (node (lf 1007709) (lf 140747555692566) (lf 1007709) (lf 1007709)) (node (lf 2105537) (lf 891813892295540772) (lf 2105537) (lf 2105537))) (node (node (lf 10134659219) (lf 112163272900684) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 8265006131814288850990) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 17180524571) (lf 7852564517) (lf 7852564517)) (node (lf 3506485) (lf 891820490707484740) (lf 3506485) (lf 3506485))) (node (node (lf 86441664369572064459407374) (lf 7379481341585722294300) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953832472922519257092) (lf 9150593966940080570422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676941) (lf 7305649320498383061004) (lf 15906676941) (lf 15906676941)) (lf 3342711)) (node (node (lf 127554691563656) (lf 7379481342685233922078) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344827939107644646129676) (lf 891797947497889800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140204310421719) (lf 738671705970737172) (lf 140204310421719) (lf 140204310421719)) (lf 1116982328389730334)))) (node (node (node (node (lf 1138823) (lf 1144021519011135528) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 7527136360068471586846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750412365) (lf 1071941932861472780) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303956300009) (lf 8560027923010472411158) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7453250302387237781643) (lf 1116992771199623222) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 7379517379178834346028) (lf 1499191) (lf 1499191)) (node (lf 6376054815) (lf 10402529318) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 140748494864420) (lf 3326217) (lf 3326217))) (node (node (lf 30238650327059) (lf 139651063988302) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548445) (lf 9371954891426951331886) (lf 1548445) (lf 1548445)) (node (lf 7986798663) (lf 675614716265152520) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 1044943972181082182) (lf 3342661) (lf 3342661))) (node (node (lf 1400995) (lf 7379562406379015110684) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 9371954901322555981888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248919785) (lf 6051198666989325418510) (lf 17248919785) (lf 17248919785)) (lf 819744752848519196))) (node (node (node (lf 2483134469) (lf 1116999921515298860) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 1116979577060179998) (lf 61026184060943) (lf 61026184060943)) (node (lf 16376283284) (lf 738671711003901972) (lf 16376283284) (lf 16376283284)) (node (lf 17181802684) (lf 882787995705966614) (lf 17181802684) (lf 17181802684))) (node (node (lf 95118293049477) (lf 1008911880586788928) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288719541) (lf 7896125292435443646508) (lf 106115288719541) (lf 106115288719541)) (node (lf 876645) (lf 134150821412912) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 140750776483878) (lf 3440927) (lf 3440927))) (node (node (lf 7896026205551422750854) (lf 6198817663272125448220) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292335) (lf 1116991671688085556) (lf 12819292335) (lf 12819292335)) (node (lf 16712016103) (lf 1044909887320358920) (lf 16712016103) (lf 16712016103)) (lf 3490139)) (node (node (lf 6641602578041397330052) (lf 9150503880653881835548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 1008918473160114252) (lf 7047028805) (lf 7047028805)) (node (lf 2007283) (lf 1153011674090078222) (lf 2007283) (lf 2007283)) (lf 1116978477548462108))) (node (node (node (lf 1006706695) (lf 1008901980485607470) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605737) (lf 783718699374067752) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108003719927611542) (lf 85222217875478) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249067233) (lf 1107975676205776932) (lf 17249067233) (lf 17249067233))) (node (node (lf 11745353871) (lf 963880282359513160) (lf 11745353871) (lf 11745353871)) (node (lf 516147) (lf 7896017207143898185774) (lf 516147) (lf 516147)) (node (lf 1990851) (lf 1098986071620747332) (lf 1990851) (lf 1990851)) (node (lf 3260715) (lf 107757508788272) (lf 3260715) (lf 3260715))) (node (node (lf 10478020865789331144716) (lf 8264898035527627112476) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17248559289) (lf 8265042165009354391606) (lf 17248559289) (lf 17248559289)) (node (lf 1071986469458493610) (lf 140746615816200) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3309933)) (node (node (lf 57727112241161) (lf 9150341752166807830558) (lf 57727112241161) (lf 57727112241161)) (node (lf 127556839309448) (lf 9371954913417183887446) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826975260727) (lf 9076861011850404134926) (lf 69826975260727) (lf 69826975260727)) (lf 878307491057238046))) (node (node (node (lf 891795199122014343) (lf 1116991674574110772) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 64324987412517) (lf 8265105207707556298792) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 140749837729828) (lf 3162371) (lf 3162371))) (node (node (lf 1946329107) (lf 1008918473160097859) (lf 1946329107) (lf 1946329107)) (node (lf 1400987) (lf 900815588220796974) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 1099005862830047336) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 140750777417798) (lf 3359035) (lf 3359035))) (node (node (lf 12819095695) (lf 8264925057125391384604) (lf 12819095695) (lf 12819095695)) (node (lf 13758963909) (lf 8265042170506912530496) (lf 13758963909) (lf 13758963909)) (node (lf 69826438324303) (lf 140746883907596) (lf 69826438324303) (lf 69826438324303)) (lf 3416479)) (node (node (lf 90068884478223274941366282) (lf 8264925058224903012382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756131049668) (lf 1071941932593037320) (lf 129756131049668) (lf 129756131049668)) (node (lf 140204310323383) (lf 101165002178580) (lf 140204310323383) (lf 140204310323383)) (lf 1144001175226966046))))) (node (node (node (node (node (lf 155653) (lf 878297596123529256) (lf 155653) (lf 155653)) (node (lf 15772016811) (lf 7896017198347805163550) (lf 15772016811) (lf 15772016811)) (node (lf 44535523139599) (lf 698139315498287116) (lf 44535523139599) (lf 44535523139599)) (node (lf 9372063017957968232630) (lf 882786896194338836) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11342520453) (lf 1144021519816441908) (lf 11342520453) (lf 11342520453)) (node (lf 11363716799950764670996) (lf 7527055302971760164908) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 8560181053094384680996) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 1144026463994478659) (lf 10537312389) (lf 10537312389)) (node (lf 4094074925) (lf 8265060175009817395246) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 7305541231908302716936) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 891820483728162884) (lf 3350935) (lf 3350935))) (node (node (lf 1843359) (lf 810733700068573212) (lf 1843359) (lf 1843359)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 13503584176538450182190) (lf 1062950676525318156) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3473791))) (node (node (node (lf 1335435) (lf 864785697394393132) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 9371810767442782191646) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791060552) (lf 85221680922638) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 141303956185273) (lf 891795194289373206) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 42334217674757) (lf 900827140743299136) (lf 42334217674757) (lf 42334217674757)) (node (lf 11437260579116744491030) (lf 9150404810258172526636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 17114603743) (lf 135250333057062) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 12348424230) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532435) (lf 1117010368419266646) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 15638257863) (lf 7305649318299359805448) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 9076861042636729712710) (lf 3293511) (lf 3293511))) (node (node (lf 55528894341157) (lf 9150449837458353291292) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181819112) (lf 738668406764765198) (lf 17181819112) (lf 17181819112)) (lf 900827138327379996))) (node (node (node (lf 9463472261) (lf 819750800632234030) (lf 9463472261) (lf 9463472261)) (node (lf 91276186993368266130636814) (lf 9150593953745941037086) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839052823) (lf 101165002874900) (lf 5839052823) (lf 5839052823)) (node (lf 14093884496544902398014) (lf 1153049058022850582) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 43432789794827) (lf 1116999922857476160) (lf 43432789794827) (lf 43432789794827)) (node (lf 136901614297257) (lf 1008900880974069804) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892581) (lf 12349300816) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 140753461166118) (lf 3195173) (lf 3195173))) (node (node (lf 153933104447496) (lf 7379409283991684235292) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325151) (lf 9150593965840568942644) (lf 17114325151) (lf 17114325151)) (node (lf 15638241449) (lf 7305793433487435923464) (lf 15638241449) (lf 15638241449)) (lf 3490145)) (node (node (lf 30239724216359) (lf 1144000075715428380) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 9371909871923351961676) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712114357) (lf 1062927584633159694) (lf 16712114357) (lf 16712114357)) (lf 774708756708950046))) (node (node (node (lf 2617368583) (lf 819754099167117364) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 7896071247040891846696) (lf 3691421747) (lf 3691421747)) (node (lf 991319) (lf 85222218137622) (lf 991319) (lf 991319)) (node (lf 17249067233) (lf 90165322580004) (lf 17249067233) (lf 17249067233))) (node (node (lf 1155209) (lf 1117002669690388552) (lf 1155209) (lf 1155209)) (node (lf 1007667) (lf 819750794927980590) (lf 1007667) (lf 1007667)) (node (lf 7852597349) (lf 1062958374113345606) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 129749620490288) (lf 3506479) (lf 3506479))) (node (node (lf 12684861589) (lf 7084324429206577840156) (lf 12684861589) (lf 12684861589)) (node (lf 680003) (lf 9150503894947532996662) (lf 680003) (lf 680003)) (node (lf 15906726061) (lf 6051207673089068548108) (lf 15906726061) (lf 15906726061)) (lf 3342703)) (node (node (lf 10920688686960707141640) (lf 774706002561171486) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1053954476615417994) (lf 698136016694919176) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905775538359) (lf 675621310516346900) (lf 136905775538359) (lf 136905775538359)) (lf 86866653634590)))) (node (node (node (node (lf 155659) (lf 92369916117032) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 7084369466302363254814) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 85221546786828) (lf 61028331806735) (lf 61028331806735)) (node (lf 2039929) (lf 1153049057888632852) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 900827140072210486) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 9371729710346070769708) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241755165) (lf 1107975678689460260) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 9076689887159191650340) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 123151745400899) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1008901980485697582) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 7305577260705321746440) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 1044942872669454404) (lf 3506497) (lf 3506497))) (node (node (lf 123158188507292) (lf 9371756723147742019612) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217821732469624815622) (lf 1008911876090347584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718439) (lf 891789697402585100) (lf 17114718439) (lf 17114718439)) (lf 136350381572163))) (node (node (node (lf 7158066364012550996100) (lf 918841537910636588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 9371846796239801221150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 891797947900542990) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410180968632) (lf 1107967979624464406) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11610988683) (lf 105564055650368) (lf 11610988683) (lf 11610988683)) (node (lf 135802505322647) (lf 8265006130714777223212) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587295) (lf 12349038640) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 135247849455654) (lf 3391773) (lf 3391773))) (node (node (lf 118209782210711) (lf 1117015865977405536) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 9150485879449511854132) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 101164196872200) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 1108015258624950352) (lf 3457359) (lf 3457359))) (node (node (lf 88255274414894044026257412) (lf 7896107269240841109532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 8265105225299742343240) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577896691) (lf 7305649321597894688782) (lf 16577896691) (lf 16577896691)) (lf 85767142006812))) (node (node (node (lf 10000375941) (lf 918829992434565166) (lf 10000375941) (lf 10000375941)) (node (lf 130854635823274) (lf 7379472340983537303592) (lf 130854635823274) (lf 130854635823274)) (node (lf 103367511432038389123694614) (lf 1062934734143586324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153061708850118878) (lf 101166075920420) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 9961593097067773902854) (lf 918844280247222339) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 136902151184553) (lf 9150548925446248644652) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925351) (lf 17181376667) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 127555697705008) (lf 3162407) (lf 3162407))) (node (node (lf 1286299) (lf 8264852999531353325596) (lf 1286299) (lf 1286299)) (node (lf 175926223028284) (lf 7527136373262611120182) (lf 175926223028284) (lf 175926223028284)) (node (lf 9150634525732254580904) (lf 8560181037701221892104) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309923)) (node (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 1008923970718318670) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007221) (lf 882783597659455502) (lf 2007221) (lf 2007221)) (lf 810737553727979550))) (node (node (node (lf 4765048839) (lf 918833290969448500) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 7896107275837910876200) (lf 12148170899) (lf 12148170899)) (node (lf 991305) (lf 1107970730551590934) (lf 991305) (lf 991305)) (node (lf 17249018081) (lf 1098968476816900132) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422724115) (lf 1144024264971190339) (lf 3422724115) (lf 3422724115)) (node (lf 1548459) (lf 9371765740242601426990) (lf 1548459) (lf 1548459)) (node (lf 7315693637) (lf 127553751547984) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 1108015258624950320) (lf 3391797) (lf 3391797))) (node (node (lf 10551960965571011592206) (lf 8264916049926136627228) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1728707) (lf 1144014369366589494) (lf 1728707) (lf 1728707)) (node (lf 1941709) (lf 738667307924226060) (lf 1941709) (lf 1941709)) (lf 3252619)) (node (node (lf 128105521160329) (lf 9371720695450234617886) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162573) (lf 85221278351368) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905775440087) (lf 675621313334919188) (lf 136905775440087) (lf 136905775440087)) (lf 1008895937332641822)))) (node (node (node (node (lf 1204357) (lf 1116985077504344104) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 8264961087021922041886) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465358) (lf 85221547048972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303956300021) (lf 828752501456273430) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 11476787339) (lf 1008906378532118582) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 7896017206044386557996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8523620447) (lf 12349300774) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 1071946878650286116) (lf 3211529) (lf 3211529))) (node (node (lf 3691241495) (lf 136347495546947) (lf 3691241495) (lf 3691241495)) (node (lf 1548469) (lf 9150548926545760272430) (lf 1548469) (lf 1548469)) (node (lf 7986864231) (lf 675614713446580232) (lf 7986864231) (lf 7986864231)) (node (lf 3195205) (lf 1153049061109858372) (lf 3195205) (lf 3195205))) (node (node (lf 352291) (lf 7896026204447548293148) (lf 352291) (lf 352291)) (node (lf 1035945575462789314) (lf 9150548936441364922432) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960233) (lf 140746884251660) (lf 16040960233) (lf 16040960233)) (lf 783715955829489692))) (node (node (node (lf 2483101701) (lf 1008900880973979692) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349415) (lf 9150503881753393463326) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443285653) (lf 1071941932995690510) (lf 16443285653) (lf 16443285653)) (node (lf 17181868268) (lf 1107986673470193686) (lf 17181868268) (lf 17181868268))) (node (node (lf 11611119757) (lf 963875879145463872) (lf 11611119757) (lf 11611119757)) (node (lf 1107986675685277846) (lf 9150485875051465343020) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 17248821471) (lf 127553751547952) (lf 17248821471) (lf 17248821471)) (node (lf 3522845) (lf 107757508788262) (lf 3522845) (lf 3522845))) (node (node (lf 963870386419851410) (lf 1144050655733727352) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575599) (lf 9371864822732938641460) (lf 12953575599) (lf 12953575599)) (node (lf 108807751456828358694338600) (lf 101164196954120) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424599) (lf 9076870070726705397868) (lf 3424599) (lf 3424599))) (node (node (lf 125905424130181) (lf 918820091125661724) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436416069) (lf 9371954905720602493000) (lf 5436416069) (lf 5436416069)) (node (lf 1675405039932162148) (lf 8781388847497343172622) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 1008892084880957468))) (node (node (node (lf 13221666949) (lf 963865988708352046) (lf 13221666949) (lf 13221666949)) (node (lf 26941189365801) (lf 8264916056523206393896) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951430) (lf 738675561106538518) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1148553160883421374) (lf 1044925280483065892) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11745222795) (lf 109956397858883) (lf 11745222795) (lf 11745222795)) (node (lf 1116998273120780456) (lf 9372062976718496792620) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990891) (lf 1044942876092203076) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 135252279214128) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 6641584557038233780252) (lf 1286173) (lf 1286173)) (node (lf 12953575609) (lf 9371810780636921724982) (lf 12953575609) (lf 12953575609)) (node (lf 15906726091) (lf 1044909887320621064) (lf 15906726091) (lf 15906726091)) (lf 3309929)) (node (node (lf 57727112241189) (lf 7527028273677414498334) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044945627757707400) (lf 1144037459110920270) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69827109511255) (lf 1071934784022380558) (lf 69827109511255) (lf 69827109511255)) (lf 878301993499017246))) (node (node (node (lf 10134610055) (lf 1008905283517022260) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 8265060171711282511912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007711) (lf 90170355662884) (lf 1007711) (lf 1007711)) (node (lf 17248821441) (lf 101166076264484) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 963882481382768716) (lf 12013707411) (lf 12013707411)) (node (lf 1564827) (lf 9150449847353957941294) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 17181139024) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 107764488208452) (lf 3359031) (lf 3359031))) (node (node (lf 10671546511) (lf 7527055294175667142684) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 738667310071709708) (lf 15906676909) (lf 15906676909)) (lf 3449251)) (node (node (lf 127555698237576) (lf 7527055295275178770462) (lf 127555698237576) (lf 127555698237576)) (node (lf 130305886871749) (lf 85221278613512) (lf 130305886871749) (lf 130305886871749)) (node (lf 140204310421687) (lf 828752501322055700) (lf 140204310421687) (lf 140204310421687)) (lf 1116979577060089886)))) (node (node (node (node (lf 1204359) (lf 783720904101576748) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 864777995108745246) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412361) (lf 1098963530625744908) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303956299961) (lf 9076536757075279380502) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1155085) (lf 1144014371850010678) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 7527091331768779194412) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604047) (lf 127553751547942) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 8781695104366632828964) (lf 3195149) (lf 3195149))) (node (node (lf 47830836371475) (lf 1008923970718318659) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 9372062977818008420398) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 8781325793804024987656) (lf 7986798631) (lf 7986798631)) (node (lf 3162439) (lf 1062958370958999622) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 7527136358968959959068) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 9372062987713613070400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753462198504) (lf 828743704826249230) (lf 140753462198504) (lf 140753462198504)) (lf 864780749122306076))) (node (node (node (lf 4630618117) (lf 1144008874291871788) (lf 4630618117) (lf 4630618117)) (node (lf 25841409253391) (lf 1144001175227056158) (lf 25841409253391) (lf 25841409253391)) (node (lf 134154513055892) (lf 85222083575828) (lf 134154513055892) (lf 134154513055892)) (node (lf 16376496316) (lf 1153029266813255702) (lf 16376496316) (lf 16376496316))) (node (node (lf 112711552835717) (lf 1008911876090257472) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107974313) (lf 8265060173910305767468) (lf 101717107974313) (lf 101717107974313)) (node (lf 942181) (lf 135250333057072) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 130849266335782) (lf 3473695) (lf 3473695))) (node (node (lf 1543675913) (lf 6346391615862070296604) (lf 1543675913) (lf 1543675913)) (node (lf 12819292319) (lf 1144013269854961716) (lf 12819292319) (lf 12819292319)) (node (lf 15638257865) (lf 140746615554056) (lf 15638257865) (lf 15638257865)) (lf 3539291)) (node (node (lf 8412526040113757855906) (lf 9371864809538799108124) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899512329) (lf 1117004865827618892) (lf 4899512329) (lf 4899512329)) (node (lf 16443662517) (lf 78070694592526) (lf 16443662517) (lf 16443662517)) (lf 1144003926019784732))) (node (node (node (lf 1543577607) (lf 1008913530592428078) (lf 1543577607) (lf 1543577607)) (node (lf 1369121227842879528) (lf 7895990182247599030312) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553853078) (lf 82471626866710) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249067201) (lf 140748494520356) (lf 17249067201) (lf 17249067201))) (node (node (lf 783713206178758790) (lf 963880277192015939) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516139) (lf 8264952088618760306734) (lf 516139) (lf 516139)) (node (lf 1990819) (lf 140750642962500) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 140750642249776) (lf 3391789) (lf 3391789))) (node (node (lf 10478164998020038606868) (lf 9371702679952213475356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151800) (lf 9371846809433940754486) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 9076861008551869251592) (lf 1941613) (lf 1941613)) (lf 3342701)) (node (node (lf 26940786647049) (lf 6641602572536254922782) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 9372062999808240975958) (lf 1663051) (lf 1663051)) (node (lf 69826975031351) (lf 1153052356020912142) (lf 69826975031351) (lf 69826975031351)) (lf 900809546275553310))) (node (node (node (lf 1122313) (lf 1116991671687995444) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 9150548923247225389096) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 891802890870751259) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 7305793448880598712356) (lf 3195139) (lf 3195139))) (node (node (lf 3556941843) (lf 1008918479804039244) (lf 3556941843) (lf 3556941843)) (node (lf 855787295240175770) (lf 7896107279136445759534) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15638241445) (lf 1108013062084804712) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 129754720993360) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140077751713934) (lf 9150368772665060474908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490495621) (lf 9150485886046581620800) (lf 13490495621) (lf 13490495621)) (node (lf 69826438324271) (lf 101164465389580) (lf 69826438324271) (lf 69826438324271)) (lf 3359103)) (node (node (lf 11745468587) (lf 9150368773764572102686) (lf 11745468587) (lf 11745468587)) (node (lf 112713499443340) (lf 1098963530357309448) (lf 112713499443340) (lf 112713499443340)) (node (lf 140204310192311) (lf 101165002260500) (lf 140204310192311) (lf 140204310192311)) (lf 1144021518340046878))))) (node (node (node (node (node (lf 286725) (lf 810740302842593320) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 8264952079822667284510) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806791) (lf 698140415009931276) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150697582724241866934) (lf 1153029266679037972) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13490004101) (lf 864791194952532022) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740197) (lf 783720898397323308) (lf 101716973740197) (lf 101716973740197)) (node (lf 122059885199514) (lf 1062939682415673380) (lf 122059885199514) (lf 122059885199514)) (node (lf 3424517) (lf 8707755005684329529380) (lf 3424517) (lf 3424517))) (node (node (lf 12147990677) (lf 1144026468625399884) (lf 12147990677) (lf 12147990677)) (node (lf 4094074909) (lf 9150503890549486485550) (lf 4094074909) (lf 4094074909)) (node (lf 16443547813) (lf 639585916427550728) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 8560181070686570725444) (lf 3375425) (lf 3375425))) (node (node (lf 1581213) (lf 7896017197248293535772) (lf 1581213) (lf 1581213)) (node (lf 43435608825863) (lf 9150503900445091135552) (lf 43435608825863) (lf 43435608825863)) (node (lf 13503516619794991923246) (lf 140749837533196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506559))) (node (node (node (lf 1597579) (lf 900814494413422636) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 7527172388865490616350) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761491) (lf 85221681004558) (lf 1761491) (lf 1761491)) (node (lf 1153058410315284712) (lf 1107967979624382486) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 42334217805837) (lf 918839888039215168) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578662) (lf 9371765739143089799212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321375) (lf 17181138982) (lf 15101321375) (lf 15101321375)) (node (lf 3326223) (lf 5369102374) (lf 3326223) (lf 3326223))) (node (node (lf 118209782145171) (lf 1144031961552699459) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 9150449850652492824628) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 738665111048454152) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 1153055658313941062) (lf 3342663) (lf 3342663))) (node (node (lf 88253503491431971867082756) (lf 9371810766343270563868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 9371864833728054919240) (lf 40136939708425) (lf 40136939708425)) (node (lf 17181802728) (lf 738668407435853838) (lf 17181802728) (lf 17181802728)) (lf 918823944650850332))) (node (node (node (lf 10000343173) (lf 864786796906020910) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 9371954882630858309662) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7986667543) (lf 882790749048438804) (lf 7986667543) (lf 7986667543)) (node (lf 14093884496544365527102) (lf 9076861016248450646038) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 25840603750407) (lf 1144019869408149568) (lf 25840603750407) (lf 25840603750407)) (node (lf 106115288703145) (lf 1116987273641574444) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925349) (lf 129754721378412) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 107764488110128) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 7526983236581629083676) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 9371954894725486215220) (lf 1581121) (lf 1581121)) (node (lf 16712016073) (lf 882780299124572168) (lf 16712016073) (lf 16712016073)) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 8265105201110486532124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028745) (lf 9150593979034708475980) (lf 7047028745) (lf 7047028745)) (node (lf 16712114357) (lf 140747018207246) (lf 16712114357) (lf 16712114357)) (lf 774706001822973982))) (node (node (node (lf 4764852231) (lf 864790095440904244) (lf 4764852231) (lf 4764852231)) (node (lf 3557187603) (lf 8265006128515753967656) (lf 3557187603) (lf 3557187603)) (node (lf 8120967241) (lf 1044920335768289302) (lf 8120967241) (lf 8120967241)) (node (lf 17249067201) (lf 1044925280483147812) (lf 17249067201) (lf 17249067201))) (node (node (lf 9530605704) (lf 1117002666804314179) (lf 9530605704) (lf 9530605704)) (node (lf 94905178124558540946620442) (lf 7896026214343152943150) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7047258181) (lf 1071965573368102982) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 130849266335792) (lf 3178801) (lf 3178801))) (node (node (lf 846763051944411276) (lf 7527046286976412385308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 963870381587415094) (lf 1614019) (lf 1614019)) (node (lf 1941733) (lf 828744804203675660) (lf 1941733) (lf 1941733)) (lf 3482023)) (node (node (lf 101716168319113) (lf 7895981169550786134046) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 698140414741495816) (lf 1679437) (lf 1679437)) (node (lf 140204444672231) (lf 675621311187435540) (lf 140204444672231) (lf 140204444672231)) (lf 107212987547678)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963862690173468712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7379517371482252951582) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 101165472776204) (lf 61028197523471) (lf 61028197523471)) (node (lf 8121147509) (lf 9076861015148939018260) (lf 8121147509) (lf 8121147509))) (node (node (lf 1006739467) (lf 963870386754863158) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 6715425585324827770924) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 140748495478820) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1153030367264423972) (lf 3547567) (lf 3547567))) (node (node (lf 2080563219) (lf 123158389325902) (lf 2080563219) (lf 2080563219)) (node (lf 1581245) (lf 1116988373153202222) (lf 1581245) (lf 1581245)) (node (lf 7986815079) (lf 666607517010395144) (lf 7986815079) (lf 7986815079)) (node (lf 3522881) (lf 1062957271447371844) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 7379517370382741323804) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1116998268757852224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 8707754992490189996044) (lf 16040911023) (lf 16040911023)) (lf 711654507528044572))) (node (node (node (lf 1089541) (lf 963864889196724268) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674252) (lf 918821190637289502) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 85221681266702) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 140747555078166) (lf 1040507) (lf 1040507))) (node (node (lf 13758472331) (lf 105558351306816) (lf 13758472331) (lf 13758472331)) (node (lf 855785096552530070) (lf 9150449846254446313516) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1144037465621446814) (lf 107762541953072) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3440925) (lf 17180262438) (lf 3440925) (lf 3440925))) (node (node (lf 118209782145159) (lf 1144037461594194016) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 7896125296833490157620) (lf 8523341871) (lf 8523341871)) (node (lf 13282196222757368004680) (lf 891787497707978760) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178833) (lf 140753326932048) (lf 3178833) (lf 3178833))) (node (node (lf 99517413531813) (lf 8265042150715703230492) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 9150548940839411433544) (lf 7047028807) (lf 7047028807)) (node (lf 16577880243) (lf 738668409583337486) (lf 16577880243) (lf 16577880243)) (lf 963859940924637212))) (node (node (node (lf 11074117765) (lf 918841538044854318) (lf 11074117765) (lf 11074117765)) (node (lf 130853629149326) (lf 7527046293573482151976) (lf 130853629149326) (lf 130853629149326)) (node (lf 118211661586583) (lf 1071941933398343700) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708850118846) (lf 882795691481808932) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 9961593105863866925062) (lf 918844288233209928) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 864792845495992488) (lf 9371909854331165917228) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990887) (lf 17181376635) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 129754720993328) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 9150296715071022415900) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 864791189248278582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449976939) (lf 8707754990291166740488) (lf 7449976939) (lf 7449976939)) (lf 3178857)) (node (node (lf 1384489) (lf 9371954881531346681884) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 1117010363385823310) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547829) (lf 1153029266276384782) (lf 16443547829) (lf 16443547829)) (lf 810734798842003486))) (node (node (node (lf 9597689991) (lf 918841538447507508) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 8265042157312772997160) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 140747554906134) (lf 778333) (lf 778333)) (node (lf 17249018049) (lf 1107975676205858852) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570207763) (lf 1144024269602144328) (lf 5570207763) (lf 5570207763)) (node (lf 1548443) (lf 7527136368864564609070) (lf 1548443) (lf 1548443)) (node (lf 7315693605) (lf 129752774836304) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 140753461166128) (lf 3424565) (lf 3424565))) (node (node (lf 10551960982613777399830) (lf 9150359765465805717532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 8265105215404137693238) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 828752500785184780) (lf 1941677) (lf 1941677)) (lf 3277175)) (node (node (lf 101166412497032) (lf 6641611579735509680158) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551661581) (lf 101165472743432) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775440055) (lf 1153003977911222292) (lf 136905775440055) (lf 136905775440055)) (lf 1008893184392585246)))) (node (node (node (node (lf 1335429) (lf 1116999921246863400) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 9371765731446508404766) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 1044920335097200652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905775554793) (lf 7305649325995941199894) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624270987) (lf 1008913531129298998) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510338079) (lf 107762541953062) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 1098968476817162276) (lf 3227913) (lf 3227913))) (node (node (lf 5838725143) (lf 136352529055822) (lf 5838725143) (lf 5838725143)) (node (lf 12684992669) (lf 9371909855430677545006) (lf 12684992669) (lf 12684992669)) (node (lf 7449927751) (lf 828744803935240200) (lf 7449927751) (lf 7449927751)) (node (lf 3227973) (lf 9076861041537218084932) (lf 3227973) (lf 3227973))) (node (node (lf 417827) (lf 8264961085922410414108) (lf 417827) (lf 417827)) (node (lf 963880284776317062) (lf 9371909865326282195008) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17248936173) (lf 1153049057351761932) (lf 17248936173) (lf 17248936173)) (lf 810737553593761820))) (node (node (node (lf 4630585349) (lf 1008913530458210348) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 963857187447881758) (lf 26941189316623) (lf 26941189316623)) (node (lf 16376283332) (lf 698140415546802196) (lf 16376283332) (lf 16376283332)) (node (lf 140753864851644) (lf 140749837615126) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 13758603405) (lf 963877535526600768) (lf 13758603405) (lf 13758603405)) (node (lf 1107989974287310998) (lf 9371846803936382615596) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 17181712606) (lf 129752774836272) (lf 17181712606) (lf 17181712606)) (node (lf 3359007) (lf 140750642249766) (lf 3359007) (lf 3359007))) (node (node (lf 963870385950048390) (lf 1144050653250650179) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575583) (lf 963869282075787316) (lf 12953575583) (lf 12953575583)) (node (lf 13282196222757367775272) (lf 891787497708060680) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359067) (lf 9076897092324469669996) (lf 3359067) (lf 3359067))) (node (node (lf 99517413499013) (lf 7896125283639350624284) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 9372062992111659581512) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712114419) (lf 9002749776382260445198) (lf 16712114419) (lf 16712114419)) (lf 1008913529384468508))) (node (node (node (lf 13221798021) (lf 1008901980485435427) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 7379481348182792060968) (lf 35737416622125) (lf 35737416622125)) (node (lf 999917328870719638) (lf 85222217793558) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067257) (lf 1062939679260983332) (lf 17249067257) (lf 17249067257))) (node (node (lf 10671480967) (lf 109964249645128) (lf 10671480967) (lf 10671480967)) (node (lf 1116998273120764072) (lf 7379508373079091216430) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1925315) (lf 1062957274601717828) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 17181376560) (lf 3326247) (lf 3326247))) (node (node (lf 33537050976269) (lf 7379454319987958022172) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197744825) (lf 900819986267308086) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040943819) (lf 1062924286098538504) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 26940786663433) (lf 756691604051656734) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 1144050653250650190) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69827109511223) (lf 140747018469390) (lf 69827109511223) (lf 69827109511223)) (lf 864780749256523806))) (node (node (node (lf 13355835527) (lf 1008905279020490804) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 9150503887250951602216) (lf 1482805) (lf 1482805)) (node (lf 778267) (lf 90170355744804) (lf 778267) (lf 778267)) (node (lf 17249018081) (lf 1044936279626416164) (lf 17249018081) (lf 17249018081))) (node (node (lf 7748434236364146507923) (lf 963882476215304259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466539) (lf 9371810776238875213870) (lf 1466539) (lf 1466539)) (node (lf 15906709733) (lf 1062977065811017832) (lf 15906709733) (lf 15906709733)) (node (lf 3408183) (lf 140750643200068) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 783712102304301084) (lf 12819095703) (lf 12819095703)) (node (lf 11953940559313576148996) (lf 9372062982216054931510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906480301) (lf 8560027917512914272268) (lf 15906480301) (lf 15906480301)) (lf 3187075)) (node (node (lf 1400875) (lf 783713201815928862) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1044920334828765192) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805995245751) (lf 7305649324896429572116) (lf 135805995245751) (lf 135805995245751)) (lf 1116999920575774750)))) (node (node (node (node (lf 1335431) (lf 878297596391964716) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 7896071241543333707806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 1107970729880502284) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 1153011674626949142) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 24740957888523) (lf 1144014369366499382) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424633258023) (lf 819749695416352812) (lf 65424633258023) (lf 65424633258023)) (node (lf 6375989279) (lf 129752774836262) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 1153049058962374692) (lf 3244301) (lf 3244301))) (node (node (lf 47832446984211) (lf 1008923977362178134) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592311) (lf 8264961099116549947444) (lf 4362592311) (lf 4362592311)) (node (lf 6912794663) (lf 1153003977105915912) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 1071965570347958342) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 864776895597117468) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 918844280381472840) (lf 1646665) (lf 1646665)) (node (lf 140753462198504) (lf 6051207674188580175886) (lf 140753462198504) (lf 140753462198504)) (lf 864776894858919964))) (node (node (node (lf 4630683653) (lf 1144008871808360492) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 8265105202209998159902) (lf 61026049810471) (lf 61026049810471)) (node (lf 16376168596) (lf 85222083657748) (lf 16376168596) (lf 16376168596)) (node (lf 2089087) (lf 891795194960723990) (lf 2089087) (lf 2089087))) (node (node (lf 7527046286980775231620) (lf 1008913531800387648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136901614297269) (lf 9150503889449974857772) (lf 136901614297269) (lf 136901614297269)) (node (lf 843843) (lf 17181138992) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 17180524582) (lf 3490079) (lf 3490079))) (node (node (lf 188437) (lf 6420178592157042720796) (lf 188437) (lf 188437)) (node (lf 17114325175) (lf 8265105214304626065460) (lf 17114325175) (lf 17114325175)) (node (lf 15638257833) (lf 891813890416492552) (lf 15638257833) (lf 15638257833)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 963856087936253980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 1144026463994495052) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662517) (lf 140747018125326) (lf 16443662517) (lf 16443662517)) (lf 1144000075715338268))) (node (node (node (lf 2617319431) (lf 1116988376039227438) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381430824) (lf 8264925063722461151272) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076798001593970114710) (lf 101165472858134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067257) (lf 101166076002340) (lf 17249067257) (lf 17249067257))) (node (node (lf 9597722761) (lf 1008916278633300040) (lf 9597722761) (lf 9597722761)) (node (lf 516123) (lf 9150395804158429397038) (lf 516123) (lf 516123)) (node (lf 8929278100447367282850) (lf 140750642700356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 108857020432432) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020038606860) (lf 6420241642551826022428) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 918834384776822838) (lf 565315) (lf 565315)) (node (lf 13429720636300764741676) (lf 6051171644292049518604) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162479)) (node (node (lf 57727649128485) (lf 7084324430306089467934) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 9372063005305799114848) (lf 5302231115) (lf 5302231115)) (node (lf 113038991888536552793096246) (lf 1153055654555844622) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 900806791725080606))) (node (node (node (lf 9740205152082650513412) (lf 1116999922052169780) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11363464594523139899412) (lf 9150593959243499175976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1826971) (lf 891802896575283236) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 882795692287361060) (lf 3219847) (lf 3219847))) (node (node (lf 3557007381) (lf 1117004868713644108) (lf 3557007381) (lf 3557007381)) (node (lf 4362575925) (lf 9371846805035894243374) (lf 4362575925) (lf 4362575925)) (node (lf 16443613413) (lf 140753461534830) (lf 16443613413) (lf 16443613413)) (node (lf 3440955) (lf 17181376592) (lf 3440955) (lf 3440955))) (node (node (lf 1302685) (lf 9371729701549977747484) (lf 1302685) (lf 1302685)) (node (lf 15369609413) (lf 9371846814931498893376) (lf 15369609413) (lf 15369609413)) (node (lf 69826438291535) (lf 891789696731316236) (lf 69826438291535) (lf 69826438291535)) (lf 3383707)) (node (node (lf 11611234443) (lf 9371729702649489375262) (lf 11611234443) (lf 11611234443)) (node (lf 129756131049612) (lf 1107970729612066824) (lf 129756131049612) (lf 129756131049612)) (node (lf 135805189939383) (lf 1098959680723877908) (lf 135805189939383) (lf 135805189939383)) (lf 774711505823563816))))))
set_option maxRecDepth 524288 in
private def p26543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64c1b0808f046e403c34186810cfa1c1439f87790e4e1b54351838d039a048406550618716417e06790050e414176240847d08a9416e17b824aa0b3072412f8fd19fa21b32827c3cf209d41261b3805120911dc639287710bbd415e14782d6a0ab0aac16a50538a9e157a828c4d109a600b280bc3610546405c81d9027a04e1c92826c36909ee01441e4904987f20e0a820c3f7090d10ce1b086cf0ef21c541bb408d9d2202348269047086540de2f084de89d7018428d4433a0923a4c2768e7f06ce10cc292904088673a0c27585230866394a275c0611d2613ac74b90190d361c14393851b1d3216b481b501980fe05040a1802f203239d470c8df902c60a3c7fe50378d361a64382873f0e4e1b5481b8e52811b4134046474b8ef21d2c26147718e7e1dc2827c4fb0a99413672981d71cc9411e8238e74a097060c16a50498b363a6a046ce91011a394c02f904b0d2a1de438a86cb079239fc1af9048a09714941b48c8300fe050401780372032386473f83c909f60e0c1cd842707ee11442435049806e0dda823c6251d35411635686b8a087081417e504187920e6281fc037204102360468e90a077064c28f81ca811b02347298e83086640c47328e75055640ea81ece950b323a6a81dc51f032601841b0814308ca37e41c68f7d0e4a05d439f8daf0daa40e611b81c8a06f0d840c9851f03960e3414d84410c0d023673a90311d06394c219861f0556023416a814303063df46fc503584660372046ce650556187c28f806100fa152c47288e9028637e40798f7d02d205d46d780e720160134046802c88673a0c28f819300c23a6428d87250e3a1cfc3bb86d50d26072c03f829b0546050c01b8e191bf239fc0798f7d026e05e42198454a06703a409b50318282386228dc3610a36110c1c6502f8b52177a816c119071940ae39a871ea0531c1439350278e7e1b52305c47d07f51356293860b09aa164a812cfc30e9d00262078e94800f394c03c8e830a3e01d46d780030002001c0048237201607240b486d70e0a1c9c1c68441088604d41558e98a04708e40e4502186be13c41bb445d9b5e05d409a416582ca3ff222dc45b08f6117280fc42708b140762d6850509bd406e151900ca03300d40188d74a02f146c225838ca02b1cfc34c501380e2022a15bc52b00e60e6a15ac2b505e20ada808c4f90c461532807c063011e003a806c1930c31402e0c982370392402606590078da240163b686a4a00700540088130a003004409946198a2601a40e543958b5a1864303413986d20e5209ac139003a04d27ffc5eb1f2d3ff6079810a8dbf1d9c36f4ffb8a2214d27fcc50903853fde15581f09feb10cc2434ff386760aba7f8c0f3026528be5dc8117145d3fbe382875685130a2408541a9832200ec10c81a88c13041c14b46058c0a133c304478385521e0c37cc7750df13fb6293864b0c053fae21485b09fd3042c21d4fd580c23f527f3c01f09bd3f9628f838b86c20e2a7f1c36100da0e323b4c7630ed13f8613582fc9fbf1c3c3494fcd875a3f32362c07f0d8a1de434a4fdd8ea61ba63b686e89fb714cc0e48fd98e1e1d3a7e8c7770dcd3f367e68fd100fd3f5e7e1872e9fab0d841c58fd380fe1c747e8c7770d253f3e0fe824a9f9b0d840c986cd0e3a072c2ec838c9f970b9c383877f0df53f26190834a9f8f0c841a64fc586060d321bac35f06e93f0e3bb871c9f8312141fe4fbf832206a27dec35f09ce0edc1ba4fbb89ce0eec29a4fb98b9a18e27dbc4ad068a194a7dac37b07f93ece25485fd0ca13ec60a58329022a05ba7d7c14b065a03240b84fad8b9216ec26f4fab89660d3c7d4c7450e8e1c32334c339094a19a43288527061e18ec2a9800c9f4b12947d24fa78b8618f27d2c6691f470ce4329400d8c7218ec2d684ff09bd0016006800507d602a27d0c1990092141c14681e7038119fe007867f0cf93e7e2f0865108f616c27cec4b30c8e1df43a046a98eea1aa27cdc3430ca93e6627481a89f2f0cfc32744318862121a7cac5df097a14d27c9c02302653e4607981369f1f0d9c0cc805700593e3621384869f170f24365475f8eee1d7a61acc35090d3e26284805707051c6639f87189f0f1de43624f8584ee0b42365c5250e551a1634286ca8137054c04d4f8386d20e5a395c36907311ade39586b69f0315e41284f7f8d161af27bec0f302611cae3bf87408d230414080802c8827124c24584130d221caa7bdc36907393de60fe856f045d3dde38b869f8eda1a7a7bac77f0e551d663b687588e6b1de438a472d8d5a1d0a345c68b0e591b763bd86dc8d231a443a084b28d131a2439a4f738e321cfc3644f718dde1dd43574f6f8e2a1de43a84f6d83fa09327b5c5270c053da60cd819d05f93d9e0fe822e9ecb1b343bb87129ec70f8c2434f61863215dc31e4f5f863e3d427aec7090d5b1dec3564f5b8e121bb63bd86ec9eb30dac1b684869eaf0da42948f5580f20e627a9c1fd06220bf27a8c26505511c3e3bb86cc8d1f1a3c38746e38ece1b8a370c77f0dc13d3e079802c9e9b109c21d4f4b8e0e3d263bf86b69e8f1e1c35fc7470d7d1df63bf877c9e8b0d3c346c77d0efe1c1a1a9c493092e28ea1a8c68d0d650b661a982d906a13d0e0a4848b060605727a0c14b092e0c8c0b74f3f87c20fea79ec31f06a13cee2ad82fb090d) (q (ReplayFast.packedGroup 6 0x1b341188001007a07246ba8e65046e037c6d742b79ca60da40bc82b700e2001c1cb8399089e114426285291d2a29c436b873ba0d636ba36bc179000e144c0c983691906019412181c90dae1b3438287770eae1b9c7dd8e7f00960e0c2438e6507ee0fd4807825c8c330adc00386110c2639d474c8e9708a614ac155839484630ddc00341cb8a26064c83181ca845b08b41768230897b0f2c39542b79c3205e40038e530326144c034845d00e639940ec873b0c321b5c38287570ee63fb415b84bc9fdb001c0ec845d0a2605e41cf83cb1cfe1d9627385328e77001c0bc806908ba01cc73281d90a26064c14d82a31d3214ac8358daf046e072436b87050eae1d94395852b02f2001c1cf83cb20323eec73f453188f20b9c838873a897b1cac003852b1d3218442ef84bd0a610ade1b481790882111c15b8e989fb700fc1bb4e9b83b23f6a6fcc0730b0b14a4395445d800e3a0c1d78df908ba183474180071cea18443098e991d2e3a6c15585ad0b0a394a6fcce191fda04fc6fc502da0560e2a7f6ce651d06001c1d78e19000e394c8168e83000e0764288836120d21c1436b903b02320e34392873f0eaa3fb2156c2ad02ee04c222ec0071d060ebc72985111cca076422e87770e9e14da22ece53000e39940ec90491c323a0c1d781930a220d8422e5049800e3a0c1d78e53027e1c746fc902d89ca139c74b84351cfd3fee28090488e3b064c28883611ff61d3c3bb86cd0e3a40b40e546b38d660b9c838c7470e053fb600385111fd941be38286d6a0db192c3024fed83b214ca538c1d91cc916160038fed1d2a39940c9851106c2076411c8fdb039212ec36b87050e4e1d941c68585088229c2835c0e302f1349e2938d26a0d3001c28887570a653f6e0c982391fb5419e7ec853288bb1b3438e81cb03920e3414d823708821172832c35b05a93e6e2548f9aa0c73f6429a437786be139c1bb50599eba0d22827c36120b105e60bc8e64a07b0d7c1bb4fef8326072a693c64b0c0129c631f860482f3349c00381e3078e05e42208a711d063fbc72985130282386403c84531d32184481e81431bf23e5414d8f7d02d205d46d7900b000601fa7cac5130326072c36b87050eae1dcc7ca503d800e144c0f1869b0e0a1d5c29b5019800e18343098e971d3616b47f686031d2a18fc2868585097614ca538c007078e078c1b0851100c20e34392871d0e7e1ddc3aa8693073a406474b4a6f82c6042a1cec4e50c263fea0bcc0071a4e0f1c0f181791cea3fbc0a08e1900f2394c289839d0dae1c143ab81431bf23e441558e990c223eec29a8e7f09ca10d474b439d800e144c1b481e3207a413c1ce4179800e349c2968e8307b239d40f9800703c60f1c53684431d32111470c82ab026a11942308a7114de05e430e84b6a0b311141c6504f8a52394c74a90238326408a81ec00700ee394c7aa8dae9fdf017c7294f558a261a92748c4e70a1a14ca34cc73f0d3201fa3b0c69b1fde14ca1c7cfef0d35001e748838f0a4a0da4003839f1eaa1d846934f9d8a4a1a9e1b486a69eab3a441c7852506d2001c1cf81411eaa3862749c36900f2114c1cd476180e60e62353c39f073116a624a8f9c871f3a44741904f00b20e3c30690631a4e01c40378e191ca636bc0c9851f1cea187c3118e991d2e111415185a90bbe1dbc3b186d3039a08dc732438fa09e016474183611d22418c693807100de38647298daf0326147c1c785210a463a5474c8243081e112c1519058871f39948318d271cea3a440038e8303da0e7c2a684f71d26413c0378daf1ca601c470c8059207a08dc28f819306c2103c83287610eca1db438287210da21a9c1c781cd02420342832c40f0a9e161a831ce830762001a807d00f1ae941660e69027071d414e0b48132a09f3a0c003839f1d2239d41d883a31a4e39fc0f6804b01151a863bb86a0a0971db43b05047842e13b41f79052a0733f4412e503181ba08cc12e502980460372801c19320b11dc6023808a8df705d4099467d8efe1bec1734009873e022a003c009000e01cc69380792061001e00480591d223a0c73a800700e23864729867d0a3e183430f86231d323a5c222851b0b520a8c3b8467d9ca601bc6d78e65046e01640388e190a3e064c0f68361088a0e3438f87250ef21cfc38a86d5039a0a6c15182d31d32148c8278e7f027e37e41478e97204200f40728d74800f00247418e530a3e349c73a867d1cca01d46d7805903ae1a9436687770d26001c03f46a58326075c81c467da062349a219c07f0a3e0d8434d86990e0a1cfc39386d5071a046481d408d8a2e103c1c54009811a349c748800901d70da429283cd0731002674890471d0602346938e911cea07b40758e191ca600241e78e7f01ca35d401e9028801303ac70c8e5303da022c0258e7f005e07b428f806d0326400c071829b1cca36bc11b81cd0dae10cc38284e10e4e15347f28521001103ae1b0806b01d60f3c73f844501ca35d401e80e31cca36bc0478e530a3e19f411b838d021e1a9439040eb83da022c0178047008a37e46ba80eb01c639946d7867d1ca540a628f806d03260d840718e651b5e023c11b904b05aa060c098813501d21104007838d20521a0a825c51f03260a6c15581cd1d321b5c814851a8d4b1db435280caa01f085c7495003a096400a33ec51f00da) (ReplayFast.packedGroup 6 0x153430f8e8c873700042988747009601cc1cd81f101153a6627083829d2f409429c4e1b9c363842732ce931cc9386e0328e171c36384c0ec877e9d130ea47314ae5961604845724e779cee39340ec8e5e9d0712e41ba4e7f807a1444316902b071937c622284471d191db638087168e8f1d1c039839b0ed932061c18505087531f63a785398a7212e429b4b2b881a10247444aa980e63e0a46ac073073523461d48d728edf12b40be4531875239ca10ac3a91c2d026e1f1809a82b331fc24340ef9fde03b634086d4800b00040388215002a00bc0258045000a03b4099813702d20a6c73f80ef030605646af8dab1b4e0fac1488da5080a147c3b185210a6236a48088db709e20dd4389870f039a096455445319fde1b3c205c73506e510166d2845111aa1c820acc4091d2a0562120c3eb06e9056603384091ad6393c6d9808f019a1a8c80287350e42055e1ba84b9071503be10a801500e204cc0b48137000a0e6c0228e631b5a35cc047829b1ca239cc03282370556032c74690050a3a3a0a076c071000a0e6c10a804b0e8e0002002c215002a01c45958133026e0a6c3b78169008e0114025802f000200146d88dad1abe36ac6d2862d0e261c3c30c81d91b4d0016204840508163a1463e8c811ae639f46fb8e51011e0d7c316819300ca1c4c38b800f0d421a7c07780ed000a032c0ac8157047a0904298476f8002085402580450ede00bc4688db11abe36ac1f5862d13571c5c46ac7010841234673f8071042a005409981691656000402580450ede011c01788d111aa29ac0bf89ab1d26019c74a8d6b1c9e37c472a808f0c5a03ec00787129d2b019c36b8721200a0334068808f046e35b2749ce851ca20764731476f80e21dba741c6d1039939fe04282149b6735ac1f58e4e965701c47c14a719ede1d923bdcfd90ec91dbe7c18a711d0a0edc73e476d87820ed4740421580e200047c182150116073c0f68e5f1c9a36a4739851f00ca08dc204877a842b01c404580711f0600046d980e5039e04343b78215081236946d8829103e2073c73f876d030a04d414d82ab1b7218442218f948edb07c40e78bad088611946dc8bb31fee0b2c7c8813516561db40bf80ff135d39fe288846b0a6e1d3c7e18461071908567428dad1ca2398c6b985130816019411b8e19011e400c368873b06461ba40b7825d1e920854383834c9ceb1d4439a903c9ccb3a146d68e511cc6144c70c870f0e9e14cc3b284e31cfa3fec7434db380e23e0c39f80008ef707243689005019e023c0728d6e8edf073c3b7877b1c9639946ba876d05363e423bdcdb308d639d43bd8db09ceb0a443bf877b1ca9399614883611b4e392c6b6819308a235d404780390e4e0a6c81986829ca70f9c2104db39ca636b46d28db308a1394e211872f0e1e3f0c7298e8508a23952729ce191ca20a44288838a9c33019411b8513039136d6288838b1b673f5c2114daf878236c2554cd5f1b4e16541168db3042e2aa26bac4511907409c30c476f9b5a35cc0478e511cc608dc032876f019e03cc80281370da20a6c0e3462d87d63ef2315c62d0b5a18aa538c3ab07423a023bfc51f046e1d363a684508ef7144429b874f0ea63f0c380838b0842019c1f38d5f07d60fb46d587771b651de61f383eb07da39f474387778a020e0a3bac0390cfd1dce19d82b08edf398c6d68e511bee35cc0c9823700ca00e404780cf0d46401436881c703920a6c25f813701d219fa3b6c2911be6366c6f887678dae147c11b874c8ec710242038db48eaf033c80381c88e9b1c9c83781c88e8f0ed41d48e7c8e8b0a6c09a473f87820ea4742439b8a4a0e6a39ec51d1f991cee032900a8e73144c74d439d875e0e7239bc05b1ea91a9602f86a48e670d9c80e472980da405a144c0f5051106460c88f988cd319a47d2415d829205720b5c14b02d505c60a58170835b06440d641a78322069a0d5c1910355057e0a4815e82c305240b0415b8292056a1b9c35f06e50de61af837882e7052c0b9416f829605ba0b6c14b02d907360c981cc838f064c0e3438d86c20e320e4c1930391190e31786428c9318bc32446458c5e1912320c62f0c810e261b083888c8f18bc323471187763f6a360c7110d811ad638886b48e0b1d1c3a246838e0a1a0a34dc7050d351a0639f86808e4b1cfc39247158ece1ca236cc7670db1010e3ba80428ddf1dd437746fd8ef61bf233dc77b0cf51bfe3bf86fe8deb1dfc37a47038ec61dba380c76d0e651a763bc869c801f1ddc00744c38e9a130a23cc73d08f11bfe39b84788dfb1ce423c42e78e060b9a36dc6ff05cd1a1e38082e68cf71bf417341fb8db607ea021c6870085003e33d800e8d031a0400746838d06003a36bc51f00da10241c546cd8a5204e2046c06701191866036903a89d70ec4275445d83323fe20d4c4ef035111460368fe4889f127c7d740f782a203da103c19b040d0f961b583e482cf05340b341c38332070a0e0c199038106f60cc81bc837f06640df439b86d20e6a13ac19d04e906ee0cc81ba82fb053c0be438386ce0e0a1ccc52b1d250e5e19f8fb2856f0d9c7c4429180ce01b46d2423185ee0bcc158400180023a0c22e80670e750596213845480031864000400785220592000ce53000e29c40038179056e0f2c73f839f1ca6144c0c98fbb0ea21d3c3bc87770e2a))) (q (ReplayFast.packedGroup 6 0x19c046823b20bd03461398fea819f3dbc29c40cd8476161a002c0cd1b4a000400288d901a236b41488da7073e04746d883cf1b56033c3b185991b75033e22887210e0210841f580ce823b0e7c0ec828f0ec604740ec851f0a6e1d3c6dd851f0e1e3f0c7f781c90a360a6c1198db90c961352147c4511aea3f0c14d874f1b7614e46d4860d20c9047630686110c2604746dc40d19b4e0e7c1e683cb1b6236ac28981d90eca1d4439a8215019f03946af40cd80020344725828f00ce102446c8005073e0334708844507121c8438080cf079e03946d98420819f00141cf828f0002102403380d111b2392c0668e11088a0e243908701084611ac7258e55019e023c0728d6a819b0e7c03880e51ad6023c06683cf1caa033c3068e4d0c22396c72e835b20a903366b580670812393c6d9803d019a0dcc260902c819f019c204851107161c847e190050e9e033c271823b1cae39642cb8e5c81a30a3c0338005073e000436b872720de147c3698237039a1024390900501a204541478067000a0e7c00086d70e4e41bc28f86d3046e10243909005019e023c31688d08da70a3c0008005073e1b4c7098703079e398407286d70e3e064c033840906c23a546b6808f007a043c33f4703800a0e7c14780010dae1c9c8378721200a147c0338409070a1c0c11b80d1039a18b408a8e1a8e0700141cf828f0002399c1c286d31c360f4438186131cda10d47444703873e1b5c033851f081239c41cf8fc30e9e138c7348721200a03946b6808f019e090c2cb8e6a8da71b5c38f819300ce10241b0807101ca3a546b68169011e3fc40998df301d21dd2316c74501a10a3e002839f00020a3c72883cd00e60f2c3818e5501ca393c6d98d6b08421db410a452f81563ddc1ba428f8002001446c862d0a5e2cac14785991d1d18b6000800511b214bc14783cf1cfa398c1cf862d01ca35ca316c23700ca366a147ce63046e01941cf8e851d261b4c6b28e192006183438783470e9e14cc2728e8b1ce6184416b82d511aa0a3c1558df7027e386a297c39f079a0f2c072807300ca14bc31685130ef207646938e1907361c3c047874f0eca35c2316c23700ca18b47408d771b37023c1f58d9a8a5f399c7308d6d0a2608541f587170e0214bc69384208a5f399c10a87350ea2139c2974d9f896206323a2c1690e8a07326b2ce931ac91de60ec87789acb398c3bc8e849a4f01cc206862d1ef6184429585291d45138e271852e975301c47f84a6d851e10da066c35f011e0fac066871306e50336350800f019a03a482948d9811200123b3c0650ecd187630e906c91ab019474687671cdd1dee3bd8e188ef338643878c7c8e470bdc7f9411d9b6e04746dd4703881a3dec2948e588c5b10347bd85291d39147639a8376880b040c07b4215807a18b208ec5ad1a4d001610a800500021de446a811d1b3e36946d684050ec614846d780e51abe14746d490111b6e147c0348445071a1c8439187010e0623647aa8bae91b3183430f8db9054640ba202c11d0ef223546d68215000203946af84050a3b0f9c1f587471b5504763bc8215000a000428e840900ce047470880e51ad6023c46c80cd200a1c84222838891b3023c033840906c2043c08b88d907121c7c390867f0e0200f47278e530e8d047628e80010812001410a877914da1b5c38f872720de35940728e951c2e2ea428f819300ce0d84225811d0242073411b80c31ada39bc33f8531007a13ec7304e178002001410a851d081235940728e950dae1c9c837851f00ce04540e682371cbd359636b8721200a019c2048e13046e033c04788d181ca359228ec001000a08543bc8a6d11aa385c7288e6300c6064c11b88d1165614840728d73011e39cc8088e8b0a3a39f41af803d20421c4c350800f1ccb043c06548d18ef223547288e63046e001470b8063000208540728d73011e23446cdc0cf0d421cbc2104a6d839e07b453684091c9a019c3bf8e5e94db07b446a8e728ef31de46d280051b3e08546d88da703b200045548dad0a2601a40728d5f088a04fc1c68e7f1b363f0c6d584350e9e0e746db4a6b82320e323bcc215000a000455487791c36039453584091d0a39447318d731d26144c0478a6d022e1cea535ce1b00c629ac7498e771cca39546b58e4b0a22023c1c58721200a1c0406680cf0842045c12a83e71b660fb4559804b1cae15ac1c14e6586c2018c0c986d30dae3a5438f87230e4e045408781170e0641bc0e682370186399c6b6867f1cfe00e47308df3086a39b43098baf1ce218748178e6e8ef32aa410a80050002073c74c84091d0a39447328e631ae6144c70c86d10e1e1c043a787650a6e39f402587791eab11ac2124e999c36018c0e7808501ca3d5422283890e423f0c380874f1f1239546b585111cfe393c210853307ce3a627c4cd75022a3a527aace851ca2398c6b985131d37023c1cd4e1b9c2e102470d4e89827e37ca4e9ca6d022e274a6f8c237039136be0f68da891a30f9c1f58e7d0e8f012c39fc4fb07051b4e289851f1d090e6e11b8756842b000410a8daf11aa0ea46d6421580021d1c002839b15521cfc10a81ed01ca3a24468808f0752147627d853100c6394411b851d1d1a37c415181cd0da21b4c8028703019e04fc5958df70a4210d42a68e8b0c1a40ba298c5230c3e153228ec50b0a3a) (q (ReplayFast.packedGroup 6 0x13a429947638ec63c9229bc30504ca14da529c0e11ad51d8e06687631c2d235625286508ec70d6c7508ec30012357402f87310ec11a6603b858486b703340048d5d06b61a641cf85850ec63c9234cca531c1e393c79b80091aba3b0c34c8f3309ca144c02987310c2614d43a88735207e3c5c28481c105163c0a34cc0531b563c0a270c6990da90d6e0048d5d1ad63b0c02f8731002201dc03a8f251c8e36bc79983b31e0623540e084e10e3a183416b835b1e7136d601b83769b5f35ac03a8e47002213f446a81c09ad700246ae8ec31abe35ac0e98db500a63a826b5cdaf001235746ed805b1ad63c5c01b807f0d261c3c7618df71b5e00246ae8ddb00b635ac78b803700fe1a5439a84b9207937de6f88eec9b5f35ac6d78f169ad7357c02a8d6b1b6b357c76180091aba074c0ed8ea11e0636ac7994d6b9e5a35ac72c8db51b32357c02a80091aba376c02d807f028200d47238f031bee3a8272ccec3001235746ed86930e1e396479987371dd939663498fc31d86376c0048d5d1e5a35ac36b8f25079239626dacd5f1d86376c0048d5d1cb63ccc0ed8513086a3cdc27283c70c2636d41c785349cb7376c0048d5d00623b0c72d8f250a3e0ec479684090e623f5272dc3c90012357472cc6cb00f2395e0a08e469cab00cc1de903c9ca7013c0df4e5180a636aa381c4f50e05393e02985070526070270dc4e90a41385e79985991e71384e384834c9c231ba412e47618a220ecc01a872f89d21d82286c4e90a1a1cbc2904db58062359602d807e819b0334349870f1e6a1cc40048d5d1d86017c6d98eec819b00246ae8db71aca00246ae80cd1b3200c4398807e9b4b00c428687618ec201fa6b2cda51e6600246b28d5c819b369479980091aba03346b2c3c51e591d7e1f3837489771cc4004807f1ab903367088731001235740708ddb00b601fc0708ddb1e6a3694799850d0e621a4c80a875f0eaa3bb429984bb1b6a033209ec0091aba04f46b24e11805e00246ae80351d4200cc70781411c8e3c0c6fbc16301e636ee145810a9b7310d41ce8f369b4b00246ae8da51e4a1d8c79a8da51e4a3bb43988ec309c63cb26d2c0091aba36946dbc05f1d8536966d28f2d00ee00246ae8d6b1b6e00dc7c58f169b6f3bb479a87310012357403f86930e1e3b0c6d9c519204536967768f35001235746ed8db30e1e36947614db5881a3cb26d9cf031b5a00246ae805b0e621a4c03f8db1801235741e18f2c9b5f00246ae83b91e5936b60048d5d005e00d40198ea11c1e36ae0f484fd1b530a2c0e04da58a321a926cdc0790d9535de1f38d7589ea0dd2120c4f5048129c628b803114e135c681e8d6d8e361a6c03f4d6b80120f0c6ae4d6582ea391a6afca531c1d349e03f8fdf03912cae28b8a71880e3f52529c0090286357246ac0091aba04f4781828b1c1d23461e483828ec70eb479647318012357476181d71dd9192e1d585328a5f019474d4521807608447df41e78a0e070201fc25d1fba14e2004cec3007e079c1e585211e660024398864a83cf00fc03981e70a5e3a84024808a8e8b0c447b3452181d600fa278c0b90805002601f807303ce14bc75080490011079e2978ea103ce3c0a01fcf250a423ccc1d780e5007e073c76187631dda1d9c796403f89e214bc75080491b3200fc0e083110e8900fe79285211e660ebc288803f0a5e3a8402485090a0e3c5c79b803d20421c4c7e184512026391a3a2c4f11ece3c942908f33075e00fc7768ec30ec6076411b8a568a433c9429083a91e5914863b18f2d0a5e3a840f5804909fa0704278803f1e4a0664072840900ce0c447768d99045e023c17b8201011a3cd4290854d023a3c5c1b384df0b8e3faa278c03f1e4a14bc750804901c603946ed8f2d1b32019c1d4840909e23ccc0f5872189fa06fa278c511071604743908f170e02394c15b403f9e5a3c943a280890a5e3a8402483d109fa3b0c0e08f030e8a3c5c1cf852f1d423e841458f371c1e13c401f903d0e263f0c36b876381c6376a3a2c39f1dda0f3c7998f2d0a22038c6ed806708120e2c39287550e8a076476147458a5e3a841ce8f371f423c0a397cf870ea214ca297c0e31e5a3bb43b18e4711aa376c297872f14e201c477683cb08d211ac761877911a11cbe39780651d851cbe0388a530e5e102420687451e491cbe52980711dda1cbc79986cb14e33c941d487671d851cbe77683c108461cbc3878e191d851d8e072876294a70e7c1e583cf1e4a3ccc46cc4091b691d8e6ed852f033e3bb46cc822d042223643b18f2d14a601cc0258eed1e0610d479b808b03da3ccc76183c10c261de2529c10d1e4a116c22283a9156523667768d990422067c116810d0a5e0f2c1e780891e4a116c799844503be294a297cf17008213d477680e301ca376c7968d99076a08441f5808f0a5d23560e88ec291a31b2c7994731873e3bb41e583cd1e2e3ccc79681d90e611dee22283a907191dd628481c08ec704fc707474d85e608ba075c07301d51d162c28f348e63144c06f84c11b31192e78b864b1bb61b4c7764703808240f2369c5130ef5192e0ec8eec8c5b144c0ed81c88a6f07e4193867b0dee0aa2271c51f00da08e4203874c89ab00fc1b944c194e20852228c06b209d0a3e0b4818c82af0ccc1ae411d807a0fac21087310e5e1cd47e18156811b) (ReplayFast.packedGroup 6 0x3f340168401195e073c1b483ef09da00f46589005119e0dd4044871b17da1a6c7dd5005874a0e9c65a81eb17d93fe664b823718553f360a881531ff106d67e682ef05f608bc242815102a606d41098217181206647c7802d080230441b484c9182606fc7ec8c150742233c801c0890a960f52693c153029e03741198d269ff306fc0cc84c9005906d617782fb045e3f340da848508023f64415482d86460d32415c15102a620ac416802c9fb33f641f683e918213f6660a83ef19a506d617782fb045e05440a983671f1e00b47ec8ff70ffe02243ff84d909a613740a8815303693fde7f283cf1fdb3fb40e881dd17d53fb663a81d717d13f967f281df03b231d27f2cc8503a232727ecc15302a20d9c01684cb090a3fb27e6c2ef05f608bc242815102a6306464f8fd9005a06642658c87042207443ff8fcd19ae3f947f6c3ff07053f9626c84d309ba05440a9808903693f763958fdb87960f240f94fcd85de0bec1178199190e3064108848506de10047e6882a9fb30bbc17d822f193e30640a9814f06ce0da466b8ce5007a147c0368fd9190e084427a81d11f7e3f6c3614fd9993e0da4672806d0a3e0d9c66b803d0992054c0a781bf039e3f6467b81eb17f20e9c03f86931fb71c3c6f881c9206a30ca7ecc1cf193e0da4672836719ae00f41d284e71fb21c6481e4fd98a3e1d543258cee9f9b0fac6774fbb80c201fa40fc15102a6207c40e802c9f73084c6044fb3862a3ee20dec28d037915a6053815e836b152c0f98199005a06d426f43f18ac615a426f435b88361224053815f06b60fc27d7c50109fe10da7d2c66b1d153e66335831b1e4a18ec2db85ca9f2b1be43854f918aae121a7c4c48b1ad53e16092812b00593ce62b6842706f63ce421b8f3f1f593e0624a862f0292122c37e4f7f884e117a7bbc42708710fc624483f08b97159c2b084de8b7b16f42e584de9edf124424a8b969ecf0f6c1e985251ef51a9e19586a69eab1cb42594f4f82ce10d42014f398a7a0e441e84f37890211f422c4f35892a125c5124f339e1a35541d38f1a9e5b19b42e18f25863618e210fc30104ae087a283c5070385094e2f484a90ca1093e12982f3049d087e0fc821e9e2f15b41fd4f038cca3b0e2c88ec2846308c41264eed8d1e11e2761c3430ca53aa634686449d4710bc07b4ea1861e18ea74ec3310942191a74dc20b04fd05ce3248f4702e53a660608f808dcb1b941234e958a0606f2749c5eb0ca11b9635f86e49d1b141c281863c8d4f12543534e8b863618ea140c2e304160a021f8c3df07e13a263368e858b8a18e2740c5d1057139fe2bc86469cfb129432a4e478932391a739c3250c89395e18c8e56815b02c4056802c9cdf09ac14b4e6d88fa0ffa735c4a10e6139a624083fe9cc31be435d4e5b8b220d0c1264e5983a63aa272bc6711c1d391e2ea86449c4b08a428181c0872b149c1ca4e17884e115a707c56f0c7537de2b880b9045d36e67bf84149b6f0cc43228db19e8e05c26d6c5830c8d35ae07f815c9abb032420a4d158bba1912529c11905511cc619586a78bae191225dc0db04a10d6e38a86b08567174432242618a0e06f20ddc437034f01543bb417580a606ea09ec10d0ba20aca02ec05d027a01b40358d14827b017469780691a31017602e805f00c23892066c4f50a41024e27e8049037d002677686a701261cc40048d5d1b6204f425d807f0d2e1ba4130821114a5024e0668d6b02ea1a64792835b01263c0c761851f1dda36c435384bb027a1cc40048d5d068e152403f86950d263e1c387861903920a6c12b8f85034d1a9e04986a706b5366603a8f4e82eb0e7c09e8731001235740ba807f0977024c6d68f0282eb024c25d83c91e4a1a4c3878d991f863cb41cf813d0e6235ac761851f0c321dec0ba4d99827a1cc41198ec31abf147c0e44175871a05d472344bb9dda00246ae8731027a0e7c78b803709763a8427a876314a7294c6cc47638d8a148225dc09309760d6a0bac29b088205d2353cea1097707a4781413d801236dc6ae4093801235746db8d5f0012357409e8f250976024c6cc80311e6603342948d6b00ee1a9c398807f0ea740543aa853881271d8c75080531ad601dc1b4819900123574049802d01e6395a25dc60d1e061d8c75080531e6604f479280cd0a5235ac03b86a70e6200246ae828b1d863bb42898df70e9e1d4c3aa870f0dd240547f7829b05a20d1c25d80371b7137de7998ec30a2604f47928f33019a14a46b580770d4e1cc43b285331e2e139421a8f369b733c5c22e820904c104f60048d5d1bee00dc0198f171c1e36e47998511001235741d98df7006e3c5c0198e0f1c2e0e343a7870f027936e66dc8f329c2f3ccc39287551b731cc46dc4df78012357479983b30a2212ec349870f1f8604f41c6417582ea376e03a902902751bee03a86fa827b11046ed8df71c8e1cc46b58ec30c320a6c09a8f91027937de39881190c323b0a6edc7311ad601d47618e4702321862343c4e9006a1a543498f870e1e06440d5862d060a07e4343413d827a383a6d7c0350d8a386a3b1c009033e07cc1ad46878a26017c31686871fdd0d6e1ad8eec8d0f099419382470dc61a1a1adcdb1001235740668d6b1d86017c398835b1d4200d403f86951f0e1d8c34c8a531b32148470d84f51e660f2478b4dab8a26)))) (q (q (ReplayFast.packedGroup 6 0x32d40a8814f00d204cc098829b0556324c65e871d1c2231342af861103962a4c02f875117da1cd4342471d890611fc22a8369197a18440a881531f7200b40cc8c7709d207540e5805f00ca2fb40718c2680d3316c527871d00d2324a38ecc4901df05440a6848314da042a034cc5b00d206b465a8513149e3ee460682fb02a20bbc0a983671f1e00b41148c77007613a40ea80ef028204fc5f68c3f079610d46588cbb0c261c72077c069032605340a7878b0f42209c3ee809f021e04540774fb9878232ca708c3c707762fb40258cae989b07540ed8c7700922fb2527cc5b149e011c624c13f187d293e5278c5a9527143c3088534949f05045f646858096011c6578711187d157e27384e9195e015c63b454f836e08a2276c15102a64142200c24d01b906d603f840b0d2906b600581a98b3632fa005c1b5001606a4657804b17da01540d641a98016303465b81b50352086463b804900a62fb40d6c143187d06a6242836f0802002c6068cb707de06d417782fb045e06a40298cab035a30fc1468e11152506b61b7875c835312141b784010016303465b83ef09da06d401782ef05f608bc63b81ad17da0fbc27683790e361a140d481d3192506b663b814d12ce00bc0238c3f01fe06b480286c8801706d417782fb045e12140058c190abe100466b854f17f201247dc8a4f010e339467783eb07422ac2527c00b036a153c5fc8049190e157c66b8c19005e31345278c4919ee0edc6774c49801606d42a78bf90092321c2af8cd7183231340178c48989b074464f4a4f819a1b2438c8a4e8a9f002c0da855f19ae00bc60c8c4d190e014c2a74c4d83ba033436490151f9a33dc6268ce500c20e9c03f4fcd83ba03343649015077e01fc02f8c9e989b0774624c0cd0d921c647ce8a4f848233ba2afc04b00aa2fe42a7c1431899002e0da81bd00150df602580470871002e0da854f00160df42af40ab811e02aa1bec21705de0bec117848507fe2fd41f680e7149e0df41b7875b07b50df61be8bf0949f2ac434c83a917e51d6e2cc8c008abf2f8c0dec04b008e06ce24184388017153c005855f182614a40da815102a606cc7c780531eee3dea0d9c00b00fa06d40178fb9181213bc0ee81bd0365157e00581b50eb6157c1d68c148abf00bc030807f0d2a1cd47c3855f181213bc0d9455f805e05440a98f8f0abd1d6e0eb8c0a83673ee47df8c088017002c10b807d036a06cc1f68fd919da015c0f180011c3606f636386e904ba08cc34d80e6836706cc24283ff001601f42a781b5005e0bbc17d822f01ce06f46768ce103c61a641cf8c9b00be144c69341bd842e01f42908ab1037a0f6a290c39f078a1a6467141bd86fa2ac20d9c48507fe002c10b807d036a0bbc17d822f070a06cc0de83ad15620df41ea41bd80c20e1403e815102a633b40f18761076600045588f8f07a906ce03083ed1fb233b402b81e30ec20002005c54f036a06cc0ee84ef0a421b1c34f8217005e06f4055800b0ec60e7c03e80e70d32166467a83ad19d51d661d883c319c106f67ec805507da050c62441b38a9e085c0da82ef05f608bc242815102a606f43ac8f8f00a606cc0f484010eb6293a708c14d01fe259a527c14d12ce2a4c4f1c0ff18851d76241843c8eb70fbc66041bd8a9e06f43acc599191d06f60da82ef05f608bc24281510906054c7c7805309fa10043ac81bd08791d6610b8c951982075c7e646c380fa039a2a7c2fb05ea09342a745879c221b1a2afcc1109da3f641ba454f836a0bbc17d822f0b0e3ee43ad875d0a9e2fa47f68fd118e9153e3ae85871fda1b0c17782fb045e06d42c3875b0a9e3ee427781a90d8e1d642af83ed0dd2293c0a9814f01ba30ba361c75d05de0bec11781b50b0e1d6c7dc802f18122f8c27781dd1f7e1b0c3878c0b00be36ca3aec2ef05f608bc0da85870eb63ee43ae8c0913c6074460549e389de012c2a7802f200e3efa3aec485036a012c20082ef05f608bc2c3875b0a9e3ee43ae89e309de06a4803c6c70eb23f642af4a4f847609724f1c04b18f60fbc0428a4e8ebb012c3ae8c7b07de2a1411c8c748ebb012c0e8875d07de325a3aec1d109de011c2a7802f029a259c2af875d0d0a06b407f8c3c8eb73ee42428c1b1912278c3ad8bfb0096100466c83ef149e0744650475b983600bc0ee81a90d8e1a7c3ad4fcd87de293a3adcc1b090a1d6a4f1cc1b005e12140e781a90d8e1a7c3adc3ff19e20fb4242847f0906054c0a78a8513c602ac06180dd1869161e0da82ef05f608bc2428151029a054c7c7804900a610042c38cd918362fec62783ef042e259c3ad81b301fe2a4a3adca4f03ae32822c3c48502a605447c78401036a012417782fb045e153c3ad8fcd17c6302c0eb85869f9b054c0a782171f9a0fbc54280dd1f753f3610b8bf1192e08e40eb8a4a8eb701240a981511f1e00bc0e78fcd042e1d6c5f88c971fa308e428c805f04ba3f440e4475b87de13b4823875b200b1c641bc4fcd839e153c0248be31816161e0a9814f0472146402f81c90da2412c2c380dd1806103460a4fb99f9a3ee460c4fcd8422085c6434fbb9f7608ec11b8ca09f77121423f8483184a08e461a469b82a6053c06e41b585de0bec1178485036a32dc606869b07fe31dc10c882b07da32ca34dcc0d196e0bbc17d822f090a05440a981991f1e) (q (ReplayFast.packedGroup 6 0x102c044838307ce02ac616804b09da12f2200cc31046e32720accc75046e308a042c06910560bd417d824b05220bbc6088229019e053404284d3103a1e5410880a718fe213425e8fc0810b0e6c034882b05ea0bec125829105de304411480cf090a05440a9885107fa1e84200839f005a05647f28085042231ec1db8c84810b02145254159890a11fc241881f0d960562428c15102a60d9c025802c8f430e6c034882b05ea0bec125829105de304411480cf090a054423f848302a60ff4200802d10a23f943d083cd02b3056464c47a19fca121423f84830d961e840acc1d102b12146043808514ad20ae17a82fb04960a44608839b019e01a46098c0b180630240e882371055213e32b863890570da40a88153103e13b4016872b0112200a40fc48500960ff4043808514b6295c20c8a58852330441cd80cf00d20bec0a882f502a6207c26a824b0522302c6018c0903a2102411b8a5b10a20214016429185ea0bec26a824b090a207c1778c1104520e6c067806900160ea442983fd109e0fac41582910422021c558429198ea0a44611851f0812023c11b9060905705440a9802d10563054478485385ea0bec12583a902a2054c025802d10a63eec2ca8fe5186e02244138c1511a530de3ff880d182b08442048c2290a7212c0448ff71005213e63d8c2b192e08442048237150d207e26a82fb1822002c242836707fa0e6c03482f50496207c4278fbb0b2a3f944298c9d192e14441d584c098230e6c06780690016121417d815105ea054c0cc8f8f00920ff4016840109aa092c40f884f1f7616544298c9d184a325c1d5840900ce0472429c51f046e30ac1d08c3103b21302427c84f10a60fac2048c2a903f302c6018801881208dc42944d581c6033a200c369019e01a46098cd107d6038c1b48c9905f60bd41258c2d046e213a1cdc0cf02a2054c1cd8ce106d210040cc80490059100664d8c15019e01a417d82ef05ea08a4000821103a2038c1258c2f046e292c042881e8737326c067806902a2120c0a98401073607640e88ced000233147c78e511f4210f21cdcc1500d20e6c005440b82a2054c3ff880100590e6e28f806d02a6053c06e8c2f011e0e6c2078cf10b2e33d2200c2fb05ea038c12540cf85f60bd40a9814f019e100407340cf80d2002c06784d50b2a102a541c59519cd1d8e0f48cc28ea7018402f8c988d3b1654644440b82a2054c60b8bf719da338c01883ad00c21d4c34e8211190a3e3c66a840b0d2a01fc0eb8c9c8d3b305c5fb8ced19c61d4c1d6848502a205340a9869d190a06647c783fd07aa26a455888cf005a014c0db8c4b01fe2ca234ec75300c20eb401881dd00fe1d8c34a84b90d3a02ac6188d2719391d4e03083ad006205440a9814f07d633547c78c8503ba084403f87630d2e12e43748fd5081240c46184241877209043a9471d8b6e16c2342c3bd0786334a290c59b180113562908f9d001614842ca868509aa2fac5f1852100d20bec0a882ef05ea054c1268bfb04721c747c783c904522fa41088a828e3b2fd45f1848507fa2fc41f58a590a962be2342c4d50a4201a40a8848302a63fb45f78f8f1ca210e226ac52100d213540eb8fed192a394454944d580d2148400584d51816017c38e86850f1601fc349870f1b66165460d46858e3a1354605805f00d214840a881531f1e0f2434287611836293e03f8fdf1b651c7626a83c3182913562908f9d00d21484005871d0b2a00c41b4815102a6293c0cc802d00a6304402f807f0d2a1a4c39a870f1b6633c466c8c4f07d61352608ca4f02a605441b48199005a014c549c1431879293e0188a4f1936325c63a80cd04833dcc1204a4f8062017c03f86950d263e1c3878db31912033466c47a19936325c63a83eb04222ac238ecf8b0a430e14067806902a2054c60b8bf719da327401881d700be1e8467c871d19aa3e3c64280e70a421d8c25c8d268e3b017c0eb803107d60ee403f86950d261cd4387837509721a940e4871d18611e8602f81d7006205440a982391b661b4436a86e9202a097403f8211077232147c78cd48f1700c401b8c108ec300d40188c088ea7077406647518e1e1a9461844eb80c23f4c27547398e720efc1e28cd28e732fd41db8bf0819f033c1e383c117e91c76119869a8d0b1a64073439999a20e6463d450d9812304c1ccc0610ec109de03687388397077c70d40cf80d2002c0a88153019e072c5f18bf11f1e2fa40ef850d17f6165c60041cb80d2078c0e58277182214e401881e30eaa405403f805f192d09de03481e302a205340a98f8f0732302427480350a721d447c381ab04ee05040a18c07180a157e02a8ffc87330e640a981511f1e078c3a9803100fe017c63a439983c6386c7c38684839701a40f1800b02a2054c309861103963e3c2af8399183a322c6d7805f1945157e0f18c1f191a36bc02f8ca4873310d43188ccd02a2053c0a08143186e0aac09841cb99b618c466e40cf80d2002c06786130732078c0e5439997fa18c460041cb9b6a1cd43a8876500d2002c0678db50e6a1d44748861106de14b424185110a2610dc64c81cb0c6233fa0e5c59707b6340c1cc855e819f072c0f180cf1b691a163a885388abf050463841cb97c6072c0ec8bea8397072c2898bea839700f42738e750a6901a60348caa835b075463b4069835a) (ReplayFast.packedGroup 6 0x3274633872919f911461d9807f0d2640547e187550a72114462b8c650e7a31b2228c50b08a110ce60b8c071816307c1d98728819f01a400884330062033c607443380f601a402c81c70d8601d4005859719d6135422f8c9d0866319a286ca6b0c311356267800b0b2e154c034805900f611fc17a83b30a2201fc80a87550b2614cc32884e50b5a3402242c4e706e9112e22583b308bf0eb4676444b99c60f1467041c780d201f40d641bd993a32847488c96835b01dc0734147993608dc617407b8016051c26a814700f6073c1cd8bed17ee02ac0ef8be8828f051c0e780ab00f61b3c1cd40ab809e02aa0a3c07b0a42051c2cd8c8e828f07740d440ab8a06089c0df407b80f601c412f407b828e011c05581cf035a022c0378073198a32ac6148c9519860ea403d41ad8106097a0a3c0ab18be04fc62140df81be01a208fcae513ed02ae0e784830156097c0388c5718b607640e88c6718aa024c7288fa1028e10f2055c1bd023e073c0e3825f00de01cc0d6844b021a11fc241845701de02ac0e880048897165427b807300de112c041853084bf039403441c7823e073c12f81c70115097e280810d039e0bec23f82f5090601bc039824b038e06b42ca853108be001422581d11f76326c6128c99194a143412f444b88fe0434241845f05ea0bec1258cb3184e32c46498cb9197a1434121825f88962c2a0d6cfe50359071e1e78ff7035b32d40d68c92823f073c28181c1037e089c08f8069010615c43bb4147879e15c43a3411f85163e843ae400b801633ba050c39f2079002e050800b01ca3062050cbf90786054c0058c19090a01440a682fb023e0bbc11580bf07ce321c65b81dd014230cc02d803517c2051c17a807f0d2a1a4c34b8f870e1e1ba438086c519ca109464f824b1c3237c411b8cf70972071c12f825d079206ac1328301063e082c4b9867d09161aac0af46c5823e321c65b81dd014230cc02d84090efe327a242c11f190e335c27a8041090a0fec0508c33001630643ab8bf90772016c3628d708eaf0bec177814d02a6011411580be8d8b047c64381d3193d1a1e27a80410a331b147df411f801630640a881530332013c64f811f0a323e3c0168cd706d23394036851f196e1a1c06f8bf9006e075c6934687801630640a9804f02a2146465b8199005a0da46728c9f05f60bd4619824b1001146628c8c690d0e32da28cc51919ca047c64f810d014230cc03d8cb68d0f1464672811f193e01d40388c3317f2075c3b3407b85f60bd40608409046e01ec125808315f5146603c8c6900e605045fc411f823e0f0c5fc411f823e0e7c0058c19009e01cc67283ab074233dc66b81eb0e4202e43a3411f80163064027819902a2054c7c7802d06d2335c1d08ce48143002c0708c1880171d5c64f881f17f2002c0eb8cb68017146440f8bf9109a30cc04e868719ee002c018805f00fe1a4c7e1870f0d2a064c242809d07fe05340a7807700ea33946348cc706c2147c30c838d03d2048408f89d51276028433f4687903e2fe4018805f00fe1a4c7e1870f0d2a1cd428c884d186605440a98513042a3fbc66b8f8f00ee01d46728a6b18d1146640f8bf9006221345f08147190e146467b83c503c213a464f805f1b4a01fc6d786868a33327c64388d119ae1d5c40f8bf903a614623abc81f17f202743ab4519903e2fe402f84fb006221346198485013a0ffc03f86930e1e3f0c46985190705234e0a783c919ca147c30c877b071a072414d8c69088208cc6ed48d1903e2fe40188241196d214e0e9807e903f2134619809d103d213604e884d17f2214c2048ce500e6002a429cc9f0182121404e83ff05f60bbc0a682f5045e32dc125823712ee2c040538a86909b030404e86c28eaf12141ff83ad078a0ee46728cf719ae13ec46885198022002a25fc2430a3210343ab411b83261a8438781c9038e032c25f811b001d1cbe0e983c50a261cba415c4a102e1207e037800a8d3701dc34d47a1996633c46d98c9a8f2b050463546cf8b361b3a3adccb3080e32c2367ccbf03ae329a325cf4b06991876276850d881a102467344ed890a11fc2418c2f186a101c61644e38756236226ac4d51926078c64e44d583ae076c65a44c1894239ac7a38fb087db143460b439b80d200445f683ed05de0bec260822f00b22fe45f182170eb62fac5f682fb05ea2fec12682390736073c20044c18a420fb2205c59517f5100611c90391b650fb6034815917ca01dc5f98beb0a3e01d45f38be317da016400f8bf703b2100411c8bfb17ea0eac39484c117fe2fc429383ed0aa61ccc5fe84e50c961d3c3878fc30c320e345f7829b0882187460043ed80d205645f2807717e62fdc5fa83ab17da2f8c24282fb05de08bc5fc83ff042e0fb41ec8ab088032f945f58bed17ee076403b8bf30a3e01d402c801f03921b3c368870f0e6a1ba43a7829117f20364200840b17ea076428f864b09c608542728bfb17e22ff42a985270e65102e5f983ab17e910065f38beb17e611fc17a82f909062ffc15c845f08960a8c573439b8e423fb45254291842e09720acc0c101cd033e0a8814d00661d846dd8c04815704fc61e40858b0e072a034c4d505220bbc17d8c1104520e6c0678069001620ac0428fbb0b2a3f940ac803b042210040e586c70d921a7c38c80ab042a3fe2055c5010096))) (q (q (ReplayFast.packedGroup 6 0x2fc436883f90dd202fc104825c80b72fd45fb83c117da0e6c0288bf10da62faa019c003006600fe01f806f01bd00fe02d825f010201c4039847f0906115c17a82fb04960e7c03d800b00fa3fec0468ce1007e31942228a5c811b016403d800b07520f046168c131932338c0478595097e339a03ec07d19c20ed4668407d87460ea4669405b80f6097c17d847f05ea120c0a78073010601c4040824b08ae295c4e98c5b18ae08dc610403f828e32ca019c0e1073500be0a8815310062014016400380061d6403e802f035a01a2017c003073e002c7fd86848007000c017808d001600fc0198763015500ce01780031932017c0c8800b007e01ec63f803500fe1a4c3878032805f0234070802f00be016c612402f86d200bc0c8815302a205e40168199011a00fc005904d00f616540674179811a00fc005904d005e064403d814d02a6016403b8595019e02ac11381e9017e0f9c66080370369033e0bc80cf19a61e8401b84e082f305340a98c8919b200d4343807f04121a5405f87351aed033e0a68153019e082405f83e702f236cc36886d50e024054210807f081a00dc615417998ea325c01a8d6d1ae9033e2008c750d0e325a046c07d00d206b403d8191000601a402c800b007e304c018807f0d261c3c64c80339b662a0a001c03f019e00c401980030ec230147288c0e8007002c01f802f019e00d401b8003032205e400080e104ee1024046869c82f3002c01780cf006e064403d814d02a6089c05f83f90866325c3b380e11855033e0bc81a9032201ec07081bd070a3f54276861d019e326a0e3c0211fcd06f628b851f194106a6030807b00fe1a4c3878069007e01f4005859501ce01d43d08b2b1f861c3c0308ca118d6147c286402f805e064600581a9007d05e601f85950015033e02f807f0d261c3c7e18db30f421b5c673402f802201a401f80cf00be0134028802f001601ec3428179032201fc349870f1b661654627419180a21a1402f802f00f601fc34a86930e6a1c3c6d98e55009e002c27a869c82f3050c62340cf802201a40268a92807f01f400580cf007e0e7c7fd8739007e033c005839f1ff633541dc8cec807f033c03d803f196a05e466a8037193a06f467181910a3e017c03f81c70ea21a4a0c8c03f193a017c0678cb502f2335401b807d00f6002c0c8807f190a1a5428180ab044e070c39a81f5051a408467d41bd807e327402f80cf196a05e466a803700f6002c0a68153037a004403b8191186201fc64286950d26089c39a870f017e37c41f38e82837b0da401f80cf02a2054c0de8c850332013c01641bd819e00fc64e8cb500f6017c0bc8cd5006e01fc34a873509ea40f20c8c17919aa13d401b807b029a054c03f86870d2a082439a875f017d05e603d800b029a054c02883f91ff602fc1048227190a327401a807d00be01fc34a86931f0e1c3c7df84b90d4a072461882330d360f6201fc0cf00fa002c0a68153007e06440178037006a10cc0bc4191807e0ddc03d81bd00b201dc6598191193506f601f8c9b00be32cc03d85131a4e064661784e10e6d00fe0678191009a00fc03d81bd00fe017c54941bd819e06440278051002e00fc1bb807b202a1d541cc81bd00be1cba0ded0150eaa1a5439a836900f6002c64b81bd0aa614a481087651946143c27f8ca50b5a137a1cccc7b18ea139c2898532832300fc1bb8369019e01ec005815102a606441f383f907320fb403f86950d261cd4387844b1f7a31ec64b81990e6e00b403b827687db05440a9805900be00b40cc8c748733033c01f819100f60fb400583f907ce01ec34a90150e6a1d547de8dab192d06461bb803f019e01ec0a68153017e08241cc81910d9240541f6c07f00be016c0708c248733002c0a9814d017e089c03d8c7718ea017c289807f0d26405438787550e6e18b43b28450807f0ddc067807d00f6002c0a68153005e00dc01a803307da0e641fc80bf0412089c61c8c75086a322c3098779007e114613b82330d350e6663d8c470a0602ac11381c3051607d21bbc0cf00fa01ec0058377005e00dc01a803308a20fe41cc8c470a06089c0e1828b198111460a68153017e089c26a8c7a82f302fc113817886ef0ddc228807b00163384030807f0d2a1cd422f83e7090a10ca22fc07b00c201fc34a8f87001605340a980bf0412089c0c8800086ef114403d83770d2a01fc030805b01c230b21bbc7350a160ddc22f450b80fa002c26ac3d91ff5117e03d800b073233440cf85111faa0384204827688a3013c028807b08a21a543a9807e88a301ec28e839888970f9c1fc8cb31f7a32ba1f6c14d02a60fb2219c3f919a509de0a68153185609dc61143ed805e00dc01a8caf18ee09de1fc8227017d071e02f8011005e349a067c07b038e033c2258277181632646508a71193509de03d86c3019e071c22583ed08661e2c0188033181a304c60d8c0504ee139421a8c1c8867144c034805900f601fc349870f0c5a10cc11c8cb10eb63f52219c06900ea1e521f6c06900b232d460b8c9d19f200c452740cf8016154c03486c300ea071c02c843307da036406743ed80d2071c00f802100fa01ec005814d07e2137c28085030ad60f5422581f307da255c52680a714d110ce03d85270866338c6098c9918c633846748031078a138480d443380f610cc018845108be) (ReplayFast.packedGroup 6 0x29ae1928a6a8f070cac2d885dd02321e0a60fc2ff182116c624c85b0982b099460a4c1d83c20e6260dc19903e130663378c1785860d720d8c1b1017a08b20d6c1190359305631785d7054d304e5fd870698230c941a64c0f8e0e1df472340ed86c203b2606c31f064a2dd2605c54b0b4d141e0f8850703e930262d68602980f0c3c31c45738ae630162e0863498070ccc160835c9803170c31a48d38cae1d8a36dc33d11a509e637786da843709e410d40ed80da03b417c47238e4603ba5ffc5b31e992ff62278ac48a0f012428341ad865617743c181ac8417082c1734bfb9e9220aa361cf490efa04f417b86c297f33d7c7ca83488d870cc43614451865211423bac0570ee92fce35786ef04fd126e08c8b128243048424d82a91cc205ba5f8c6ef0d7507de0fb867c97df08bc115804f03cd2fb61b68367086d2fae32c86c497d31d74822822691e323c43834be7860208725f2c77d1ce51e86355877d0f4219125f1c315003216f414b8053052904a609486aa97c31284198816e975b0c542e6863c90570cc44154b2b8e1e0e7c63e4afb8096100a572c34d1e961d72549c4091dc52a1e08c8115147d2a0e2bc80c1049d29c61bd843894d71b943234a5d8336093252dcecf1cbe08646be4a599cc20a9252bce9d066212846d8464995462b4c2608ad08b63177432442a1884e09461bd843682531df42d8862f0652052c7a4877d10560a84060867d03ee0942091c129024600b2150c32b094206cc150816e909f0c542e2884e94a7171432b8f24949f17645294a4d885e121a525c301069d18262e6860893ef23e447e802c827b12841988f490efa04f2354c33f1d251176135845c828b1aec35481448f0f1e1c32449d59b8a08646d349d38ada18f249dc7870d7e047a478c77d0365234619788d0854f0c9c3be86f5054e19f246cc4ab02f90dde1f4837691a712ac096817c91a31bf4562484d86a21e1a40fc339100b199c1ae469b8d36086a400c4ff09f216723d0c49d17191b5e2568f5883c33d741a641db83b6399c72c8d3a83b71b5c0ed81e11c951e56188822d0526059a3c5c0df1f6e12b4293872e8eff34f475781d31ce11b5e69081d51a5516e62e8810d0dad16c62bc8e9c885b10b42f185b90b611b4e19884a10da63a723bdc3a51a951de609f8d128edf01c409847678a7e137a3b2c6f50d5514d61cf85348ec717ac06f47619cfe093a3afc11505511d762508fb08eb70c7c1a6464381f2190a3acc5c50eaf19ac79247538c8a1d4624e8a388e8f11dc322473d83fa0c542b7863d051a08aa39cc645093a2b1239bc303060225b2046c56f0cd60232321c09d02b50a9e1538642835f06bc116472f9eb20032394c56d0c751bf624e8dac8dcb120c3c446d783661b4e7a3816e827b06cc09e816e8d9f15242cf45a9833a16a2362c5911f6d1b0e74e8e9910551a9610082fc848b052c7a486e1048a19f234ec549035e07c2153c2e3047e0a9a10fc21f0d371b7c358469786f63dda343c3230c96047a342c37b0805182618986088c5b3d2c0b8461d96de045c50a45b184de16c22fdc833106e137a2f7c5e91f3516a6136802c88970dec22584368ad7113c19686e4848b091414e816a815702ac14c44bf8bf612fa276c4ed0022012c7bd83d88ad30c8c18f8a148a430c8429045399eba0b62290c31f15d114761b3836907a1145e17e8f690402137a143c311050d143e3258fb08a1b3d2c1a4450b804604da276c3db07a201cc7bd44eb821a0aa21fdc37b07f5025604a8206850f08ac14382fc89c312b41a2865489ab041c0b344bf8bea137a242c429086d120e347834c88bf0c8c0b8445d867a0bf2228c121093605ba225c48107f5112610180ee886717942f784de884307f411543a18b16163c26f411d87420472205c62f0b510fe603284be86b70c241ad43f5876213aa140c30505010fb61db86d2848300d4120439b894236da1ccc3071ad50e4e035877a83f701946f84195832a07ea113c309044d06ce25081b2835b0cac0d6408d862a02321bbc0411ae90be60368d5e853f076470c409383d6024a13bc3cf0e8d097e02b845c84670cc47a4877d094206cc0b785d1021a1162113c48d0ad1072624690590ad106f6246834d1eba15a20dac10502cd06ce1988644835b126468a41a989320c942ea8ea905b106463338fa282f304547a041478efa191c3218477053e19f208fc49b022e05ba077c33b0495037e25683450ca1033e7d484b2811b171431b40818aee18ea03ec3430b22193a03dc4490df901e62f3903680df0d143b7405b87ea121a01fc46d08d611945d64033a0ce0722017c5c30c71002e03a80dc8007002c17d82f5000600fc1cd8bed00662f945fa805b00de2fcc8268bf1076a2fac125823700f200bc57d4079881a102a017c003007e2fb40198be517d608dc17a82fb049601bc5f9836900b60e6c005815105f2054c0a7807d005e066405581e9005a01e41c98be7055e047a017c003007e01bc5f9805b0736002c82682f500660bec1258bed17ca2fac11b807d036601ec0a7802f00f20e4c5f389f7022e2c2a017c2f505f6092c01780ef03dd01f61cd904d0906013421c406f807e000c5fa803317ca2fb403d83a90ece2faa02dc003007e2fd45fb83c117da00cc5f2839b00f6002c0a6815300b62fac11b86d31c32)) (q (ReplayFast.packedGroup 6 0x217443c8d750056204c0d08255021637ca09bc137028b19cc2b78ea0826f20dc090885d03f20c3c6bb8879060e05243398cbd103e0d7447e8933063a0ccc113862f0d66225a090c1451266197419a842102aa35dc6bf81451266060c3f88d75099200ac010801902420b041cb88130382247c09981171bce378c0e88de48243048449681551aee35fc43c8183112e1fc42ec8ce6824305546bb8d7f028a24cc19a88791aea0da4015802104a60b0c48f81370306225c08c87f104ca37ac2218120828b0cd46bb88790ce609d40c187f108420b341618813028a225a210c30f06b909d649686730c7e18bc19a8d7710f20c1c0aa81491aea134401584db061e10844098c03112e09d43018d7f04ca0cac2eb8c5105fa07dc6254421861e35dc43c81551aea13240158019004e073c0e08cbd11fa108441b80bf0342029c0858d62884315bc2104d7f805600640854d778ce63eca6bac0f91a2935c617f8686981f0c946074d6d8636059a0abc2bb02ad35ae05a84d4852f0c5414b4c0f85fe303c60845d984ca17640904d5f829a3d6269ecf5d02b934ee78983ef1b2920a61818fc68f4b1e9446780a7105105b6060816c9a5704342e8845a9a4f106c4584d13831219c401580191a2534861b583671e2d308e1838c229a2734547d9810a99ef053467b4cff8946115266ec665094a12da22bc4a308ad14667708e63043235fa1c2c519073e0da41b3838519fe349c1d48d131a423372693ccff070a14641cf836906ce344c7798d2189a213246904cff8a320e7c010801907460ed467f808a9a4307b4312854c9a2b0d9c1b6843899cf0d9c7bb891e89df13bc673438586d20d9c1c24d1386d20d9c6898f0707823c12689c3af07523c32681c4a3096d2fb62e18bec9a030c2c40f46b7892e0ca435b4cff8a320da41b38f0507763c6c0f68ef88ef7084c20045198a320da41b38cfe877f0efc3bd4cff99fe35141d48d4699ff0ed41d18d4a8a330ef428c4cfd9e921df422786fd0fe212b44994cfb8a8e0f4267cc36906ce400a492c46b08c2249248bc46b1206106c48b4cf7894a3d6228cc36906ce0f0c1d88f0480c3018401a85189903320421c4cf192161fb4064885899df17b422a4ceb82aa0632426c84d0df933a602f81d7080104760338409023933862a3851c91d3014c6d440ed832603b2446c8e90bae2232641cc8319c119d6187867499cf084c7df403380ca076411b80328f0f14147a640338a2600ca35fc4a1065e113c2c186bf0f0d33967d4875a99c70c8c24b8faa99b70c547444385870a3c841da8f0a870b0e141d48cda90a700d44294ce18a3e3f8a66ecef907463bd266dcf1307463c82372c6e51ce533660d08e5e99af120421b4cd58946385a669c437198f11ec25b460b8c1612da662c30f0c6d19d633a863899870e64822811e835b09940d64c1398260b62660c325090712cc2418748997f15b465b4cbd861e19cc3944c158cde305265dc3430c9d32e62928138996f19ac6004cb585fe0d3234ec2cb0d39138e03384e287db07641f641b5863206d237ec32f0df932ce1838f8899630bec001855d05de08ba0a3c32b028d046e031811a995f0cac5704ca38606328a576c32506420c7c5764cab88d611845664ca788d627aa652c4d50319057e184815e994707840af4ca19a72074c7534491892a125c2488a42993f0c8c08f4c9d86463f1235bc6b70965326e198840a976f11ac2348bb69933120421d4c97892a39ca649c495064a3eaa647c1d103ba34c2644c199191131b6192840a89ab0c4c26a426d885609b209dc42b027509be1378c6c88bb053c22e41bd861206f2646c56f1759322e181815e9913066c1154c878aba000a642c97308ce25f263fc2130422364a5d2c46b174931f67a58a4a98f7175c4ca41c98612096c0e44c77862a16f431e4c75833207ba202c0b3005909b6136840498db16fc7f54c6b88d611842348bae8a2f0c4428b4aaf970e2abc11389a498d31ab411346b78d6e05ba316c3230c5913f627e853098cf3d247d84c65892e0c8c631c4b30d6e05c262dc1d905f1315e230846b1729142e00d850a98ab136c268860682d70cb40a5816a989f089c7ae8a4a989b0c941918a4697e3114459f4a599f5a18e20a2c26501fe2fc452c81d302892fc6132830701fe1d745f8827e94b30cc408a8a5898971bac18380ff050616cc31c4a5994b21d720b5cf490dea19f40b5823d054931262138232950f0534397461d950e1872623c503038530fe1a2876304a604da5fcc31f17f130f625486528b830674014801f02660ae20dac5750b8218da090c329024102ee18b80bb036916c619585b0987312ac80f46c386761b0a130c2611d2a18da0a2c32b094204540a2816e986f17c40994c178666305a60cc30f0666306260ac30f005d1d1e1218eae8e630bfc14142a78efa18bc3a382a688ef1df460a84770e6130d63ae85d70d761be43af4c3386520cc45ba4c3183f20c1433d475f84ca1d7a49dc3311276391a2dcc33b066212847f985b9056130be5a38b4509822c7a616c6dd0cf609ec10e40818632020229cc539073130ae18c82fc8ecf15143b34c29812e0f92613c5e9203d309607f830702922fcc13f847304f11ace13286b297e70c1c07f8bf30731308e1928c1c91e3175c4784ae586622b92610c33b1ed9) (ReplayFast.packedGroup 6 0x1e21d0c009074110ce00484328bf700247c245cb80123e622dec0090b9515ae0048f3887e300241f844fd801216f2273c0090d2102b600480ac89bf00247d644db801219a2006c0090019135e00484de805b002401644d183d213f2266c72b099a0f92264c4a90bd2193225ec073097912ee3be86fc895f03cc5374415801231d43b3441180be214a202cfcb06950e16618870886db3df415e8ffc86d71f0c3e482550f890da61098ce8859b109c21b408583be084404240af801202bc2024137802a4002090c6fd1e8e113a067c3030eb500867d4836680132fb400481850242053c7ac84ab12490026010800919ee0b32004c0091a260632010c009070a344c090818d0c6e345408380cf0042232c44288ef05fe04dc4838489105a3ea41b54021819e0024689818d1a2a041c0908637070a10441b683691162229409b88ab0bf6122426b836b0b061d0467c8ce1109208cc16b86c300410da61988d15020e344c090838506d20ecc3838741082a32d44354415826e0dac2448c1f10dd0ece7a4877d1e8234ac73940cf8012344c0c68d15020e048431b87db0ffa1f44192813705fe0ecc3f1834d0912033a208c0091a2606342578d5e874f0c0441643a5868212ea1b5c3a509650d9e1818c10859b0dac09042c386722012160cdc70e8e3bba019c0b5045100ae08a86b680130514004402189a2136c301836900560084098845b095d009e73b82c303be074475840198a8e1692004ccbd031604842088415082200cc26884c909ce0064004854d0cf2168a004c3670ad6006478783691e3a139c208803309a2136c01381ed059a0b046ab86b30c060e9c477888d0011009e2b58efd0033139c2cd8411030e0e1400c8027017e1e946ca456b8aba00cc33985a28a3b08641088ee48823139c2a384110032132467c81bf0002062c090846b1aee1eda273c0330ce61692208c18b074a04821eac001191e32821aece4d1cbe075c69142c39d4a0754766407b864a328a019c0331a260482019c3d5006634842bc84e70ad60b0c636807a8587139c339830f1a4215ac1ea80330af2102c18e83310656060c1ae87d505861fc203dcd210ad60f5401984950af2102c2598331065e104403d87db1092143606d86da89cf061c1ea8d2106d615e42358bed1075135e6368c9b0fb50f5669083d5082b1054479841f11ad105620d841d119d0f5669083a487671f9c20d87e2874b338448b41c18a1a327a019c1c106d600cc33988ca83830dac6908907082a0e941b58d21120e0d9c7748cf91036070469d8f2f0b2a3cac0ec8ebe838333d41d2836b0066232c69084d709a20da400c8367004e061c05f80e50ade0f540e08592874b0dac4778d21120e107c01988cb0ce60ecc1b383a501ca165436b43b386d20d9c1d985991e263c841d38d5a80670dac019838511dd00ce01985990a3900ce1b58d21120e00cc20ac41b123500ce420836b1a42241c244857906ce3c4c25987411eea3ba448d83df082a190479583a509ce00cc75f464186d634844838841091212cc3a186ad06ce3c4c2ca8f2f0c8234ec1f780b519161f02420c36b0926246a320c9071082089c74587c088230c94195888880f718bc2bc87410e861df47ba86470c820b7c19288ab116e22c41ef807b0821055e18581569077240c462883b127121767388e9f03b2397241dc48918d920de0ef8000903f030452b4287816a059a0e0c1fd0992006419a830d06ba08ac14381e903810e961b483671e263c841d28f2a902f0c547424805861e201236bcd3b1e5d198e7a5882c877f198c60b43b386d20d9c1df8f33074a0ecc6a343bf86d20d9c78283bf1e350dae36b88170cbe00ac00c836706da170c1b5481786361b5c409c65f005d1b5e36b8d5f095224923fbc591049d1cf620d84b28daf1cf41a384b1031a053c36b47f1830611ac3fb47ab868a094a39ec73d030e00ac00c836706da1eac08584388f6f205c43f81a110751eae39e86671f651e5632c8fb28e7b1cf423588c48e7b0da41b3838519f62292359c6670672064432784a918a918de24984970fcd0aee15d8d008bf7349c455456b891612243d544438ade3e921b5cfb3021610f213cc3190ade18da09ec3191c1d048609e87b71aea048445f8303003200ac01380211a4227dc246815d0d5a1c241a68321064a0c8c42e8279126504f61b58879030e22fc09e8e8b0ade006426481c3106e0c6c017838511c633e440982d70843068412d8e5e86d73ecc09ecd5f091e0da4339866b0cb222fc4968933064a0dac21087071e921df409e86471ce6391c2eb891f112e12ac15e890f0fe2204c67e817110ba103c206873d106e096c76f44219abe0dac33988bf0cb224cc192831b09ae134426484db069a0c042fd80b50ade1e5431e413d864a123c3be8e731c8e175c48f8897095609ac48787f1027a33f419d885c86d719cc45f865912660c94335892d091e21e417f8c0f1822247c4878707095633f47a4877d0fe221743238a8302e109e65f587f084eb07e4064856a826f0dac1b380b707f9048609086731d4104862b78137024221746bb8879060e05540a48d75099200ac00c8837038607e413a82c10216225c132832704f2108414186eb0de619f41a88473188208440b0442186ce0db42d9843c84f330ec13c827e84eb132400c81c3106e))))) (q (q (q (ReplayFast.packedGroup 6 0x38c0728c1b033600a40ce8133026203bc0b982b10ba217f411a82c7050211b414a8934858f11b43f9417383320cfc0b987c904ae296c2cd8ed682e70c74180817304ae0a0643084a10c9505ce0b9846d126905ce18e8172838b31d407180e50502071415ac46d1181071623682b50336066444c835904ae071442f811504960d043f9428198ea038c072819b033a174414080ef055e206c2fe833d08da24d43f9885f052b1afc489428189a61374301806f033211b43f98899022a07167158e150422359a0b9cc7d17c102463f38333050205cc17482c906aa061c048417386aa0a043f3833506660ce419b84d3003e00a426e860302e620f43fc8861126a0a540988359058e071440c429584aa20641638c75011211b4475417389ba1f9c19c833309a6180c1aa8281066a0cdc18e801f00520a541638131082a0dac25084d9100620542eb81151c4e08dc11c817289b3066426c85d7022a38740e88e2689b320e412a885e882b105426c85d70fe6217c0e2c1c5022a388226ccead1c5a071408a87c8882b1f0c40a85d7022a38b21acced51c560a8c7524295850206643f382e9033a0a521aac2810fce0ccc174819d0332208c1aa8809058e0a562e6829486ab0ccc19a884505d206740cc825506aa0b2414a80270c423b5a1aac333066a211412a82e9033a066420a835906aa0a5220ac1991ce20d5c72f43598666226426e833909a6180c19a884504aa073c44e8337003e00a40cc841503aa0d643bf8ed71de23bac2ea90110262223c1e6845a882b3abc1ab8ea485031f9c1aa87e7066e0a0419a87c90f8a21043e683330fa6210c3e18029003e0ce43fc813109b2134c26e8c1b082a15240c386030fe620142eb8dc889b30cdc19987d306720d5475284d3183638ac76982a31daa185c604428185021362421c19904aa07140d08e4a89b31f9c19c833510c220f44218255103221741aa841589b2137460d80e30829217619c833510c20ccc44e81150052007c19b813106aa061c4028da090870ce4199889d022a00a400f833702622192140c8410fce0cd442e881d06660cd442288430c5e052c19b801f005204c408a82810d722f82140c333066a21141328305063a1bb433d828110cb0d54715485d8fce0ccc42e8c1510ca22640c5886b88d6224a432c0290666007c19b813109ba0ce42698603063a219443d85d7022a0d5471a48658c5e052c1328c31186a20e242ec7e709421e0418e86b910ba05c2402c029002e042c0cc8025046e37ec4028cbd017e39341088d7890bb030418e864706b221262bc82c1047608e46df48418fce16cc17486730c711f9e41d8017004a007c0cd819d061e0bf40348cbd017d1e5e69481d71cb91dce06d824a8ed3066442e47319cf23b3c1088d848cdb0d74330cd3503a63a922edc19b033a0c346448c8705f916d618c8c888aa30cdc1878f68853b095c37e868d1f9109f60ce8772847b17747a8423586460c943fc4195863e214a0bdc6870f5d05de25b856d1cd9051e3368017005212dc23d85c31e5a3fa2048c27d1ed215440488841046a219c3cb8029002e042c1a288810682210c181814902ee05ec317831f028e04fc6fd8d9d053a06520a3c62f063e388c6d08237047a090c1a481470e0d154642080910052005c085819b003e066409887cd022a37a470a81431a2e039471582291ace0844402423590820244014827d0336007c0ce82fd066e04c43e6811506b238da048c091005d06b62a48c1a832b08f411b84048123099401480171082042c13e860d033606740cc82fd063a19843f3814901fe0c1c6228df51bf621240d6885306ce11bc38387090efa19f435686ed0c8a191c0ad87310bb608fc2a8820f012213cc2da8769032906b642481ad01fe37ec6228307029209941ac88b3046a1bac5ff8282846b0d6418e8f490cfa1d743eb834102f608d44234849863a21244298359118d214e1838c1c9093122c336892e8fcf19843f387bc8cc30ce433047e7835a1ebc3cdc5c31e9908d611e82351b8119861a28661031918562548c2684fb005c00f8029029e0534420810b0fce04c43cd827d0f9a045462f427d8052007c0a787e70262066464a8c7918be310c151827d1996332430a8ccc8f3700a43f38017029a2104085879b13c621923f3c2f5029e007c014819d0fcd21060ce81990b8e0a5241dc14d06363da240dc4d309ba067415782b5067e1802402c82101fe1e4a3fec4970942127c5ea47f18c5a0b623f3c2af186e0ac23f1c5e70bc216f465b455b8ac21f8c329847d0c760bb42ad47e385d218ea3edc4bf1f2d19562fc864c8b53164432a430b866a07f418587db19610c2e3f183351ea607f41858229036e1f9c2d480d504951f9e19a80d91f9d1f8e19a81fd0fb70384125464b8c9605ba3eac3210fa3095c6274225844a1aaa3e0cf4b089d1ede12b8fc888b31a44328442f885e049422c47a58bf217cc26b4767864a391c34683668e8f0c0c69e83668abf10ec2af84368c9b12a432642259e92113a111c223044a0bf236bc3af0c223a5c28d46b38b9a3d32348c5270c76154c006467980ee3e0a294c5530a52135a334c02f196e0bac1748f9f0c9e16342de416589460592004c0091b31145e00485168c83002463b45a9801216a231bc00914b1048e0048122897f002425f40798012) (q (ReplayFast.packedGroup 6 0xecc0ce417382e620b20efc19b03bd0676048882506d608d441e87c50336067441c84150676077e126824b0af2207a0cec3f9105e12840ce81df15ca192c411810d0be207120efc1df0eb20d621fcc6871276077c1ac8759107108ee415823b1d390d5624f864a854f175c15341df86020c0c3c941d58ed2077c75781d51dd5077e0e881df1d810b9e0cc82c986ba07440ee8d2c8563176c04842958ade3222140c4951ea909f6252865284d33a0432241c586760ae20a3ccdb028d063e0a7855082f7129478141738e0e04c67a4877d087d009609885c3004a06240bf8173012205ec168883b067e0cec0e2818f0fda24bc1648cf11825063e012817f031e11ac3f9418f812200940bf817b02e60b4441d831d067e0cec0e28359069a1c1c3be8f490e120a6c0c781990296125c7a0817100c611ac41c878d10f624d442f8687021e18bc739864704ae30c40618515048609a42ef8e4b0ed6068c33f427b892e3ec20bdc5cd026100960988173012200940bd88390b9a230418087b910f60b4413e87f3031a09ec19184b50cb61a1c1a6893512423124383427d860206141d9892910be32cc190825720b109ee3dc887b11820c040cd87f3031a0c8c1738d030692248412b8cc310be123415880ef01c205da0bdc5c3026100a60a7827c804b09ec1fc829506aa05cc0bd82bd06b20fe413d8091031a18341408671064600a400f8133031a009419f833b09b2095c1a487071e92327c227890889b3218449d8854804b183426984dd033a0ae430084a50ca6009412b84650b222152012c323003e066401283490e0e1c247a486ad193e1ebc4388c4f01fe164447a815b10aa0374484856d019227520bdc13102e61834048817a87f309ec048818d07f2340a21fc82b15063a7220ac8230f8a130441e43f984f60244338818c86ab09ec0988091104a1f5c3ce801700520634232846d1166228425184270b9a337408588c714e208cc45382cb8d56089a13dc091030a09ec16542c99066095c42c427b812205cc098818504f60ecc0a78017033600a40ce886b057a0cf408582fd0c6611ac41987b310b221d412b80ff1c0109ee306829b02f717341684131826205ec164817f06aa0d6400b8029033206141d9883310ea1ecc085885901fe0524190825703f237cc6208dff069209ec7e5435582f60b240bf813102e60af40c283b310661ecc42c852104ae313c47c831513a50b26235817b02620b240ce819910720c040c2817f076624a43dc885f04ae0c841a487090d5a3d0c65980f910f60c5414c417b82f60b243f9809106aa062423587ec86ab06343388d03052b11943f4417b82620b240b9809102f620e414a867106020c8c0cd81990c6a18e4174831505a20b9c1a4825710be03bc12680e30b2a07ca173c7071e92327c6818920852b24a40c6849706020c8c0a5883b063618f42ae882d0c961c1c38481151e921df444c8171057a0cfc19d887b126a217c3178e9d04ae07e41218c2d1d5505ee0cc817b03123c9418d863d0b3607cc044846d08d6237a0bdc091031a05ec0d6c6711f6505ee09883590052005c08582c91e9a0a040bd8f4d0646119414a843f06f606f447a4131859205cc04880170052230417381ad1176062409882bd02163d341aa4131803e00a409888c109a6007c0cc8355059a128c7ee8e1686ab119445941ad8fae12c40c6831b10760d54168833f067606b21aac19d0332041c14c4333848608ec75342e791820614165c46b11750b260b9809105960b140a382c9104a219c44388bb060a09941aa87d702fe1e740a48cb306a20ecc42381f9064e0b9c3178333118d0ece0cd83410ee50d5644388bb003e00a40b48329092e04c47d886bb0df21d7c2e8835508c222ca1aac4d3003e066421384371fba116a164c17305960d64162814705920d54014801f0262134c0cc83f90fa61a1c24b882d111e1c1c2138615086e22747ee83b287f305cc1658359058a051c1aa8029003e04c418f875b0e0e1c247a4877d02f21f343e28265082a1f241fc81190fd2136430a87f889b3095c132831f0c5e325c61882a3192110561b587f9082a12543b044158332038c2a481f287f3095c0fc8c5d18b219f21b5c19b1cb50d6617f830110410d5643a88930ad21fb417f81150c96127c48542c982e60b2c0a382c502fe0b2441188210f2620cc18f83378916214a164c17306660c040bf82cb028e0b140cc85490cd607cc07185a70b4a15b42bc833706aa0d3416487070f7a1df424a864686ab066c18e824b15d90b26180834d037a1c2435682c8866f005c00f8029004a1ecc60681bd13ed0cce00f80290332195c61f80df00de187c07181f285931e9c659886c858f0dec66b8fb4856b11bc5f242b191fe119447a4295924211b446d428190721194417427d868a3da20e2c7d7035b231c4238121115905ce63a809102e606b404488a0835b0a040d68173038a31d460d81cf0336022407280e311ca0a5412b884b049e09f4125859111160d0447584c10fb90a560cc8ea51d9635f452d8dc1011e16541fc8ed0850306b40b981c518ea306c0cc808901ca038c140884b04ae3a9452d8dc10486165476842818336137412780ef0b223daa0e2cc750112209a0b9c1ad012205cc236883882e7071415a8173030a11b4234892882e70c040868c75003e) (ReplayFast.packedGroup 6 0x239c29485bd894615aa1f3c58707ce113465f85bc8b97168c2db828c8b7b233423188f68ad719c425b413982723e0c26280110705139e1c182cc87cf33741f3844d09ce19c40d38d03126e119449341a78ce212dc23d85c3196e334c0d3843a89cf19c472b8185064a062427387c7037a1e3a295c48d10a514a6231846d1245147625086fe8a370c0c82c8398889b337422644df8e120d9a226c44d030a1fec26f844d1cae1f1c18083250ce206243c784b709461fac3b387f519b61f3c07f81bd03c21f8404e817689fb046430044df8316137a1f9c71507e5137e22681850fb1113627e844d19ba137a27eccdd089a13f448c451581f2173464c44fd8646113424f81890f7e0c0c27e817102de113c7d8811f01820434431889f124e128c25b834d0e121ab480f85ff0d7e20fc113890506f60a843188f3f00ad13f622681890f7e0c0c331444d8ce212dc251847d09fa0cc422686ab1e920fec28a444d8312062c25b84a308fa13f4198851b0d761a2422683fb8ada0fea226c4a106ca0d8447b811708ca113448085d1002d146e28a8081023e22d43d888310602190a28ac11f11ed13f633884e7896e128c0c5818909fa205c27387b10f3e35c43cc44e789420cc4317814b06ca0d8c24686ff09ce1aac08b839910e513f627e84a10c5e052c1b28363116a06243d88367091a3bb227ec4a1066218bc232811709ce062424687ba89cf052c1b2836308f21b040b7425184a21ea226fc18b119107960d081e489bb12ac70b44bd8a5612f226dc46b171d02ae5d685cd015513661358e6f05320af47294405864a18bc0fc8301080908ee7a4877d04750a5e135829689af07f414686cf17dd134e2b786591d15132e1cc87651ea112fe17f80ff03c307840ad445998fe147205bc0b7063615b47a789d28817160c205445181b6093a175c1851459005e00b82ea8867005c33443f1802e11621d9c01709b10e8600b851486ef005c3ed436b802e14a21abc0170f490d3e00b8690815f005c0574009802e0022173c0170c810b5600b86368563005c5434123802e048a151c017097d0a5600b872e80f3005c03c428d802e0e8213ac0170865088e00b885083bf005c2fd41db802e172a0dfc0170b79067600b856a8337005c1f84199802e13f20a3c01709cd02b600b80ac8123005c3994057802e137a016c01709b5003600b800c8053005c26b4027802e00b2012c223037d007e02b828c802f007c01480170c4a00940e7859b04ea2eb416b401f805219c401281cf033202440ed801704ea007c16b80e5194a009400b81cf04ea0b5c013819b062a1172048c027002e09d4151814706760dac1d988c703be1f5a013c025039e005c13a82d5003f19ac0144017805200940cc80270b320a5404880250332009c0ce81cf002e007c1738e5f1d4a3b5404583cf079a0e7c7638ec90e0601b4815851a852b009412780e305cd06760128199004e00a426984dd0c3616640ce836b14ba0cec301419d852a02460ce81470412024214ac025039e0b9c0cc802709a6132c2a683cd079e0e7c01485990b36397c7678ecb1da23b1c764840706ed051e151814684eb00a41ab82b083ab0fec2408a708067160c13a402983aa0a54048878b104a00942288255006600a41a74451852a02440ea8025039e11423c5c1d5004a073c14a80910546114676b8fb305ad07562288025039e005c00f808b0a8e0752228c02503321dfc012845103a211fe0ee8d3288a300940cc879683af075c694434f804a066473d81d11d650a8e012825b0339051e012884704aa0672019c025033a096c12a836b108d00a6463884707661f5c01281cf05aa0cec0ef402580520a540124029828e202c01983b3030a05fc40188110f220c842458853100e0c5401488190e8e11ac23080f9102a1e6c407418f81fe37f20a3c18f006700cc4058295012100ce3e18033028e2064151819d04ae05cc40142a38f86051c40c803306460d3c3838f490efa10fc40181211019051e01987c306461e341a787071e921e2c0a3865708fe204475788091e820a8c2288ef10bd2203a3c5c6590f151e360ce825706d6200a019c19b03320c0418187ff00661e423c5c3470f860a541b587ff10060c0412b86871dae203c1cb82d488ff0cfc23f47698d0a022a3b1c30115c919867d88f4b1e7917062e182a088ff0e5c2f587630b810d7617a847f0ca5087e053821f044d09f61a1827c85cf06641ae82e70cc1154e2d285530b4d161e33b8d0287d309c4751437787d226ac1bb45098a1223a2277c4ef0426161a321c47d08f63ed43218a7085d7170c3358cb70ace158431c862705d614ec7f584d68eaf170c3ab4761863618f23afc4f909ee18d2146c28d03cd1ca624a8a6a8d8708b43ba84028d7f0cec7e746698cae1f8c2e186688c8f0c0c38387091e921ab47a0813f02b918ce19d905a8a3b14746c046178052185a00cc677003105de33881768ab719642ad442f895610ba2d4c3430b5112be02684ae8c430c146164245864e091230bc14f0f15180617f8bf88bb70ca461a45b5802e2f8a2a8c3290ebd145625487a50ca113662548459861e0ce432e845903211056361870687f319643944359863237da14ac319052908d64248ddd046e3b120cec19d0b6a15bc0ce4033862e00ca0cec091104a00943ff8259103a))) (q (q (ReplayFast.packedGroup 6 0x18120dac66b063215bc13c81b50b6e135a1b0c35d0da901e62c8855b00fa179c2f08079037e301203cc0791975086e36e82ff064207e410d8c308347068c0d2836084e309c401344c3891612244db44798aea159401444679e92113c5c544538cce3b0a1f8c49707e10d861ae83608827272463d89ca87e3124c51b42ef85de290a1efc0c102f90d9624e8a6a86c70c941918a4282ab0554341400f82aa003a1b0c15509850d7e0aa874a86bb0554340435582aa19fa194c323064227e218bc46b179d0bbe52085d714250b9624a841b07be113c06485831b710aa619283010dfa095c7a242518836160c63642338646095c63e844e830309ac15e85b882ab0944235831702aa060432c80de83030bbc12889150926147411988c3062e05540c0848b02920d941b185d10bfa226c18f832906aa1374383810d0dea1bfc17282a886530c5c28e85f90be60bbc48a815504a206041b0836308a601bc060807708261cac20d890101c2066c342431785de11e426f893685df10cc23c8cbf196e0ca448242958cbe1eaa0aac15504a21c0c0aa8251052a11ac3fa4295852a11e40aa87fb030208cc3ec83031f8e189214ac15503020944245870d0e0a1f94249873d09661f8420e819d0fbd08ce23c8251182a08cc23589368467055412883f1076612b438141558bd6109c0aa823309520bbc7d782e10c7216ec18b864d0caa0a5218bc34f06d61152170c4a905c10bbe25484270c6a18ec2e482e185d20bbc1d08f910ca508ce0aa85eb04a2125c23c8181046624dc23388ed05c203e434b8905062e3a8431d88c906320d7441f431788f20ca2170c18108f23ecc441830704a2122c0a4835f06ca0d8c0ae86ab0d5a1bfc38482e119be314c1a68435180e2322119c3170bd505562f6834702d206040aa8233031917b623c860309be230c32e89368bd7137c28ec2510e2a094423084790866249a26fc46b04a111e623c8251092a0604245836506c63e043a1846b09be245439e8cbd1201137e60a847984a212540c0848b06ca0d8c7c08743096611e435a84df08c211ac1cc8469116a230c43488a30b8e0a8428e88a889bf09440c0836506c63e0426f432983020944245835f06c615742b783288bc70c3c16a45a98ace33122aac0570c69147620d88ae88f30604128848b02920d941b1862f092a11e21f9c5eb0d5211ec1398fff0b1a16240df8c05005109ce139871c865320fc053822707e61ac218bcc010617005c2b385610bda178c01442518466094445e8181065224c41b3851d08de08cc18b88fb0616094445e832912621c1c3be8e73197e24ac48684650bae1bf448e88950a1a216a28ec233062e23ec12888bd03020ca4498832510a621dc226c56d17590c5e0c0848d04660ca4498862f02920d941b1844d062e1c1a226c233065224c40c0825106ce22f2185c23304a233ac0c0425184660ca4498862f030205241b28363121a127465e88fb091a094423c86ab0d82060c3f7844f0732089c42d8877061620d218bc6890dfd0946119832912620c5c128432984660ca4219892a865308cc194844c86bb1234053832319450ca632c83290952194417a82e90c9a109c31c863b090e17242dd836b20b90a56329835d05d20a5424385550c750d560678180865317cc2fc8659037e18d402b82df8b12156a15fc5fd0b5109460c187ee8303094411982df125611341288233030224c425487b5029a109c24382bf0fde0ca42fe8f37121a043424f851d117a0c8c32582ff0cde21da194c51d04a208cc15f87b50cde08cc12887ef117a225408a832910ee0bfc1aa444d88ca24720c0c2510466113419884a10302094411982df12561ed4232846d123a238428e88bd1e4a3a2c7d985bb10ee0bfc60f864b0e0e04343be81b30ba2116c1c881be83030944119866903022472334c23304a20b7c232892a830308cc12887b50cde21dc0c087ef0ce622f417f8c1f0e0e1df448686fd02e6216a0c0c23304a21ed416f892b08ca24740c0866f117a21dc1928c1f0e0e1df4348825104660b7c49585d10bae30e409688948a3b08cc12881870f690c5e0a5836506c618bc28e4287862e0a1a2afc4ab03be05f215fc25104660afa16fc23304a21d5c3da425185be11ac23087bb0f62109c12887bf0c2a170c427855e84a30b7c33484610f6211ac3dd84690f460d941b1862f092a1eb4128841b0e7a1d043358cf30dfd094621382508cd30b7c23087b1084e11ac3dd84690f461224128c5c304a10b7e3ab872f0cd211ac23488e7033a2404244866f092a18bc16f873d12290b7e1b283630e821d2437f868f05be052c367472f88d61c5623089228cd311ac2308937124619bc1d9887d11860bfc33484a9092e0c8c325810d022a407c2fe889a8e0711843f546cf8fea21f40c08cb511851ace33981568d231914344c49d121919be08386b28cd305fc3fa46638cb23a2c792856100ae19062c686548c6f19641cb435586aa2432312c5e9095216a432f80df0f95180e3378657119118062c684c88bf7035c069802689e315dc7b0843509e111363f782bf82fe1ed214bc2bf052d08ce2de8233031622d4226846311450f9e74e840d105508ce1f3844d0bf606140c487df0f460c8c2328303069a237438384a3084e08cc66e88ec8bf711b41f345298946407a1f3c3e7089a) (ReplayFast.packedGroup 6 0x10c010841d15f212c43268a27061604845d34201854a008420f804301e3106c2358baa80870a940218053054a124c01080430c6e0d5c25880f106460c2c2fe82010cde08bc0908a8515b20c042f58cb4845f2c2456080c904ae1fc20d2c65905be1852078c0430c6e1322021c2a50042106c32983570042106c31b86250c06150410084cf00860c04052c46b158d010e317844108d628ec4888ac702962b940fc823f0e0e1c2c3378f490efa19f459d8f4110563a7464b80f10b56044c0a0813f018616042be85df0ed60d7c1aa81a506e202940214201863615bc05a855b1ada08b41178e4f086a080404483d68a83180c24486550faa11ac2a08ac68cab11ac4e1454188d6270c42985408c4b008420d86250ca711ac58746258042106c1ab84b11b3e0ac431282df0cb216341cb8f251d16185427f859505a2013c76b81f104b2095c5284637854a18dc029864d82fe0d5c19c85fd8bfa0c841928b088bfb124c3268975137a160c154896714d632342fe464d8916214c216846b160e2ccc1548c8d157d18de152802106ae05fc19c841b0c06122423589c3161e1f544298ac70a83323459d416781c2059a0e1c32d02961d7408a82650d721aec369867b0df2070a1abc3570a81185618a81990c710d5e010841b054a136a185c663031905be2278bd680430a941858021091211ac583402186ae05bc1918497061612cc3a4868f196a0084300c46b15bd008633780211b3d05be1ab830b02de00844fa89ff09120c9424a84b30e921a3c65a89ef0c0219bc49f460186ce27fa1abc2a507420c2e152816f00420c2c1ab84890c0204840294601891213262358a3486af1224216430b86ae0c84264849509661d2434785ed047e1d0463685830c02008424a84b30e921a3c65a8a0313ca275c1b3856f06162522300c23b05b113260b780210992133e2358bd68993124c25987411e92113c241c46b14910d5e0b7802106ae122450d8b8902422e021abc357004205bc79a84b30e823d2422784da88e30b5402b85970ec10d5e010816f1e6a12cc3a0877d144a1bf450e430b816a06ba129c39716bd05be0b7830b08d6094c583430b82de120c185802109621964312839709920d5c2bc847116be08cc54e44c98cb20e5c2588625056215e4238846b16c911c624b86611f62045412b86bd0d6e2ae434584711ab905be18584830646125c24484b30e823d240b7810d02f2132430a8659072e11ac57544c98906125c24484b30e823d2418581790e921a3c63280210962032411f86590c4a0e5c54f44838042120c23582531469120e010848304a611ac4fe42538cae094c17488128907122418580210962194c32c84830c02076c0c64483864211ac4f5830104ae0d4c7d542b185be1964254864d056230f2185c02106162bbc4f88497091212cc3a08f491f6218dc57042b18caa0ba4158818c86af195c264430b8ca618dc010830b14362d3408a86b70916198c4ce430b80420b7c32c830b091212cc3a087431e921ab42418fb113be089c4a18e8b1e4a159c1ab84cf00ad194e01084b10c4b134c0c64483941a113c5a7430b8926125c50e4251865a194a0ddcdd71d7e08dc774402182fe0ce418584ab004206ec58089750926122c25987490d1e18920ddc1bb04a2259c4da82a9137909462458251177e1a4455c42518606122c190849309663eac3a082570efa1bf456041bb864209444da89bd0dfa1e243478cb508d6260c0dd89ba84a30c8424588530906122c24984b30e821df437e8c8d1669008619c830b0d021224010868909261cf43a187490d5a1a3c128895f12fe1a5e1808c1084a3089c1b38a8c80431224128802112d22714348c30104ae324a010c4890faa008456442518642122424982510e7a1d24347882912e2095c525468189120ce418586810c06120c4e2849509661d243478cb5191a2612241c853090612546468b3c89070c0c241468992ee2c44010c495004212ca340c48906720c2c249873d0e861ab434082a50ade1a24235897c8d130c64255814f19160274341c22f03fe08041f28f8c8d031224249873d0e921a3c12882a506423f142fcc46b13a10c2e1858541854a102e2358b8686170a9418583a188d62bd2185c33908d62e3c5ce848906150ce61a2865905be037c1d085f90ace1552185c32f08150a961858cb6847f0c043db41c3847e0a92029c46b1779013e0e18053009e35b2160c589067108d611a82c086730ce41d043e980e201cc70b43d780ae0e442a083d6824f049c1f444559b3611522c9c5a50aa6164a1abc2df06ae00a42c6864c8cff099407f82828cd30f1c1dd8d468cbb11ac5ce4653819217ba23cc4a91d8510b62358bca837710b42138bad037611e41c88cee8ca30c9418f8a168c4b0d9c5844603864a0c8458842bf89520afa0ddc4270632170c3cd8fa71ec206ea2f4c427095217a430a865f0c9a3d5c22a40818cd602022fec2ff130506c62b78cb6817b02f40d886c28be7012c3bb415182a229322f7c49718c5155e2ab8c28825f04bc09380268bdb096416c45eb8e0e29ac2068bfa8bcf09ac15c41c78bfe17dc0e345e1864a0cbc65744379c6e05046a141e78eea079c21b45b9899a121a2baccb51691159665a8a088ab715bc3b0451d8b2217ba23fc47f1cb9137e6598b4089bb0a8c03e44d7857a)) (q (ReplayFast.packedGroup 6 0x60c02984b1031a008433982c118d5014e010805301e2060c094c461134103c6230894b139625e417289be80a7014c01080f10306041423080f103063dbc578832f03622aac11386ab0efa0acc00b410588c22e5a078c4b1182a063206cccb7002e159c2b0827480a70084052802100a6060c62b405380a611ac248846116e229045ca8fb10d721ab46bb84de80a711ac029846114822c545ca8673061e055c6018b4109be29f435586b11e921df411d86d917c220ac74e8141048605140f28caa814b11ac23089c880a711845ee4021854a03c40bf80d901e2008426780a500a611ac55f8301146a2d9424b83230a1d036601080a5057e10b406c802101e202ec052846b157d03662358053064a02940108a3502621c1c60f8a4b1666096c0c08a7680a7008402981db01e1014e02980a50815035606a80d901c20ac2078c2a50042029408280f117d610b2082c021014a014c08280f1029e12ac06d86db0252122c4ce89bb1322259c18082718d4e1a34608412988d626ec5c38427064a214c3a384870a2a2cca082c021061603c66cf8053830e30540528053004203c421640538306014c01080a5020a122c4dd894709822642082c335099211ac6bb89bb020a2ccc5b283070251014e010867302ae09c40528053083a1324187828109163a8431c89a90ac2064402b4281814a0084235810502621aaa138c2a5014a061c138848b08d626ea138c0a5004203c40c1842d092a12cc3a0877d1e9210fc264410593760e6459940a5814a04145f58020836b155c13883e4814b0a9405240ad8e86140a052c10500420d0406d88d9025604940bf86db015a06d4140841b014a0b9c5b6831f037a2712173c17f064a11ac0de89c28503122414082e708d627445bb80a7063e328a173c301091212546604281869e125425987490d1e11ac1b3896e836b0084082834101b62364092812b015a05fc0c1848905ce11ac32e8281155d02b605681b4869f11ac56a430b81b60d047e742e78836136a0a3c14708b6036479287610b2e093a160c1911d4215842f142b98b1e093a158c1471ad9094e19d8fe082db19cc19a85e30b1e17fc15c824f021a05b20c8c58f06a5041601082b1020a11e4244834f083611ac1528a3a820b041416082b1083e0084129851d0e921a3c1858cb5088606443ac83011822282a129c4790e821df43a4868f061632d4337825314150b0620f802103b60b04158802109120afc173841b0a810b9e259849509050b0620f80210582076e0ed866b0b1e14ec2d2419193da1d640c842c1820a1d2434782b1083e008415f866f08d615941928a488323307c4ee41058562107c0c8810484e3081412641058eae11ac5114101820a04040a6c0d501b2009a05dc33b029a07f435f8c2b0176035406c82708563107c3ab841f0322008425883910582164415842c1899e125c16082e706be11ac254846b0646125c17f850f16d50b9e19184970e821d247a4868f1f6232d433783a7151d0b06191849705ce0b041af813108d61c1c65a84a98cde2cea173c33b06360c8c24b814d0e821d247a481310d1e3d040b8810d018212a41359043049e0ae42c785f7037e0b9a26cc56709b112a6191846b0ae90e46010839108f3196423c439183220e4432e44539e9a16ec2e48452872300840c883910951133e05a81b48953125c1af84da88b7051c2e485bb01b2114e146824e883f06446cf437186060dc44164191830e06421f9c7410e863d243568fb10732089c547432d8d5a0cb20c8cc1503220fcc235894e87e7064401080f10bf2125c0c883f306be19521f9c021072304c43a04191804203c40c88483092a05141c887430d5a089c653439186be1502196c399044e2772129ca010d4e28220c8c02101e2122424b814504a60b043a087431e921ab47d8819107210b061af84ce83231acc0c84253828a094c24b86ab0e82089c1af80a484a704c401041918732089c54c40f18952114a010c0f1004206442358c15160d06460108c15004203c41f9825303060642129c3b309160cb20c8c02101e20fcc029842d0952199c0c882c10992159c12943f38042305407880210306014c09084c884a7094c20e85a70a862e92196c1871379094e24b832d0bde12cc0648741177e3d243338fb104a50f5e396835e869f12cc249849514790cce2a285a684730fcc1998dc3047236f20b7c55907c903c60108c15069e05bc20f80f0872326641138aa686a714f42d2434f8042305401083d706a6106c0c18673099e0c3c31d85610bc60e4429e85a50af20d3c22d810d0da615062358a3a86a7008460a816f87ae0084244854103063ba40c3846b06a612cc3a087431e921ab40b785a912fa3ecc6598ade8b531df437e823b147505be58e816f149115662ac82fc8a8319cc010450389260d7a1f9cee71d7a08dc6ea43d787660082055c31501550096281802486e3122c323435f89121cf2160c66705810d5e183867e84030cac100430b864619420dac3191ef1023604681b480f3195c03c42738bca09ca153c65907e50a5633985a8847b0c9c153422f8646192a100c1190479010e18c856f0c7900861008021008611a45cf4021840200840218357083a2be41178295144e04842f48ba6852b2be41908295174e1bf4154878915621a3c65a85ed16521a74534422f8402) (ReplayFast.packedGroup 6 0x2dd45a38b1b0296040c10e870708ea319a19fc989138e13f44cb433597b62b945b7432d86460bfc1a687071e92052c0b4831316d23ec423a821c86532c4c5b78acb026a1874630821c809f0c6c746804e812b196404a8179140d0c5e5a3812116710c4e3e08278861b27ec23b870704f10bbe3a88e7283eb196403e800d0a4607d2173cb7517d62852160cb4717d6281a15fc5790749003616f800d00f90aee4e78beb12990ace20a834c85631bf45b4429580662702140c6ab1e922ff213ac2df0cb2155402b856704ea06fa0dbc1b71671069632c86410349082e24680a702be1abc377835104ca09fc1058c4e84f72ab405389a284f320b41a6832113f509d615180d084a709641a54251995a0872112c0a70d36089a10ec32104ca0e1411f420791e2307a052c659014906e67ad8284836f089411341959e1a0ef46aa413187b614941e9406f81be01bc30340bb80421e540944021817600ac010813102fe060c2308b61098626dc5978195170504c60988187005602ec010846116c228c45978b83022a125c17f822e8333046408b8a1082f3196416f8615019f13140cc40bb819e0c6c05d8128819f04a4098865905be3edc06780de826300ac010813102f106662c68376826300ac010810708c22e0c1b88a30820f00ac0108461020d04a6094802b00421d5c230846b178504a60108131005600840bc8021005604a42308bc5064a11ac4298bc305622cba0bcc461136d04c623084c282531184010802b17060084015810788d630545e1410385fe0d2204acfb70b1a16242b7855480df3edc2c486c501be0d140a785ad0b5e09e417e8207012a01ba052c2df0b2213742b3875f0b3d02360fc8255043901e62a482c50b4e154c2b382750a0e18a2029c0c1057100ae010805300560234052810702fe04a4383870d1e921c142818461146e05e41538079020504a62308079065232d45298a95047e2b6a052c08d02fe02340158053004211840524109863602ee16f86590c76159c1bb858d05a90296269846b09122b345208bcf0602106c6718c6504ae03043fb8b14811b014c052808d020e00ac0108109060202ec4698461137e26542498ce506bd0426230896a814b023401080a4819f16342fa81bf0aa90236083802b00a60084084808d11a6118418180cf044e1ab438487430eb6140c5b340cf9586033c2498fa906bd02361b884610119042601581070042014c2308371011a042409482270d5a1d0c2818beb161504a60848beb151104263ea846b159902360468a3707e20f5a083c053020b196409e40f1864232d205dc02b068e367a037c50b00dd00ae0298795005502ae135810709aa182415e80aa811b252c11389e6805702340bf802a815b0e7c6b2402b88c202340c3805300420c6c32c82df1e4a18ec27f8b8b143e125c244841b06be00ac3a084dd1e92113c578408d804202340c180ac811b12c40c680bb00a6008423083f1011a03c460a810481e312243a081311e92252c13d8994811b199c2448c1905be04143a1808d0d5a03c42c884dd10020a52082c503062d02363a087431e921ab404640bb817635ac05d814500a6367c32c827905be037c7db85270331040e2448ae716ce284c20d8250817702ec010814508c202b40bf8489020a00aa046c2b3089e023205dc0bb1ad604a405d80531b3e06dc188845d03fe0cfc135814f0d4a040c14c85bf0b9e145c151858d09c1040e0848103024617ec03741b7862211740ff833f04d6053c35281b9036e0a8c09185e6825302ec15d8052817704a405d8252815b118424482810d5a02b45c5412980a60084129818708c22bc40948497057e119c3a0425380a60084160825285cb0c6416f86590c2d0b06256818318ae197c354425388c2094c1f882bf86be0c5c5c5830d077d094e24487430d5a0a0418683bf08d6094a159c9bf07322cda140c9a107322c8a129c4df13910796101825282af0c0417f8a9880a700840ab805308c207920a3c31b01de093c15c820508e104060808449028d0796235875717b9014e010805302ae0a0423081e4852f0af415c87230b6a048a0f2cacf03ca11ac7d9866b17b907964e582270d5e1bbc18184891686079429c80ff05b609fc109835b17a10a06646846109122d0c4e583990d5a1d0c2818bd083cb2d0c42989ca82af118414081e500a600840ab8297092a0acc3838f490efa325c235875916e23ec40bf82ee85671a5c3ac8caa852f0a5c23587070efa325c2e887090d5a0acc113801708250ace00b8acc852f1a5c067caa1019e25aa0abc1e500a600840ab8313020e13545d685cd09b1055e19282b30e0e1c243be86ad192e17442358297037a055a159c46b06ce2724158c66b1f650a5e00b89c882af3d0c65580f902ad0a0664681e580a6008423081e5064a08ec3ab81b1130e06f454a423b88d62d020f2cc1f0e0e1df464b85d1002e125460f870d0e0a0d7c230831683030bfc12d81a117ce0b8c13f41578b8a0a5a078ca89044e25e2015ca1f00562d42046c94b07322812029c053011a076c078412982fe287a082c41b171503c60298021030e05fc082846101e10236010808d18ad03c650f8af105ca2e2a046c18700a7008402980f1011a3054094408d982a3dbc04684611556089c356874306be2e2a098c74307e60cb2078c02118ae)))) (q (q (ReplayFast.packedGroup 6 0x2b74503830103f208fc12b8707195a09140648b38811b00cc168808d1e4a3a2c2e485bb0ac200a429f8506811b0c140198659014618bc0468b19148a070c5b940a397362c6c12b8344811b0c14019808d142a0c34510408d8066176c1c2832d16a500ce01981830ce60c3c65e81871806098404680a501462a5c4f48abd12da2b4c246833109420e6466186ab15963d2406a882a814702940c18187197a028c4c48a0716622d1c113833109421aac7a4811f10562cfc06ac0c101de0bdc102816c814719cc1878187197a306418280a303423a8431c84ff0ac216cc2dd85e3051a093c07183d50322035407f82850de60d441138bc708da2e8a06ac9b9138210644d740a3814a19cc1878c03030e32f40c18c1914fe27641bb8a810d560cc425084651e9205c453d80c11d421584319816c811b00cc0c18cbd030e023454b8a8b13d22af44b6848d05020e62046c187197a060c0468add1312281c0db8b30813f3d242278b38811b19cc1878187197a0c1404f81a1019e3a8431c855d0b66028c07f82850de21bcc36f8351044e023458240a3830625ec4e7894d04aa0a5204fc673061e300c0c38cbd0306297c4ec83770d563d242278a788067028c5568b25013e299c0d08305006603544d1810102062e14113827b091a1ac45f986df05c608842ae8cb68203028c06a80331732063406d86db02bd03560518aad164a027c53381a1006602940ed817f009e0b5c5cc8a2119b2040406a831b08a6058c1278d6f0b16163c10b82d50b2e1cc2080cb9b12762e4a051c033014a0404569809f0146076c084818c820719ac2b685730b9618d2051c325152e0bfc16b80a3056614344f441018066040c080810981b619ac19d802f05da092a080c1010319040e0808033014a040c5a38989168a06343b380db0db62cfa081c09f05ae040401980a5031a036c36d810304b610840d48175031d040e53f8a8112b61d9c53d4101860200cc052809f03b605fc02782d7189a059c080842105662d1a080c2b3150100ce0808b250066268c556809f14ce0684579825503f20c141128b85197e040401989a3155a2c9404f8a6703422bcc0fc82d71732063419e80cf17360cbc0af8c25025a098c157403382022ab404f8af302122e6c533825502fe28840198b8c8203027c08082a7028e040c5458ad3065e06fa081c1470202027c0d182a7043232fc0c0810284332d1c4c48325189e32fc5984103820608fc10d41818e121bb436e86ad03460ddc0d08cb70aba06045f380ff03f225ea0dfca97151629544b682590a3632fc1c841a384b6095c52f41478eae0402091cadd0842297a080c1010246027c16b82a3019f196416f80cf04e9040604f82d7009e04240bf8101028e2a5c54589e905fe0c4a0a3c167060209e40a3870682cf27642108a06828f3d2441581470842058618b8adc828f297c0648a7882032c6c56983a7148d027e04f810101b6114415c80ef0b160bb416a80570b2e18f2080c18d013e0c6c0808167028d055e05782188187268c13d848d02c1028e54b8ad1181e2b2a04fc079018606340a781570c5e073c14d812311722ab45928af313462e6419780ff02be110436d84ab01822e3424e8583084e121c1ee86fd029207e418287810f0a1ab433d86e30d16056c1338249082e027c0518c830c320e1c1b0415f88ca2e4a091c18d067a1cdc19281a316322d1456889cd03f2095c11f8149189e1c1c3848bc70dc2057c2b6809d1cda0ffc2018bd307c60e042c1812307be091a0d1c3250e6e0d34383877d0346234454541a3864a0d34383877d1c8e1c24356818d03462b744bd8b13044e0e6425f86db160a11bc04e80d70ada191410c85d1085d068e192834d0e0e1df4723833d0c5e0aa40fc8257179a04b459c89c10292146c33e846f04c609a2061c17f009e030c162854903e1030e0ab80c315e628840cbc1211719030e0ab80c313f627a41548a388187055c02784a101862a2c42b8add16320c0460f870714d608bc7a4877d0226043c586882b036615ec206857f06b6031e2e981a30001030e0df804f02422b14250814b0c7e095c180823f080a304c535822f0e0e065c06380c3048616042be810f0efa06cc2e983170346392a0dfcad104ae00cc5e9415782ae06fc5ef80798cd601e20abc1bf17362c6c5698b4702ae0c8412b823f0e120e9c523817f139e0524627815f179202742b6868508da2ed2151cb1b15a62e6c12b832102ae2d1c1df8a47047e05fc6548709139e313c0af8bc9013a15b452d825f080506fe32c82df0212033c0c680df0bea0a8c0df8332877f05a40c6810916362b4c1d3cb9b04662f521c8c48d15790e165748add0bb62c621bbca75044e256a055c0ab031908360a483250c5e0c041b384bf0e0e083433e437186021d6c1afc7070e121bd4376835e86930c7c1808349041e1c221afc3570c1e3d7a189c3131589083e0a4820e84ff26e40a4827e8353273c4e381a913990d1e23184651765083e07f8265041d09fe4dc8b3116c603fc081826504fd0ca61a382d106522cfa13fc20f0e11086e1928b1a8433100c1ff838107c6009a0afc6ad02be056c239821a841f1bb4356815d02b609fc14184730432083c310435b818a030c586435397e22c7a105c149060203fc105434f981a0d2e5238b750ffa143a1a2cc0d148e) (q (ReplayFast.packedGroup 6 0x2544c483670e0e12ec59c4095864a01bc1928cb50e0e1df437e89c10a562eea017c07d001a02ac190802f012a2d1a055c00d16360b944fd402f80fa027c051802f1791028e082800c813f00342b7817f016a35b4269855b140e08b407c8c4d011901f60b4807d15e6063400684d3014501f60b4809f031a18fc191800d0ade02d46b6855b045a03e42d9819f00fa058204fc323051e00342b780b51ada134c2ad822d01f22d1c046c5b3033e01f617f81b9069901be582897b0a562b72017c52b139d0036006844d001a35dc006831500de19ac017406f80de2ab4006879500fa19244f48ad315a22a8c2eb832502fe25b41b387070efa1ce203ec06f155a2b44006879515a62af418a826b011a05fc4b6848d0ece1d1c56580f90db617342138127087a0a6406980d71f1d01be037866b102e0032037c00d1aee027c006807d00de2e6c5c28b9901562d4c19585d702fe268c3d082268157027c006807d00de2e6c5c2817f134602ac36d80db171a089c4268af28157027c0af8b9880df19640bc806e813f003404f8fb280df0c547db81a50b1a01ba04fc07d02fe030c19280ab02020c040618325069a1c1c3be817f013e175c739849d018d02ae03e80c3064a05fc06a80ab01b61b6c0778101978e06f44e640ef864a0c041a687070e121df43568e471782089c4e340d585520c94063c9c1037a2eea061c17f0cb2053c00683150186031c18e8c0d06421ab4135845d16361c24821820301b60b6412d8297150101f603e808d16a62e6451080d501bf13045cd40d58f2a0032051c197173501f6006808d00fa03542b4809f06020d3405184c10e1225346348a3281ab15a47d980c38cb22f240de89ce80fb0234061856906020d3405187070efa01f43be8e470c7e0c04006866f0669030e0068fb30ad20c0432c834a81572c140de897a811b02ac006407d942a175c177404f8ada196416f83f90aaa0ba42c6864f0a461672019c151015d00360068c15001a060c02789e900662a8c54b8ad100fa176c569404f801a30540274053a08a2f82027c04f001a32f41878673030600cc0c386390b6601f40298989140e2cc45f48b4680a7023402983570dd61bcc7a483510eba089c519408d939e031c7b8835680fb19cc7508561061e18e402b82c30b1a0b4c29f85a480a725342ed89cc809f00340198c15163e0c1465e8b6303062854187867316e6061c4cb80ff044e1aac3578f490dde3a8431c85610b66015c14182db08ca2dbc1d98b690ffa113c0b8805315d10036019800d009e2ab454b8aa312da0c7c03e82a5086632fc5658ad3157a177408c808c80fb2ab44b68aa3063e2a5c568818d00fa2b4c60f85d70e0e0ad4429407d86721194565404f801a00cc0278b25163e262403e866b054a10cc65f802f196e2cfc5a38b3105da1574113821f0d562b747a4877d06a616c415f8a0680fb2c944c48b1f168a063403e83670bae1c1c3be8e73093a2ce203ec16913122c7c18f8301168e0b0406f8add0aba15b412b821f04fd013e006804f134600cc5a9807d054a10cc65f8b9317362e142ee81190656023624684ca80fb013c00689a301fe05240198b5304ca03bc18282d1173201f45f580db06822e6c317832b0bae023446c810d1ea21bdc06a820e811b2d4c5cc8b9b0bae0cac31782650c0a2e4c76a820101aa1bda03ec9a301fe05245a98265060a2bcc0fc8327184a067c0d08a6700fa2e6c317867d0d56030c0ad8b85013a08442b68a5a80fb19647db80df0b2a07c2027c0ef001a00cc03e866b054a10cc65f802f05d20bb4027826502020d2412b87730292303458d862f011904064e389cf0bba1e0c19f857904ae0e944bd404f981a265c3b9804e80fb0c1403e831f04ca042406d8101029203fc1a481130c5e0354709411380fa042406d810106822fac18f830517be044c46c810d06be0d32089cbdf08ca2f6a080c34117d6099418f8169139a0aec0808c0f0bae1c1c4e386f509d62362084c265060a04241a482571632083458d83710672126a084c31f139a25ec11f87070dea293c4e38339047a273a03ec16916e6265c03e8beb05ce303404f8c0f16de06742368b5a80fb0c142908ae904ae313c5b1856d01be01f45ba4101983e273a06fc65905be037c7db85270aa903be006818c81ab0c143768e9b0cf5031e4e782271791027e4cb81bd16c50236027820b043a2c12027cae90fa22d8a006c7570636013c046817f15a200cc5518a97155a27a4103800d15a50236027803302fe2b445518a97155a27a40a582070bb22b4c331832880fb2ba414e8b68809f00cc168804f063602340bf809f01aa003403e8c2e814b2d142608b4680fb0c6c052800d8cb21644006807d0a46169204fc08d00660b44027809f01aa052c0638af314ce095466c40d582ce2882063c4210346048c1288a62813f02340198b2514c22b7450385210602094c04f8706811b00cc18d817f011a03540638b47164a2c7c3b18a06818f00cc18d804f011a0354052c30502fe03bc052817f060a03bc0638a1514420c7c3ad85d70e0e1df43a940c7860a176c61984a116a62244535822f069a044c087870716d23d243be857b0afe20ac0d980c5081a031a077c34f173503561688659001a07d407182b8814b2e64051ca4515ca2dca046c03305a205fc0468b25163e) (ReplayFast.packedGroup 6 0x2c60c28094815f2acc49d8ab480fb2ec403e8017015e2dfc059810705d502be0c580b280fb06240594019801a01f400c80b0811b0614006407d801a170c335808d01c601f466e86390c4e0ba417685270496164a046c0b1011a159c03e866b096e11ec72b8cdb07b20f6c1b5825f0b6e18ac1398fdb0cea0b3a046c66b0b4e01f62a380b080f3062400b402d95221f44594401781e2251405d808d136201e44d984a5005a266c03e8e57002e02bc12b897280f301f40a5899b017a01840788945017602344d88cdb1cae005c12d807912ad02f605d808d1362336c4c0814b13360bfc0788ae5128901f605d814901e2251405d808d1362336c4c082ff00fa161c4d6408d817602f40a789ad011a24ec4d9414f8b7a02ea046c0bb017a02ec016899b0cb61834191814f13020bfc65a8d710e0e26b437a839700c20b4413281150aa2333c2e8816b011a25ca0a7c0bb0cb63eca0a5c18b017505260c5899a820b126408240f1830a02ea05ec1851289018605e8b4b01e2061450780611cae05ec54d8ae304662d5a030c0bd169603c40c4898f060606145078b5d0942018205ec18b01e1018605e868701b201845ac40bd941e128405e41478f0e0e0a0a2c3431cf904f6282809108620f841c1412d9c4a00aa04cc09905f904ae69786791a0d044e089819916c1011607280450ed10496092877f03a2075a094c3eb042a1db4080405589ce0b3402a8f4c824f38c40a08d3e824b11fc75740819446020457a41239c6605046a041219ab61024684403f807e0f0c1e083a91a9900fe01f83c707623c6a08cc1171341044e0cc81151461015e02b8028820f0c0c34341058baa036619286e481a3005c49e818501a101862e88528802f01844b280d1020a25bc2c3896b022e327c35d86f919b6005c06c89610ba23d7c4b1410580c2259406886711f66258466e8d0312e2303c4b540618316034201acd17028637a2010c3b1006a074c20884f307ea018434a86931f0e1c3c0d582f90a6e1862006c0210019040e01084e28203008421240ff8042108a078c02116b503be0108a3e81b700844e340d780422dea068c02112d902ee01089ae816700845da409580422eca046c34311a900ae174874c8043023405d8cbd004202ec07880db0056034404a80b301ce15b402240d188c202ec081823a816f158c79f402b8056034405b848b1846008405d810301ad02de01080bb08c2040c05d80b708d611a44e4819d1361034605d802101a2122c1838461196603fc23486af0dde040442982db050616cc081846b01de2edc1508bdc820303bc32e8b7f0b822e5a068c0b701de04a4230846b08d2272c4e885c11365015e02b80d081e302dc6cf40d781de04a4235846918ae06745be40218056035c0808021020e03c460f87090d5a32cc08240f1820e02dc06b810100420e8423082a501e1041e05b80d702020084077846115ee2c5c4bf848b10a62bb4235812d163a17c461c40f195e225e4192833681af04040c180ef025203c419784950202008405b810705fe307c53587070e1215e42c1877d0d5a191465985d108c226fc2558cbf0ada06744e1827113261b6c09680d71efe042636585a0820f03bc094846108d6041c37e87810d5a32cc65f89a4820f2e2c1528b8e81e304040c180ef0202008405b8461020e03c438486ad1966272c15285f8820f03bc094846b197e2e72082c0bb016e11844bc8cbf033a3212080c0b70056367a038c0710265034e12d81c903420b7406940ef809e02ea05bc0b70175037e2f08af7064e2d52040c081171d035619d823081a70c2411240b1997e069a022c04515f5026e058809a818f116400040c39e921df41f340bd821a08ba05ac325147902be32f8ec28157054c0f240a59c861114790409581b60d0446c812b024a157c057809481473ba45498dc6813f40240e6409b83fa0c442a740958406026a043c53b033502060908b9c805732f4083402183060084046808100562c82040c04f030602340108129197e11ac5934021804202343008cbf01750086235808d0042013c0948087011a05fc4c5898d130a0aa40408960810f04a40468cbf06062cec0438b48811b113405d40878b061ca203ec323038101ee03d8669032901ee1da83c107863522037c0751f26002a01fcd55075e352a017c0550705009e0438083004d00360178cbd005e00342bb8bad001a00bc2bb83191f4e0034017835905e60bdc05c857700f639b41ff80bd09021a14278806f068e00fc5ec407b801a00bc2788287031901be0a78c2b00de07fc0ef406f81ee17ec0be402f801a32340068145005d010e008810a805f003401784cf06160632017c02f00862bcc5c28b5300de268c2468b2516a601bc4d1800d0ade0994193831901462e6c31780ff060e05245f9815d033e1aac0fb822a80df0034221817f09a62e6406f8a20808700bc0068043163e15bc0378cb716622624246800d0ade2c7c18c8b4501462d1c260876700f6281c59f809d029e12ac341406f801a110c26980a5013d010e00681b1001a010c2d9813d0cb200bc290807d00de0bfc65a87070e121df4376808d06ae273423b89ce811b0ac45ba407d8ade02d46b68761045a03e4046402f801a01f40178af3164a2e14510817f05ca268c5cd8b8d091a21341cc402f80fa027c017832500de))) (q (q (ReplayFast.packedGroup 6 0x10ac126843b040a024200ac08d002a02cc2e880e1007e001c0468009001601cc0608167009e07040ef80610c3e2f741cd8a40802b0054003808d0012002c1c0803f09f602c408581c1036a06e402180618246056c09340438a62187c26b402f805e05a40b18f20805f354c0ad8d5a802b038401f8007011a0024005807309f6062c0608095006a05a40ad84d10a6202bc03081cf02560174200400b807e13ec1c18043002a04dc017816902b6343409f8d188013001c01f80e1011a070c0b281f5084e148c03a8069090e025c0058009002a0e0415680ee8013070c2138487012e01d4097813d001204ea039c5990b2a39b40da40498b42109c02d40478316011c000804902c63564698877b1aad012678e8d4b1e3e0da475c404782d2056c0958d511a4a1dec6a74017802e043c088809e802f064c1ae83550daa1a8c0e681150195003e3508e65001d001e04c8007016200b40e7801703820794023837d0392171c21c801d0115011e0f281cf039210e482b81ac800f01cc058808d009203c40ad8093008e026400380cd03820792066c017019a38e409f81ad1c0607b43b88a6d003903365d4843880930124049c0e5012601ca024c09903ee01246c681511b11026604c80728093012403980e30127026400b404980e6039c0668eb51b9a012401c803b1c0a000472880eb0359012611b808f00ca0124000821109de100478785951e21012611b809303d60124104901304ba38ec08d86e6819b01cc0a8803d019a000404981eb009203ac10490131d72374471f808f046e046c373825c819b00f40398211019a13d436386c90dd21c6412e837904720fbc2ca818280e701ec0a480730b0a07042d240998a4a02c465c81c303ae0a941668f77037e13e42a680eb0d96037404c801d18120af40f740f3853e08dc0ec86d10dd20a4204ccf77059a0a4c00e402f8df6025200dc01b03461b2a00dc139084e070c0a7848700360e0c017801103fd011e20183fd0b3611f40da4007802e070c6688f7702ca0b340fa842707d2011c079800705120ab404c40178342005a0a4c16d029205820b6c16d02b603c4783416d9e1a054478d416182c205b478241ff9902053c00985b882a7054c7b141f983ea12f40f041ad83f2056c0d641f99dea054477c41f783ee056c0788ed883ef3b7c0a88eda801b15ac00640d781ae00320faccd50019026e04d800c83e7115c0064187830e00320f2ccc700190786294800c83bf09f400641db99ba00320ebcd03001905960b2800c82ef05dc00641d38c1600320e4ccd30019070e251800c838319c400641bf8cca00320dcc4a5001906de253800c836b12dc00641b1896a00320d6c0f11de506260c4800c828b051400641ab801a128c681861b01b906a667f800c8287050c3bc8d1e8287050c0a08dee834f38dc2228efa834b0b2433641a380221cfa0d0c16902b603c46a2414f834233b40a78bf4834305a40a48bf6833f39042238f2881af0f3c25b80e508fa0ff204cc09901ad060e075818301e2056c784419d853e07645954017802e351c0b18f04802f005c0a88d4a833300bc0cbcff5003713140cb801b0e5506260c4894e813302642434197898e0dfc1f2419586060c04068418f8c5a32720c6ce2f088a3b8a015c02b1ed904ee7a6813b0875062e0c58d3902c63b7a0c5c15b02d234da0c3c4a31f19026e6638456804b09ac1888cb103fa026c3a2833b004a08a20c2c30303c1060e78e81511e1d060621c843b0a4e02420bfc6431779031e025814680f3031c0ad8078825b0bcc174812c80ff0e7c03f417d873e14ca080c39f020103fe1cf80fe82f70e7c1b94179873e0dd20bac39f071905c61cf838a82df0e7c1c44017877a005a0b6c3bb002d05ae1dc801682d30f0c00b416788c6005a0b1c3b1002d05861d7801682bf0eb400b415d8756005a0adc3a9002d05461d18016829f0f1c00b414b878a005a0a4c3c1002d04a61db812881bf2bb406f4109835a0032077c0970369036e07780db030a252a077c17f031203ba021c4fb005d007600e8042820f311c0f940f1876a005a06ed01f084e115206bc16f090d008e011810a819f395c0064035806a04fc0a08d0a817716ec2424095812a04fc0a18d1a8167008c00e80dc815f344409f8d1c812b37b40a08d0e80f701ec1ed801680fb161408440798a3201e46b982131b1d01e610882171d0d018669282111a09013e2368016807f0f6401f8017802e00b406b804f19ba2dfa027c019012a00b400b804f143202f4059404f802e00b40c280d6805b062c006401780f2003403e8095015e0524083800d0312005c32d8fb30176395c02780cf00c203c41a4802d15ad052619080bb001a0c8c0c289f280fb19dc219807c820f006405d8079001a025472b810700c2033c55b825715fd041e0068671030a02ec03c80f104ae2bfc4f987951a062b5c2ec8afc81e300343388e57030a01e44f08ab70f2a340c54885d9156502ee006817b015f01e4057800c80fb340c03e40af8b7a01f203cc00d00f20c0c05e80bb0942006404a800d0ce2395c192893b015e29ac0de8579174215b42d140bd8b7a003205dc019012a00343388e57030a278418081051a0628a2059c93b16f102c60c4800c812b02543388d03012a19c40588a2b01662df45d78fb31ae22cb2059c18b0129) (ReplayFast.packedGroup 6 0x28c0098a3114e62e0c015825904b62cbc58180251575004e0038445022e11940d3819f0c3e28d2007c0e3000b002404d8013000e00146e98dc71b7e01ac28881d907261b5c39387251bc241bc3aa8c5b201a0e746e5823505360e546ef40058012026c0018013001e06340818ebb0a26076414f819d0e1e184c3a78f271df605f47d084e90009003e004809b0006004c058800f1dc63aec11b81d9053e1b4404480e50dd21c044ac8d9104ba029c080401380123764791800f88120042004c003079a0f2c07280e3001236546c58d971b0635841f68d7a8013000c1e683cb000e038c0048f2b1e2a3bac6ec803d07d6023c7608063032608dc00b84b902f2003c389400980060f341e580e5000e004c09f80e3005a022400c82d7001204a476e8dcf1c0e415c78c8613033a3ada004cee91c160a2c004800080273c046c38eff02523bda003ce43003e38f40038013079200bc13b8143086e10d472880208027004c01f8e411c8a038c0818da280273914003801f1c7a0f2c68f8143086a01240238e491ad213943098031002638a2003c04b005e007c71e8c7104ee001c68f815f1c8100be00f8e3d006e01340278e4102be00bc68f404f809a00dc0eb8cb8809b00dc025ce450296057468f8e411bf2169201bc01f06f638f200fc01f000603946b48037079a04a47224037803e03946b480e31b460474720401f9c5e347c01b816b06de01ec0a184371ca2387c12084f503ba35a40708da3015a1a5439a801e809314b403d8d1f1c86011c71485131a3e052c07084351b46392430984e50a6a1d3c38781fb1c5d011e0f18e2e806b288c08b8034808704644a14041805a01040588043017a076c084804712a2036c6078940808f0104001802d0086003423e83fb017a033c0ed804706c6279c0de8a30808f11940204043817a119450f40418032062400c802d1446070400c81091412075c06789eb001a000c23e83fb146a034c3ea89db13fa02242a58c0b032213b40834035955e2e740298a22805314f4014402f879e000a014c02f016e00a2017c4f909ee112a015c0190056013c0e0802b005e11945c1402f83b60bfc01784a1040e041453580d916c200ce2bc85d10b4616940f28faf0ac214f402b402f88ca2f12015cb871ae22f0a011c13f1c15007e0508041006e34a2009c51300be14d41c7807e802302c40e081d703b6004c008846517a1004600980cf005a007c0118011133d008e00f802d001a06dc0ed80130ece008a00fc02d001a06dc067802b03b62e2c4df8bb91586007c0de402b80060dec0e0802b0ada074a015c1c103ae00ac058802d011a076c5c589bf1772007c0de80cf158500ae23280138032004c0168b8e80270704015801317ad00ae0e08325019e2b1c180808d1476075c7d980b1179e2cec4e18c9f19861ae40b3848d0d5a05fc0da4023972224ec50e401f864602d200dc04d004602fa00acf490efa047c74e8b96802706e40da4011832a0412004cd9503760212003c139038606640a3801300221cac26684c508620152001c0090006006c00385f3056e2aa40728079045a32dc00a401b800603940bb401582ce013c566400b95862aac1b28ace8013000c00381c3002a09dc04683e9084e088c0c3800b01ba32641f08008802b070c0038003002a031c1f484270446121c02d83e10b4201f40c081a8802b070c05880070006012c21383e9011a022c00582b703e20db40f98003000e012c0e1842707d2023400583830446065a005c1c307d2012c0a981f9025e3df2001c00b000e000c0738ffb002a00fc36685a0802b002c65c81c1005d002e003800301ce3fec028809d0162023401681c3084e075c00584fb0e7e03740d5859920820fdc05c852303b60bd417d8f3b0066024412681c71e9a03e406f804f0102065400d8015030a253a00dcaeb154a2dac1548b76802b2b940c289d0801700fc0a790410035000e00380e100061a6403b806900361b2c33c81c30091002629180908007001c04680090016007c2b8801f0aba000c046802b016600b405880e1007e0024003800b00e600540378381006a10a4137805b021606c40a14035800e0234004800b007e062c00f80350056001c27d802902ce013c29f808714fa2b3412a8b14806b007c0468009000e158c005401f811a00ac059802d0162038401f8009000e002c039801500de0e04060815700b2007c01a818b008e0f540b4815b025607446924035807e1c840f48060803f023401580070012002c07080b302ae39a401680b1007e01cc00a806f070208b402181af003e3944030401f8876007c01a4043807e00740f381e9006900ae016808d0162038401f8009000e002c039801500de0e04060814d04da01d407a805d038a010c049802b04bd024e02381cf059e0692021c015005a023405880e1007e0024003800b00e601bc1c0814d00ea03d421a8feb028a010c01680b101c200fc003808d0012002c1c0814d00e60054037826d03fa3db4174812d00c207a41144043800e0234005803f016200b404380428043387c7208e291a3e31cc63780211c9101d621580f705e20bdc126406f80ea04d47f8813300de10ac21d814501aa3084311804382ce013c5ee8acd139229045ca830902e50056070803f000e0234004800b00e6148c00a8075026a3fc4099806f0676)) (q (ReplayFast.packedGroup 5 0xe0ed802d017a002c0018465172d000e00580bd0012000c0ed8007000a00b419884c112762d445c180cf03822aac11386ab0efa005401981b2801702f400c81db000a00b4058808d172a033c01a40098032076c003802d0162269c4d2893b017a2682003c08d00810016002800306f602ec0cd81310002039431882c6800b02c40018685000a112c1bd81d500f600a42df85ad095e00740f08f66800b000c0418089008900060018001079e079404680210006000406b80e3079a0f3c0728089000a004c007801e800b000c00083cd014a002c0084001804a03940018089000a3ba47958d95002e001c0048eff00c60f4479080a50a2205d438f8f87039600042848022802f00147958ee9004a023400180171c16009c1e58f131d7e1c447b2829e804f00147958f210a22000c1e880e51b2a02c404680171c1600e40868025011e3ba4071808903ca3afc0dd81d901e614bc076873b1e5e103c07480fb01fa1b4c280802700e21dbc4a9895512ba0b840554005804a0394001802b1dd6365c04780051e46019c204802f1d8205c411b905e800b000c04680e3000a005c0158e0d01ca365c01c8025011e0f2c78a83eb02f61c5c38d8ec10d3e064c03280a901f60552015c003011a038c0028017004a02240f2802b079610e2015c02b02063b8a015c003005a040c77d8ebb033a183430890551e5100960718dd7004a00140158dd8804b03940718d611bae000c1e683cf1b9e0fac012402b81c6371c6eb80e5011a000c296802b0796374c6e5803103ae04d2018c2ab1b7e37840ec806d0dad00be28f8ec0805737646b081291b9d009604e800301c6035c046808903ca0dbc0098021802e10e200fcf211b220fac785401783ae2ea2007c003000e01ac222800b01fe3f5c0b7400b811a002c00b80408017001c0a0801f027e026c001802d004229940058d5b1dfe3ba47058f2101c6375c2078f31001e0f447958509106d003e0718d9500060f3c06b8f1300260fbc2ca8f2e8017000c016809b000e05040108a65011a287c0588043003e0094071800f01ae004c0ed8b9701860b2c0054025807e050c21b8e510249008600180890a9600fa00bc0070282007c24f813f021e026c0588003002e02246ad80e71aa603042038a57031e06d40dc89ca802f007c01680171ab63bfc7748d951c163c840718dd7018a0324010828b000200ec75f81d101d9008600c82d6803f039407081211aa5005e04d80b1005a002c191849f06020d343838f4908be030420480a301ce3bec6c88e090422003c7288e8e8017033c24f8aab01a2076c0c78195081a002a009c09b011a00b40038113145e) (ReplayFast.packedGroup 1 0x2c400280070006033c0e08fb3001a0654000848f105a08bc383810d1e92050c22f801b02b1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26543 : (runProg 6 (evenMask 217) (s26543,get4 s26543 0) p26543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h62 h64 h72 h76 h80 h83 h88 h103 h104 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have good : Claims4 f s26543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4256,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z5235,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1975 u110 110),(R Z6026 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3046,(R (R Z7237 u64 64) u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u72 Z173 72),Z4466,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1329 u28 28),Z5411,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2322 109),Z6367,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,Z7525,Z3325,Z3325⟩⟩,⟨⟨(R u106 Z492 106),Z4611,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1502 29),(R Z5551 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2554 113),(R Z6706 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3594,(R (R Z7722 u28 28) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u80 Z806 80),Z5117,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u106 Z1756 106),(R Z5717 u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2805,(R (R Z6974 u88 88) u104 104),Z2805,Z2805⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1120,Z5263,Z1120,Z1120⟩,⟨(R (R Z2053 u8 8) u56 56),Z6106,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3089,(R (R Z7320 u83 83) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z256,Z4514,Z256,Z256⟩,⟨Z1376,Z5448,Z1376,Z1376⟩,⟨(R u45 Z2398 45),(R Z6434 u83 83),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3382,Z7559,Z3382,Z3382⟩⟩,⟨⟨Z531,Z4682,Z531,Z531⟩,⟨(R u29 Z1555 29),Z5599,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2602 113),(R Z6794 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3645,(R (R Z7775 u64 64) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z894,Z5142,Z894,Z894⟩,⟨Z1819,Z5755,Z1819,Z1819⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7057 u28 28),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,Z4150⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4368,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1165,Z5300,Z1165,Z1165⟩,⟨Z2189,(R Z6187 u88 88),Z2189,Z2189⟩,⟨(R Z3232 u64 64),(R Z7369 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z300,Z4542,Z300,Z300⟩,⟨Z1444,Z5480,Z1444,Z1444⟩,⟨(R u49 Z2498 49),(R Z6494 u28 28),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3467,(R (R Z7622 u64 64) u83 83),Z3467,Z3467⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5060,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1593 93),Z5640,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2664,(R (R Z6831 u28 28) u104 104),Z2664,Z2664⟩,Z3758⟩,⟨⟨Z933,(R Z5167 u103 103),Z933,Z933⟩,⟨(R u44 Z1835 44),Z5802,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u126 Z2983 126),(R (R Z7107 u28 28) u88 88),(R u126 Z2983 126),(R u126 Z2983 126)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4418,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5347,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6251 u28 28),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3296,(R Z7502 u88 88),Z3296,Z3296⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4571,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1476 29),Z5521,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2522,(R Z6570 u104 104),Z2522,Z2522⟩,⟨Z3536,(R Z7655 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z696,Z5089,Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5674,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6900 u64 64),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z3821⟩,⟨⟨Z1005,Z5212,Z1005,Z1005⟩,⟨(R u109 Z1905 109),Z5935,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z3026,(R Z7172 u64 64),Z3026,Z3026⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4266,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,Z5244,Z1095,Z1095⟩,⟨Z1984,Z6046,Z1984,Z1984⟩,⟨Z3050,(R Z7264 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u72 Z186 72),Z4472,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1343,Z5425,Z1343,Z1343⟩,⟨(R u45 Z2331 45),Z6386,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3333,Z7535,Z3333,Z3333⟩⟩,⟨⟨(R u106 Z505 106),(R Z4626 u103 103),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1508 29),Z5558,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2558 113),(R Z6747 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,Z7736,Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5122,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1787,Z5724,Z1787,Z1787⟩,⟨(R u120 Z2815 120),(R Z6993 u104 104),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4332,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u88 88),Z5271,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6126 u28 28),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3100,(R (R Z7331 u64 64) u83 83),Z3100,Z3100⟩⟩,⟨⟨(R Z269 u8 8),Z4519,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1383 u28 28),Z5454,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2420 109),(R (R Z6449 u28 28) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,(R (R Z7572 u83 83) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z555,Z4698,Z555,Z555⟩,⟨(R u29 Z1565 29),Z5608,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,(R Z7796 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z906,Z5148,Z906,Z906⟩,⟨(R u44 Z1823 44),(R Z5762 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2895 49),(R Z7084 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4380,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1174,Z5311,Z1174,Z1174⟩,⟨Z2203,(R Z6202 u104 104),Z2203,Z2203⟩,⟨Z3237,(R Z7396 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z320,Z4551,Z320,Z320⟩,⟨Z1452,(R Z5487 u103 103),Z1452,Z1452⟩,⟨(R u113 Z2509 113),(R Z6522 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R (R Z7634 u28 28) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5065 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5651,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u120 Z2672 120),Z6842,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3764⟩,⟨⟨Z959,Z5180,Z959,Z959⟩,⟨Z1847,Z5810,Z1847,Z1847⟩,⟨(R u126 (R u106 Z2989 106) 126),(R Z7126 u28 28),(R u126 (R u106 Z2989 106) 126),(R u126 (R u106 Z2989 106) 126)⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4427,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1261 29),Z5373,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6274,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3300,(R Z7507 u88 88),Z3300,Z3300⟩⟩,⟨⟨Z406,Z4580,Z406,Z406⟩,⟨(R u93 Z1484 93),Z5527,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2526 49),Z6594,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z724,(R Z5094 u103 103),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5682 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2772 120),(R Z6931 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3847⟩,⟨⟨Z1030,Z5217,Z1030,Z1030⟩,⟨Z1936,Z5974,Z1936,Z1936⟩,⟨Z3031,(R Z7177 u28 28),Z3031,Z3031⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4294,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,Z5249,Z1107,Z1107⟩,⟨Z1998,Z6062,Z1998,Z1998⟩,⟨(R u44 Z3060 44),(R Z7307 u83 83),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u1 Z200 1),Z4493,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1352,Z5433,Z1352,Z1352⟩,⟨(R u45 Z2383 45),(R (R Z6401 u83 83) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3341,(R Z7540 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z515 12),(R Z4637 u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1531 93),(R Z5565 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),Z6760,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3620,(R Z7744 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5129,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,(R Z5731 u103 103),Z1799,Z1799⟩,⟨(R u120 Z2822 120),(R Z7008 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4347,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1147 u88 88),Z5279,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2170 106),Z6146,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u126 Z3195 126),(R Z7344 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4524 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1408 u83 83),Z5464,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2435,(R Z6458 u88 88),Z2435,Z2435⟩,⟨Z3455,(R (R Z7582 u28 28) u83 83),Z3455,Z3455⟩⟩,⟨⟨(R Z559 u76 76),Z4707,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1569 29),Z5620,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2650 u56 56),(R (R Z6810 u83 83) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3690,(R (R Z7814 u64 64) u104 104),Z3690,Z3690⟩⟩,⟨⟨Z921,Z5154,Z921,Z921⟩,⟨(R u44 Z1827 44),Z5778,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2942 u125 125),Z7089,(R Z2942 u125 125),(R Z2942 u125 125)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4390 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),(R Z5319 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2233,Z6226,Z2233,Z2233⟩,⟨(R Z3260 u125 125),(R Z7492 u83 83),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4557 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1462 u76 76),Z5500,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2513 113),Z6534,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R (R Z7639 u28 28) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5072,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5657,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2694 49),Z6852,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩,⟨⟨Z990,Z5191,Z990,Z990⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5827 u103 103),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2999,(R Z7137 u104 104),Z2999,Z2999⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4446,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z5379,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2299 45),(R Z6290 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7511 u64 64) u88 88),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4590 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1489 93),Z5536,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),(R Z6614 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3568,(R (R Z7687 u64 64) u88 88),Z3568,Z3568⟩⟩,⟨⟨(R Z748 u16 16),Z5101,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,Z5695,Z1731,Z1731⟩,⟨(R u120 Z2776 120),Z6949,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3856⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z5224,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1948,Z5990,Z1948,Z1948⟩,⟨Z3035,(R Z7202 u83 83),Z3035,Z3035⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4310,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5258,Z1114,Z1114⟩,⟨Z2031,Z6082,Z2031,Z2031⟩,⟨Z3082,(R Z7312 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z239 65),Z4502,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1358,Z5442,Z1358,Z1358⟩,⟨(R u45 Z2394 45),(R Z6414 u83 83),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,(R Z7544 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z522 12),(R Z4647 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5578,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2588 49),Z6770,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,(R Z7767 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5137,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),Z5744,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2871 120),Z7029,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4139⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4358,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,(R Z5287 u103 103),Z1155,Z1155⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6178,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),Z7353,(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u72 Z289 72),Z4533,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1412 u83 83),(R Z5473 u103 103),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u49 Z2490 49),(R Z6478 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,(R (R Z7597 u83 83) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z563 u76 76),Z4728,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5627 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2654 u56 56),(R (R Z6821 u88 88) u104 104),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3735,(R Z7848 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z927,Z5160,Z927,Z927⟩,⟨Z1831,(R Z5790 u103 103),Z1831,Z1831⟩,⟨Z2976,Z7093,Z2976,Z2976⟩,Z4178⟩⟩,⟨⟨⟨Z88,Z4402,Z88,Z88⟩,⟨Z1206,Z5331,Z1206,Z1206⟩,⟨(R Z2238 u108 108),(R Z6245 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7497 u83 83),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u72 Z332 72),Z4565,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1468 29),Z5512,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),Z6554,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3512,(R Z7643 u88 88),Z3512,Z3512⟩⟩,⟨⟨Z689,Z5082,Z689,Z689⟩,⟨(R u80 Z1642 80),Z5666,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2726 113),(R Z6859 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3813⟩,⟨⟨Z996,Z5203,Z996,Z996⟩,⟨(R (R Z1869 u104 104) u108 108),Z5854,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z3009,(R Z7162 u64 64),Z3009,Z3009⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4452,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1315,(R Z5392 u103 103),Z1315,Z1315⟩,⟨(R u45 Z2312 45),(R Z6358 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u120 Z3308 120),(R Z7517 u28 28),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z459,Z4602,Z459,Z459⟩,⟨(R u93 Z1494 93),Z5542,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2550 113),Z6658,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,(R (R Z7697 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z757 80),Z5109,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1737 u42 42),Z5711,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2787,(R (R Z6960 u28 28) u83 83),Z2787,Z2787⟩,Z3868⟩,⟨⟨(R u29 Z1044 29),Z5229,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,Z6010,Z1969,Z1969⟩,⟨Z3042,(R Z7207 u104 104),Z3042,Z3042⟩,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4258,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),(R Z5239 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6030,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3047,Z7248,Z3047,Z3047⟩⟩,⟨⟨(R u72 Z174 72),Z4467,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1330 u28 28),Z5421,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2324 109),(R Z6370 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R Z7531 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z495 106),Z4612,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1503 29),Z5553,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2555 113),(R Z6710 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,(R Z7725 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5118,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1761,Z5719,Z1761,Z1761⟩,⟨Z2807,(R (R Z6981 u64 64) u88 88),Z2807,Z2807⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,Z5265,Z1128,Z1128⟩,⟨(R (R Z2055 u8 8) u56 56),Z6114,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3093,(R (R Z7321 u28 28) u83 83),Z3093,Z3093⟩⟩,⟨⟨Z264,Z4515,Z264,Z264⟩,⟨Z1380,Z5449,Z1380,Z1380⟩,⟨(R u109 Z2409 109),(R Z6438 u83 83),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3384,Z7562,Z3384,Z3384⟩⟩,⟨⟨Z550,Z4683,Z550,Z550⟩,⟨(R u29 Z1556 29),Z5602,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2603 113),(R Z6795 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3647,(R Z7786 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z900,Z5143,Z900,Z900⟩,⟨(R u44 Z1820 44),Z5756,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7067 u64 64),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z4151⟩⟩,⟨⟨⟨Z61,Z4370,Z61,Z61⟩,⟨Z1167,Z5302,Z1167,Z1167⟩,⟨(R u44 Z2197 44),(R Z6190 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3233 u64 64),(R (R Z7376 u64 64) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z314,Z4543,Z314,Z314⟩,⟨Z1446,(R Z5482 u103 103),Z1446,Z1446⟩,⟨(R u49 Z2505 49),(R Z6498 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,(R Z7625 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5062,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1594 93),Z5642,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2666 120),(R (R Z6838 u28 28) u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3759⟩,⟨⟨Z934,(R Z5169 u103 103),Z934,Z934⟩,⟨(R u44 Z1836 44),Z5804,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u126 (R u106 Z2984 106) 126),(R (R Z7110 u88 88) u104 104),(R u126 (R u106 Z2984 106) 126),(R u126 (R u106 Z2984 106) 126)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4419,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5358,Z1254,Z1254⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6258,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3297,(R Z7503 u88 88),Z3297,Z3297⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4572,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1477 29),Z5522,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,(R (R Z7659 u64 64) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u80 Z708 80),Z5090,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5675,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2763 120),Z6903,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3823⟩,⟨⟨Z1008,Z5213,Z1008,Z1008⟩,⟨(R u109 Z1906 109),Z5954,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z3028,Z7174,Z3028,Z3028⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4270,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,Z5246,Z1096,Z1096⟩,⟨Z1986,(R Z6050 u83 83),Z1986,Z1986⟩,⟨Z3051,(R (R Z7271 u64 64) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z191 u76 76),Z4474,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1347,Z5426,Z1347,Z1347⟩,⟨(R u45 Z2333 45),Z6390,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3335,Z7536,Z3335,Z3335⟩⟩,⟨⟨(R Z506 u76 76),(R Z4630 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1527 93),(R Z5560 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,(R Z6753 u28 28),Z2575,Z2575⟩,⟨Z3616,(R Z7740 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5124,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1788,(R Z5726 u103 103),Z1788,Z1788⟩,⟨(R u120 Z2817 120),(R Z7000 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4334,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),Z5274,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6130,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z3103 u108 108),(R (R Z7332 u28 28) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z270 u8 8),Z4520,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1396,Z5458,Z1396,Z1396⟩,⟨(R u109 Z2421 109),(R (R Z6450 u28 28) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,(R (R Z7575 u83 83) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z556,Z4699,Z556,Z556⟩,⟨(R u29 Z1566 29),Z5612,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2615 113),(R (R Z6806 u83 83) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3680,(R (R Z7807 u64 64) u104 104),Z3680,Z3680⟩⟩,⟨⟨Z907,(R Z5149 u103 103),Z907,Z907⟩,⟨Z1824,(R Z5765 u103 103),Z1824,Z1824⟩,⟨(R u49 Z2908 49),Z7085,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4382,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1195 u83 83) u88 88),Z5313,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2209,Z6210,Z2209,Z2209⟩,⟨Z3242,(R (R Z7489 u83 83) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R Z321 u8 8),Z4552,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1454,Z5494,Z1454,Z1454⟩,⟨(R u113 Z2510 113),(R Z6526 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5067,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5653,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u120 Z2673 120),(R Z6848 u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3767⟩,⟨⟨Z960,Z5182,Z960,Z960⟩,⟨Z1848,Z5815,Z1848,Z1848⟩,⟨(R u126 Z2990 126),(R (R Z7127 u28 28) u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4432,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),(R Z5374 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6278,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7508 u88 88),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4586,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z5529,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2527 49),(R Z6598 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3563,(R (R Z7677 u64 64) u88 88),Z3563,Z3563⟩⟩,⟨⟨(R Z745 u16 16),Z5096,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5684 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2773 120),(R Z6946 u83 83),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3852⟩,⟨⟨Z1031,Z5219,Z1031,Z1031⟩,⟨Z1937,(R Z5978 u83 83),Z1937,Z1937⟩,⟨Z3032,Z7179,Z3032,Z3032⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4296,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,Z5252,Z1108,Z1108⟩,⟨Z1999,Z6066,Z1999,Z1999⟩,⟨(R u44 Z3066 44),(R Z7308 u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u65 Z221 65),Z4494,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨(R u45 Z2384 45),(R (R Z6402 u83 83) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,(R Z7541 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z517 12),(R Z4638 u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1532 93),Z5572,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2579 49),(R Z6763 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3632,(R (R Z7747 u64 64) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5130 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,Z5738,Z1800,Z1800⟩,⟨(R Z2839 u103 103),(R Z7011 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4350,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,Z5280,Z1148,Z1148⟩,⟨(R u106 Z2171 106),Z6150,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3197 126),(R (R Z7345 u28 28) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u72 Z286 72),Z4530,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1409,Z5467,Z1409,Z1409⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6462 u88 88) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3456,(R (R (R Z7587 u28 28) u64 64) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R Z560 u76 76),Z4708,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1580 93),Z5622,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2651 u56 56),(R (R Z6817 u64 64) u83 83),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3691,Z7835,Z3691,Z3691⟩⟩,⟨⟨Z923,Z5156,Z923,Z923⟩,⟨Z1828,Z5780,Z1828,Z1828⟩,⟨Z2946,Z7090,Z2946,Z2946⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4392 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1199 u83 83) u88 88),Z5321,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2235,(R Z6231 u64 64),Z2235,Z2235⟩,⟨(R Z3261 u125 125),(R (R Z7493 u83 83) u104 104),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4558 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1463 u76 76),Z5502,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2514 113),(R Z6538 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3503,(R (R Z7640 u28 28) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5074,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5658,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2708 113),(R Z6855 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3795⟩,⟨⟨Z992,Z5198,Z992,Z992⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5829 u103 103),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z3000,(R Z7144 u64 64),Z3000,Z3000⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4447,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z5384,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2300 45),(R Z6291 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7513 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4592 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5537,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),(R (R Z6625 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3569,(R Z7688 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z750,Z5105,Z750,Z750⟩,⟨(R Z1734 u42 42),Z5699,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2777 126),Z6950,(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3857⟩,⟨⟨(R (R Z1038 u83 83) u88 88),Z5225,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1949,Z5994,Z1949,Z1949⟩,⟨Z3037,(R Z7203 u88 88),Z3037,Z3037⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4312,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1116,Z5259,Z1116,Z1116⟩,⟨Z2032,Z6086,Z2032,Z2032⟩,⟨Z3083,Z7314,Z3083,Z3083⟩⟩,⟨⟨Z244,Z4503,Z244,Z244⟩,⟨Z1360,Z5444,Z1360,Z1360⟩,⟨(R u45 Z2395 45),(R (R Z6418 u83 83) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,(R (R Z7545 u64 64) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z524,(R Z4648 u103 103),Z524,Z524⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5580,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2589 49),(R Z6771 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3641,(R Z7770 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5138,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,Z5746,Z1815,Z1815⟩,⟨(R u120 Z2877 120),Z7039,(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4360,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,(R Z5289 u103 103),Z1158,Z1158⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6179,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R Z7354 u104 104),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z290,Z4534,Z290,Z290⟩,⟨Z1440,Z5475,Z1440,Z1440⟩,⟨(R u49 Z2491 49),(R Z6482 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3463,(R (R Z7604 u64 64) u83 83),Z3463,Z3463⟩⟩,⟨⟨Z564,Z5057,Z564,Z564⟩,⟨(R u93 Z1590 93),(R Z5629 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2659 120),(R Z6823 u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3739⟩,⟨⟨Z930,Z5162,Z930,Z930⟩,⟨(R u44 Z1832 44),(R Z5791 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u126 (R u106 Z2978 106) 126),(R Z7094 u64 64),(R u126 (R u106 Z2978 106) 126),(R u126 (R u106 Z2978 106) 126)⟩,Z4179⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4403,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1212,(R Z5332 u103 103),Z1212,Z1212⟩,⟨(R Z2239 u108 108),(R Z6246 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3293 126),(R Z7499 u83 83),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u72 Z334 72),Z4566,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1473 29),Z5515,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2518 113),Z6558,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3522,(R (R Z7644 u88 88) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R Z692 u16 16),Z5083,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u80 Z1651 80),Z5667,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2731 u125 125),(R (R Z6862 u64 64) u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3816⟩,⟨⟨Z999,Z5205,Z999,Z999⟩,⟨(R (R Z1870 u104 104) u108 108),Z5856,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z3012,Z7165,Z3012,Z3012⟩,Z4212⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4458,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1316,Z5403,Z1316,Z1316⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,(R (R Z7521 u28 28) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z460 12),Z4603,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1496 93),(R Z5543 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),Z6662,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,(R (R Z7704 u28 28) u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z758 80),Z5110,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u106 Z1749 106),Z5712,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2801,(R (R Z6970 u64 64) u83 83),Z2801,Z2801⟩,Z3875⟩,⟨⟨Z1065,Z5230,Z1065,Z1065⟩,⟨(R (R Z1971 u104 104) u110 110),Z6014,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3043,(R (R Z7216 u28 28) u83 83),Z3043,Z3043⟩,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4260,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),Z5241,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1981,Z6034,Z1981,Z1981⟩,⟨Z3048,(R Z7249 u104 104),Z3048,Z3048⟩⟩,⟨⟨(R u72 Z179 72),Z4468,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1333 u28 28),Z5422,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,Z7533,Z3328,Z3328⟩⟩,⟨⟨(R u106 Z503 106),Z4619,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1505 29),Z5554,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),Z6722,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R Z7733 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5119 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1765,Z5720,Z1765,Z1765⟩,⟨(R Z2809 u56 56),(R Z6987 u28 28),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4326,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,Z5267,Z1139,Z1139⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6118 u83 83),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3096,(R Z7323 u83 83),Z3096,Z3096⟩⟩,⟨⟨Z266,Z4516,Z266,Z266⟩,⟨(R Z1381 u28 28),Z5451,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2411 109),(R Z6442 u83 83),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3385,(R (R (R Z7567 u28 28) u83 83) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z551,Z4684,Z551,Z551⟩,⟨(R u29 Z1557 29),Z5603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2604 113),Z6797,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3649,Z7789,Z3649,Z3649⟩⟩,⟨⟨Z901,Z5145,Z901,Z901⟩,⟨Z1821,Z5758,Z1821,Z1821⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7082 u83 83),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4374,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1169,Z5304,Z1169,Z1169⟩,⟨(R u44 Z2198 44),(R Z6191 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3234 u64 64),(R Z7387 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z315,Z4544,Z315,Z315⟩,⟨Z1448,(R Z5483 u103 103),Z1448,Z1448⟩,⟨(R u113 Z2506 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,(R (R Z7629 u64 64) u83 83),Z3489,Z3489⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5063,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1595 93),Z5644,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2667 120),Z6839,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3762⟩,⟨⟨Z941,(R Z5171 u103 103),Z941,Z941⟩,⟨Z1837,Z5806,Z1837,Z1837⟩,⟨(R u126 Z2985 126),(R Z7113 u88 88),(R u126 Z2985 126),(R u126 Z2985 126)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4422,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),Z5367,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6262 u104 104),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u120 Z3298 120),(R (R Z7504 u88 88) u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4578,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1479 29),(R Z5524 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u49 Z2524 49),Z6582,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,(R (R Z7662 u88 88) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u80 Z709 80),Z5091,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5677,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u126 Z2769 126),Z6918,(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3825⟩,⟨⟨(R Z1010 u28 28),(R Z5214 u103 103),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1920 u103 103),Z5958,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3029,(R Z7175 u83 83),Z3029,Z3029⟩,(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4282 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,Z5247,Z1098,Z1098⟩,⟨Z1987,(R Z6054 u88 88),Z1987,Z1987⟩,⟨Z3052,(R Z7282 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z194,Z4476,Z194,Z194⟩,⟨Z1348,Z5430,Z1348,Z1348⟩,⟨(R u45 Z2338 45),Z6394,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,Z7537,Z3337,Z3337⟩⟩,⟨⟨Z512,(R Z4631 u103 103),Z512,Z512⟩,⟨(R u93 Z1528 93),(R Z5561 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),Z6755,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3618,(R Z7742 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5126,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1789,(R Z5727 u103 103),Z1789,Z1789⟩,⟨(R u120 Z2818 120),(R Z7001 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3963⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4336,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),Z5276,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),Z6134,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3104 u108 108),(R Z7341 u88 88),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4522 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1405,Z5459,Z1405,Z1405⟩,⟨(R u109 Z2424 109),(R (R Z6451 u28 28) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,(R (R Z7576 u83 83) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z557,Z4700,Z557,Z557⟩,⟨(R u29 Z1567 29),Z5614,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2628,(R (R Z6807 u28 28) u83 83),Z2628,Z2628⟩,⟨Z3684,(R Z7810 u104 104),Z3684,Z3684⟩⟩,⟨⟨Z908,Z5151,Z908,Z908⟩,⟨Z1825,Z5774,Z1825,Z1825⟩,⟨(R u113 Z2921 113),Z7086,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4386,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1196 u83 83) u88 88),Z5317,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2215,Z6214,Z2215,Z2215⟩,⟨(R Z3258 u125 125),(R (R Z7490 u28 28) u83 83),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z322 u8 8),Z4555,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1457,Z5496,Z1457,Z1457⟩,⟨(R u113 Z2511 113),(R (R Z6530 u28 28) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R (R Z7637 u28 28) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5068,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5654,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2678,Z6850,Z2678,Z2678⟩,Z3773⟩,⟨⟨Z962,Z5184,Z962,Z962⟩,⟨Z1854,(R Z5823 u103 103),Z1854,Z1854⟩,⟨(R u126 (R u106 Z2991 106) 126),(R Z7129 u104 104),(R u126 (R u106 Z2991 106) 126),(R u126 (R u106 Z2991 106) 126)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4434,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5376,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6286,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u126 Z3302 126),(R Z7509 u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4587,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1486 93),Z5531,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2528 49),(R Z6606 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,(R Z7680 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R Z746 u16 16),Z5097,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5686 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z6947 u88 88),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩,Z3854⟩,⟨⟨Z1035,Z5221,Z1035,Z1035⟩,⟨Z1940,(R Z5982 u88 88),Z1940,Z1940⟩,⟨Z3033,(R Z7180 u104 104),Z3033,Z3033⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,Z5253,Z1109,Z1109⟩,⟨Z2001,(R Z6070 u104 104),Z2001,Z2001⟩,⟨Z3079,(R Z7309 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z232 65),Z4495,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z5437,Z1355,Z1355⟩,⟨(R u45 Z2385 45),(R (R Z6406 u28 28) u83 83),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,(R Z7542 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z518 12),(R Z4639 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5574,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2586 49),(R Z6766 u83 83),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3633,(R Z7758 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5132,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1812 u103 103),Z5740,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2867 120),(R (R Z7015 u64 64) u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4351,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1149,Z5282,Z1149,Z1149⟩,⟨(R u106 Z2182 106),Z6154,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7351 u28 28),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u72 Z287 72),Z4531,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1410 u83 83),Z5470,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u80 Z2471 80),(R Z6470 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3458,(R (R Z7589 u83 83) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z561 u76 76),Z4726,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1581 93),Z5624,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2652,(R (R Z6818 u28 28) u88 88),Z2652,Z2652⟩,⟨Z3719,Z7844,Z3719,Z3719⟩⟩,⟨⟨Z925,(R Z5157 u103 103),Z925,Z925⟩,⟨(R u44 Z1829 44),Z5782,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2967 u42 42) u62 62),Z7091,(R (R Z2967 u42 42) u62 62),(R (R Z2967 u42 42) u62 62)⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4398,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1202,Z5322,Z1202,Z1202⟩,⟨(R Z2236 u108 108),Z6238,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3263 u125 125),(R Z7495 u83 83),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4559 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1464 u76 76),Z5507,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2515 113),Z6546,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R (R Z7641 u28 28) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z671,Z5075,Z671,Z671⟩,⟨(R u80 Z1638 80),Z5662,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2713 113),(R Z6857 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩,⟨⟨Z993,Z5199,Z993,Z993⟩,⟨(R Z1867 u104 104),(R Z5831 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3005,(R Z7148 u104 104),Z3005,Z3005⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4450,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5385,Z1304,Z1304⟩,⟨(R u45 Z2304 45),(R Z6350 u83 83),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u126 Z3306 126),(R (R Z7514 u28 28) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4598,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1491 93),Z5539,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,(R (R Z7689 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z755 80),Z5106,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1735,Z5701,Z1735,Z1735⟩,⟨(R u126 Z2778 126),(R Z6951 u104 104),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3861⟩,⟨⟨(R (R Z1040 u83 83) u88 88),Z5226,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1956,(R Z5998 u104 104),Z1956,Z1956⟩,⟨Z3038,(R Z7204 u28 28),Z3038,Z3038⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4314,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1117,(R Z5260 u103 103),Z1117,Z1117⟩,⟨Z2035,Z6090,Z2035,Z2035⟩,⟨Z3085,Z7318,Z3085,Z3085⟩⟩,⟨⟨Z247,Z4510,Z247,Z247⟩,⟨Z1374,Z5445,Z1374,Z1374⟩,⟨(R u45 Z2396 45),(R Z6426 u83 83),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3373,Z7553,Z3373,Z3373⟩⟩,⟨⟨Z525,Z4675,Z525,Z525⟩,⟨Z1553,Z5585,Z1553,Z1553⟩,⟨(R u49 Z2590 49),Z6775,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3642,(R Z7771 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5139,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),Z5751,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z7042 u28 28),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4366,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1160,(R Z5291 u103 103),Z1160,Z1160⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6182 u83 83),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z7361 u64 64),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z292,Z4535,Z292,Z292⟩,⟨Z1441,Z5476,Z1441,Z1441⟩,⟨(R u49 Z2492 49),(R Z6486 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3464,(R (R Z7608 u83 83) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u12 Z567 12),Z5058,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1591 93),(R Z5631 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 Z2660 120),(R (R Z6828 u64 64) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3741⟩,⟨⟨Z931,Z5164,Z931,Z931⟩,⟨(R u44 Z1833 44),(R Z5793 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z2979 126),(R (R Z7099 u83 83) u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4404,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5334,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2240 u108 108),(R Z6247 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3294 126),(R (R Z7500 u64 64) u83 83),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z352 u103 103),Z4567,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1474 29),Z5516,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2519 113),(R Z6566 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,(R (R Z7651 u64 64) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R Z694 u16 16),Z5087,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u88 88),Z5671,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2734,Z6876,Z2734,Z2734⟩,Z3817⟩,⟨⟨Z1001,Z5209,Z1001,Z1001⟩,⟨Z1871,Z5861,Z1871,Z1871⟩,⟨Z3018,(R Z7169 u64 64),Z3018,Z3018⟩,Z4214⟩⟩,⟨⟨⟨Z141,Z4459,Z141,Z141⟩,⟨Z1327,Z5405,Z1327,Z1327⟩,⟨(R u109 Z2319 109),Z6365,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,Z7522,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z462 12),Z4604,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5545,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2552 113),Z6666,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R (R Z7707 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z776,Z5112,Z776,Z776⟩,⟨(R u106 Z1753 106),Z5714,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2802,(R (R Z6971 u28 28) u88 88),Z2802,Z2802⟩,Z3880⟩,⟨⟨(R u93 Z1070 93),Z5232,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6018,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3044,(R (R Z7227 u28 28) u88 88),Z3044,Z3044⟩,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4262,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1091,Z5242,Z1091,Z1091⟩,⟨Z1983,Z6038,Z1983,Z1983⟩,⟨Z3049,(R Z7256 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z180 72),Z4470,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1335,(R Z5423 u103 103),Z1335,Z1335⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z6382,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨Z3332,Z7534,Z3332,Z3332⟩⟩,⟨⟨(R u106 Z504 106),Z4620,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1506 29),Z5556,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2557 113),(R Z6735 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,Z7735,Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5121,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1772,Z5722,Z1772,Z1772⟩,⟨(R Z2810 u56 56),(R (R Z6991 u28 28) u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4330,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,Z5268,Z1140,Z1140⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6122 u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z3099 u108 108),(R Z7330 u83 83),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z267,Z4518,Z267,Z267⟩,⟨(R Z1382 u28 28),Z5453,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2412 109),(R (R Z6446 u64 64) u83 83),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3390,(R (R (R Z7570 u83 83) u88 88) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z554,Z4691,Z554,Z554⟩,⟨(R u29 Z1564 29),Z5605,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R Z6798 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,(R Z7795 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z904,Z5147,Z904,Z904⟩,⟨Z1822,Z5760,Z1822,Z1822⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z7083 u88 88),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4378,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1172,Z5306,Z1172,Z1172⟩,⟨(R u44 Z2199 44),Z6194,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3235 u64 64),Z7390,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z317,Z4550,Z317,Z317⟩,⟨Z1450,(R Z5485 u103 103),Z1450,Z1450⟩,⟨(R u113 Z2507 113),(R Z6514 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R (R Z7633 u28 28) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z618,Z5064,Z618,Z618⟩,⟨Z1606,Z5646,Z1606,Z1606⟩,⟨(R u120 Z2671 120),(R Z6840 u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3763⟩,⟨⟨Z957,Z5178,Z957,Z957⟩,⟨(R u44 Z1838 44),Z5808,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u106 Z2988 106),(R (R Z7117 u64 64) u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4426,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1260 29),Z5368,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 Z2259 44),Z6270,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u120 Z3299 120),(R Z7506 u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4579,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1483 29),Z5526,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2525 49),Z6586,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3545,(R (R Z7663 u88 88) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z722 u110 110),Z5093,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5681 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6921 u28 28),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3830⟩,⟨⟨Z1029,Z5216,Z1029,Z1029⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨Z3030,(R Z7176 u88 88),Z3030,Z3030⟩,(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4290,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z5248,Z1101,Z1101⟩,⟨Z1996,(R Z6058 u28 28),Z1996,Z1996⟩,⟨(R u44 Z3055 44),Z7285,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u1 Z195 1),Z4490,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,Z5431,Z1349,Z1349⟩,⟨Z2382,(R Z6398 u64 64),Z2382,Z2382⟩,⟨Z3339,(R Z7538 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z513 12),(R Z4632 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5563 u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2577 49),(R Z6756 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3619,(R Z7743 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z830,Z5128,Z830,Z830⟩,⟨Z1791,(R Z5729 u103 103),Z1791,Z1791⟩,⟨(R u120 Z2820 120),Z7004,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4123⟩⟩,⟨⟨⟨Z35,Z4346,Z35,Z35⟩,⟨(R Z1145 u88 88),(R Z5277 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6138 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7342 u64 64) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4523 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1407 u83 83),Z5461,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R Z2433 u103 103),(R Z6454 u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3454,(R (R (R Z7577 u64 64) u83 83) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z558,Z4706,Z558,Z558⟩,⟨(R u29 Z1568 29),Z5619,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2649 u56 56),(R Z6809 u83 83),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3689,(R (R Z7811 u64 64) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z920,Z5152,Z920,Z920⟩,⟨(R u44 Z1826 44),Z5776,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2934 113),(R Z7087 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4388,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1197 u83 83) u88 88),Z5318,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2230,Z6218,Z2230,Z2230⟩,⟨(R Z3259 u125 125),(R Z7491 u83 83),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z323 u8 8),Z4556,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1460 u76 76),Z5498,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2512 113),(R (R Z6531 u28 28) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,(R (R Z7638 u28 28) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5070,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5655 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),Z6851,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩,⟨⟨Z989,Z5186,Z989,Z989⟩,⟨Z1860,(R Z5825 u103 103),Z1860,Z1860⟩,⟨(R u106 Z2992 106),(R Z7136 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4436,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z5377,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),(R Z6289 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 Z3303 126),(R Z7510 u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4588,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1487 93),Z5533,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2529 49),(R Z6610 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,(R (R Z7684 u64 64) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z747 u16 16),Z5099,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6948 u28 28),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,Z3855⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z5222,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1943,(R Z5986 u28 28),Z1943,Z1943⟩,⟨Z3034,(R Z7187 u64 64),Z3034,Z3034⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4304,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,Z5257,Z1111,Z1111⟩,⟨Z2003,Z6078,Z2003,Z2003⟩,⟨Z3080,Z7311,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z233 65),Z4496,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,Z5438,Z1356,Z1356⟩,⟨(R u45 Z2386 45),(R Z6410 u83 83),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,(R Z7543 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z519 12),(R Z4640 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1534 93),Z5576,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2587 49),(R Z6768 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3635,Z7761,Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5133,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u103 103),Z5742,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2868 120),(R Z7026 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4352,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R Z5286 u103 103),Z1154,Z1154⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6170,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7352 u28 28) u64 64),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u72 Z288 72),Z4532,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1411 u83 83),Z5472,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z6474 u88 88),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,⟨Z3460,(R (R Z7596 u64 64) u83 83),Z3460,Z3460⟩⟩,⟨⟨(R Z562 u76 76),Z4727,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1582 93),(R Z5626 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2653 u56 56),(R Z6820 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3733,Z7846,Z3733,Z3733⟩⟩,⟨⟨Z926,Z5159,Z926,Z926⟩,⟨Z1830,Z5787,Z1830,Z1830⟩,⟨(R u126 Z2973 126),Z7092,(R u126 Z2973 126),(R u126 Z2973 126)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4401,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,Z5330,Z1203,Z1203⟩,⟨(R Z2237 u108 108),(R Z6242 u83 83),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3291 126),(R Z7496 u83 83),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4560 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1465 u76 76),Z5511,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2516 113),Z6550,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z688,Z5078,Z688,Z688⟩,⟨Z1639,(R Z5664 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2719 113),(R Z6858 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3800⟩,⟨⟨Z995,(R Z5200 u103 103),Z995,Z995⟩,⟨(R Z1868 u108 108),(R Z5836 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3006,(R (R Z7151 u64 64) u104 104),Z3006,Z3006⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4451,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z5387,Z1307,Z1307⟩,⟨(R u45 Z2305 45),(R Z6354 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u120 Z3307 120),(R Z7516 u28 28),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z455,Z4599,Z455,Z455⟩,⟨(R u93 Z1493 93),Z5541,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2549 113),Z6654,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3574,(R (R Z7696 u28 28) u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z756 80),(R Z5107 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1736 u42 42),Z5706,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2780 126),Z6953,(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z3866⟩,⟨⟨Z1042,(R Z5227 u103 103),Z1042,Z1042⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨Z3041,Z7206,Z3041,Z3041⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4316,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,Z5262,Z1119,Z1119⟩,⟨Z2041,Z6094,Z2041,Z2041⟩,⟨Z3087,(R Z7319 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z255,Z4511,Z255,Z255⟩,⟨Z1375,(R Z5446 u103 103),Z1375,Z1375⟩,⟨(R u45 Z2397 45),(R Z6430 u83 83),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3375,(R Z7556 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z528,Z4676,Z528,Z528⟩,⟨(R u29 Z1554 29),Z5593,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2591 49),(R Z6778 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3644,(R Z7772 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z883,(R Z5140 u103 103),Z883,Z883⟩,⟨Z1818,(R Z5753 u103 103),Z1818,Z1818⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7054,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4367,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,Z5298,Z1161,Z1161⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6186 u88 88),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3211,(R Z7362 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z298,Z4536,Z298,Z298⟩,⟨Z1443,Z5478,Z1443,Z1443⟩,⟨(R u49 Z2497 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,(R (R (R Z7611 u64 64) u83 83) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5059,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1592 93),Z5638,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2661 120),(R Z6830 u28 28),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3756⟩,⟨⟨Z932,(R Z5166 u103 103),Z932,Z932⟩,⟨Z1834,(R Z5795 u103 103),Z1834,Z1834⟩,⟨(R u106 Z2982 106),(R (R Z7106 u64 64) u83 83),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z4187⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4410,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5335,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2241,(R Z6250 u28 28),Z2241,Z2241⟩,⟨(R u120 Z3295 120),(R (R Z7501 u28 28) u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u72 Z380 72),Z4570,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1475 29),Z5518,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2521 113),(R Z6567 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3531,(R (R Z7652 u88 88) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z695 u16 16),Z5088,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5672 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2757 u56 56),Z6887,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3818⟩,⟨⟨Z1002,Z5211,Z1002,Z1002⟩,⟨(R u45 Z1873 45),Z5867,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z3023,(R Z7171 u64 64),Z3023,Z3023⟩,Z4215⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4460,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1328 u28 28),Z5409,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2321 109),Z6366,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R Z7523 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z471 12),Z4610,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1501 29),Z5550,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2553 113),(R Z6698 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3593,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5114,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u106 Z1755 106),Z5716,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2804,(R Z6973 u88 88),Z2804,Z2804⟩,Z3881⟩,⟨⟨(R u93 Z1076 93),Z5234,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6022,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3045,(R Z7235 u88 88),Z3045,Z3045⟩,Z4254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26543 ok26543)
