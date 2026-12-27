import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s22270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139652204838996) (lf 57349) (lf 57349)) (node (lf 855780147877691534) (lf 7969732108252646506510) (lf 855780147877691534) (lf 855780147877691534)) (lf 16309215443) (lf 134705544077493)) (node (node (lf 13490069641) (lf 1130512367248523272) (lf 13490069641) (lf 13490069641)) (node (lf 9076626847213796245654) (lf 8560262117887677497380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12691792317210438565960) (lf 3350935)) (node (node (lf 12013723795) (lf 1130538757541249062) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047702584) (lf 1062957271447371844) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892581) (lf 3359063)) (node (node (lf 125906229502117) (lf 1108013062084804712) (lf 125906229502117) (lf 125906229502117)) (lf 128107668906181) (lf 9224444023324234301610) (lf 1425454))) (node (node (node (lf 4630618117) (lf 139650057355316) (lf 4630618117) (lf 4630618117)) (node (lf 29140480991253) (lf 8560181040999756775438) (lf 29140480991253) (lf 29140480991253)) (lf 121510599237781) (lf 140204310192311)) (node (node (lf 112709673787531) (lf 137998105182220) (lf 112709673787531) (lf 112709673787531)) (node (lf 516139) (lf 118760544075846) (lf 516139) (lf 516139)) (lf 1810587) (lf 3359007)) (node (node (lf 10256777044238822162438) (lf 16846274670) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125907840344261) (lf 9076770970644182138950) (lf 125907840344261) (lf 125907840344261)) (lf 15906709733) (lf 3342697)) (node (node (lf 11208532105) (lf 107761266884616) (lf 11208532105) (lf 11208532105)) (lf 44535388921925) (lf 1067481769849749676) (lf 116558836432926))) (node (node (node (lf 1006706695) (lf 9371846803936382615596) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025317) (lf 1062930883168305172) (lf 134702591025317) (lf 134702591025317)) (lf 48934106488855) (lf 7047159865)) (node (node (lf 25840603750407) (lf 1130534358286712852) (lf 25840603750407) (lf 25840603750407)) (node (lf 2056347) (lf 135254426697816) (lf 2056347) (lf 2056347)) (lf 15101305045) (lf 3457327)) (node (node (lf 1302683) (lf 138001863278660) (lf 1302683) (lf 1302683)) (node (lf 126458200129735) (lf 9076897081329353392216) (lf 126458200129735) (lf 126458200129735)) (lf 7449927751) (lf 3416479)) (node (node (lf 11745468587) (lf 8560181037701221892104) (lf 11745468587) (lf 11745468587)) (lf 1062962225558880396) (lf 1080995317913796782) (lf 116559910174766))) (node (node (node (lf 11208417415) (lf 9371864822732938641460) (lf 11208417415) (lf 11208417415)) (node (lf 93694038668630720082395158) (lf 91270471270436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 9076798002144061571270) (lf 17114783983)) (node (node (lf 9346855575561) (lf 1130494776941264932) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228309039) (lf 1062950674377605176) (lf 4228309039) (lf 4228309039)) (lf 15101321375) (lf 3293509)) (node (node (lf 15101075615) (lf 1130538759688732742) (lf 15101075615) (lf 15101075615)) (lf 48933703852101) (lf 1908841) (lf 105562780467216)) (node (node (lf 846771849111306380) (lf 7231790286609372577804) (lf 846771849111306380) (lf 846771849111306380)) (lf 7583965257) (lf 132507124990184) (lf 116561118134336)))) (node (node (node (node (lf 1138821) (lf 131956428636256) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 101164599672846) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 46734814781461) (lf 1103514964915290292)) (node (node (lf 9597722763) (lf 1044920334828765192) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558581) (lf 1062940778772955174) (lf 35737953558581) (lf 35737953558581)) (lf 123709622493385) (lf 3547567)) (node (node (lf 46732801122323) (lf 16845930564) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926223028280) (lf 8707836088069808390212) (lf 175926223028280) (lf 175926223028280)) (lf 1990887) (lf 3391835)) (node (node (lf 1324114368627269638) (lf 1108019659154571380) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1044953874296258756) (lf 7315497005) (lf 1638472))) (node (node (node (lf 9463472261) (lf 116561655005256) (lf 9463472261) (lf 9463472261)) (node (lf 33538661720085) (lf 8707836058382994440206) (lf 33538661720085) (lf 33538661720085)) (lf 134705007206597) (lf 1144050111280234678)) (node (node (lf 112711552868493) (lf 1130538755796418572) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548459) (lf 134153707094086) (lf 1548459) (lf 1548459)) (lf 1826971) (lf 3195173)) (node (node (lf 100615985488007) (lf 16846340214) (lf 100615985488007) (lf 100615985488007)) (node (lf 117111747289221) (lf 1062968266563715152) (lf 117111747289221) (lf 117111747289221)) (lf 16443613413) (lf 3457393)) (node (node (lf 15637733513) (lf 127552476479496) (lf 15637733513) (lf 15637733513)) (lf 59928820162573) (lf 69826572574767) (lf 95669054717996))) (node (node (node (lf 1543626759) (lf 8264961095818015064110) (lf 1543626759) (lf 1543626759)) (node (lf 6936804533563976614036) (lf 9076536757075279380502) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311441748167) (lf 1693417238545760312)) (node (node (lf 87420906365063) (lf 10403102742) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362575917) (lf 135255500439656) (lf 4362575917) (lf 4362575917)) (lf 6510338135) (lf 3424567)) (node (node (lf 34636696838159) (lf 1130533261996294212) (lf 34636696838159) (lf 34636696838159)) (lf 126458200121478) (lf 6912794663) (lf 3539325)) (node (node (lf 15772016811) (lf 1044909887320621064) (lf 15772016811) (lf 15772016811)) (lf 7449747527) (lf 1974385) (lf 117659824472116))) (node (node (node (lf 1122313) (lf 8855337975369133785142) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 101166076067876) (lf 101717107859607) (lf 101717107859607)) (lf 9076798002144061472918) (lf 17114734785)) (node (node (lf 1225023080250834952) (lf 1130538757407031332) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8523341871) (lf 8560262128882793775160) (lf 8523341871) (lf 8523341871)) (lf 1843297) (lf 3260743)) (node (node (lf 15033958558) (lf 127553751547984) (lf 15033958558) (lf 15033958558)) (lf 48933166948361) (lf 16175145191) (lf 117657408552976)) (node (node (lf 8707709974640019669132) (lf 9395896332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7583965201) (lf 16443662547) (lf 139650862661696)))) (node (node (node (node (lf 1204363) (lf 112161729380396) (lf 1204363) (lf 1204363)) (node (lf 12282405043) (lf 130851414065166) (lf 12282405043) (lf 12282405043)) (lf 64327135043605) (lf 8523800663)) (node (node (lf 13624270987) (lf 698139315498287116) (lf 13624270987) (lf 13624270987)) (node (lf 106115288719541) (lf 135252279214136) (lf 106115288719541) (lf 106115288719541)) (lf 778333) (lf 3260681)) (node (node (lf 98966046916740) (lf 2056272) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581245) (lf 972886377069412422) (lf 1581245) (lf 1581245)) (lf 7852597349) (lf 3408225)) (node (node (lf 11745419399) (lf 8707493781512778776584) (lf 11745419399) (lf 11745419399)) (lf 1044953874296242312) (lf 132507057823949) (lf 1835104))) (node (node (node (lf 10000375941) (lf 7527082324569524437036) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740197) (lf 107762072190996) (lf 101716973740197) (lf 101716973740197)) (lf 9003002018649834406084) (lf 7986913369)) (node (node (lf 918828891648401546) (lf 16845488142) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564843) (lf 15838576720) (lf 1564843) (lf 1564843)) (lf 2056395) (lf 3326245)) (node (node (lf 819742003734659206) (lf 1130522266074546232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1026937276696404100) (lf 1071984262045827152) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16443547813) (lf 3252619)) (node (node (lf 15637880969) (lf 828737103596027912) (lf 15637880969) (lf 15637880969)) (lf 130305886871749) (lf 132507192090799) (lf 112161729380396))) (node (node (node (lf 4765048839) (lf 9371846805035894243374) (lf 4765048839) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 135249997512726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 119311441649815) (lf 208914994790460)) (node (node (lf 96217938911367) (lf 891797948437413910) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953559221) (lf 135255903092846) (lf 12953559221) (lf 12953559221)) (lf 778327) (lf 3375425)) (node (node (lf 10551960982613777399822) (lf 108862053679174) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 57729259987013) (lf 15638257831) (lf 3473791)) (node (node (lf 59926403915789) (lf 8560262102494514708488) (lf 59926403915789) (lf 59926403915789)) (lf 7449665551) (lf 62129722695761) (lf 105565330604086))) (node (node (node (lf 1188989884648439812) (lf 8265042170506912530496) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135801968418983) (lf 118758262374436) (lf 135801968418983) (lf 135801968418983)) (lf 48934106603593) (lf 17047617728)) (node (node (lf 9731940489) (lf 891803996086911014) (lf 9731940489) (lf 9731940489)) (node (lf 17114341567) (lf 8781695115361749106744) (lf 17114341567) (lf 17114341567)) (lf 1585320401457348688) (lf 3457357)) (node (node (lf 1315106070263537668) (lf 135250333057104) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 57729796874249) (lf 16175145161) (lf 94567664025616)) (node (node (lf 11142328850567594852366) (lf 972854491232206860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 53331750363153) (lf 16309182643) (lf 131954818023496)))) (node (node (node (node (lf 1409359877) (lf 139649520484396) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 882783597659455502) (lf 16308953267) (lf 16308953267)) (lf 134704470319301) (lf 140204310421687)) (node (node (lf 42334217707533) (lf 16845471756) (lf 42334217707533) (lf 42334217707533)) (node (lf 105565532897460) (lf 127556503011396) (lf 105565532897460) (lf 105565532897460)) (lf 1827037) (lf 3490065)) (node (node (lf 116560313360516) (lf 16846225512) (lf 116560313360516) (lf 116560313360516)) (node (lf 11953868503918762827780) (lf 1107994367903793222) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 7315693605) (lf 3342691)) (node (node (lf 15503515783) (lf 90169080578056) (lf 15503515783) (lf 15503515783)) (lf 13758980235) (lf 1080994218402152652) (lf 95668115193886))) (node (node (node (lf 13221666949) (lf 8265006130714777223212) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 129752305074196) (lf 103916265447589) (lf 103916265447589)) (lf 9003002017000365523092) (lf 7986683961)) (node (node (lf 25840603766799) (lf 1130485979774369812) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466523) (lf 127557845188696) (lf 1466523) (lf 1466523)) (lf 6510321741) (lf 3309863)) (node (node (lf 963870386419851398) (lf 1130538758749208632) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12027736550504451858438) (lf 8781695132953935151192) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7449944167) (lf 3187075)) (node (node (lf 127555698213000) (lf 8560172030501967134728) (lf 127555698213000) (lf 127555698213000)) (lf 121509793800333) (lf 140203773485231) (lf 100067235512366))) (node (node (node (lf 13355786375) (lf 7896026217641687826484) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508519) (lf 891795194960723990) (lf 65424767508519) (lf 65424767508519)) (lf 135804116164759) (lf 2089087)) (node (node (lf 783713206245908618) (lf 1044920335768289302) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362592311) (lf 8781541992974418231352) (lf 4362592311) (lf 4362592311)) (lf 778271) (lf 3506497)) (node (node (lf 14966579343) (lf 1044943975603830854) (lf 14966579343) (lf 14966579343)) (lf 44535120453641) (lf 16577781959) (lf 94567664025616)) (node (node (lf 130303739125925) (lf 9076842994153359736840) (lf 130303739125925) (lf 130303739125925)) (lf 12322920488879004368910) (lf 132507192107241) (lf 123157516910646))) (node (node (node (lf 110510650499207) (lf 9372026971011221946454) (lf 110510650499207) (lf 110510650499207)) (node (lf 135801968320663) (lf 134151425392676) (lf 135801968320663) (lf 135801968320663)) (lf 53332287332425) (lf 3195139)) (node (node (lf 3422740499) (lf 1044926383417786406) (lf 3422740499) (lf 3422740499)) (node (lf 12819226783) (lf 9076897063737167347768) (lf 12819226783) (lf 12819226783)) (lf 1843421) (lf 3457359)) (node (node (lf 12148056197) (lf 1130534362850115672) (lf 12148056197) (lf 12148056197)) (lf 110514274869385) (lf 15906726091) (lf 7896107262643771342864)) (node (node (lf 105015105872015) (lf 6051207674188580175886) (lf 105015105872015) (lf 105015105872015)) (lf 5839167571) (lf 958549) (lf 131955086458956))))) (node (node (node (node (node (lf 90119) (lf 123159664394326) (lf 90119) (lf 90119)) (node (lf 1071961176664260774) (lf 8781388847497343172622) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14430134419) (lf 134706416615636)) (node (node (lf 900799099506311300) (lf 85221278613512) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651826838) (lf 11140726822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709622509781) (lf 3449251)) (node (node (lf 14161207443) (lf 12349300792) (lf 14161207443) (lf 14161207443)) (node (lf 1441187619047702584) (lf 1071964470836330564) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925349) (lf 3178841)) (node (node (lf 125906229436549) (lf 1130538761970434152) (lf 125906229436549) (lf 125906229436549)) (lf 119310502109321) (lf 1941613) (lf 1474612))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (node (lf 31339638464533) (lf 972855590743834638) (lf 31339638464533) (lf 31339638464533)) (lf 134704738771141) (lf 135805189939383)) (node (node (lf 112711552835723) (lf 972862741059141644) (lf 112711552835723) (lf 112711552835723)) (node (lf 11584834534455200006170) (lf 127556637229126) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1827027) (lf 3408159)) (node (node (lf 100615985488019) (lf 16375832692) (lf 100615985488019) (lf 100615985488019)) (node (lf 112713432342661) (lf 8781695123058330501190) (lf 112713432342661) (lf 112713432342661)) (lf 16443580645) (lf 3285391)) (node (node (lf 15637733541) (lf 108860778528776) (lf 15637733541) (lf 15637733541)) (lf 51132727140421) (lf 1080994217999302828) (lf 117658348077086))) (node (node (node (lf 1543577607) (lf 6715425586424339398702) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025301) (lf 6125057705276382412822) (lf 134702591025301) (lf 134702591025301)) (lf 65426915254295) (lf 1693418338862825528)) (node (node (lf 3154370575) (lf 1130538756333289492) (lf 3154370575) (lf 3154370575)) (node (lf 9224227824150015983770) (lf 129757942218856) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15101305037) (lf 3506479)) (node (node (lf 1269907) (lf 972885282054144068) (lf 1269907) (lf 1269907)) (node (lf 117661167575174) (lf 9076897090125446414440) (lf 117661167575174) (lf 117661167575174)) (lf 7449927719) (lf 3441021)) (node (node (lf 11611234443) (lf 8707754990291166740488) (lf 11611234443) (lf 11611234443)) (lf 1062970472097464460) (lf 1144046262788374702) (lf 117659421818926))) (node (node (node (lf 13355901063) (lf 9371810780636921724982) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855654) (lf 7969741127546529169444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8191327264458147414166) (lf 17114718399)) (node (node (lf 44531361898509) (lf 11007123492) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228309023) (lf 1071957873766563896) (lf 4228309023) (lf 4228309023)) (lf 17114587351) (lf 3342661)) (node (node (lf 15101075601) (lf 118753162035227) (lf 15101075601) (lf 15101075601)) (lf 57729796874309) (lf 7584161865) (lf 109960827043856)) (node (node (lf 1062952877763674276) (lf 90169349013516) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5436416017) (lf 1990771) (lf 117660629778496)))) (node (node (node (node (lf 1204357) (lf 94568603549726) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 9530114062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 64327403610181) (lf 134705476960436)) (node (node (lf 11476770955) (lf 1130533257969762312) (lf 11476770955) (lf 11476770955)) (node (lf 3825655861) (lf 12348686392) (lf 3825655861) (lf 3825655861)) (lf 123159866687700) (lf 3178761)) (node (node (lf 10182981059645083369476) (lf 13288824902) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 175926223011896) (lf 9002983993249698086980) (lf 175926223011896) (lf 175926223011896)) (lf 1990891) (lf 3490139)) (node (node (lf 1324114369164140550) (lf 1130538762775740532) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 972888033719779464) (lf 132507057873101) (lf 1671244))) (node (node (node (lf 10000343173) (lf 7379472335485979164702) (lf 10000343173) (lf 10000343173)) (node (lf 64324987297813) (lf 8781623034677966864398) (lf 64324987297813) (lf 64324987297813)) (lf 121510330671253) (lf 1112522164304265398)) (node (node (lf 112711552835717) (lf 738675560569667598) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548443) (lf 135253218738246) (lf 1548443) (lf 1548443)) (lf 1728715) (lf 3227941)) (node (node (lf 118208171532423) (lf 1130512370469748792) (lf 118208171532423) (lf 118208171532423)) (node (lf 1026937276964864197) (lf 1071975465952673872) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15906676933) (lf 3482023)) (node (node (lf 12416491657) (lf 130851011411976) (lf 12416491657) (lf 12416491657)) (lf 59928551661581) (lf 7584210991) (lf 98967589650476))) (node (node (node (lf 2617368583) (lf 9371765740242601426990) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759972) (lf 108861718052886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 119311441748119) (lf 2089211)) (node (node (lf 96216999387271) (lf 16845553686) (lf 96216999387271) (lf 96216999387271)) (node (lf 532541) (lf 130857722298476) (lf 532541) (lf 532541)) (lf 794719) (lf 3359035)) (node (node (lf 52228882882575) (lf 1130534361507938372) (lf 52228882882575) (lf 52228882882575)) (lf 1646665) (lf 16040927463) (lf 3359103)) (node (node (lf 15771984011) (lf 1062924286098538504) (lf 15771984011) (lf 15771984011)) (lf 5436399631) (lf 62129856946281) (lf 123157382692916))) (node (node (node (lf 1188959098322862084) (lf 9371846809433940754486) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 135802102669479) (lf 107763145932836) (lf 135802102669479) (lf 135802102669479)) (lf 9076798001593970114710) (lf 17114603713)) (node (node (lf 79724190736521) (lf 11141341222) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341855) (lf 9002983986652628320312) (lf 8523341855) (lf 8523341855)) (lf 12986944728738600517712) (lf 3293511)) (node (node (lf 15033958544) (lf 138004279394384) (lf 15033958544) (lf 15033958544)) (lf 57729259970569) (lf 15638257865) (lf 123154966773776)) (node (node (lf 1062952877763625100) (lf 118756651761676) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 62128917192781) (lf 16443662515) (lf 112163608428616)))) (node (node (node (node (lf 80273610948740) (lf 116559775957036) (lf 80273610948740) (lf 80273610948740)) (node (lf 12148170899) (lf 7305739393590442262542) (lf 12148170899) (lf 12148170899)) (lf 102762974726248130400632852) (lf 8523800631)) (node (node (lf 13624500363) (lf 698140415009931276) (lf 13624500363) (lf 13624500363)) (node (lf 12416639157) (lf 108864805060676) (lf 12416639157) (lf 12416639157)) (lf 761931) (lf 3293449)) (node (node (lf 116558232961156) (lf 14496784472) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581241) (lf 1044943972181082182) (lf 1581241) (lf 1581241)) (lf 7047258181) (lf 3490145)) (node (node (lf 15503581351) (lf 78074452492296) (lf 15503581351) (lf 15503581351)) (lf 1663051) (lf 132507057823917) (lf 1966192))) (node (node (node (lf 11074117765) (lf 8855247897879028072492) (lf 11074117765) (lf 11074117765)) (node (lf 101716973740181) (lf 9932767252) (lf 101716973740181) (lf 101716973740181)) (lf 8117540287063797563540) (lf 7986913337)) (node (node (lf 918828891447050372) (lf 1130511268139532302) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564827) (lf 15972810832) (lf 1564827) (lf 1564827)) (lf 1663131) (lf 3162407)) (node (node (lf 963857191810515078) (lf 1071957876786708536) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1026937276964839556) (lf 1099005860212703312) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15369543845) (lf 3424633)) (node (node (lf 101166211170440) (lf 7969822176946659196936) (lf 101166211170440) (lf 101166211170440)) (lf 112713566560397) (lf 140203907735783) (lf 116559775957036))) (node (node (node (lf 9597689991) (lf 8855401021365870575662) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424645268) (lf 828744800177422358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804250415255) (lf 208914994659388)) (node (node (lf 6420178585566483398790) (lf 85222218137622) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953559213) (lf 882806687403638840) (lf 12953559213) (lf 12953559213)) (lf 8523604055) (lf 3408193)) (node (node (lf 10671546511) (lf 138001997496390) (lf 10671546511) (lf 10671546511)) (lf 40136939708425) (lf 16577847527) (lf 3506559)) (node (node (lf 11068316684945203691532) (lf 8707836055084459556872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12322920488879407054918) (lf 1657386792662171728) (lf 112162400469046))) (node (node (node (lf 1188989885118226438) (lf 8265096213702441074752) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 135801968418967) (lf 127554355527716) (lf 135801968418967) (lf 135801968418967)) (lf 5973401685) (lf 17047486656)) (node (node (lf 79724123619464) (lf 1130512369261789222) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819292335) (lf 9003056044246666379320) (lf 12819292335) (lf 12819292335)) (lf 1585320401457315920) (lf 3490125)) (node (node (lf 12148121765) (lf 138005219033168) (lf 12148121765) (lf 12148121765)) (lf 57730333745161) (lf 1080992019110461640) (lf 116557896908816)) (node (node (lf 96218744414351) (lf 1044912086343876620) (lf 96218744414351) (lf 96218744414351)) (lf 62128917192721) (lf 9224480056519836713138) (lf 139651399532616)))) (node (node (node (node (lf 2483101701) (lf 98967723868206) (lf 2483101701) (lf 2483101701)) (node (lf 16308920467) (lf 8707745986390446866446) (lf 16308920467) (lf 16308920467)) (lf 117112149942421) (lf 135805995245751)) (node (node (lf 42334217674757) (lf 882790748511567884) (lf 42334217674757) (lf 42334217674757)) (node (lf 516157) (lf 130855037943876) (lf 516157) (lf 516157)) (lf 1810643) (lf 3195157)) (node (node (lf 1237015) (lf 15838961772) (lf 1237015) (lf 1237015)) (node (lf 11953940561512800755716) (lf 8560262136579375169606) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7852564549) (lf 3178857)) (node (node (lf 127005875364007) (lf 8707601867903835865096) (lf 127005875364007) (lf 127005875364007)) (lf 15772246155) (lf 1080994218402152620) (lf 98966650126366))) (node (node (node (lf 13221798021) (lf 8855301941074556616748) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447573) (lf 130851816718356) (lf 103916265447573) (lf 103916265447573)) (lf 9003002018649834291348) (lf 7852597337)) (node (node (lf 2080514063) (lf 10403086356) (lf 2080514063) (lf 2080514063)) (node (lf 2056371) (lf 129756868477016) (lf 2056371) (lf 2056371)) (lf 794717) (lf 3326247)) (node (node (lf 7896026205551422750854) (lf 891820488761327684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 127008023060679) (lf 9003056061838852423768) (lf 127008023060679) (lf 127008023060679)) (lf 7986815079) (lf 3219847)) (node (node (lf 127555698196616) (lf 8707745983091911983112) (lf 127555698196616) (lf 127555698196616)) (lf 130305886822541) (lf 140203773452463) (lf 105564793733166))) (node (node (node (lf 10134610055) (lf 7527172400960118521908) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508503) (lf 972859988790345750) (lf 65424767508503) (lf 65424767508503)) (lf 135804653068487) (lf 1720444884563640414)) (node (node (lf 783713206245908614) (lf 1071941933532561430) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362592303) (lf 9076689898154307928120) (lf 4362592303) (lf 4362592303)) (lf 8523603999) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 1071965573368102982) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 57730333745223) (lf 16577781927) (lf 95667175669776)) (node (node (lf 103915460010125) (lf 8781713103371979554824) (lf 103915460010125) (lf 103915460010125)) (lf 6510223437) (lf 16175194349) (lf 131953610063926))) (node (node (node (lf 13490004103) (lf 10402988040) (lf 13490004103) (lf 13490004103)) (node (lf 7010591510958326464662) (lf 135250937036836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510288981) (lf 3219847)) (node (node (lf 10134659219) (lf 1071947981182058534) (lf 10134659219) (lf 10134659219)) (node (lf 17114325167) (lf 891820483728162884) (lf 17114325167) (lf 17114325167)) (lf 1843417) (lf 3539279)) (node (node (lf 15369412773) (lf 1130537661385048152) (lf 15369412773) (lf 15369412773)) (lf 128107668906183) (lf 15906726059) (lf 8855355968876922372112)) (node (node (lf 131404458746023) (lf 90169483231246) (lf 131404458746023) (lf 131404458746023)) (lf 14430150867) (lf 958517) (lf 139651667968076))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131955757547606) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1071952929991475342) (lf 9002749776382260445198) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 16309182611) (lf 134706416615604)) (node (node (lf 1006739467) (lf 972862740790706184) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 118758396592166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 119311441764553) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 16845832248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441187619047702584) (lf 1098986069003206724) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990885) (lf 3211609)) (node (node (lf 1026919682631049348) (lf 1099009161364930670) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 128106595131529) (lf 7584194637) (lf 1490998))) (node (node (node (lf 4630683653) (lf 109964048269376) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864357) (lf 1044913185855504398) (lf 64325255864357) (lf 64325255864357)) (lf 119311307415701) (lf 1144050111280365782)) (node (node (lf 95117487743109) (lf 1044920335097200652) (lf 95117487743109) (lf 95117487743109)) (node (lf 1564861) (lf 129755660517446) (lf 1564861) (lf 1564861)) (lf 1827019) (lf 3473695)) (node (node (lf 118208171532435) (lf 16846323828) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377215173) (lf 9076843028238220197958) (lf 125908377215173) (lf 125908377215173)) (lf 15638241477) (lf 3375473)) (node (node (lf 12416508041) (lf 9127460872) (lf 12416508041) (lf 12416508041)) (lf 59928820162629) (lf 1957999) (lf 131951999451166))) (node (node (node (lf 2617319431) (lf 7084369475098456277038) (lf 2617319431) (lf 2617319431)) (node (lf 103915996881045) (lf 90170020102166) (lf 103915996881045) (lf 103915996881045)) (lf 65426780905495) (lf 1693418338862694456)) (node (node (lf 87420906365067) (lf 1130493676490096662) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548349) (lf 130857453863016) (lf 1548349) (lf 1548349)) (lf 14832804045) (lf 3391797)) (node (node (lf 1269899) (lf 1130522266879852612) (lf 1269899) (lf 1269899)) (lf 126457260597382) (lf 7986798663) (lf 3473789)) (node (node (lf 15772000427) (lf 9076689871766028861448) (lf 15772000427) (lf 15772000427)) (lf 8707854107422429315212) (lf 1144046262788341934) (lf 100067638165556))) (node (node (node (lf 13356032135) (lf 7896107283534492270646) (lf 13356032135) (lf 13356032135)) (node (lf 93696104703966975552176150) (lf 9002758795676143108132) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 9076798002144061571222) (lf 9408965512754617893054)) (node (node (lf 44531361898505) (lf 16845668388) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341879) (lf 1098979471933440056) (lf 8523341879) (lf 8523341879)) (lf 14967038111) (lf 3162439)) (node (node (lf 12886196368) (lf 118757658394704) (lf 12886196368) (lf 12886196368)) (lf 44535120437257) (lf 13282160193960349040712) (lf 112159850332176)) (node (node (lf 1062944631225090188) (lf 101164465455116) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7584096337) (lf 7986913395) (lf 123158187999296)))) (node (node (node (node (lf 1138823) (lf 109961766567966) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 118756785979406) (lf 1466419) (lf 1466419)) (lf 48933972254741) (lf 2023543)) (node (node (lf 13624254603) (lf 1130538755527983112) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 118759604551736) (lf 4362543159) (lf 4362543159)) (lf 123159866687688) (lf 3211529)) (node (node (lf 117110136283283) (lf 16845946950) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581247) (lf 8707908145663846449220) (lf 1581247) (lf 1581247)) (lf 133056612319460) (lf 3318163)) (node (node (lf 10847144912193109417990) (lf 76974940848136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1044945627757707400) (lf 132507057873069) (lf 1736788))) (node (node (node (lf 11074084997) (lf 9371864810638310735902) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593337380) (lf 675621313334919188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 134705007206549) (lf 1144050110474928310)) (node (node (lf 774698310208405636) (lf 747682759824424974) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2056381) (lf 14496235600) (lf 2056381) (lf 2056381)) (lf 2056403) (lf 3260709)) (node (node (lf 118209782210711) (lf 101165472284728) (lf 118209782210711) (lf 118209782210711)) (node (lf 954875284611965060) (lf 1098997064119550032) (lf 954875284611965060) (lf 954875284611965060)) (lf 15906676901) (lf 3506545)) (node (node (lf 15637880997) (lf 134149546344456) (lf 15637880997) (lf 15637880997)) (lf 100344237589254090412032012) (lf 8523735087) (lf 100067101294636))) (node (node (node (lf 2617434119) (lf 9371810776238875213870) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424759956) (lf 10066984982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122610110881943) (lf 2056435)) (node (node (lf 96217938927759) (lf 1130504671606538262) (lf 96217938927759) (lf 96217938927759)) (node (lf 499765) (lf 135255768875116) (lf 499765) (lf 499765)) (lf 8523620447) (lf 3506491)) (node (node (lf 10551960965571011592206) (lf 1130537660042870852) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 44535120453701) (lf 16577798375) (lf 3383707)) (node (node (lf 1053937981860438154) (lf 1071931485487497224) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 7449747471) (lf 62129856946257) (lf 131953475846196))) (node (node (node (lf 9740205138888510980100) (lf 8855401025763917086774) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802102669463) (lf 108862657576996) (lf 135802102669463) (lf 135802102669463)) (lf 1777753) (lf 16175079617)) (node (node (lf 9731956877) (lf 16845684774) (lf 9731956877) (lf 9731956877)) (node (lf 12953575607) (lf 9076770962947600744504) (lf 12953575607) (lf 12953575607)) (lf 12986944728738600517712) (lf 3342663)) (node (node (lf 1351717) (lf 130852286480464) (lf 1351717) (lf 1351717)) (lf 57730333810761) (lf 16175145189) (lf 131951059927056)) (node (node (lf 1433647) (lf 130851279847436) (lf 1433647) (lf 1433647)) (lf 53331750395921) (lf 16577880275) (lf 117661166649416)))) (node (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 828740402130911246) (lf 16308936883) (lf 16308936883)) (lf 134704738771155) (lf 7986667575)) (node (node (lf 7453250302387237781643) (lf 747682759690207244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953526455) (lf 13153992772) (lf 12953526455) (lf 12953526455)) (lf 778315) (lf 3326217)) (node (node (lf 116560313360530) (lf 16846094424) (lf 116560313360530) (lf 116560313360530)) (node (lf 1613893) (lf 1062958370958999622) (lf 1613893) (lf 1613893)) (lf 7047258149) (lf 3514795)) (node (node (lf 12282290311) (lf 8707502788712033533960) (lf 12282290311) (lf 12282290311)) (lf 630859) (lf 132507057627309) (lf 2080894))) (node (node (node (lf 13221601413) (lf 7379517379178834346028) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 118757188632596) (lf 99517816152213) (lf 99517816152213)) (lf 9003002018649834406036) (lf 7986815065)) (node (node (lf 918828891648401540) (lf 137998239399950) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2056383) (lf 16375513168) (lf 2056383) (lf 2056383)) (lf 9224371956932425629850) (lf 3211559)) (node (node (lf 963870386419851410) (lf 1130537659237564472) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1630279) (lf 1108013059601662032) (lf 1630279) (lf 1630279)) (lf 9003074085041038983332) (lf 3449251)) (node (node (lf 127555698213028) (lf 882780299124572168) (lf 127555698213028) (lf 127555698213028)) (lf 130305886871693) (lf 132507192058031) (lf 117659287601196))) (node (node (node (lf 10134560903) (lf 9371909855430677545006) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 882787995705966614) (lf 1499191) (lf 1499191)) (lf 135804116164807) (lf 208914457788476)) (node (node (lf 711647915559436422) (lf 137998776270870) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12685058221) (lf 7969876246530466807864) (lf 12685058221) (lf 12685058221)) (lf 6376054815) (lf 3440961)) (node (node (lf 12819095703) (lf 972886381565771846) (lf 12819095703) (lf 12819095703)) (lf 48933703852103) (lf 16040911047) (lf 3539327)) (node (node (lf 11068532865973856059404) (lf 9076770936559321677832) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 12322848423588385046542) (lf 1657386792662138960) (lf 116560447045686))) (node (node (node (lf 1188989885118226436) (lf 8265105225299742343240) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105015642742935) (lf 129753378816036) (lf 105015642742935) (lf 105015642742935)) (lf 6510288983) (lf 139654084690112)) (node (node (lf 1204243) (lf 91269867634726) (lf 1204243) (lf 1204243)) (node (lf 12819292319) (lf 9076843020541638803512) (lf 12819292319) (lf 12819292319)) (lf 1585320401323098192) (lf 3359055)) (node (node (lf 11611185285) (lf 1044953871208480856) (lf 11611185285) (lf 11611185285)) (lf 119310502125765) (lf 7449976939) (lf 7527082309176361648144)) (node (node (lf 131403384971431) (lf 1062926485121794060) (lf 131403384971431) (lf 131403384971431)) (lf 101553901350691461164236816) (lf 2007157) (lf 116561923440716)))) (node (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (node (lf 1089971177462849682) (lf 891790796914212878) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 121510599237829) (lf 140204310323415)) (node (node (lf 81000834017446539126980612) (lf 891797947766325260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 499755) (lf 134153572876356) (lf 499755) (lf 499755)) (lf 1810635) (lf 3277077)) (node (node (lf 47832447049751) (lf 16846258284) (lf 47832447049751) (lf 47832447049751)) (node (lf 11953940565910847266820) (lf 8707836089169320017990) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7852564517) (lf 3211625)) (node (node (lf 1035927981531652230) (lf 8707610875103090622472) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 128656552321162) (lf 8855504637150434525356) (lf 105563719991326))) (node (node (node (lf 7231862348606289805445) (lf 7527172396562072010796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702859493557) (lf 882786896194338836) (lf 134702859493557) (lf 134702859493557)) (lf 1761367) (lf 7852597305)) (node (node (lf 3154255887) (lf 16845537300) (lf 3154255887) (lf 3154255887)) (node (lf 1400987) (lf 130856380121176) (lf 1400987) (lf 1400987)) (lf 761941) (lf 3391789)) (node (node (lf 1269787) (lf 1130512371275055172) (lf 1269787) (lf 1269787)) (node (lf 118210990497927) (lf 9076843038133824847960) (lf 118210990497927) (lf 118210990497927)) (lf 7047274567) (lf 3375485)) (node (node (lf 1400875) (lf 891787498379329544) (lf 1400875) (lf 1400875)) (lf 1062970472097464516) (lf 1144046262788374758) (lf 109962840309806))) (node (node (node (lf 11208351879) (lf 7822320306140008218676) (lf 11208351879) (lf 11208351879)) (node (lf 65424633258007) (lf 1062931982679932950) (lf 65424633258007) (lf 65424633258007)) (lf 122609976533143) (lf 1720444884563509310)) (node (node (lf 783713206178758790) (lf 1130534358420930582) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362592287) (lf 972878680488017976) (lf 4362592287) (lf 4362592287)) (lf 15101321431) (lf 3178821)) (node (node (lf 12953313425) (lf 1130537660177088582) (lf 12953313425) (lf 12953313425)) (lf 48933166964745) (lf 15503777959) (lf 98965710602256)) (node (node (lf 130304812884133) (lf 9003074032256896827400) (lf 130304812884133) (lf 130304812884133)) (lf 7583965261) (lf 16175194345) (lf 139650191573046))) (node (node (node (lf 9731907717) (lf 16845438984) (lf 9731907717) (lf 9731907717)) (node (lf 9076653869361651925158) (lf 9002893903664964468772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5973385289) (lf 3260675)) (node (node (lf 12013707411) (lf 1130534359494672422) (lf 12013707411) (lf 12013707411)) (node (lf 17114325151) (lf 972885277557784644) (lf 17114325151) (lf 17114325151)) (lf 843877) (lf 3244369)) (node (node (lf 15369281669) (lf 1130538760896692312) (lf 15369281669) (lf 15369281669)) (lf 119310502125705) (lf 16040943819) (lf 1294366)) (node (node (lf 131403384938639) (lf 6789140487533087719438) (lf 131403384938639) (lf 131403384938639)) (lf 16309199059) (lf 7852433461) (lf 117661971955796))))) (node (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 9076536752677232869390) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1744981) (lf 134706416484532)) (node (node (lf 2885804043) (lf 1130522262853320712) (lf 2885804043) (lf 2885804043)) (node (lf 1515577) (lf 8707745999584586399782) (lf 1515577) (lf 1515577)) (lf 123709622509769) (lf 3514795)) (node (node (lf 1220629) (lf 13154607172) (lf 1220629) (lf 1220629)) (node (lf 175926223028284) (lf 8560262135479863541828) (lf 175926223028284) (lf 175926223028284)) (lf 1925351) (lf 3277145)) (node (node (lf 1368103) (lf 1108016360619688046) (lf 1368103) (lf 1368103)) (lf 128107668906121) (lf 7584194605) (lf 1572928))) (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864341) (lf 8560262105793049591822) (lf 64325255864341) (lf 64325255864341)) (lf 134704738771093) (lf 1144050111280365750)) (node (node (lf 112709673787525) (lf 1107970729880502284) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548467) (lf 130855172161606) (lf 1548467) (lf 1548467)) (lf 2056415) (lf 3490079)) (node (node (lf 118209782145171) (lf 16510050422) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377247941) (lf 1044953867785797712) (lf 125908377247941) (lf 125908377247941)) (lf 15638241445) (lf 3408241)) (node (node (lf 15637880999) (lf 118756383326216) (lf 15637880999) (lf 15637880999)) (lf 44535388872717) (lf 8523751535) (lf 139648580960286))) (node (node (node (lf 4764803079) (lf 7896026214343152943150) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460773) (lf 7231862349700968775702) (lf 134702859460773) (lf 134702859460773)) (lf 103367511432038939215151126) (lf 1693418338057388088)) (node (node (lf 96216999387275) (lf 1130494776001740822) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362575925) (lf 134155988795496) (lf 4362575925) (lf 4362575925)) (lf 123160135106764) (lf 3424565)) (node (node (lf 1302559) (lf 1044942876092203076) (lf 1302559) (lf 1302559)) (lf 1035945575462789254) (lf 7986798631) (lf 3506557)) (node (node (lf 11745452171) (lf 972852292208951304) (lf 11745452171) (lf 11745452171)) (lf 1062970472097415308) (lf 1144045712696983726) (lf 105565196386356))) (node (node (node (lf 7305658333200028598407) (lf 8265042165009354391606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407757334) (lf 9076545771971115532324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9076770979996205891734) (lf 17114734817)) (node (node (lf 44531361882121) (lf 1130522264732368932) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228243487) (lf 1107986671322398776) (lf 4228243487) (lf 4228243487)) (lf 17114587295) (lf 3211591)) (node (node (lf 15033680016) (lf 138003205521488) (lf 15033680016) (lf 15033680016)) (lf 57730333745221) (lf 132506789404873) (lf 116557896908816)) (node (node (lf 1062952877763674252) (lf 108861046964236) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 6510223377) (lf 16577896691) (lf 131954281152576)))) (node (node (node (node (lf 1204359) (lf 100067101294636) (lf 1204359) (lf 1204359)) (node (lf 3691421747) (lf 127552879132686) (lf 3691421747) (lf 3691421747)) (lf 64327403610133) (lf 8523800679)) (node (node (lf 11476787339) (lf 698136016963354636) (lf 11476787339) (lf 11476787339)) (node (lf 4362543157) (lf 127555697705016) (lf 4362543157) (lf 4362543157)) (lf 123159866671304) (lf 3227913)) (node (node (lf 117110136283269) (lf 1269840) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559225) (lf 9003056050843736145988) (lf 12953559225) (lf 12953559225)) (lf 1876069) (lf 3375457)) (node (node (lf 12282355879) (lf 630578719991365640) (lf 12282355879) (lf 12282355879)) (lf 1044953874296258696) (lf 130307900154029) (lf 1753174))) (node (node (node (lf 13221568645) (lf 8855220876281263800364) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337364) (lf 90169885884436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 134704470204565) (lf 7986913385)) (node (node (lf 918813498284261508) (lf 10403037198) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564851) (lf 15570108496) (lf 1564851) (lf 1564851)) (lf 1728667) (lf 3309861)) (node (node (lf 118209782145159) (lf 138001057972280) (lf 118209782145159) (lf 118209782145159)) (node (lf 1026932878649892996) (lf 1108004263508508752) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443547845) (lf 3539313)) (node (node (lf 15637717129) (lf 7231952413996934955016) (lf 15637717129) (lf 15637717129)) (lf 100344827939109294114947084) (lf 140203907735787) (lf 105564659515436))) (node (node (node (lf 4764917767) (lf 8855337970971087274030) (lf 4764917767) (lf 4764917767)) (node (lf 9002839869819446395028) (lf 118757322850326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804250415303) (lf 2056427)) (node (node (lf 96217938911371) (lf 1130511268676403222) (lf 96217938911371) (lf 96217938911371)) (node (lf 499757) (lf 134156391448686) (lf 499757) (lf 499757)) (lf 6510338079) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 1130538759554515012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 48933166964805) (lf 15638257863) (lf 3408255)) (node (node (lf 1417261) (lf 1107960283043332104) (lf 1417261) (lf 1417261)) (lf 5033746447) (lf 62129856913489) (lf 139650057355316))) (node (node (node (lf 9740205138888510980100) (lf 9371909859828724056118) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617327796375) (lf 11006509092) (lf 100617327796375) (lf 100617327796375)) (lf 53332287348821) (lf 17047617760)) (node (node (lf 9731956873) (lf 1130504672680280102) (lf 9731956873) (lf 9731956873)) (node (lf 12953575599) (lf 8707908139066776682552) (lf 12953575599) (lf 12953575599)) (lf 1585320401457348696) (lf 3391821)) (node (node (lf 1315106069726666756) (lf 134150821412944) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 48933703852041) (lf 15638241481) (lf 139647641436176)) (node (node (lf 61026049777679) (lf 7969876222341210996748) (lf 61026049777679) (lf 61026049777679)) (lf 62127843418129) (lf 16577880243) (lf 123158724870216)))) (node (node (node (node (lf 872488965) (lf 131952938975276) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 8781478919489890746382) (lf 12282388627) (lf 12282388627)) (lf 119311307530389) (lf 140204310421719)) (node (node (lf 1155085) (lf 10403020812) (lf 1155085) (lf 1155085)) (node (lf 12953526453) (lf 118760409858116) (lf 12953526453) (lf 12953526453)) (lf 12765570287955020955674) (lf 3244301)) (node (node (lf 954862087049461892) (lf 15570526312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11953940565911115726917) (lf 1071965570347958342) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 7315693637) (lf 3195235)) (node (node (lf 15503646887) (lf 8707538817509052563464) (lf 15503646887) (lf 15503646887)) (lf 15772262603) (lf 130307497500845) (lf 94568603549726))) (node (node (node (lf 11074183301) (lf 8855256905078282829868) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573461) (lf 127553281785876) (lf 134702322573461) (lf 134702322573461)) (lf 9002984002601856041108) (lf 7986815033)) (node (node (lf 1171471) (lf 972862741193359374) (lf 1171471) (lf 1171471)) (node (lf 1466539) (lf 16509747280) (lf 1466539) (lf 1466539)) (lf 6510321749) (lf 3260711)) (node (node (lf 963870385950048390) (lf 1107986673805738040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5839069255) (lf 1099008059235991632) (lf 5839069255) (lf 5839069255)) (lf 1892455) (lf 3539321)) (node (node (lf 127554490237064) (lf 7969876220142187741192) (lf 127554490237064) (lf 127554490237064)) (lf 130306960629957) (lf 140203907735727) (lf 139649520484396))) (node (node (node (lf 11208302727) (lf 7527091336166825705524) (lf 11208302727) (lf 11208302727)) (node (lf 31339772698647) (lf 8707745990788493377558) (lf 31339772698647) (lf 31339772698647)) (lf 118211661586583) (lf 1711431637323710524)) (node (node (lf 783705509597364358) (lf 1130522263792844822) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105565801316524) (lf 891813886658396216) (lf 105565801316524) (lf 105565801316524)) (lf 1040479) (lf 3473729)) (node (node (lf 12819095695) (lf 1130522267014070342) (lf 12819095695) (lf 12819095695)) (lf 57729796874311) (lf 16040911015) (lf 1179664)) (node (node (lf 95119232770189) (lf 8707908112678497615880) (lf 95119232770189) (lf 95119232770189)) (lf 12322920488879407054862) (lf 1657386792527921232) (lf 117659958689846))) (node (node (node (lf 9731907719) (lf 9372026963314640552008) (lf 9731907719) (lf 9731907719)) (node (lf 135802505322663) (lf 130852890460196) (lf 135802505322663) (lf 135802505322663)) (lf 5973401673) (lf 16107962560)) (node (node (lf 1543675923) (lf 137999850012710) (lf 1543675923) (lf 1543675923)) (node (lf 17114325175) (lf 8781713129760258621496) (lf 17114325175) (lf 17114325175)) (lf 1843423) (lf 3408207)) (node (node (lf 15369347237) (lf 1071975468972752984) (lf 15369347237) (lf 15369347237)) (lf 128106595147973) (lf 16040960235) (lf 9371765723749927010320)) (node (node (lf 131403384971407) (lf 8707836057283482812428) (lf 131403384971407) (lf 131403384971407)) (lf 1728595) (lf 958579) (lf 117661435084876)))) (node (node (node (node (lf 2483134469) (lf 116560312827956) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 7969885230639977381902) (lf 1482805) (lf 1482805)) (lf 134705007239381) (lf 140204310323383)) (node (node (lf 95117487743115) (lf 85221547048972) (lf 95117487743115) (lf 95117487743115)) (node (lf 516147) (lf 13288210502) (lf 516147) (lf 516147)) (lf 2056413) (lf 3277079)) (node (node (lf 10256777031044682629126) (lf 15973179502) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747322053) (lf 8781623065464292442182) (lf 117111747322053) (lf 117111747322053)) (lf 6778560549) (lf 3309929)) (node (node (lf 12416508069) (lf 101164197019656) (lf 12416508069) (lf 12416508069)) (lf 1679437) (lf 1080994218401956012) (lf 112160789856286))) (node (node (node (lf 1105927) (lf 8265042159511796252716) (lf 1105927) (lf 1105927)) (node (lf 101716973625493) (lf 8707745989688981749780) (lf 101716973625493) (lf 101716973625493)) (lf 65426915254343) (lf 7852466233)) (node (node (lf 25840603750411) (lf 1130522263658627092) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056363) (lf 134154915053656) (lf 2056363) (lf 2056363)) (lf 761933) (lf 3457325)) (node (node (lf 253979) (lf 107762542051396) (lf 253979) (lf 253979)) (node (lf 127008023044231) (lf 8781713147352444665944) (lf 127008023044231) (lf 127008023044231)) (lf 7047274535) (lf 3391869)) (node (node (lf 3154485291) (lf 7969885227341442498568) (lf 3154485291) (lf 3154485291)) (lf 990904631520952460) (lf 9372026984762366017710) (lf 112161863598126))) (node (node (node (lf 13355835527) (lf 7822338320538517733428) (lf 13355835527) (lf 13355835527)) (node (lf 65424633159703) (lf 1107967979624726550) (lf 65424633159703) (lf 65424633159703)) (lf 135804116066455) (lf 1720444884026638398)) (node (node (lf 1187857) (lf 1130538756467507222) (lf 1187857) (lf 1187857)) (node (lf 8523358271) (lf 1044936275599687736) (lf 8523358271) (lf 8523358271)) (lf 17114603743) (lf 3195205)) (node (node (lf 15100797073) (lf 1107994370387132486) (lf 15100797073) (lf 15100797073)) (lf 57729259986953) (lf 9076870068535266164902) (lf 100065222246416)) (node (node (lf 130303739076749) (lf 78074720927756) (lf 130303739076749) (lf 130303739076749)) (lf 5436448785) (lf 16175177961) (lf 112163071557696))) (node (node (node (lf 13490004101) (lf 1130511267736879112) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651925142) (lf 9076680879959936892964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510288969) (lf 3293443)) (node (node (lf 14161191059) (lf 1107976778201088038) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 1044942872669454404) (lf 1581121) (lf 1581121)) (lf 1594336947366314084) (lf 3391829)) (node (node (lf 99517413499013) (lf 1130533264412213352) (lf 99517413499013) (lf 99517413499013)) (lf 128106595147913) (lf 16040943787) (lf 1409068)) (node (node (lf 131404458745999) (lf 7305649321597894688782) (lf 131404458745999) (lf 131404458745999)) (lf 14295916691) (lf 134706483601589) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p22270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12d2647c525191d325e22a84b4992b022406b44298a9a0dec2144c93806202ba648c04718ed09de138827705852be62ec8c8a8e2f1cec38b84fe80eb151c57c407380e6000403a4c8f86ee15ca646c01d0639322e2bb85c0991317642a585c0990f177c2b94c6798ce1662642c1c90585304660886de990700746324c818a8e097c0c54c7d807231f263fc549031531f61c0833098f7095c0c586b30e721a2c0394c7980620eb263bc545087e0ce263ac0070a5e108c1984c73884a044a638c4fb091931be38686b898db154c3308c250a1616fa635c50b0b8d31a62cd8c678a16180a632c51b08160c72631c6610c5111a631385b90a19119e23384a308d12eae0328baa98c30fec2324c5f8bce14bc2864c5d881a0c723a1c52f08461d0a62dc25f18a131662a284450671315e03886938e1a1a4a141c55900b20d1a140c281055e0a0a62ac451068d314e00580070261314629f804d0315313e07b82570316048435b8c4d8e461a7a305c05f0689094e0bc810f049f094c153824e8273113c1a041358272003c09a460781f604422d1c60b0a0a181a2cfc5a30a06167a625c4c3078d312625f809917e216240ea87450d7f1cac35f4c4787d20f7c3fc4c458a66061220dc41b0969310e04480ac9883179c3024c3f8bce14bc3024c3d85ea0be40ce4ae585e609ea56fcae515be30f45934adf95ca2b7a61ec63f16652b8656f8ae30b962b8261dc40509692d765ae81f08e431b3c3904c39803e07440b74ae595ca2cb431e8adc95cb190431d8ae4986f179c6124c3581f6045a619c08901a530c632586728c5b179c30446298c5214243164c2f95622acc2e58aae985b156c0ce4c2b85de2e8a614cab5155e18ec55641e981ae070c04481e88e6b130426183328d931cd43644c278c2a18443ee4c258aa619843134c2383c607ac0e180ae9843189c312827908c5307e04480ae983b05140574c1b87fa17ca564c08901a92a465488ac89683070c0094af984b2062a576caf90c7a18ec5764af995f219045a04c1980a20ce2574c211058518ce319863115d1305e01c8112982b155c2864c138b8a1a2a354c6a918231cec3464c0f8b8a1c6a606c06f0dcb1b9439c868a97b3003c5ec4c0b838208023a1c3830e6700bc19845ed8a1a19342f684b48c8b1d0c32286838d061cca4f0c01f004e2782604c7390dc9301e25084b3077d301602a80828ca30b343284c038a9615ca5fec64d17f93006289836306352ffe2e081c105852ff62f484b497f7088c28a802302e12fe60e0808f01a50eb607d8112816b0e5425c83ac816302c400480b497db2fb42774bf7898a0c7c1df4bf5827e0b9c061815097e70b6c5e74bf1859e162432a4bef89e22fb618386d98e261c5436c4119897e16142e94115822a002c08c467b8022003c27280d48cf3001433d867897d715f41ce4be380c62f8a5f4c4f117cf197c5f2cb510e1d2f8e22f855906912f6e22f8bda95932ae4547863915912a465488a8d0c6e2b02548c6410c6a2a425f0c2fb0cc92f7e292832a97bb14540b74bc5978a039c0218a4c8853113c1a34419883210a425a4bdb84f22ee25e2c0e7008a2f145414bd9802203525ebc21905852f5626283c297a7084413e4bd18072045a5e7c2cb060d2b9e5e78add15be18d45734bcf979e2c9c31c8b34979f190431b8b2e978b039c0208a0b01be2eec0c780e7008200fc5e24bcd81f604da5e5c2c9169919963258664979300ec0094bc787f612d25e2c0df0d62282a5e1c1c103c11a6e39d869a978314cc01d832e8dc31c343704bbf82a604c400880d2977b1cec3544bbb82a603625dcc5e70c552ede2a783448ea303f416146b182a61d42340c6810d6102560a280948e0f1c8c3834bb5812203525d9c5550aba080a5d2c17500251a865d286a097631694103475181aa004409846f98ea21be25d7c5770b792eb6325819d0aae156c3324bab8aba0d125d4c10102612e9e07d8130974b1d343874ba38382081a5d0c4c508652e7e0b0877c973b2e3c2784b9b8aba0d225ccc55d03392e5e1fd84388d2f1cc434b46f58e9a1bd234ec7230d392e562f386029727130c1df4b918e761b7a35ec7410d792e3e39f87108e031c043a6873c971b1b8438686ae97170b4c5b747058dbe1cec3824b8983822daa5c3c6df0e761c725c2c5fb059a194a5c1c5770b351b1e36387350e852e060e0820296ff15342b94b7d8382165c0bb81e296f7148c30285090ae52de6280862696ef142428585bc96e7140428185bc8e97154c31347298b4e2dcc392c5d50e961d3439246858d0a1ca25bacb510e792dce26b85a70cb52dc614282b704152dbe0e081e6969b169c5a64b6d873212d234ccb6106051a1e343869896d705cc16a81e096d31b4c362c7410d892d9e2c381d496cb08445b1c1c105aa0b0a5b0c73f0da52d7e29783308b8b1ce435945c38b86141c2e240db81762d5206cc0d9001a036a36dc3030d131a2436d4b5d96ba197a3a8c72b0ea12d763a886c18e561b025adc3fb0869174e2e986550e4e1cfe3a0873e96b31b445abc74d0d412d5626c813f0b4e0bac32f815116a71d4c353c7150d4d2d463a6874a969f0b540f14b4d85be135c32f8b4b860e2d263a5874d0da12d1e1f2830b899613c2184c30b05360c2227ac397077913ce27a849109e52d162c082bd0969) (ReplayFast.packedGroup 6 0x14a4302850b0b31356608d860d04fd355e0c782009aab018c1a146e5808a0d742a480710dca0ce267ec37f19f9354e2a4818881fb03f410e4c7780ba31da6a8c6af0d262f165e280709a9f022407680d69a9b017c67046df8dbe319266cc0191992304466c4d1188223442659c509196534f62998d3c8d531aa40b84d4b858635262f5821c9a8f0f6c4044d45806a0cb2687c3751a1d350e22e83489a8314cc01d833297d702345f547218a7a0d7c00d85150e4134fe2bf81cc999f005c0208cce978b2f140394d3d80760cc2390c72100dd042e08581708e7703b439d4d3b806231e43038407043e347418e4d3981da310a699c2251a6534de29185729a6b018c5db4d2b8a86005c0708d2a9a6714740b84cf78a3e33da698c3970b011a76108827e82171a740854d2f80be2eda696c543008a0394695c1ef1a5301bc609818899b7336c0414b8786362e1c2b24d27804a088c0b84c9d809a3272692c49908c9348e28083449a430b545b74d1f81520f0262ec0270a3e31741118d1d8dc61a040b84d1b8052020a686c44106aa0ce265cc54b197133d6016808299cf147c0b78b8d063910ee02c843a99a701645db46ad80a6020a34ec69d0d590f1e29f818887830f0424e83c6989319846244a03804a280a663c5950bc131de0fe855703392f3617a827e973710142f7810488431c745c883df1801105e210841694ff087c08a4a7d809e331a359c6b313f519f6277867d0e211ace35983cb14dd299e2e78a7694cb084412446b38d6629b2531c1c90a191ace35980571735022e2bf808b0399290e0a38a0789d205a2502c3a51801280e2068318940314ac19949ff8aaa0d224fec04d19a51ace686834b0d660e1c1bf81b114c229bc52189fd140227fc31f8639140a281c68b8a02948729c45368a6918ee18fc52146b38d6629ca523c4c1086527e626084b48d6727ec5378d0d13f233d41a5837d06f2298453886350c7629f429f8a6b14f629e4671855917721c6c12a86b293f327ec5378d0d036a27e467a4a4394f629b453c83d11a2e29da4fcc07b06960df41bc8a43148e27e450086350c76281c6738a049487290c53186350c76299c6738a64948f29c429f804b0c6a18ec523851314fa159438e871b172217143848bcd031529f62e78a7714f6345c53c4a47948e29fc6738a7c979b09545228bcd145d346612d84430fad345e2f38cd09a2b130c1de4d13821a041266fc02119bd344628d831c9a1b34344fd4d0f884a0cc2686ccff19eb33d45374d0b94e2110c53d4d09805e341e292832e9a0b08441254d03898a340621984ab077d33fe02c834299fb01645df4cfb89ce056a67cc39901292dc61798b709493095c12c8a488cff19fc35c4cf7874e0c6a67ac3cb14d933ce5ab814e99c7144c2b24c6f98de31fa66fc3a7180132c61e589fa995b14ac1974ca196e6300a624cb7719a1280e1e583c91405308612a8134868f15741a34bbf8a9e0d1a234c55308d12d9e2ad8c20968b01446564741859e3122398c05b177d1ac602d86b08e57193c5a24719859e2d9a38ac06119bd1c4e0288ca08e1b014465846338c5e18ca05ac3db01691c2e5cf878682a304fc0a8414f827e053a0a6c13f02991c261b38ce2892f1c5424b46f38e2a1c4a367c7150de51a5636786948cff1c3433f46eb8e1a1baa378c72b0de119f63a0867c8ddf1d0437746fd8e621bf227fc71909fd125e38584968cfb1c2424b40058cfa001233fc67f000931a62948c6899e3142c2cd4cef8aaa0d0263fc05118fd32461ae8c909837193460d4c398a3230e24f0c02313c12fd626c8bf4820b050c08245f38c9a17ca2c0c64f0b01056e0a0815a9977156465d4b9980ca2e62676c2b7056209f2675c1fd0b8510b61fd8460875b10b41d64ce981de2eea673c55903d709b45dc41e583ca0aa40f546cd86f20d12151c49705461b343854cd986ce3362672c0590689338e0128cd899c315541a2428386fa113c141423b8a5608ea5b2c2f316c91b3638a86cc99bf03ec66f46bb8d9e1aea66fc279026d33761cc83c299b7002406b4cd18aa63342607cc0f0ac9219612d844510c904e62ac81388dff1c443a086fe987f14bc5ca8407187e087c0854cd98a26317266bc01d00e110ae2ad826b1771106e215841a99ab07bc0c44cd38a7e3272668c6610c49333e070806e999b018413c8c2c999714a45ca4cc9803201c2663c4410671314604684b48e73017c1a446b38e721acc6284cc5880e122a661c5770cc216f2660c31f091532fe1898676997b01945cd4c978aee1662390c6950e42159222dc45b192d31560318c54882f105c25a4cbb80c6117c1a34c4f809a313a5f4c4cd17d132e62ee85728e4714943914c7d838e08023a6c0ef01051c8e2128c7c8d971d3436582a28d3f1a7c3918690996f1774647c54f191d32b62208cac996b15dc2ec859c9967142c2e04cad8a9232b4658c25718fd32be01580828877153c1bf8344886f10dc24d843a98ef014463b4cad98de0ce2655c5030b8132a625584a508c1329e1548200994b00a40788082993b095c0c5423b806a3272119c23b04660b0a63bcc7718de01d2651c0f7024131562a7837b18a9328612f8c5918fe31be63786ea8e77054c56446df8dbe1cec3468070993f148401a8377193b0eec1974c9b808601c264cc3b90766)) (q (ReplayFast.packedGroup 6 0x182404e8917112e000c31688eb09420dcc1b3887b005e241a250c53f0d2e11b444b82bd055612842578635124e1a6c2b285c90c76248c29485e719961814087824108660784194859e8d37005438e871f17221a4c3ba8bc510f518b60d2881f1216157448b8697002a232423684a9095e21ec1b9869b120e18b423283488c5b067c5e288e30d1a2e445de8c65063a05c44918407043e14a4316469b80860dcc34b8015007600e447188bb01ee3324346869b177a05c411589230c6a30fc493481f919211b425484af066a1104231878e8eeb00bc01589070e1222ea304c09d122e3734304877510f60dc44874775805e241c1b1890e8267050c0a08451026518266e6889709661284304802f120e243c1df83a700fe1faa304c09d122e373434b8775002a244c44b800310f6207c53f8a030c12240a53fcc0700dd1a5e2898515120e00ec47146098d1a2ef45c880151872249c34b8c87120e29fc01b88bb1a22248c2f382410c1129fe00a88e314fe00f2643c015007600e447188bb02e2087c115862d12451a5e5de8b91002a101c18e89070076238c34b817098731a4c38f868d1722005429d85650b9218bc4918c39080e108c18e890698730af41558c690b462fee0bf81e094071a345de8b911406241c66f890e940700ec01c88e317f622ea40fc1430282011c0228043121623ac4648451027609e413489270c6e240a3bacdcd002a027448b889700060504287852b0a5a14a448388e31246207c43d803d06d6280c203831d0dc61a543408d331206301c037804500861dd2603c0e7121d280e48b887b06d6238c50186af14ff29fc0b84a038dc233dc487481f9246238c48382ab09420ae4257802b117610e412884110456207a34bc425084622ec11589228b3b13ec1898168813b050c0a2809d002510a629080d38bbe166a04ec09d0006148425982bd0556128406985d90aee10a443d802d03c21672214c0d3000614842bb85d9085202740348913120e225c4878c07190e1a5a069c429122602744838015112e034c43d8369121e0e9c64388bb1872280a643c369002a00dc4718cf718731b8c34a8bc48eeb23246cf88ea81a70274483802b005a034c44b4429813a241c44b82bd056610a42a585510a9e247c475820312161dd443d802d0056034e4878c07074e034a3bac051028a05041a98d2b1ba110a604e8907002a000c44b82bd055610a4015803710f607844718775123e243c0738365079233dc48586e318aa1a54464804300dd20c648583c9121d1dd629084b3094217642bb859d877e1672214c09d0006148421485d90aee20c41c38c070d2f00f40ba859c885322ec00a8897123e1a5c016887b121e039c1e4890b06f610a40d188ea8d2f02740018521007a0e1c2b985df0005034e47188bb057a0aac15982b9028a050403e81a90362080c481824901a6088c45780e30ee902760018521057a0aac01d81e1013a0e0434b8c8690631484355c5d90ae510a60228c55177e10a4464843d124e03dc035825f0d3e048234bc2bd056605140a0854b0aa2153c48f820312160f446e843c582860504099409d805e21ec00a8913078a02742a8854f0a9a23ac4858927087e1b921e2c52106460ddc487890b079232d448f409d8a42321a001cdcd1236225c1e289071aa200ec47181d1005e21ec00a8c390d561abc34b86931062245c48783a901ce0dc404e800300dd20c601d80390702225c48d88e303a222ec15582bd03ce12cc25082b90786243c5ef83a90846248c128822b10613546017887b122635441a5835d06e6375a6a8c02f10f600ec47180151aa230e21e2c897123612cc250831507560f143c54dd7922e2edc485406b808601aa039c34b00e537561a583711a9a2562651c0431945374e0a2814101b9374606e88ae9b9f0b741824dcd828605140094dcb86f20ddc0db4dc98b161644286426185b209841828dc78d921b526e2c64f0afa12d26e1c32307213706092812b002536fe233846b07f6123a6dec1c7040d36ee2668d6317ca13ba5aec1bf017a2d726dcc5090a0218226dbc391071636d62a7834896bb0ba42d68b5c9ac70b946b14db38ace0cec1c44db1895612942324daf95fe27241a98b129827304c0c542098a620612102c209056208126d6c18f05010c0e1818dab969219726d4c4bb1709369e0df87409b4b100c0824da399760d1c13e465f85d6136c32f4da1897e19526cfc26900c22e9a07ec5ef01f92ec605b8bb08d8707c435386c28d8f1b1c1164d9d831e080a6b1c4cd1ac52fc625f8bf0875f0e541d7444787f211cc2234d9b8b2616342864d8189a636026ccc2df0cb9361626b8d848bfb0b342fe86529b2702946c94d9783820bec1034d958b52197a6c9c09f0025364625283c29b1f14ac1984497892e1d1a6c6c19504f5362e5b086549b1312ac1e14d71859a35c43294d878a5e0cba39bc6890e6d36162d3865e9b071cfc3294d818c2219726bfc173049535f61fd8462903b2e1440e4d7b80ba004a08cc3ef023135e6175865d1aef2d4c0a84d7589ae0e546b64d738b5a197a6b8c6c7045d35be39f8b849adb197c37c83d69ad7094415b81e29ad312f42fc86529acf0bbc1034415882a12d26b2c2e51ac7184c32e4d61819a081a6afc55919c91b3e36787468de31d1437883ae9abb07840e285989ab7) (q (ReplayFast.packedGroup 6 0x7f44574229924e15140a1814111d61c4c46483c5087a0ce409886ed04aa1aec63f4221924e088407288af00ba016c475871311910886023806f0d160f2c60488af00b6223a0f5c90f1236021c4858133007e01a4489838b03d6251c44b8017079223fc48f89270bb2152c66141eb921e246c00a8087121604cc023803f0a4201a40a284a1077602cc60e81cf03be037c471806f11fe1a343458927177a30242a6816f09fa1474686833912462324418843d0bce247c0f58577182a06ca099c359121d021e110834b0266017c03188c9002a33244758045007e246c4c3891f1ba21ae43498087128e225c00b806a810f327c0438906844304cc02f88af0566005466482bd040223ac022803f0a9e246c11488971a560882114c1330566005466482bd00be08044758045007e153c48d84a100e21a2c2e28dd104432be448f41339b9a00560038003006a241c00a808786ca243a00ac007000600c445d803311c600d44838015007e08844858133034e240c62e80871226010c62a88c88267001c0018015007e246c475890f0266247c696862d115d04ce00380030a4204ca110c007000600c445d803311c600d44838015123600fc2908047010e240c0d38133123e26140a4c3d1115d021e0438c570d5d04f60768ac8826715dc2ec81098b3202ac2cd40878a3e349a01fc91b078e00fc1a5823b1ba500fe48b890f078e1084340803f000e00d42ce8033006204f40a088e3120e1a5c45d862d115e01040378cd90d1a244c5c88bbd18020c740b8813307420e8c204822904420424464877d0cf2021c0a4462d81da0504564459d8282037c0728ac9115d00fe34083c712361c842ce803f0eea01ba01fc143028a00fc009459d9236051406f80ad0b3a2e3431647758d1a2e4431647218842332434083c7028a02cc60e81cf01be1c845ee86af0d2601bc022804101da22b2390c91b028a02cc0ef88e28d030f1c250891a88430f1c48d81451216011c29e8421094201bc346869317222ef438f859d0c5a02cc01a80310d2e241c45d8565063a34442e4840718d2248a316c39f0776243c60089068b3b246c0e781df17ba238a250c1450941108648d814501be108400a801d015e0eec483442181be246c0a28421015e02b41cf83bb121e073c0ef89071802238c371868117b9108601a89070a7a243c21083e919c5128600a801d0036241c47183bb03be02ca1e3c0030942017447584a1078e333c64389171baa20c4001803f0a7e251c02e805b11b623ec63d859d12650f1e390891b0aee000c250805b00ba333c3ba83c70c5a256447c88d90e2633dc4c0462d999e12843ba800300b600fc00389470c5a1ae434986eb00de226c00b8019113a224c4488c3f0a7a29f4451462d999e12843908775078e246c2bb800300b6017467b862d11e2234462d895e8c5b000c250805b00ba00fc4a3862d002e01bc3458c09111f232462c8926878f000c02e803f03da22544ac88f1111e0f1a44ac003007e251c44a88a511f2005c2a48d28912b000c01f888f078e23aa447c003007e251c35c86931baa01ba3bacc0712d20d7c4a847218bb6246a316c8a511262254453835f0e251286667890b0e42333c001803f128e245c1af8c21111e005c037868d0d161a4c5c88c090e3e22bc001806107960f44469853d007e0ce421e8c590942061c3ba891b127e25b44b8857718be25bc31e8cb5125912860c387750a7a246c2898ce306360c742e4839f080e12840cf862c89431dd448d863d094118b62e4862c911f223c1e5889e984330846eac017112d30861af853d000600fc4a3806f0d16302419c843d0b8a01a4033814111d6308463f48ab8a260c6a390cccf00060af4159890b0e4206441004721800601a40db8199128e333c48b8c73123615dc2e085c90e4222ac5374dd3922e0dac4834dd18a8606240f788ae999f0acc001805f057a01941008063123623ac4578917112e2324487853f002e0dc46968ccf123e1a3434586930aee15545c885c50e3e337c62d8907124e317c49185110aca172433085be973b2e7432a48f5862619c203cc0791aa11fb622087d70fda095c1aa88f49b3f001c01480029aa303c40014c73921e31cc4574cf78aa61702151c00300a601640a5c90f115e0f2c48541498292052c151410b8a3a08ac0854ccb857a0aac0a280af016200cc0f14cc9828605140328012996b09ac631459d82821672036c34b00d9322626d8150980f0d646ea495b80ba037247dc95b11b623ec603897696b32d641824c87922e0d7c4854c73879a0f2c4ad4c3f828631ca61cc14102c92d161ae8b44980f110437249478006225c4a388af01c6243a4a3c053180e21ea4a1c46519fd24ee49d8c3906a20d9c4aa493b9276251c1ad8942987325641a78974981b0c4c0b24c03971a0c6a5e2c3791a9929fe2bb8c889407050c0a2802f002522ae1e588aa930b0af415989849313176466149878a42176460149858406374a44dc017003a226a49bc14102cd23fe0238c0d19211c860238720903f176c2a98cc28eeb1dd42ab855311fd1dd64c3855b11f51a6e02383388c5b24cc66189368c13050c01b8112894312844c28cc3131112862948ccb192e261a04ec5771829000e04e89170c12000c32089028007182404e891702860504001813104da18d449340039b9a) (ReplayFast.packedGroup 6 0x184c3944ddd8652043c5d047ef8ffe11f43f74985930a1f92105c5530416004a6edc33b071d18ae28585070c55376624283fb1baf0c7c5d04dd58a52166a0c1c183049d374e2ad862a9ba301841024d918cc236426d0c52d1239367e27186649aef197c17584db1aed36560c98204990b193c6424d9183ea09f26c6c3fb090a131418f84309aff141c2cd41298252048c009425d85ca136c250825d029d243e326890e9a7f00c4019824e980f00c46034c03980605c25e3c4c5178d277e0478d3e81c7038c4ef80e101ca27a26bdc8fb010535e62f38b790c051b3e17e812d0d9d35d620184b49ae70b241834b5d89b60bac5ab8b5116b935b61248531049935ae031813698f70bd463d4aeb9b82056a361c1bf0d851a8e57586a29ab30b3c6b44d57836a06ec02b819c9aa70b7c1834d51821a09326a1c4e502b531ce1088c729a7713141de4d2b89ca04b40ad4d298ab2189a361c5ab0d85349e2ad862699cf152c6734d1187be35d2687c4d71ad932d60298057040105fe16a817f19692e3617584db171a197a686c3511379320e1758c829a13084413d48fb80aa23ea4efc99313be039c50540e39326263407189a499f715a42864ce78a9a1992619cbf91866079a66cc2b703c1333e2a6862681730b9c05c4235846a0b0a661cc5b1983015409b4cb580520782641c1c104022e0405b85a519063222655cabd1572172c55d4c9f837606d402b8c2c990f009c69d40b98b5202e4641cb530cbd31ee0948d8c981f0bec60748ad915a1d220c0c593030131ce096827e98cf07140f1495f89ce0bf44af4c5b842603ec1244c598596194a62bc6210cc9311626b865c987f064c1014c218b762f82607c5bb0b7224ea603c179049125be17d85bb0406156c46d495f92de257c46d4bdd8b4a183446d4bcd89ae35ca5d8c33d08cd2e365a9814e96bb12846ac814e95f3197c5d88c88893312646c84aed8c9e071416140b989b602e2418c5f510612bae39f86549593050c1098b6292ab03444aa46cf8c4209fa1d7cbf10d9e0eba53ec05d01ad262626384b4930f180c1264985851a1f624c0c2b7040523c626288f0875f12fc2c483ae92e30b5415b823503c125be6668bad00ba09924b6c5011955257e63b8bad00c2056a4acc2b70552092a4aac0cf0025254610a85f2927f084c009493b96c6085428646c397ea0b9c36148d38c3e234a499c19101a20812496c38d19820e3a105c1c70415249e17d864b0c3e1864491ca630585247e0198c4290930b6c424491782e606da424c2d91091244e0448b6a921f085416140b981720542192c3250c0214d2485c5050a0218aa483c061175907a60f4890700be0e3a483c05303d1240e01a833291ff004409b48fb80a6099247cc335071123c618f83bc91d7023c0e648e384620b0a46dc4e705fa199246cc5bb0a19234e30c850c875f02641ef83ae91a3071469848c985b21a6245dc5710bc122be26a81508e8316e469842a185962fc43a08749054222b63448306914f047426a814e914b0b540b98d6a914712ac1de489f8b0a368244ec17b0375226e0e08b4e81d301a4074489784222f3244ac1730375060616a81810382078a449c5b10b6a1432114c351045122461748d94911f135c5ae406b803201aa43dc4db1af120c616a8d7e809f013c68647ed804e339a250c4db09411de60288d528bfb12f42fe477586d2320a390c5551a851aae01c8d0e8d372bb431786370c6a2baa34bc3851a110d1e03283468d0300ec622467985d62d5c5a884db0942053c306862d823611922cec2fb0b76064c5c0451d978208ec0f044fd8e921a245f944a185d61972210c18f15c910261e3850d0c9a08545b143c7832616d45c042b185620a940f143c589de2f9432e43a385e6355a153c2b7054e05cc0f143a18406081c0448d7a85470b2c6b4426780ba30b2132c2fd19f508ae1d883b7096908a600e85130a7a01c4346868b1722302418e84730d350886133829f04c907ae1c28cd28297009c28f831c8293113c31441338a52319a03cc007068900fe6078188802b005443d803f00ee354201fcd9f123600fc1a5813300f2000a099c07b007d01e660e83bb026500fe03c84a9095e0524001894700b20154231803f122e242c4648913029611043bc414b921e0d5c1b68954807f0524001891b130e016401f41499b3e01e448d823b0292373402c8053026624ec2a58c728267246c11081328293246c6cf823b0292052c041416f8a3e05ba0a5cd9f1236088403c8059127604ca0a4c07909520acc15c84af035206c4672814900aa118c13d890b1192240c3f689128293367c04140878a3e009c0a44079810e01e402c837d03d501e6043807903d6014c0a541eb994a000a03cc0870706367c0f58079045108860a282208453246c0a282a30443077c05641eb85460d2c078813282df009c0b7413391c6241c0138132829334441158d1c810f005443d403f9216247c0298148802b246c01f8521010e247c2a580150d5504ce48d8145015e02b41cf81cf03be238c28f816e810f021c4184015921e0054043890b026600fc0f58381120e0074114854d04423732114c03f010e08a41d08989123505be18d8b8d02dd08a60438229074320c448f4229810e242c023891b026607ac487803f0702241c00e8221045215dc2ec83cb0b82)))) (q (q (ReplayFast.packedGroup 6 0x14cc32686dc909f153c0dc484b910224c2423c8510b4e213a389c71f0d2616a236ec4230c0516a61b58cd684b30aec15a827b010a129c25681b90d5622cc29b85690ad6152c2a7846b04b2223449c890111be25845a2888112f9096615f82b504060aec13d8905121a212c36e825910ca231a12cc64b04b21c4c4358869108e16a446e484b857e0ad4101864b1096231c47e825b088a211c43785a910d9212e45a88ca908f211c308884a916b0964325844510de21b462786390b4e230439189788dbb220436e48b3810a06e4450c527110f193c326850c9103192c27d866e90ff23bc466892b0e2624e236ec6dd110e255c1a989448dbb1b7443f835d12791b761a7836911011aae326864b199d02160d081ab0dba0d2c6a98e8f010a357c749834b05063a5c69e82831d2e109447982bb056a09ec3258629087a23b448288bd189e232a33fc4270c0502166a986dd0356021433f8e970e861aac49c863d13151aae31b862f126919fe7488e9512ad021674786dd0696129c25689431d1e354c36e81ab034201641a5802d0c9e0afc25882b50c960aec2568ca5010603bc1008095002603d408286ab010a3a34459408586c6235447b892f114222d402689fd0042021433f48b3928222cc1e6894a8d5714cc3554e8f8dba0d2c7478e9908a2355274cc9150dba354c1b689109d2b18d432089389d1f354c36e81ab1d263a3c2298e949d2f3a5c1ab836312793a5e4a9835112813a56486835712e618dc4974e8f9d1e3a4e4868e9186b60d5c4b34e8f869631c26a9c1af12311d36029874c8dbb06bc48c86dd035606846a94e8d8aaa171a745c6370c6a24c26a9c5c511da354c4824e8992420f244884d5393fa232c32586371252190448a828308a624346a986288dbb06ac0d786dd1232241431e89250a6218dc4948641122a1d0c4848b950a26101c18e8427004a22f2743c5cf121a15544904e858c9e1934299850c91e714f429f88f2929b144c288894c9d0714bc5ad43eb87d616145ce429d8a96155c0db403f8a7e00fa0f8c2db060e0a740f846c381861b0a740c2cf0b0e2e72607c64b181d36ae26784bb1c4d2da61468b689aa7095463f4c198a923062269c2df09a636ac6a9449d895612742184e7f89ba35f273ec0f1078139ee26284309bc3003c6f04c59815207925adc4c109062d6a322c64518b139e616585871b1635ca73bc611165d39d617f8e309ce7153c1a04e7185d636026f5c2c71bd539be264847509dd397e17483c499db397c1b5835f15250a5614a8cec8453011c114474183921d025e6c2e9179937e610d8df88e43018c39042ab857a00542c182ab03cd368e00d8a6e973b12ec5ce484580c6368a172c2e5108937de0a18df697cf13345f384ee9c570b7c16d82d9109526de4db836313a12a165068e2b150939b616786529cd700440894e4d8a4a3932734c52f0665399e10a85ff0be53996006800701591a8635084f09cc715742864e61806a0cba481c3bb120516060e585809cbf2a641a98aa29cbb26a44d083511345396e255849d0869396626682df17dd03fe07f81129caf35041c64e5585be2fa2729cb990371344e1ff8d1282770ffc09d4e3d842a38f2728c36b15f9393e089824e9c9b00d41984d538596354a08fc69f023d1fae2b4819c87e30fb41f887ea9c97148c293824a9c9314941984e4785da0bbc5cc43c5899a0f1201ec1790079391660380b29c87029c0094d138426344a720c2dd060d38fe300824a9c7b17fc60d441f8c02094220ac41f082935462ff8d509c77100430b84649c732c44593835f138d240e2958902855f0abc15282509c6f084c1284dfd85ee18646fe46a18d42053a71ac47b0f19238e23a847b0ff908e611c88e29c670adc15482509c6313a40b54e2f927e0b0a716c6f309e138ae0f78abc9c5314242808602957711ec3d048ad859622b462c469985460b2c34c49eb957627ac0e88a709c4f13c435081509adb09342f389879ada261a712c6f309e51d7e146875e91ff003447f4e1f8282387c0ad4e2380c2118a117c5f5045d2e0e2908b829c4314c43024e1f9c320b0a70ec5210369386e13682989c3309cc70c4d918012364270cc1011c2f17bc10e43d789ae02f41eb4e1589ca31825aec2f316b9384e16586549c23100425a4e0f8806041415d84b49c1b15642f643d78b5a0f5a32bc2cd0cad382e280852d1aad31ae2848c6a845f041c1174263841e0b645b48dc704c538060ba8e009c1305dc0da4e078ada33ea702c0910739380e008800f01ad17ae2f586049c0302ac0f04dff8be2100c10e4dfd843209f2641c18f05e6320a6fdc18f05e62e026fcc4050be50986107828904c137de326821b05852be65ab8b5115f137d60058c1e845b083c144822c9be70b3444f43d7872a0f7c1eb4df182ea02ac0f24def805202ba6f6c2df1bd70a3c1824de98da22d446c04de78bce189a62bc2f718ad36b62a7850c9b23001c06b4d2b85ea34aa4c0c18f0746081415b8d90829b053408d8dad084219844c049df83ee277a676c18f19da36b40a983a296bb2d5c5a88b5d056e2be26f2c3270a692da616c830495f30bac57c48a785c6229a180c5010c0908b61808b690459378e29186049b0b0b7c6c248d98b7223626f0c007022500de12680370495377e26d82eb029d32261758c888e53) (q (ReplayFast.packedGroup 6 0x1aac08e8c93022239940b28167073e392c0e788550cda32e40c686b302de13fc4a5411d856a129c0ad82bb04f6021408e8537119a231411188b88a6f021448285371a3222fc11188e68a6f021447482231185047604282bb055a092415a827b023a24e449888ef119a110c12f8858823b14dc3e2879b023a1f2229bc8d70c72237a12cc4a718e213ec3558dbe807f183c423803f010a06da01fc53704b2211c30785bf0dba0214476891111ca2484458884b0a2a07bc025803e8dbb03bc029808511da2444472853f109622f4041871d005e00a45c8890919be226229bc847123109664238919108e0964488836d122909664888c4f06c6096448489290a6e193429786dc8b7f246448885bf06da23722dfc91911da19342df890d0e9621ac21e8cd110be21823a5c9190c9a192c12a874b125218d446ec85f122916fe04288e511da14fc32782bf0c9a0ad43258d4d0aaa080445885bf0096172442f88bd122a1c6c31a85c5125223740c5460f908e246442f89150c6a183c4944c4f9232304e4888357121923d65d382930c0d21e62ab81fd0b8d215604282bf055a078411d8972908f069c32782bf056a192c42388550a9e35342ee82010b7d215642f81b1010a2454476891111ca248443e854306de006c69688b100be2efc42a8cbb125218c4492852310c9215604288e50036011425384ad08ca1aac12a8c1300e1214e2b68864908f217c32588470bba23d2423cc4f0c96129c15f8921056a080c256846118de218442388530b4e2152423c5ad0b5621e227fc4ff108d31be327864d1c0d313e25384ad0d561894136885f08c51896326864b0a9a189241ac8410c2620d2620c059194919fe042864d055a0aec291867f1bc530660158c0486170f9c1854c1187f6120c2184ba583ce078c0448ba498170bc46cf49f7856e0aa412449ef8142390a1d5c52d01390ea64fb83a913e20e944f743a987520eac57e49f7965227dc1d38b0896a72f345a98bf497cf0a1c5ae4be5819a0be45d14b7585f23582502c2ed14092d161488bd2954b0bbc5c04a4f88f636ea275c4eb1ac52816148869c93fb0c4c0dd49f583a22ac24f3c2e90b5a02f46874973857e25ca4c5c0a9077d260e0668d2a8cff19fc124498181da000a4bec2dd1ae525ee0ae867692f313a433b4973810a078a4b5c2eb17cd259e04282bf055a078a1afc35f1369255e17d89568db31b64182496187b613c24aecd6f0e211b6e14785fb05962e146b88749053e1b6a4abc5b7040d254e5b08dce929f0b7c1638de91bd92536108829105da09ea2fec7110e7e17f2275cbe509d525161f789f492871374230494196ea0a8a463c8c7154124f626e8462926b2a9453681d113cd24ae1778c0a91fb0bdc4c048f79c4a1d1a479c4e309691a8626782e30d41237612a862686d70dac68648d589ca05a2465c71109e5231e5608445149d23061b88513003a0c6c608806e8af715dc2bd820680df0104072837100dd22f628a8564916b33b472e48b3859e161c25d8654915714a462048a9805e2d7a450c4331b0e10d218ec027063921de31c864112e615344b5486f86761182434ce8b1d2a25f2430c90d125210fc48a485f89f621ba42dc4e90cdd2146327854b0c9616f22e1c64f057e0ad432585bd0b86155c10047138aae171a31bc2e909760f12307c64d0c96156c13586268bcb101c08a45378c5e2492288c94f159a0eac45444ff8b5616b443b418d831a13fc4ab834d12cd13fe1b0834f12a5063649e894106aa25120a4c5e504be13fc35d818c810b0524042834b17561c4a042c9110a22052404285310a6d021643481490346021430787130aba0b04742850f123217442b2871d172218dc48447138a22243231bc01d1409183e6d08511029214de48682c18c9e193473140858a2205240cf81a3010a193c32685371d0a183c160897f0a5a1432160c1490346067c28885371d0a0214307853b0a22193c25882c1094e127c4868929123a14b4706460f8a6e193c32689090c1e2274286460f8962127c2c183bd074a246429d860f12ba24d44c5888d0c82113c4bd460f8bf217ec24f864b095a218442f885b0c1e10c4242888d130618f449c4511810a21f40a481a3123205242888e850ab61c4c31e86410c6e25f4428898a9097173c49047138292067c48245118e26242449280470c9a14c42d4868d1722180c20385108e2724240a4819f06be011c114871310952236326864b1119212e29e8ce30c7a1724425488d8ab618920a4c14911d90966326864b04b121b6326864b1a510526042814910f909662ac844f0c490526446814904b20d7c45089250c5e22cc43689288a23144c1b58c8c829305242e2871b111a14fc12c88a111563a1445a8511124922d648883711d0e1592455c259114205242e2871b0d721a4c35a8b91111a2534455837106d62502455c9090a7e1594022801d115601bc1f7891082930964446853f008a062c12a864d0c962284492862f0c7624a448a8627029222cc48648a18c9a2282459c62f1252154c74448a184823882446c259035a2462437c313186109660428259037121b6326864b0c4a189c21e825510d5096612c84a7056a0aec256852710ca22842b4854d04fa21b4325866f0ce2058409a486d91021182435cc6f183121a6042887c90cb193c3268dac90a3) (ReplayFast.packedGroup 6 0x2fba323c24305310a76149829c8c8b0b2c46486528c4b12f42fc84730c89168625d857785960a3c4a98b848acf2e3c737440b88f6102a257c73f1b5107be0f78a8289530e2c0d88388891b114c24644a78bba236a217c3050e6e191a213c4cf059e0faa20ac363170d1026368849119e50ef60ba81b2857f16dc33242a78a9e1ce214ec18f17a5042616882bf02120ae40b98248827b12a4257846109f624da08fc3e507ce1db208ec4e907ca351c3fc4109823a0bbc5b182a717120bbc15f81df049e14a4084858d0811042617782d1057e2e240ef824f0382243c294811d053a13a404e810915920e84055817f0c06101c01a83bd01da2d940e785990cde141c2bc88951a6e0d2c09e814711b6054c0ac862b082a10f4213842f14de1fb451e811f1369109e213842f988e1d5a213ca6f14b6294c5168c5d14a9042607681df049e14a456485770bb604244aa8166813b081c04e8200853b0bbc08e8b63054e2e2417781c105a2047415f8ac903be093c2948427014602ac2c78e2f074224ec65a829c884f0afc5c481df049e14a421382ef023a2d9417f85990af602dc3c8866b0e161e143ca861310f5109e3368790882f0f945ce43bd9856017455242bf8382047416882ef057e25c415582c2857f070415f83a982e62d3a15fc2bf05de0704018811d15920e842ed8b7305de0afc290811d159200c40e083a90742198454843a983820bbc15f85970a4204742c1801500622b241d085db09f6044c44a80f11bde059c046866f09ce105a15fc2ef023a160c00a81c105a2243c0188ac90742077c2bb893b182a152c0da411d85a20aec3268085049604744b985290c060b4415d808504920bbc15f811d03c2301c12589730a5200fc327864d084e10bc08683a10a1a10b42a58388823b159c16882bb010a0924125864f057e12c432682ef094e13ec3368dd5077a180c087842f021a34ec36e811d102e1dc4408850d07de0ea443b892e877b193c15d82d1010a092c253866d1baa0924258849f0a5e18041de8625023a1dfa253c64b0cde0b4415d80850492092c32684a70056043c3018e4b0375129e17782d10ace0aec04282490496193425385a1021a03ec0b3860302b6392c29481b503fa17822d0c2ef0ace0afc2d081670dfe19fe4aa82068b430b4415d80850492092c30081128acf0b4415d80850492092c177803f0c9e1934325816302ba19fc355810f085e043433786cd0b421bfc2f085670a191bfe042864f0c9a30542ee81b48dbb034c1d08c150401168632782bf0962127c2d085db07420efa366c085057e25cc0f085db07411aae168816302ba19fc15d808504961934301467f85760214124824b0962127c325852f1c961804294866f12e60ef42f086250b4a04743db88131016205440884b705d60f6c5f446259c8a301c735460f801a001c057414f96b2053a2e1c4c1063e2e4c24484ab086516fe2918b948a6f100c092846489db187430b850c88df0b2c6c58306882711bc1fc84ed0dfe104a1d5c1c104022dbc1d581e08a232d5c5fa41d983b2077416144ff8a9a17bc286431d8a3e103418e443180be0d0a216c5770aaa1432212c2cb1c81102e25b84ee856b137421642ad8af209f6046839c84b30d14283839c823f010c07b811f04b1095e12b8a2b07962c7a12bc3c9079a287a112c0590d99088e2128bd0807f00fc11240d3806234e201fcbab044600fc327864b0e2500fe01f80d30ac202140dd80d304ae09f402b888108da021415f82ad056a192c27d8ca51862123c0f0840b01de057410385a50bb6047441f8841105612ec4b5440b857e0ab404281e100ae193c258864d093e192c2568caf0106064c0c7802f0a1a189c1df84390a52047441a8511107909f65d58c1284b700bc1964257844a2eac12b42598036326a12bc03f01a6089432684a70c9612b45b38868844b00fc04280d30ac206d20b7c64d093e12b430285a30a5e10ca069c9190c9e1934069816f1c0e22020b7c03f095a193412b8de3093e08942928431122a2494488816f121221f4205836f10b90896042864f0c9a089212bc0850c9e193415682bb1c96089628685510365063632785210b3105be042890511ca0894492411d810a239444c81d11239034e48c81a9007e034c08e82b50c960aec0b7827d0c1a32ec312812d04ae177465c85c30a4a02dc0c6880d10f61fca12bc0d3007e04740b782bb056a09f465d82239d1224320b7c055094e12b4355816f186234d42308135026e0574005808282df1aac02a864f0c9a129c32584ad02de002c629813702c21184429867082df015404181631c0e19c208ec11d010a12c4156849f057612b427d88810cfe123c2ef824b07861a5c21c802b0c0d034e01f84a7056a0aec25680d318e206a413d86ab19a611aa069c03f094e0ad415d84ad01a61aac312827b1756118a069c1a9095a129c2328cfd007e034c02980ef010600ac017808505760ad413f818d104621fc0b78a4911c105be0b7825704b624020b7c8d71172317446740d3894e12b4232803f023a33f406985250ada06340b740d399fa12c415f82ad010a0784327864d093e034c1e18697031a33ec0b7c2bf056a080432585c309fe248208ec085057e0ab425382b50c960aec256802901e206a4041800d001e016402a805304f608040ad825908c6))) (q (ReplayFast.packedGroup 6 0x2ec5ffc11f155902ee55d83e7017504ce68784e9017a33c467d893700fe0f9c718830d19020b4c62781670022070c2728c9f035e078c099818d17fe346670f84ad08c1327e64f8ade9a1f02f4678837f09d20f9c7188c811a1e31c205dc0bb1415343e22f8ae69a1b0c341698c4f02ce070c04a84e516d612c470f8ca899e302f40718cf11a030e2c1c780350ade0cca678c4e919e233ee695816699e7049c4064cf1867613a449b8e3101c60c3464082d3173206e40d9856f010a05cc0ba8c0718e213a422e8c50817b0f9c05e4ced89c619ba05ecaad08f202f45054c9783ca079c0b98177056e2d046038104909f213c5ce46dd8c361b72385c70b192d2e760dc8b9d0365338e0dc81b30a4e32e266dcb411749335e23384011849314626380af183a3142669c4e3175a2e647114b8f97162e3c0f14cd1980e11aa667c0110016380c4774cbb89ca059a65ac2c3095a385c2324c9f87120e3c0178e68993734d42304c8d80ba014c0dc4c8b89ca056c095808311de02340714c87810a27f233fcb7d038206e40dd81fd032605d433f82891bee1432640c3131c610eae0e08bc3075633e40ba8df7002531ce17781c105a62e2c296857b0b3131c60b3830d1a851d460a1875098df02ac62ec0a3189f059c18688ee988f35740f24c3182ce054c70a4c2d973230b42334c1b89ca056c0958c1b037206d40ba8082983713946668bab08c11ef60298cda88f31f0423c87bc8a5b079c29681e0982725442c74c119bee163a256c4ad1bfe0b0a603c4011bfe2bb428646c78ada382232bc6c70cad26d61b9836713692dbe0618b6e968f36cc6cd46cd8d9a2d1a451c49b11452ffe0b9807f1c9d2fbe2ed8ce10c1e079a5f4c10d1bad0f5633083d494fb180453e4bdd87f611840318c6097af17e4456482988fe11ec41443d5851213b21cac4cb072a0f6c1ea490189c624025e9ce2103c92f4619480ab07812d963108b64977f0b2c3274b9d8a4e15ca5c7c033183d2e260a18d74970f10042c74a5394a6028c009477b87ca0f6c3bd46ab8c9607043554b839b2207a41c5475f8ebe1d825c0caed09d92dce28085050a0608745ff4b6f899e389a5b2cb6508cd2d9e0e281e696cb236c6a6826496c7086c6d247c78afa38123e2c7c50f8e1f423e2c7c70f8904be097812700251f1614787c496b316342c984ed1697176c46d476587b61d925a4c49b1a49163e2cb858f0a19294e5298012968b188c1b5c61b0a190d7e311855e83d30ccc6a085250a5607a211ac08504690ba66d7836b06be2bea172c2df05d20b92575c12b1b822d0404a486985f221a22fec4cb0bf9096612c84b495d315ac0ce81b2952337141444a7d864e39ea529cb4119f129265d58d4d170128f62748672900311ec40045fd89761fec3e7880107da17f42784a2d863e12241c5410182020802515c2890a1900160908c4d000927d60818d6a93d30bcc6ce45ef84ee17bc6e949e78a0a33c24b9c5d517ba190a4b8c32307810c2e4ae830a92d712ec2788b8f17e1254e25e8e1292a319345eb418185f205042ca82d503820604690890f12ce02ac4498ac90cfd252e16a88a502e6043c61149398a42232237cc3d70df22f322c3c2cf0b0d0fae16683ea90c30f9c430414d831e23f405b814c91230b7c5a588908203040449c42c985be0b245a58bcc881735a45c7840a9273018409b49319126081a497c3e51d0124a617383e5018636aa12ec2eb027e2d5c5a8825d0d9524961658d6516922da2490c3231b6d247626289ef06523402488c5591221246627688e6922b2414286491186922f8c486c05f04c9242610c88d8806f00dc094490588022542472c8db07f6139c13288e508c9240631082be91df139457548ed863e12741df48e984ca21f402f809112aa035a473c4e307f60bf46e088db02b63854472c46b090a3532470c2fd0c4231ca46fc2bf0ced237637c83d891af0b2c5b448d18192031400945678976159c5c248cf8cbe0f3464448cd872e1432464cce70ae520ae26e882a918b0d041a18501000e0cba461c5590c1522fe196832b000e348a45ec02f00b2020a45cc28d0d3122c627a850c91330b2c6e7487f96ae1a9c36887531b9e18e46cc487d89ca35f243dc2d115d121de2ac822490d705dc2b681ba90d325540ad486190aa124c4f3485f82e6327a3e3c28d05161f1a42ec05f177d21660fe808914f9052e013814a90ab0ba41f385ad17d1214e189810890970b2472c4847819a0812420c5f31836126c25583c31a81147e29485790a19052e0a5851f1a3920fe0268c8081ef008c07b45d389ba0d222c3c5870ba51bce3798b468ba70f9425d85d2907b162425f846e906b17ec456482b87f6120c2324817837200b40da481584ea09bc16148118aae07f4645480d842e3692405c43d194503de07b810a8dbf00741b486de8ff3076c0eb82768fe7002c003813688130b746b984091cf10b1e4fa89e884c70b1c131422d858e08b20ecc08503b10dae1b1836a8bb317645c142b589060ad229bc4e50a6d0afe17d82be8f930bb45a2474b8982304239bc0310c0d0ab61da82ac8513163c468420b8ab6082a131c28904c508b616c822c8e27147c6434261858e0982385c5211c151bfe10a8d508473021411c46dd843217ca36cc6d909dd1b36288870e8d570bec161464f8996) (q (ReplayFast.packedGroup 6 0x17605d8e31190213a405e82d3126e04f42ca89671be207a41de816700ba15c4646889519b60454406405d85a604f42ca8967126e07a41de8df110d6380c66d805d191a31ec6718281051213fa0f4c13d03d2123c2b88cc718ee06e20f4c731027a16546f8866905a603642728e0319b6017c64681cf88ce118c2b4818d8802189a09ec0d9027a0b4c0b7ce030cde04b42728c570c421b3c14082b700ba20445d2413d81b205bc3988937061a0b4c0c6844d0cde139418682d312be04f40d9856b0ade05cc1ea8cd0831b19bc272895f037206cc2b5856f02e6301c1ea846482df123c0b740bd839e02ec718830d19020b4c2748937017a21ac2b88c8d13fa06e4042818d077a065c0e289510586366c10b8ba4831b38c40e780bd0ae232040dc8b990b3102f627481cf017638c464080bd01b224dc18682d309ca04b46c88c1f03d222041d4856b0ade07140f38a7f03190ea6646859901ae1124048898883d336447018b8303d2017c1c88b410ade2e944a8842d031b315c33740bd817603647188c81039e2d1c05d873109d224dc18682d309ca307c7018113017a11342cc856b0ade19bc6238173180e11ac70b8b80817b380c5a3830d05a62e0c0f4805f06760e4405e8b41192e06340b98cb4839f00fc05d8c811c6213a449b81cf075221ac16983bd1b220c3460f8e0307af0f5c64681b91682065c5d289511b350f5e2ef8569038a079a1dec05b02a62fe461988150bbe06e21d4ce31039e19a405d8c810fd6307c7018113075205cc4fb8b6a87530fc41de85fd10c211e20e7c4e9091e02ec640816f1776059c5b2866e82df213c398846701fb099c0dc854d173902ee71884e901fa05bc5758e3102de02ec2ca8df101fa13a40e740bb89d233ec0b780fd0176320471884e9007e13141fd82d3126e33b425a839918e2313c60c817517a2380419484390b2e27dc5bd86050a12355a1afc3fb0866317404141c386760d7a0b7c3a902dd0666310866e82df38c42748c71017613a47188c8101fa06640b7848508da19a4169805518323014652817503c20fc44fb84f30e1e1c4437a873f09760f5c40d416f997631c41fd85eb0ae21c4c03f8937061a0b4c0b38c4f024a070c303816f0e151c4e0b9885f036a2e64230416f82de352a385c57107f610d421b849f06f2346442f84608bd70c340e783fb02ea00a40b381e50bbe306a219c02f005610ca0ccc0fd017638c41868c8105a613a433784e3183a0f9c0cc8485039f301463841998cde1c2c63882d3061a19bc2718c1d18ba020c1a5893707f6334c32585eb08c231b40cc8c930e6e02340b9841b14de1c4c50c4199869624dc203830d05a6073c0b38c4f033202340b9824f083229bc3f68a1994322bec1e88b028bd70dfc1bc81b502e605dc0eb8737058617ac21b470b89c60b4c1868c1d18e2138c62e80831a1a0b4c19d845f18161c2c5b385c098bb015402c8d7c983b00a40038175175a079470e8c4681fb03f42748e3118de038a07ec4e919f603f21d4c4e919f503f605d8e31190213a41d4848501fa15c40dc8b99071d03f65a3830d05a6038c60e848507f619bc32584e319a606e40d9856f02e6075c16185eb120e35f46308c8f01fa10da483c3fb0e6e386421b8c8f08c10ea671884e918e238c40718c81120e1fac60e886b065e19a401f80bb061a0b4c05781c30586317444a85df075131761f887370bd610dc23684f30e1e1bd43c083d78f160f5c3ca47eb800e05d44fe87eb0365241e718830d190213a463889070cdd308e2728c8b0969241e27189070372339c5ce4b47800e05d405e481b970a206a0e2c2b7038a0dac13f46dd88021b720ccc4e503312ba66668462833304945a08d18817b2ba44fe40bb9c6213a405d8b47017904f6271830d05a627f40dc889502ee2eb41ea8199027a3342427cb99109d2d1e2478c6f01c62bae03d807f14a60044627444d86f6113242bc2e90e22207639f881c90ab2eac42740bd89d233ec05e4843850209fc0d08cd8817b13a471880bd18e111361be8e52817b02ec274848f017a15c4718866908da3204169844d089611442cc807f10aa31e462882bb010a09244214855817613a42478e31017a15c4228859900fe19a42368c4f03862dac421c3e7077b13cc388873f1b52210a05ec4e919f613a47188c71017a02ec44084e9089a112c1de802918a10ef62748c81017602f40b3844b089a22041de484389761f3c6dd88570df2210a2ccce5713f90ef63378c5112be0ef205ec4e91c6231c405d84e9091e38c4071807f05a6059c627812503862bac0f3852d0736166205dce3109d202ec05e85951be231742ca8df105a6079c0e18c4e817b13a467d80bd1c6202ec64084e918e238c442a802905a613a402a80830ae2059c2728b470712240c6a08c22968f0cec22b8d57010a314242ac8550ae2394c680485587e220a455640bd9c62251c07180bb061a320416980bd00f601fc42a8b47056e2d04093827f04f6186c31181a11b3607925a3c1e103ce25446a08b4690ab38c42748c711c62038c05e807f017615c44a3830d19020b4c27481671a1a313c092833b0386355c0f38b6b03b23524099480187ce2ab2099c3e715bd02f671880bb097619a41f88aad1002215423c40bb9c6213a40998c6f026602f4718830d01c601ec03f8a53199e) (ReplayFast.packedGroup 6 0x536178814c875f330c0d9419b83362a921cdc6d11ae50a0616f82dd105905f62578710814b1e2c052828102f907a61d7876082fb029401981e8814b0f6c1cd80a509d225ea052c39b014a0be40668d43025604940ae8d2b09d205f408d84b90f0e107c0f4c1e90efd107e0e08ba31b2608042d28b6b030e39543e782610fb905f627282bf0c3a185c2db89010cd20be40a080cd16ea09946de82b70552072453184591b820e742b6817d00fa06640dd84c70532043c20f458d828234ac096858785da07cc4a6458182f206ea25bc7c7096e0e7227fc08101e50e6e3be839b12f2047426784ff014a214c26787930a3b0fac3c1439b873619a450344ff92d61dfa1cdca07014a1e54267839b07b625aa1cdc77f05de133c0e08af90e1e0e6a275c5b51b2912de0e48202895b031c0658012892b032c0c8820488f316ac2c3444d9712004a1f9c3f311ee22ca205c12d14090296052878a87db0b3c205428187da1d92052c3db089a029404c84b9050102960528756889b113405280330f51113605287571b4e00cc3bf42bb88f61eca052c2bb014a05743be42bb85761e0221ccbf10f2d107655981ef83de282a0c1c601021e060a20acae908c109de04f82768827050c70743f1898a23b21ebc0850ff10e6e25c8960829313241cd404d809a0522122c3e70ef508d6122823487ab132c49742ed85da21ea1e3c0330f1d0ef61bc88bc853b0bcc14e43ab80b61cea1d4c51308290e6e25b8412829f0b740a741498a8e0522085c02302150ba625d82cb0db102963c583db01490aee25c82e716dd0a064b58bf10b12125437840a5814a1efc3c382db09762efa052c7870f020b6c16584b90c9d027e17e80a5013e03b4477427796b2079210ec4cd09d507a6265896a83c70e6c2c041df836a33d40dc41c5890a31820c6c54f08c105de016817682ff1a6c59d403380661d5a0bbc02b13ee05fa099ca0d01ca269a05dc18d08cd01761768950806700cc718805d09d202ec0f48b8b03820b4c0f18c6f0cde04cc0fe81a3198d04ce0198e3100ba070427480bb03d20bbc1698b8b015631bc0b389551bee19bc5528b7d112500ce02e8033031e38c402e8033038a070416982ef12a204cc1898aa50d8e224a0bac19b01f904ce05d885a806713a40b38e3100ba02ec27480331856033c099866f0b2616342ef81751bde077c4fe417585de07041698bc302ea25546fb83c70a1904ce0e082d3171d00ce71882d300ba070405d84e9006619bc2ed8b8e806738c427282d300ba07140e082ef0626042425680bb09d224ac0ad8557024a05dc15d821d1a9214145bb85db0bba2e2c0f1803318a209dc242813284ef38c402e892b05a607042ed81e303422e2c01984bb0bba13940e282ef17de0fc41978d1905d211b440e88ca82ef0bbc0e082d3190a0b0c2de85db12cd02ee718805d09d2138c0bb84e902ce38c416984e9126e01740e082ef0626042425680bb09c609dc0a9828118162df41ea428189c61984235846514920df41bd867e84ef0bbc1698c2b18de056c09583aa817738c4271805d09d202ec0bbcc570c420c4c0b38d2b025a07f414040bb89d2059c71882d300ba07140e082ef0626042425686ab0cd20f9c27480bb04ee033c0a98177090a131c0cc839d0a1615e410e8df5171505de16981c503820bbc08484ad0d5619a427184650c2e198470b8aa50016307c5e1817703462b7a13bc1c105a60bbc08484ad0d56138c6158c7302b62fac09281991a92131c242890715bd02ee71884bb00ba070416981c505de0c4c08484ad0d560f9c27484e3017629240a984631b7e11b43308e1709e62a940058711183e35ec5c58bc30a3a068c174881c817738c425d805d038225bc16981c505de0c4c08484ad0cd20f9c27484e30c9630ac4958c7302b62eac05d860f024a3464263841d194a2dcc236857310ae13ca0f4c5950cdd071600a89470b06332a0ccc64b11e505de6ad8bd282df138c62b413d880208aa05ec50516f102ee2728c23096a002401982ad18ce0e7202ec0bb01b213a449b80bb00ba014c718830d19020b4c0a9813d017a1ef403f8e0301ae2d0466d808912a2366c3118842827b02ec71884e919020b4c0b780bc81fb188c14040bd8176054c27284e9126e01740298e31061a320416987bd00fe380c06b8b4119b602240f08b6b095a076470b8465089a11aa02ec0bb01b213a47188c810176017405e893705a6054c07e84850ae230c464689fd0372380c6c88b41010a09dc61640fd8176054c71884e5190213a402e80bd10d619a449b83fb05a603f42628595152237c47018cdb00be35f46df846d0c1a2d141f384f30e1e2d443ca84cd0cb6358c2d687b881fb02ec0a98e31190213a402e80bd10d624dc18682d301fa380c6c88c1f07ad03f671884e9190202ec02e80bd0976054c272866907e203f46be8dbf08da1834279870f16a21e5472f8d630f7103f602f8b99176e06e205ec0fd01b20fec16984e502a602f42428d8d1862118c2f385591c06364402f858f19b502f605e819910aa36fa07ec0d9126e0fec18682d309ca054c07e848508c630c402f8e031b22336c5a08c1f03c22dac04281d9022222ac70b843706ee04f207ec15309ca02f40cc80fc827b054c18682d313fa06e40bb8197038a09dc07ec8e50cdd02f642780fd1b7d))))) (q (q (q (ReplayFast.packedGroup 6 0x123c1a2896314462c441e783d10cfa2cac1fb85dd08c2077c31381f5121d05d62658aad0ae20be46a184e502ba19a4168814108a2112c0ba8383064627f4477808519321bc20bac5711a5600cc17c8141071a01fc47781c71b7a080448785b10bb630540d085350bea12ec27787110e7e39b4352881881a70b441088291081604b42c681750c3635b424f84b11b92034c1e1411f8e26057420f878f078e1c4c10f845909d2123408f84c507f613940a0866f03320e5c14b815311ca344c30e86170d7e255428f825288f70fec0a084c503320e5c23d448d8e260b4410f845909d213cc105866f098a0fec17c8d43028206641cc88ef021e1b641948b97091a18042ff88d911b513ce1e3811f9c6a047c2794237890a376436c873a84170fec17c8d43024a04ac2728141090a08dc6c686d914fa32142ff850d041621ba279c4f30e931c4439f814982921d9c1738d688e8b1cc45d581de8e770434009473781a2033c17c8141037606e40f981791c5d1cc6272846308ce10042018d27102e255205dc0bb08c51c4e20f821f08b238c44bc84e90e260aa63398251819a139c13c89570b6e0afc13282b70552081438a855b177209440cf824c8e27033417c8d43025604944f786f101e601f4477470b83820b545fd470192b2080237cc063075d1bc60e38cf88db30fec6ee46cf8f4a0f543cb46cd97ea1df2365c4bb1cdd1b1e26484bb09e11b063ce88a70fa11a964078a4f10250fb63b983ed0ee111663c084590a121a943348b530f291a9635287808ca70b9c32988b30f251a9625d86cd0f2508de6ec82371b1918de698850c8a13026c3be44b997321052257c089002507c63528b570d821b440f844598136281a1f9c4c5063e0fec6c68db314fa17fc6e488b08137026c3c043018a120c0204dc09b0f050ebe48889ff11b50ba6475823881370ba431b809a82ef05ec71f41498efe0fcc3c9409b813638c433483130d8e0f1c16882fd0c96050408f8177042212bc22c84b915da041c2fa88db11a60524300878c82ef00cc4af8173075e06cc13288fb02ee380c06b8b4112251b1e33484788d7f192c5e3861709da0e6430786011a7e02b225cc4b90afe0bb233cc6150eed0f1623a83c481370ba404d863782ba1e1a04dc795013600cc3bf888f0ead026e04d82ff0c6d194e6b487b285d30ba43c1447b86520c9c48c42e98f020ba473a42ff88ea1e3a174c2db05fe0ba4265878f09760b2c23a8bec85d30b6c052847b099619e43c2828d05d111ee236847b0ca61e3223cc77f08f21e4a33fc0c911a227bc4b841238246344a33cc29311c1194e273864b02822f1c1cc839707f629f427688e717ba14dc087891c85ff0bfc51e43c58c220f12327c48b11c62ab2324c0291885190e14687ac8c27298c10143f1863e2fdc1cb83c11baa0fc2307c3c117aa0c9c46645898b1216d62da89b50c0d16d61b0836d06de26e22d6c9c91c720d6c4de4589936e271a2bbc039065d0466004811889a303ec60b44bf8aa61432088c0070221125e0638dbc88df2e244f7444787820f0c19484358732004a04ec2b7042a02721fcc4ed12090e6e32484430c850b9e167877e85430b343c1428187f2125c6b4425d85be25046c040bf89a20a8c38084468173184c3eb4005800a1e4433680b8813718443c740058f2202e400280bf0f0e026c3c541e9898210d204dc1e901361d5c06082df038237ec1d185a5016e34420f4c15f0efa199c3ca84db190607564928784817f1e4405c80bf0f7e1f7c5f986d116a22f3433387fa817f1e4405c80bf03aa1d843dd86670df21fa20eac5ad0cce06fe30787e8817f1e4405c8005017e026c16f84bf115a11bc41a8bd70bea160c3c1894b0f1902fe3c880b9017e001207ccb530f0102fe04d80bf0b69030607c8784817f12fc26d89250aee0b2c3c087830f0a13f414982111062194a002c791017200143c580c10f5e02fc0f440c181821dfa07cc4d71249030605f82a10ead02fe05f87b10cce1fec0af879f09b61f7c14089250fa6134c3fb84dd01821fd41fd84830cf20e6a060c2a30d322f9c39e40bf8f0e1dfc04d82df1079026e3338794800b1e4405c8005017e1ec43ef87bf0cce026a05fc7810efe369c3ab40058f2202e433380050fbe1ec43df809b85921fea002c0b90f22057c33387810efe0b3c2c481bf0c9e1e743f4813f05ce2fc439e874516ae2d4412e86cb0d7e377c6448d8103aa03e406080bf01360012327c2db1079188e46986648c1f2d4c3dd460795fe2c9c1b489c88bfb1d843b7894f0eb917ae2aa85859756081208cc00701b902e63c8878b02321e4c05c859f02c616140588099128a1d5a04cc75701321dfa05cc78b0f262e7c2f58163084a1e0405c87568bd72e7c0e082ef084a2be439e8df310a61e0a212c66b0f29046633b878b0f0e046421287928a23144439e44258596227c21285b582be1df2212c7490d12109208cc78b0f260b2c44f87490d122fcc2da85eb02321e022f5c75705421dfa08cc757059604642d28dfa8b6b161425f846f05b21e122ccc5990f0d16b60af879c89a71844269459985962d32139c273124d164e1498d0884f3139c15f85b7019a211c13c82648aaf0bf40808264898f16dc5f244b999ee17042ab87c8895f0b4c0b9829114c9116616981730522341220fc0a50f1d) (q (ReplayFast.packedGroup 6 0x20a43f74177897600120bac21f08b1054626d887e829b0b1c537414b96ae2d44467413387320efa08ec2f70509043e419883b04c620da086c5590e71034e5268aad08822a7a063ca5f165e110458c40b985d60f1202dc05b1ba102d627388de813302e4403403789d202d401b821f10a6116201ec64b05f62b2416a80a9007a0aac355403d85aa070405480950e16079c2968099002500de01e803708ea107a01ec03708ea1e3c01e803708fe031c23683f30f11031e71a803789d200dc0b4803d0cd21e5425d80370efa133c277870f16a22d5c6ef8c890942197c08d860d140a0f3410e8784816b00dc0b4403d806e13a40b4803d097600dc05a8e6f0e220474264873f018e1c3c5a88e7102662d5c45380d3043e1164148814c81a71f4c5f887ac818f10e43cf40b5814a1e8c3fb8805084e1ed2056c2dd05c61f4204ec3ff17d100f60a5815109d200dc10f845902d200f442d821106260bbc168818f053a164c47e817704e6032c4c04095838e031c1cc80a101290266065809c807b052c0a88037043e1164274816905de0c4c05681351a2619bc01e8175030602640c881fd016900f624b849513de004c194810f00fa00f2056c4e9006e052c0a881690626087c22c82ef05a2131406983fb0cde06bc056810d0a0a060c0bb809903be0ae40c88e2f07320662086c1af021a15ca056c1af05de0b4405681cf01de01dc0788dcd0de238bc00986ff03bd04360d782ef1b1a12146ec85ff07e21b6408688d914c60e820a8c24502a2238c10f845910b6188414e4151806e091455d84cf057620a447184e901a6052c10f84590102216c33b82d1062606bc25d81cf0ade0934171820b056e085446c850d1ace34c405b858302a20b3c351420b91c6138c10f845905f600dc55d846d0416092c30b84010c5909361ea87da849712ec350824987ca1e4a04cc17b036a06cc29180ef0131091625d82450e221cfc3294245899613ba105c6031246261c304824a839f0b4417d80ad113a06e40c88dcd039e085449f88d9092d073e0d782fb12460b0c30b81f5181506be2dd861d1815060627a85bc829713a401b8166829301dc0c88066816b02d400941338f6e25ac3fd411f86b22c6a084c1331559034624d8d88816b27bc37840ad80fa160204cc1a9035e1c0201bc21f08b200dc0ae84e9015a034421e82a8806f026410880d1087a050410f845909d205ac189803702a6161c572888d140900de274816b0626026410880d1087a087c22c80370841026605680d1087a087c22c84e9039e047c20380ad0292034421e821f08b20be40ae8669062618a40848e3d030202dc0a9820b1a261b1c4aa870f0e2205e437a86ef14de1e2c04c80b5072a0cdc0a5418185a213ac0c081df0402081c0c885db112605ec44e8183064a020a11bca5b088a2c4208fc11f01a210f427480ad043e073c22c411f829203440ae843d023e082e1f387648293052410880ad01a210f410f845909d2073c189842102a600da0a4c149015a087c22c80d1087a13a40e782f90cd20c4c3148e3d0416054c6898955021e060c0bc889313ee080c0c98dc90c6d082e16884eb030237240ef8201040e16c460a860102f637920efc2b702ee298a0e7c2a902d5060616885dd1ace081415b81c90aa2392c286414981a210f427480ad043e11640a4825102ba19ca0a4c0d1099210f447180ad09d2087c22c848b030220041f64137832201ec03341018ad615bc28640ad89d219dc05680d1043e116414b810902ba02c4122810102a61b2c2cf871108ea1cfc0a48d1312aa05e453782c70efd0406056821f08b20a5c0ae824502120b44068843d10b61b2c2cf871108ea1cfc0a48793020205dc47e826502ea24cc1028c2f026e068c62d417591b20ff40ba411f89d2193a080c2b70422155a056c4e90cee02b408082d109d2034c068843d043e116417c8141052e047c6898955021e05e4129818313ee09242ff866f039e23642f788da839f0adc10a88d90405047e068843d11c613a4245821f08b202b40668bfe8203054c056c15d0159034e325866e815b13a40808297043e116408482d101a210f417c814109d200dc3f988ff01a6047c0568c8502ee19bc2cd8bd5095605d446d82050e2a156c5dc824c82eb312473388d8806f0a5c1688211052a063c1d18205038e345c01b411f81a210f4471821f08b20a5c08484c909761d24277410184ca19ba069c2b7020103463c780d3014a1394389821f08b2047c17c814102ea033c0688237007e2f1c1cb829702a6344c4aa810f02f2094c4fb86010bfe224c61f850c82eb029406984c50e26047c10f845905a2139417c8141041600fc5e38399072e23bc0878329172e18042ff84eb0a19034e08f821f08b20294389815d0066139433484e9052e05d4068815301a6077c247829b176e073a14dc0d10e89077e10f84590e260574019811f014a38d425d866902ea034c26584ef0e221cfc3878b5102a60a5c272857103be01fc4aa8c4308060f1c3988537077a18341e0858305350f1e25d84ef0e221cfc3878b5100660e0c1be83c108d6160c306829b8976195414d82cf0cba20620efc29705a2321c39b41758e26057401984cb02ea0f9c1f641758e26047c10f84590cd2057405282d11a56132c17c8d43025613ac27482971c6a12ec272814102ea) (ReplayFast.packedGroup 6 0x2d2c4f3406f9572269c5388a0d00361aa40374023844209a4030817509c6067c17d8297043e192c0d38c53174e04c4008814301ea040c564802318ee07cc5f08e2f08be08f40b28169023e0e3c076866709f21fc425a810b0b3e08ac2bc839f09da143c0438aad152e05ec5338a8082f727846014087823e07840bd8a6f1466021c54a417b853627840b886af0dc23194145410b985e32ac14d817b02160a42011c64b05f62b240a1801102d2138c0cf821f0c96199c0b280f30166326426181af072212d45d58397076a32a433084ed0a1e1fc46178cab053605ec01181710d5e1b8418e828b95260f2454d4221862609a414c4175997a069c0d2838f057e09a408d828b026a061c3c7816110460a1c30a822102ea2092145c29504d20a7408d8287030e185411086c90daa0c4c184828a82eb0b2c0ba42bf834e069408f402d82be0574131862100590aee02f89fe807b00f400242b989ae045a114c2fb11b2184a0c0c5eb19c905ee51b85d11471047e0bd8181023e08a44df429b94ce29ca148cac70b9e2b3a13bc5dd0cdd09ce56185cd158909ae2a18cd484cf06dc0dd826b04cd08fe20682ba82bb05742e4867684732b8411c8af70ba22bc211ccae10472173c57742398b9a2b82104c597041108c62be83c2845306041ab89d084130c84625418182f6047c1b683551381047e1b8836f023d05ee2d68e3906e60d74589417985ee188a08bc2df060503361fd8403022d01f62fd82cb1132053c03e86d2818b08d408a40b58a0235fa04fcbaf030101f62488d828067057433b802d85fa13940ae8141018a056c0958125019a236c5a582bf094e16cc2d7895f013e00b40da81b7053203c403e8081000a004c1e081cf19f213445af8e32805b00b407981b9011608e414c402d805a02041a280b502f20614282803282f305ec48a40b5841214c42868e3d0bd202d204fc4e505fa03140ad8125025609dc04f80f3005a294c00240cd82ba0bf427280c502b604ac09286170c3a00ce0198005052209cc4f78dc905b2073c34c829a819327bc00240c58192129c062861705fa139467385df02a603b40ae80330ae2182c06682e110f903360c1848f1519032617e84e5019a03245d680ef02ba05040bc88db0b5e06e416e829882f30bf427280cd01922eb407781b9018b03344af815302ba03bc06280c9053208a40db8231047e05e46d280128453057430e86170c1a00cc0a980ed019a15840d6857104ee182c2ef82e110fa060c15c822885c3123c307800485730ae4165842e85bb245c17481b685ab01ac34f8ca2859f02a41e08d3d18b10b362ca83c0858f0e14399410b881e042a15dc3670e121c1415440338066261215cc03310910aa60198480854300cc1fa429d8066219a14dc0330ffd0a560198874852300cc3f2428b806621c2140c0330f9509e6019880284e700cc3ec426380662022130c0330ed5094e0ac89f902d5094604480eb1bdd09365888d5514b5066e310819a84931874610400580660012117c4c3131505fe117817f0d362bcc31c8b42845f17d4319869b167a18fc57a4229806620e4439887108fa27aa0d7c589035e08a43038365160d08a61b88e50841f267c54580e713c908360728a088417182c2c241e789c6082a0f0cac7157e2a744d68229155106fe0df8a8f0c7e2ae20dfc63d0c762a3209fc4d5027e12f4140414b8d060e6a052c0330f2101c61a58070806f184433c4033806e1e0c0f3824d014a0bfc0df84cd059a12ec01981e1170a260c39e874702961df20f0c2ff037e38d43c2820f1ac60a2c23f874f03c21e220f3c4bb037e13344ae84ee83c31b140efcdd9045e3632019c0330f0107065db85e0806706fc4308033038205743ab4033806628f20e0c77d03821e020a5c14b1c5907065a981bf80661e520cdc12f08c900ce01b80330f0505f63fe812d0fa904761cb84ec81732fd43e040b5891e118204dcb7112120472019c03309d212ec05c87870ace026c3c785fb051e02d431086450f0905d66e38b68817300cc3c381df0f01026e05c8786806719a4019817d014a05740ba82d30152070401e81e70b06026c3cd87cd099e0a8420b409b806605f405281750152026c15582d305e2192c0e082c3041a07840b681e70b0612ec3c2828b059a17ec32b409b85e2026c2dd819a82eb05d433480370f560f543e641758cd209240be815d0cd21b3c25d84cf02e905f612680370f0505d60be84f0813707041698b8b0556304a019c17502ba06fc019878f02ea159c04d41758f0209440ba84bb04a624a43cd42539b521bcc3a3425182ea19a43e687a50a2236a20dfc669037d093625d830b0ead092e6e483c2848b0eec67c41bf88f21e020bbc1bf0f3902e62d0877c814b02943c7878b017200dc12284cf0ace14743e640b9817219a412540b9883e00dc0bb82450ace02e43e7424b94860916125815d0489092e01b879b014a159c3d1424589d205a401b82450f0602943c5878f0f2613241f54245806e092c3c180cd048a16dc13c8265108e1e1c08d818704c21e12122c24d0f0e12ec3bf8795048a212a126cbe5098e16943c384bb0f2a091472a424b8a1202942b3878e848b0f6c3c5421d85ca213417088628417198423241df85b637ac5b08da8839f13142234149819605220d7c46d0b69066628283f88307))) (q (ReplayFast.packedGroup 6 0x17406481fb044a055c1e18b8913de1d5a0abc3b3072e0e6407985bd11de19ac0b240c5810a14cc01d81a30212017406481fb0aba08940ab80c501e609843b6828b0cda056c0b240c5800a055c04285330076068c6648bab0212017406481fb03ea1574032831f018a059c0b984a305160414131821b126105ce1d983b90491059e0c7806513de09843b6866d018205920abc0850a6600ec0d18cc9021201740c780c90e4200140ab8c9908ae27d20abc08500762eac18f85330346042402e80c903f607d42ae822500ca03cc67c876d002624c45f18df71bf2091c2d140c98aba089403285e102d6098c3b6873501e6032400280b182d60ecc134405d821200ec0d1805d03fa02c42f0816b04c61db4256805d0a6600ec0d18065033e0214664810903fa063c05885e103e608846a08d310aba14341a4816703f237dc10d816b080205b414581631932055c42085f5048e1f343f3822d0fb505ae617829504e5055e22f8b9b02ae04520b3c01104c203543b681610ebe08e2058c55d0e7208846a083b700ba07cc0fc8109010a00ec66485330aba05cc05884a302ce055c0c281dd1821055e10982351b4902c61db83b1007602145c484ad0ead023e1a4828b171101761108d410212067c042803b19922eac2ae81a30a662e640ab80b102d60ec40ec845b00ba139444b84b5170e061202ec085007633245d581d9044235040b583b10a66068c084815701622e642ae895b011e08340ee858f0b2a254402e840105ee12d41458674841b021401d8cc91a820ec422d8b99033e1a04176869d05ee19c42ae8175051619ca0ecc55d0e7105ae04285330076068c6648bab021208846a0815701620dd42ae8739173215740328d4f01a212641e18465072e0daa058cb9906ea157403284c3076e098439c8b490c42186c138850d02d615fc058867282d717840f1826302ba03720abcb990aba055c093873882af00ec66482211732055c1378ccd1a8204240428bab06ea067c03281a30026023c40a816b0d02091c0bf417388ae1174115416b811207641698cdd0986098433f816882cf33240328013095a0244130828b09690426084800482b3077440a415783f209d45cc4109810a14cc01d8cc90aba089408480e301be01940ac8681014a1cd41458167096a0d241cb8399176a143400980d702ae054c5b181f30469059e042803b0a6615741128109014a1cd414580e30956059c5c4873882cf0564340803b0aba089408480e3033e0194009816702ae054c06783491732115434e4167810a00ec664855d044a2eac08480e300ca004c04780d102b21a040528375063e037c0cf81a302ca0b4472382ed0cda19ac4878c690c4e05fa0acc08500763324299855d044a067c084820f01c6037c0328173041a0044047809102b203442c781dd0be20b0c7238c3d02c9056607180df00ca05ac0ac828b02cd05ae11584b5174a130c169816a841b33242ae822501c6037c0328013041a0a4433d80d70456063c5c587c485231ce4071410981be00ec664855d00ca14cc04281090112004c002891f041a326433d8348841b100c20282bb145504265d58375033e157411281a3021208343208290852b30bc2e785d115950a4650789a901ca2aba145c55d00ca174a134c5e104c60d2426e8b888493104c1a4422197560c7c002420d951608344cf41e19b720d120e0c011001e03720d7c1af07221e220ceccbd0e7208020c1c3370f1105ee67081c0806f00dc3b441758b2237244438e10827b121c052412d827a3722060c0a50cce05843ca80c10f0d04ae0b080a4824b177c1e0402d871e00b208fc22b1959042e0af80a482070e3445a878881630c3418882c280df04b4695887d11863852030c14109be192c2418bc7024a04ac36c843480670ca46e04031873e0012011c1a5034e00cc0378391004600c4443402384d2069c0d2806f071e040c0ba845708ba0e440308033033e067401180b10216314c5d381310022047c0b1829902f603cc63b81f903e638bc11e8b5b030608ac50041838bc219c20bdcc990166226c48182ad08322d6a08fcc0d021709a40ba806f034a069c1c8838f08ba115c08180b1000a0c8c2618c99045633746e040b184d2069c0d2806f071e040c0ba845708ba0e440308033033a00141918c99016204946e089550de102c6134810300c206745d4813101622f640718260816302c427f41038282314c66440b183e605a41878e47058501be0d281a700de1e22043c32f1d060cb2019c1a502ea069c6ed855d005b047c3c4402382ea09a401681a5004500b6271806112be12e40818130804705d411084e3034e0bec0118141005a0e3c1c8845f0cca07d42dc8033182a00c61908004805b069c0ba808704d208840308023006200b40a980a50cce02c408581f50ec61fc41f48c2e82170bec33082068163029433384e3033e0bec33281f50b7233845a784610ec61fc420080e307d2305405888a30a5e30a2043c34b00df2eac08f4033833208f4487403182be00ca016c175004604940a98141044201840cf82fb0c96069c2bd80870a5606bc1c8806f0466071c0fa801311b600c401680e30ec501be17d857b010e14ac1c881af0a52143c10f84371c6601bc4ab818302be1fc43b183e9185101be0378aac810f050417d84e30492192c276850d1276) (q (ReplayFast.packedGroup 6 0x29142208a6d06fe0ddc4cc8a6b0086007412286e30d2a0944036415d800229c421e826714f218fc534826d18c60572133c43d1a2e0572128c0e5054e27ea0eaca7b1a1610fc5228a6d00c636d20c4c00114e210f453986350c76190453d8a7914d210ac0db415d94ee10f40ae8a6d079229ba0aeca770a9a1ce453783cd13f5012611a85410a920f2c53b8a6113f617743308cea8063037c03685a30032090c5174025803a144c2d480050d1a0e7c15f400189f60574024800114da0df40dd81d514d605740008a6d06fa266400e804914e629bc012871d172200c4600410381da2162012c025000229b40248a7303aa29ac2898a6f02ba040c53d844f0576299c53b853904dd040e0248a7303aa29ac289815d0a7609bc2e48cbe804b27ec0ae804914e60754535800114da0df44cc8a6f00622302000c1d514d629bc0248335020600943598053009229cc29e815d010201fc13082670e3a1c6c5c885c519be278c044801300020f2453b8e0310b207b40c48a608003337c4f1800118020e7c1284267809229cc29e851302ba0fa4137402583aa012419a810314d629bc0ae8a73087a020403d807f04c232c413386e71722337c4f18089002619ec01242678a7a08d400083df07d20ea2012c40302ba0124539853d066a144c37386eb17221c7c137829b0ba20fbc53a8c01004a28bc07d881f08d507560ae8049070606ec0ae838306ea29b40248a7303aa12141408283036e07f463b8267052629ec31782c2850732c4537428182ba0dd45368a6f044f0f2453b41d582ba0e0c1ba8049125a00120aec15d009229cc4cc819d14dd05760248a7314de08340ed8a6b14da1d0c1418a790c5e29ea024c04914da05744cc838703aa29bc0e08a6b023200bc241874d0d6507560ea815d13320e1c0248a6d14de0704535874314f21c8c5178a69049e089c14041d582ba06c44cc415d94de13ec0ea826307d20572161c5a314f10afe5c8823882bb0754131804914da07741c08a6b003a011c03683c90d1a1a2c53b8b911812057453d8545046a10f41ee8cc5048907560248a6d0ae20772024c04914dd01ae003833080933154522837b087607540d38a6100d629ec41f86b7189a097c2a389990426012453589fb0e4621744058a2e83ab2eac0d9406b86f604e2024cc55148a01241bd818b0d721a4c0d8899901ca084c0358a6b0e4628ba07cc2bf03aa320c07c42bf82c61e1a0eac4db03a90a2605484df0cc2186430f828902f2163c104860f059d02666138098855b03144d942a9818a274a126c4fb04990a860cc8b26853b149465c4275830609d2148ca47052207a214ac5e7097d0a462a98c5e809b15d40264087805e021a13fc4c1114109f658780c5167509de0a689eb03b224d213ac257162109ce54c8aa303962ae2138ca9703c62a4a137c34b0ac909ae1a582a884d30d2c150424986960c5a122c34b063108e61a5831a846b0d2c19c422d86d21e22112c3670f1108861f18788843b0f843c4421b88fa1e22109c3650f1108361b1878883f70dbc3c441f988ee1e220fac4710f1107ce1ae878883c70d6c3c441dd86b21e220edc3570f1107661aa878883af0d4c3c441cd86a21e220e5c34f0f1107061a68788833f0dcc3c4419d86e21e220cdc36d0f1106662b1878882e72ecc0ce407d851e01f20b3c4e303350576330827681d703ac324404b809609aa0acce2b043905462858198823314941634113800e2482088c091096d042667f8e73035d03260078110818b0d843c440b38232070408940b198c20fec64d409382a23222047c8c7088210fc528408d9496231c2218aaa81171d042ce850c80bb245c14c403b807614cc04280650aba3324112819f00ba023c5cc809301e6022c199808d03ae0f5c0ed8d93102a085c13f8e47187a05a44158348811b022c06480850076332402e855d044a024c079808f17321a0404682ed039602ca046c08f0d0214cc01d808b00ba021404983331992157411280f31732019465e83fb1a5602c4009808d018a05a439a84b48163049c689408b810a00ec664805d0aba089404980f3011e2e6403281a3015227bc1dd83b90d0202c404582ed0212100c1a441098aba01940848c988193021401d8cc900ba14cc2ae8225012603cc0478b9900ca14340648005015202844f783b90d02073420284b505da042614588d5069103262ae805d044a024c07983b304f9024e2ae85330076068c664808517560424064817300ca0174130873505160dd40478b9902ce0ccc0ae85790a1a0d241ce86dd0c36024c2ff8db102b206120aec15d096905ce2f0816b0ed9059e39a834902ae14341cb8b890026072c12281e282af1b7430d8bfd1b620e6409740c9811e15740ab85c10aba055c0848261011e03220abc15702120984145853300761cd40428cc9011e2e6402e855d00ca15fc6e28349080634ac529868105da05920abc10904c20a2c299803b0e6a3324047855d00ca0ccc0ab8dc502bb0fec1a441578b82032633385c6818b0a2c0b4408f821200ec042805d018a00142ae822500ca0eec1d883b701e61bc4130808f0025031602e8109010a00ec66485330aba089403281a3019207d40fd80c502ae09840ae80f3000a02a404a81690d020b447174157800a15740328349051614cc01d8735010a03142e481a30212) (ReplayFast.packedGroup 6 0x1fcc241835e80a3130c66e404d877211ba013cad315ba08b44d8401b83da14942b7801b03522eac026401b803615b42b78501004e33945ce40278a4e07b4537801b0a4a148c02886b5177a009c54a4051803607b4292856f15162a545418a9f039601443868c7f155a01d45268255156e114c485404d83ae2a52013c027151634cc55a401b8a4a06c42b7801b03da2ab42938001152a148c55a81d718aa293407b8a330a1e15b429081a71562140409c860b1ce60d1455b80c9009a378414b8ca10e9623940b440f7882203da0e8c1d11319035606a8aa0809b2a0c20e804d1565075e4d281d7153d07b62b687930ade08720f5c0f101d1057620d800d8a020574006834483d325940ce897483ab274c0ee8b1c82c3084c0fd8b0882bb140c193839c81d3006c54b8aad0426269a04ec6f9121a0eba030c0a5000a01840858161013a0c7c24487870eae1e0c1f485fb051e0c2436886d30dae1b5437a873f0d0a1a0c5c2865112e6124c24885cb0ac223e41e9409d814a042c03085c9000a130c273864b028202743c7848307f62f1c1af839908f61d2c5d08b7b060203241a2802c813b087421e818302ba2a7a030c0a502be001405280610986139c17e864b0282027425a83fd039a075418f88f117ee1d5c1f480e9035e0e2447d83ae81d3025c2c1856119ce175c2c7872d1cca1a1c0748db683ab073404e8005014a01842e484e705fa05740ea802d127223241938d1483ab23ec68d8d7b005e32bc68141cd89f6029204ec0a5000a172427d84ab1bba12ac53e839900c2139c17e81d50df204a40e6809d1af6232401641cd8df2139c17e8cc1039907562558a7d0732139c17e82651a26004c47d805f039b00b451688c880c3139c325814109062f1c030815f0db2344c474418b83322aba0aec91119de236a09dc16501cf039c099c66d014904360b180a481cf02940b180e70eae02940b0879301b61df2073c425014903564d381d7152d031e0f981cb134101ce1398271039a089455040718f3a1e5c5e587a6809f0a94653404b87920f2c50b4049818e08dc221843f14b1011604480c101a900c64f8898f033e27ca015c02b006228940ec8a208063066c0f18a1c8057288c50f81db144d00965ad813b03d1006600c81b1004300840fd81f3153d00864d181d91349006e01081fb045a2a5200cc1b10032006c010c9a1018a269200dc54f0c1626944c983cd053a26aa00cc1a703f62a0c11681fb152a000400d8c8f0a4a0a742ef8ab31562150c2ba85191a5e282c02586b5177a1c5c0b885e30bee087c3028ab48003000453880211332013c00c8021133200045388043008a011c5228a6114da009453481a714e618d40154025804226640228a61008e29b42ae8043148a0004538863f0c7229e45ed8a7a803304340108999000229c40128a73009229ec31c863114d229e400c800500e229ac1bb831f14de29b464882790dda119c34a83cb006227ec13080e70756278a038c005073e00640008a71009229ec3188a790c7229a40108999003a29bc03880df00da1a343478b910dfa091413484070b92168c14b867680e30064130802514e60fa42b8826280330004538804914f6043401089990032101c1358703181232440384019803201c65368005004226640128a7306ee29ac00e800114e2012453d863114f218e4534839f034e01c4530868d0d16151c5c885c5048a20fc0c5840d148a095451780fb00c604c40b0864680330004538804914f600844cc833519220014376869507160c8c0008a71009229ec3188a790c7229a40868021133201c400c8a2f0f1e090c61a8466809300140128a7302660c7c02485bf14f10126010899902ba29b4002802514e604cc18f810d14de0004538863f14d2069c0248a610dda1b9435d86950032005c1e5877900e628bc4f189fb03da037c6f08c94826700844cc802514e60434000813314e105760128a73021a00844cc800114e20ddc099ca6b003a1b7c0388a790d221c1c13584070b7d00960008a710c6a29ec31d8a7900422664002802514d614bc18f8b94809f07ec537402b97c629ea010c15d00420e14539800114e200ac3208a68805700ac522815d00420de4536838514e629bc0008a71044e18ec53c863514f609b461b402b82ba00841bc8a6d070a29cc29e810d14de0004538804f0c761ba453c87070a5e09ac31a8407172a29ea010c10d14de05740008a7114d600841bf8a730c82144c31d863514d229e453d81a514c214fc11f8a2f048622ac53a83a50ba209bc38e8b910bca0922010ca6d000205741c481d5000229b45378a7103d600845228251009d00865358a6f13c60e9c010815d000229c402a82350dce2e4411c82450a36103453c8a2f000a00ac07d83ad0266004a11ac10d14de057411a83cb079201444fd8a7714c207f467441eb800205745368a6b021a29c40f586e90e0e099c522826b080e103463c8a2e84cf29b40f582518dda1aec000815d071212a40d48a69193a29820f5ca6f000229c40278a4507960eac4fd41d58a9206a4530415d800229c40ae8a6d03b229ba0c4c4dd178d0576537800114e203140cd8a6b03d629ca086c43d000229c40ae8a73031218d431d8a7b14f2345c53786b3021a089c536415d800229c421e81d5000229c40fc800514de0e7c239843d02ba)))) (q (q (ReplayFast.packedGroup 6 0x2a5a052c2490149014602880a480eb01d405240df85220292043c0870149037673f80a4819b093405240cb927a029205cc27f014902d60c480a4804b009405240b39a2a0292056c82b0149027e15a80a481372d6c052409797260292045c4dd014901f624180a480e31224052406d89820292032c6670149013627080a4807b19ac052401d89f2029200dc4c30149005e3c9801b043a005c0c5401b814a07340af81630036005c0028081036e06e40d7816d010a0a1c191832109ee013401e806509fe025c1dd878702d6198c00e8201037a0b2c18486d30d7a074c3bf4065814a001400b801b02c6073404081b9036e02140d78323064213dc026803d005a172403282bb0e7202d40b54065814a020400b801b036e06e400281cd035e0c8c1908163010a13dc026803d030a09040af8ddb02a208a400e403d814a130c01681af01520aac02e80f305ee0a2402f8665057615540ab803c809b02940408017003606e40e68005035e06dc0af85c90f2a09a434080a901e602dc5aa877c8037029427d808100350106052812f0491006e0528017000a17240d7802d06460c84145855d197a019466482c1003600f4659840103fa326427f403d814a130c216850d0afa01341e1401b814a32f41458017000a130c0b583bb076203cc5c484ad01f205bc5cc4017814a001426185c9007a152c00d80a9002e16f45d78230802f029400b801b02c6010400280a904120aac2e4803d10a2152c0e6810b0986303c46c808109fe198403680710646044c0f3811b0efa1e1c03e878280e3029406584df012a042c25684051bf208ac2d18db70b86059c066406d814a02a427f82091a3e37c418f85a30115006e052803d0082005c002801b03ee07f40ff806d02c616e433085d901de03b41e08323020212b2036c0a5003600f42a58005098617242de8baf0afa03b41e1401b814a00f42a585a5008207340028017012a042c2e48163003613fc053809b00da1e542de807116ee07245c6865f05d60e8c08d87530eaa11a423386a70d122f3c36087e280db0294002804109fe02040e680170216025401e85c902c6006c04b80a701360e2c1d984f710a20bec46c878700da04dc0c8811b040202b40de8dfd050e1dfc18486d30d7a1c62036c0a5014e130c03689ee813702942a58561000a17241bb809f05f6198446c85d91a2a228c1c98787016627fc65e817300c6026c15b85f30bea02b405c877d11321b540a5878e81730b2c3e28e3d0efa0a343c7813f0fa902b60568786816702943c38005098617240f38167023602b6056877d0812190a056c2cb0efa13640a7406d9b9a30ea01ec0a5000a005c0e6804100da00f405681630b9219c2056c0a509ee08142a884c317c20bec6cb8207057a072421480ad06420e142f683b301e502b673e838a811b13dc052403d814a13dc05280b302c6005c2e4803d039219c44f4862b17c100f605281cd000a02cc020806d01de0e2c190856b002e0c8c2568263016e058c085850d011a1e545f08179026a2e6c08a803d0efa02b43c788af16ae1b443c3897d0efd02ce0528041000a01b40e680ef07160c842b58887002e0c8c25681630986172426e8403171211841cb84ed0ce101b605281630082005c00284c30b92153c1bb806d09ba0cf405980ed13022e4c1e084b10a42047433840b3814a010400b854f00da0cf426e843b000a130c07980a71b9a02343ca864b0ade0472046c0a502c61662036c739197a0812020c5c90082152c06a4041839a005c023806d00822af40ec8aa680db005c2e485a7014a1e5426f823c80832cac0208b16808f153c105404183e6273407781a90409005e05285c9002e152c08680050986057c53f85c10afa0f0c054801d8f02010416d801c80831e7436187ae803b0b2c18386d116ae1b3200bc0a5000a07340af80170b9203e426f80d5046a05a400d85070a9e0bdc00e8c53026a02c41358ca91c92228c117859a803b119c046878e802f029427d8017048e2aca00bc247157a00141cf85c901be005c05480f101da26ac508804107962a9c1bb8a9b003a01b43468b910eea08e41228acf0a2e101c6348aca802f029455e800502be058c06f89ed01ba2a9c1288385063e03cc4d580b3016e011c00b8a3b00da1a2c6048c9115a216fc567840f0f821e843f081f101710946040838a81bb029421d837701e6094402f80dc848f16ac3c0423d85f605a2080c1011bee37e416b8247047a06ca04fc0a50986152c04f40f9814a1e540b1815f01f205dc26b82cb112103e6052815f02c61e643dd8bcb01f21ea2135c943014909a614b8670819b029426e8ba7019a1192133c0a509f600b2131ca2d0149035600d8572818f035413180c71525022e2568df90115098e06a80c7045a268a130c021134e0774550425d934a2ab40cf80211ce62aba12ac0071a0d04765f0811d08b5079e04f81e708022362128c09101122e4a124c4031279090e0cf819b134908fe4d48aaf03f62ae211bcb33160a089459640fd975603f41a2423580362dfa0f4c1e9046a25a40cf8882846b07ec0cd888883d307a444242279bc232ba0f6c1e50eb1075e16c88b882d3006c464407580aa01d2062c169018a08945574169952a066c54c40f78f1a039c12e87868193006c65c408f9b0a169c392408d811e023203ac4c10106) (q (ReplayFast.packedGroup 6 0x7b2033c01b0785016e0fc8e7680b327ac3ac4057809a056a027c07d035d011e1cb83990a1a0cfc009402b84220d1c4228d08804b0a6430d8e06803f007c01581dd03e60734594401f803e00ac58a81fb0049010e0f289350eb100ae00f89c313960764012c1cd03a9007e00f81cd004a272c1168b28804b0c540b082a8803f007c56180431756001400f802b004a246c2a78e73176e182c0038e4900fa02d400183b3196e011c071804f03f610743ad404f94522cfc1e68b288087007c0128b0d008628fc2a7860b143634d452b8e73087a2eac5438b0102c2039409c82d504be2b32021c01f161a2edc73980251602058403e8de0805725fc4a4852510c9009600f89bb13ae153c3058995139632dc1e689da803f00944dd801f13a6066c4e5401f805601f445f802b00fa34f44cd851508a2265c2278acd0892022c445891b193226445d5801f133a20fc35a8bbd02e2087c31789dd18ea0782015c02b0846013c4ee4025804a06740cf8b29033a015c21e807d089e114469e8acd14ba29bc6d18bab00861454544825f107e1ad435b8bbd189a05c46518121043e290407a822280af00ac2118b37009f04e43178acc80570d0c1a0850100d500960ce8b00801b003459a819f139d00360cd81fb13b1000e002808d00060164017874d021a042c00d800d19fe009401f802b002e01942f085830762363c00a84b507fa37243ca84d7009e0a1c0d28795040a157c0bb860d0596045a027c059000600bc3a68017021600ac01f80250bc2160c00a801b076200346c784b507fa372420c8cc7021a33fc027820500ce095c56f404f8ab605fa015c01700b2000c015802f0b4a03c4086810b001a01942ed805100261e1c3ca877d0f1e2e3407b894f0236344c3c1402b80ee000a012c0c90006042c0d4800d002e019407782050f2a00943e18b530f4500960fc800301de003467e8274801b000c02c808b001a1a5c08c810b18ba0fec501803f016a016c0588e5b072e05a2006c059001a00ac0128d3d03690096045805900060094043803f003631741fd8a03096a08ac1cb80170bc205ec06f826a8057000c0d5800300b2009404380f1005e1d34086810b001a015c1988b5f1b1e0b3c282850101a20144672802b04ee09ac0658e1b00aa04bc0988e37017a3094027806502d6044c41783cd03dd015e045805900060094043803f005e043400d8c5d07f6026c1938a03096a051409b822b072e04bc14c805704d605ec00b4057852a13b42f08268804b00340458059000600bc02b802518ba042c01f805b178206d447a80cb00060164017808b00ae009462e810b007e016c1978a0302b9016e0458c5d005e051409b812f174d00960018059005e015c19884d10a02016a006c059000600bc012800d00af0fec07f400d8006015c006818f021600945d3819300b73394065402580b2000c0178057001a063c0c9810b034a280c0d081870116021c00d8095021a03c4009803f08062e24115839719ca079413b826b0196183462f8025049e0cc42828c2502d61784087400d80b2000c045800d010e03c402d83fb1756105202dc08b005e0cc46c7850101a2339420a400d800601640178057034a003426880ff019603f4616400d8006022c1fd84b9082a065c672400380b2000c0798035001a34f41988e490a0202e4016402184c20972006c00d00b2000c079823b004200b46778148804300347398059000603cc01a8d07011a0a7401f809313de016c02c800301e600d4683808d007e024c4f7829d001a00840ca80a9150a1e02054c00301e6016401a8d070152042c086801700cf01943ca817703f21f0c16487b48043016400180f3006a341c046803f012627bc0068e73021604d4033855101aa0194010862901322b02049c14307fe3262006c059000603cc080823b006a042c086808b07f600fc00685251a0e02c40a58cb919320ecc054860d00ca0acc0a182bd0e560e845a28093116e25941e6897681271e540bb82cb02c6024c26d8117051a030c3dc400d807e00b40f48c990019000e02c80ed02ce353402f8003001a2edc218808b007e04945e383b10293178400b4125829204920b4c54d18bd059e010812482c71e5c1648798824b269c5568125033a017c5db823e82bf230c056412595420774556410180da006c6a24059802e07ac02c8125000903ee080820d152d016603981af00b203bc0788005012e2eac67281091abe33840c084ab094a0e6423280fb1c52052409f8a850bf21f0207dc01b174210cc07d80128293086c3c640b9975633940db405b80b6052203cc41115f900360068255176d003603c88c5007e0fec045806d03d212d4006832f0aee001c05c407997be0cac12d832d0a0201e401640f9811601b41af40298bbe057c3c7802901f207e455040f9839603e2014c0c70f1e2a4c2ef83c1005203c40418055152e07642208a5482bf031c04588a30782118c01480f11809054666b80ca8177119c2a6808b00ca02ea05cc06d017207a40048258829f0874110876c828b006c0a28b6c8297022c06a8235031904fe11b827d03360834585413781ba21dc056403b837200ec0dd4027804e04dc10982ac826f26bc0fd8ad4823b022c71d41138226047459581e3162d04760cd81db163d044e59c8b2303b22cc2080c0c5157103e65508aad0382) (ReplayFast.packedGroup 6 0x70a00fc08d001a002c00a815301120044099807b039a007400084b508c6193419d804100090056001801901ad004600180190122035a005c00d0032063c00a80910016007c009400b811a005425884ab0726063c179800d016e07340008571001600446798127042e0cd419d810708ca164c21081110c1a186c1438dc9022a17842d281f70ea20b14010802507b212440998065104e1b6c41040258266000403286f70df61b14344882710420c1414f81de8043135c46e865a802b02340c781cd003a0004010800b00222e2419d80851b960052010c18f05e6006400f8013038e080c2ed800d01120144002401f839a00042b8800900fe06bc5e481b6803307340008571067a025200ac0070009003e3a787550e7e1a24099808a801b000c09981651a560302000c1330006059400a800100ca0034143875f05ea01bc3c785fd0056084463d81cd003e12ac00c800f04cd00660018026801f000c00a800d0ebe073400f84ab00020a1c0b2806500f600fc037878f0bfa084463d82f50056048c2ef800500520e6400781ce801b07340018165001a0bd4000801f0956008401282670032009e0368082804b000c046800d0042007c255800100f6059401f82f5002a177c0028029028a0e5c1948c991c0e04a40358219035a068c13d4021800600040b2806f05ea013200fc0030002059403782f5009a000c000816500de0bd401080191a36020c01780c28033014c02a8056801b000c04680650002005401f8165039a003405e8629015200646be80c704ce00cc2ef8bc11cc201aa00cc003000201940068629015207340b285591bce006404d400d8006023400081cd007e0594006809f17ba02b45db8003015206bc019803b0046021a006c003002a01940e6801f0f1e00dc013800d00922b6c5908025033606c4592400d99fe39cc00689d5165e067459e4027811a000c0328015006e007c00081cd02ca055403a804d004b2c6459081fb13890006001801500021d9a00ac0010f1a000c0b281cd002a01a4012806f01810096110825c802b000400280150f1a00943c781f90006007c0e68073134e0ef455040258006059405480e302a603a200ac0010f1a000c0468005039a00fc03d801501520fec5e38c99093a0e5c0778e070bce02c200ac00302ca0734032878f002a08840fc89c6802b000c046801f1a363104029805502b60bd4110862901322c62007c08d000600d464c80ae800f023405985830029000600380010096073406540078002001c0e68108800f0014001808d0002012c2b4856d080e006c5db8ce51a6a003c0038de1004a0f0445180b31cca12cc0238133039a0594232815700be2e5415888a5035a1f1401340258bbe012a000c04b080e39240038bb70006012c012811b026605940a98001039a007c3c781f50bba095c0664001811a000c012840700962f7c7248e4d026605940a9807b0142046469e85690ada221c09680e30eb2000402140258266101c0258bdf1c9a009401cc3970b16019a012c08d080e012c7248039023234f42b48e07004a01dc1278c5f0bd211ac0404077804a0a1c1498065080e012c5ef8e490142393469e85df039a02ec13b878f013201da012c0030096381c0b28407023201e40d3829905ea08641428025010307340104079811a000c0b284070096392403c87c505ea08640ad84211b2101e600184070096393408c820f0ead012e001808d080e03c411380791a7a22a41de802f180a0cc404186ad0a02140c099800f02ca03ec43480570b8e0bd415782990f8a012a03cc003080e03c411380f919ca38a404080c5039a04fc2078079027d03160e680c48103073404040f184ce2eac20380ef1a7a06da019c3fb006503a60af80a68083006c125401180220102037c07d00dd037e09e8dda81bb15c466340b98ae2370a036c06d0865029e03e80dc814316546f84093839a2ab2045c08b0f5e35643f0408b9ae60a8c3d94073821200a60148072810f02e40d7405f9a6a2edc02f8056809b35542188056806701340a28032810328d45188225146d01ee0018c3880e300d425740598006059200cc0e9000601340a080391756037c6838bb71ce6153c72485250256017c69583fb110e047c64c80e319721d7c0438019035a2a340fd8a8a8033000c0d9801900b1005e03f807b0025000e0028003021a1e1a001c08b0b06005c032800302161e543be878d05be136c49289530d321e1439e84fd050e2d743c040038116005c0018071063e177c04081ae8117000c00b88bb002e000c045807101260c7c2ee81ae81171694001801700ca1e5408585dd039a1df46bb80b709fe000c00b80650f2a006c07880a1014e00b40d783b30642022c07b878e812702040014015802a05d2043c9a513260f344d5404b80962b5c0438ae28097012c0498ad881f700bc6bd40f9839a01ca00fc1830f1d000600f814d03ba074400040f580ca1e52079c01b0a1a0e5c12540ef839a06ba045c08b1bb60cf4443844c8007073400140ed8a5610b206fc0df047d03964438321007d031e1c580c681bf090c4d3819d1559031606280fa81ab153c06a406380c600b2065c0290009030e04b800481732f040db40a980fa03e2027c14b009d025603d802c81270f34509408787920f4450a40778f5e18943d9405983ca0162035c00304ee))) (q (ReplayFast.packedGroup 5 0x1e32000c1cd00320074049800108e600ac01a87950c222ada000c02b000600643ca88db00c2000401480270c0600e455b40018f1e001c1328001000a0bf429b800915ce004c0118c7d002d0026073826511b6169400c80610ac21754393872f0e7e1a243c382a311ae05f2003c0e70002001446d864b0a6e05040a984671b62008408e833b067a0024038800b0112009408188a30022007c0db85210451000e0738659003500060e680030ac2000400680c9000e00bc46d802d00321e54007878f013e005410d872902f9005600180c9001a001c46d81cd0f2a006401785a71655003e00180c9001a001c46d81cd0f2a00bc02d40078006003400081cd005e001c04f878f03f2060c5884007802a073401787a104362ab2001c0e700b2039c0e6802f007600643ca8199006e086c001808f0fc1000e0e6802f003200dc0fc878f033200140a0803f001e000c05a83b30066272401880e9000e289201dc03b0332006201dc1cd164e086c01ac01900c21e32007c07d001d005601a8015003100e63188ab4806f08741504035828e0162016c04908ce1e3a009c037035e00b406f832308ae039401a8012806f015403140018002035201ac08d0289000e00180a8805f000c000814e8057000c09d4029800225b2013c00119650096001891e80430234232400781c2001a00fc00301ad00761f4800680370004338401980021e4a00ac007007a036c3ca4011811a000c03d864b003612d422b816501d60992007c00300020fec054804e801b000411a400b8156028c0098dc117610026046801b012e019c25a840101d9001e00187568003001c03287950002134c3c7400782661e1a000c08d0006001c1fd8009001a04cc03d800100ca05940a980a7038a0cec4368de70c4e094c6c6850b1c09001e0018009001a073400e813300020194358800500160044007833b06f2001c6d8860d1af20054143878705ce019415c8794802b0b9c099801f01ea135c08b8786801f000c000801100fe002c006801900121ac40e680a508ce004c306800f0029007e0e680010ae206fc55f8641158d003e06780f500ca04cc0ac800f18890056001813302c90046001808d0016003400c8009000a0114358813300f60734000857100ca037c01681af007602e40728321053204b407985e100a20344635821503fe277c00982330209002e0018005001a0064004804500721ac40e68133000215c403280dd059a21e40a88bc500ba00ea004c00d0016005400480110112007c0cb8005011a04cc03d81cd003a055c020401f8006003400580d9001a002c00a80890022007c2008005000215c402880410bb6) (q (ReplayFast.packedGroup 1 0x6c015800100320184001862101ce1e1c3c681d70f09000e0158019003a1e3c04e800105fa0184001815301a5000e015860d00ae046c0738787017e) (ReplayFast.packedGroup 0 0x1cd01ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22270 : (runProg 6 (evenMask 217) (s22270,get4 s22270 0) p22270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h62 h64 h76 h78 h80 h84 h88 h103 h104 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4049 u12 12) u14 14) u76 76) u78 78)
  have u81 := (R (R (R (R Z4050 u12 12) u14 14) u76 76) u78 78)
  have u33 := (R (R (R (R Z4051 u12 12) u14 14) u76 76) u78 78)
  have u97 := (R (R (R (R Z4052 u12 12) u14 14) u76 76) u78 78)
  have u39 := (R (R (R (R (R Z4913 u12 12) u14 14) u76 76) u78 78) u103 103)
  have u60 := (R (R (R (R (R Z4918 u12 12) u14 14) u76 76) u78 78) u124 124)
  have good : Claims4 f s22270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5041 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1195 u88 88),Z7088,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2121 109),Z2992⟩,⟨⟨(R u84 Z186 84),Z5996,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1410,Z7546,Z1410,Z1410⟩,(R Z2264 u12 12),Z3328⟩,⟨⟨(R u65 Z446 65),Z6444,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7743 u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2506 113),Z3716⟩,⟨⟨Z927,Z6666,Z927,Z927⟩,Z1858,Z2731,(R (R (R (R Z4907 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5126 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1315,Z7139,Z1315,Z1315⟩,Z2175,Z3044⟩,⟨⟨Z277,(R Z6072 u104 104),Z277,Z277⟩,⟨(R u29 Z1474 29),(R (R Z7653 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2317 109),Z3460⟩,⟨⟨(R Z536 u12 12),(R (R Z6480 u24 24) u88 88),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1750,Z7780,Z1750,Z1750⟩,(R u113 Z2549 113),Z3800⟩,⟨⟨(R u84 Z1018 84),(R (R Z6819 u24 24) u88 88),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1925,(R Z2785 u126 126),(R (R Z4930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5472,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1348,(R Z7267 u104 104),Z1348,Z1348⟩,Z2198,(R u60 Z3072 60)⟩,⟨⟨Z317,Z6220,Z317,Z317⟩,⟨(R u93 Z1498 93),(R (R Z7671 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2356 109),Z3540⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6540 u104 104),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7830,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2587 49),Z3875⟩,⟨⟨(R u93 Z1070 93),Z6850,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1973 u104 104),(R Z2836 u103 103),(R (R Z4972 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5624,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1381,(R (R Z7489 u24 24) u88 88),Z1381,Z1381⟩,Z2236,(R u128 Z3242 128)⟩,⟨⟨Z354,Z6352,Z354,Z354⟩,⟨(R u29 Z1564 29),(R Z7707 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2412 109),Z3639⟩,⟨⟨(R u80 Z813 80),Z6596,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1829,Z2628,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R Z1142 u88 88),Z6907,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u39 Z2036 39),(R (R Z2889 u88 88) u104 104),(R (R Z5005 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5047 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1199 u88 88),(R (R Z7107 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2145,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z221 65),Z6006,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1414,(R Z7607 u104 104),Z1414,Z1414⟩,Z2279,Z3339⟩,⟨⟨Z469,(R (R Z6456 u24 24) u88 88),Z469,Z469⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7749,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2512 113),Z3735⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6702,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R Z1865 u104 104),(R u62 Z2754 62),(R (R (R (R Z4911 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5150 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1324,Z7153,Z1324,Z1324⟩,Z2179,(R Z3048 u124 124)⟩,⟨⟨Z289,Z6096,Z289,Z289⟩,⟨(R u93 Z1486 93),(R (R Z7657 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2321 109),Z3489⟩,⟨⟨Z555,(R (R Z6488 u24 24) u88 88),Z555,Z555⟩,⟨Z1756,(R Z7798 u104 104),Z1756,Z1756⟩,(R u113 Z2553 113),Z3829⟩,⟨⟨(R u84 Z1025 84),(R (R Z6823 u24 24) u88 88),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1940,Z2796,(R (R Z4952 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5527,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1354,Z7318,Z1354,Z1354⟩,Z2217,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z331,(R (R Z6246 u24 24) u88 88),Z331,Z331⟩,⟨(R u29 Z1502 29),(R (R Z7676 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2383 45),Z3575⟩,⟨⟨Z741,Z6552,Z741,Z741⟩,(R (R Z1817 u97 97) u103 103),(R u49 Z2591 49),Z3879⟩,⟨⟨(R u93 Z1083 93),(R Z6857 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u39 Z1983 39),Z2840,(R (R Z4985 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z5668,Z141,Z141⟩,⟨Z1394,(R (R Z7501 u24 24) u88 88),Z1394,Z1394⟩,Z2240,(R u128 Z3299 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z6396,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1568 29),Z7712,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2435,Z3647⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z6606 u104 104),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,Z1833,(R u84 Z2661 84),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1146,(R (R (R Z6974 u24 24) u88 88) u104 104),Z1146,Z1146⟩,(R u39 Z2040 39),(R u113 Z2927 113),(R (R Z5011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5093 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1281 93),(R (R Z7114 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2156,(R u60 Z3005 60)⟩,⟨⟨(R u65 Z233 65),Z6034,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1440,(R (R Z7641 u24 24) u88 88),Z1440,Z1440⟩,(R u45 Z2297 45),Z3355⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z6464 u24 24) u88 88) u104 104),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z7769 u104 104),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u49 Z2524 49),Z3759⟩,⟨⟨(R u84 Z968 84),Z6726,(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z1870 u104 104),Z2772,(R (R (R (R Z4916 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1335,(R (R Z7228 u24 24) u88 88),Z1335,Z1335⟩,Z2183,(R u60 Z3055 60)⟩,⟨⟨(R Z297 u78 78),(R (R Z6124 u24 24) u88 88),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1490 93),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2325 109),Z3496⟩,⟨⟨(R Z559 u76 76),Z6508,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1762 u97 97),(R Z7804 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2557 113),Z3854⟩,⟨⟨(R u84 Z1035 84),(R Z6831 u104 104),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1956,Z2817,(R (R Z4957 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5550,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1358,(R (R Z7341 u24 24) u88 88),Z1358,Z1358⟩,Z2224,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z343,Z6258,Z343,Z343⟩,⟨(R u93 Z1527 93),(R (R Z7683 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3614⟩,⟨⟨(R Z748 u16 16),(R Z6570 u104 104),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1821,(R u113 Z2605 113),Z3884⟩,⟨⟨Z1114,Z6863,Z1114,Z1114⟩,(R u39 Z1996 39),Z2852,(R (R Z4991 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5712,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1401,(R (R Z7505 u24 24) u88 88),Z1401,Z1401⟩,Z2244,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨(R u80 Z390 80),Z6414,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1583 93),Z7719,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2459 u16 16) u64 64),Z3675⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6622 u104 104),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1837,(R u84 Z2673 84),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R Z1172 u24 24),(R Z7009 u104 104),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2048,(R u113 Z2939 113),(R (R Z5017 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5101 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R Z7129 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2170,Z3038⟩,⟨⟨Z263,(R (R Z6056 u24 24) u88 88),Z263,Z263⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z7646 u24 24) u88 88),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2313 109),Z3397⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z6472 u24 24) u88 88),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1734 u33 33),(R Z7774 u104 104),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u49 Z2529 49),Z3774⟩,⟨⟨(R u84 Z972 84),(R (R Z6794 u24 24) u88 88),(R u84 Z972 84),(R u84 Z972 84)⟩,(R u109 Z1906 109),(R Z2781 u126 126),(R (R Z4923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5459,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,(R (R Z7233 u24 24) u88 88),Z1344,Z1344⟩,Z2187,(R u60 Z3062 60)⟩,⟨⟨Z308,Z6172,Z308,Z308⟩,⟨(R u93 Z1494 93),(R (R Z7667 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2331 45),Z3505⟩,⟨⟨(R Z563 u76 76),Z6528,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1789 u33 33),Z7819,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2576 49),Z3866⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z6842,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,Z1968,Z2828,(R (R Z4967 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5592,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1369,(R Z7362 u104 104),Z1369,Z1369⟩,Z2231,Z3211⟩,⟨⟨(R Z350 u103 103),Z6270,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1554 29),Z7701,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3618⟩,⟨⟨(R u80 Z759 80),Z6578,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1825,(R u113 Z2615 113),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z1128,Z6872,Z1128,Z1128⟩,(R u39 Z2003 39),Z2867,(R (R Z4997 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,Z5859,Z174,Z174⟩,⟨Z1406,(R (R Z7509 u24 24) u88 88),Z1406,Z1406⟩,Z2253,Z3319⟩,⟨⟨(R u1 Z420 1),Z6426,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1593 93),Z7730,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u128 (R u80 Z2477 80) 128),Z3684⟩,⟨⟨(R u84 Z923 84),Z6640,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1848,(R u113 Z2713 113),Z4862⟩,⟨⟨Z1191,Z7054,Z1191,Z1191⟩,(R u45 Z2084 45),(R u62 (R u60 Z2958 60) 62),(R (R Z5025 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5042 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1196 u88 88),Z7091,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2122 109),(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z189 u76 76),(R Z5998 u104 104),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1411,(R (R (R Z7570 u24 24) u88 88) u104 104),Z1411,Z1411⟩,Z2269,Z3333⟩,⟨⟨(R u65 Z447 65),(R (R Z6450 u24 24) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7744 u104 104),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2507 113),Z3725⟩,⟨⟨Z929,Z6668,Z929,Z929⟩,Z1859,Z2734,(R (R (R (R Z4908 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5128 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1321,(R Z7145 u104 104),Z1321,Z1321⟩,Z2176,Z3045⟩,⟨⟨Z283,Z6074,Z283,Z283⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7654 u24 24) u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 Z2318 109),Z3462⟩,⟨⟨Z550,(R (R Z6482 u24 24) u88 88),Z550,Z550⟩,⟨Z1751,Z7783,Z1751,Z1751⟩,(R u113 Z2550 113),Z3823⟩,⟨⟨(R u84 Z1019 84),(R (R Z6820 u24 24) u88 88),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1935,(R Z2786 u126 126),(R (R Z4931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5509,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1349,Z7307,Z1349,Z1349⟩,Z2199,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u39 Z320 39),Z6228,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1499 93),(R (R Z7673 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2357 109),Z3542⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6542,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7840,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2588 49),Z3876⟩,⟨⟨(R u93 Z1076 93),Z6851,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z1974 u104 104),(R Z2837 u103 103),(R (R Z4973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5662,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1382,Z7494,Z1382,Z1382⟩,Z2237,(R u128 Z3246 128)⟩,⟨⟨Z357,(R (R Z6354 u24 24) u88 88),Z357,Z357⟩,⟨(R u29 Z1565 29),(R Z7708 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2420 109),Z3641⟩,⟨⟨(R u80 Z823 80),(R Z6601 u104 104),(R u80 Z823 80),(R u80 Z823 80)⟩,Z1830,(R u60 Z2645 60),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R Z1143 u88 88),(R (R Z6947 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u39 Z2037 39),Z2893,(R (R Z5006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5058 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1200,(R (R (R Z7110 u24 24) u88 88) u104 104),Z1200,Z1200⟩,Z2150,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z226 65),Z6012,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u60 Z1417 60),(R (R (R Z7635 u24 24) u88 88) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R Z2291 u76 76) u124 124),Z3351⟩,⟨⟨(R Z483 u12 12),(R (R Z6458 u24 24) u88 88),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7751,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2515 113),Z3739⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6704,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R Z1866 u104 104),Z2763,(R (R (R (R Z4912 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5212,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1327,Z7154,Z1327,Z1327⟩,Z2180,(R Z3049 u124 124)⟩,⟨⟨Z292,Z6114,Z292,Z292⟩,⟨(R u93 Z1487 93),(R (R Z7658 u24 24) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2322 109),Z3491⟩,⟨⟨Z556,Z6500,Z556,Z556⟩,⟨(R Z1759 u97 97),(R Z7799 u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨(R u84 Z1029 84),(R (R Z6825 u24 24) u88 88),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1943,(R u39 Z2797 39),(R (R Z4953 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5531,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1355,(R (R Z7334 u24 24) u88 88),Z1355,Z1355⟩,Z2219,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z332,(R (R Z6248 u24 24) u88 88),Z332,Z332⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7678 u24 24) u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u45 (R u39 Z2384 39) 45),Z3589⟩,⟨⟨Z742,Z6556,Z742,Z742⟩,Z1818,(R u113 Z2602 113),Z3880⟩,⟨⟨(R u93 Z1088 93),(R Z6858 u104 104),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u39 Z1984 39),Z2841,(R (R Z4986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5671,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1395,(R (R Z7502 u24 24) u88 88),Z1395,Z1395⟩,Z2241,(R u128 Z3300 128)⟩,⟨⟨Z380,(R (R Z6402 u24 24) u88 88),Z380,Z380⟩,⟨(R u29 Z1569 29),Z7715,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2456 u64 64),Z3649⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R Z6608 u104 104),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,Z1834,(R u84 Z2664 84),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z1147 u88 88),(R (R Z6975 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2044,(R u113 Z2928 113),(R (R Z5012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5095 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1286 93),Z7119,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2159,(R u60 Z3006 60)⟩,⟨⟨(R u65 Z239 65),Z6038,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1441 84),(R (R Z7643 u24 24) u88 88),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2299 45),Z3357⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z6466 u24 24) u88 88),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z7770 u104 104),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u49 Z2525 49),Z3762⟩,⟨⟨(R u84 Z969 84),(R (R Z6736 u24 24) u88 88),(R u84 Z969 84),(R u84 Z969 84)⟩,Z1871,Z2773,(R (R (R (R Z4917 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5439,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1336,(R (R (R Z7230 u24 24) u88 88) u104 104),Z1336,Z1336⟩,Z2184,(R u60 Z3056 60)⟩,⟨⟨(R Z298 u78 78),Z6132,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1491 93),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2326 109),Z3498⟩,⟨⟨(R Z560 u76 76),Z6518,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1763 u97 97),(R Z7805 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2558 113),Z3860⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z6832,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z1957,Z2818,(R (R Z4959 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5573,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1359,(R Z7345 u104 104),Z1359,Z1359⟩,Z2225,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z347,(R Z6262 u104 104),Z347,Z347⟩,⟨(R u93 Z1528 93),(R Z7689 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2394 45),Z3615⟩,⟨⟨(R u80 Z755 80),(R Z6572 u104 104),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1822,(R u113 Z2612 113),Z3885⟩,⟨⟨(R Z1116 u24 24),Z6864,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u39 Z1998 39),(R (R Z2864 u24 24) u64 64),(R (R Z4993 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5733,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1402,(R (R Z7506 u24 24) u88 88),Z1402,Z1402⟩,(R u60 Z2245 60),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z6416,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1590 93),Z7720,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2460 u16 16) u64 64),Z3677⟩,⟨⟨(R u84 Z920 84),(R Z6624 u104 104),(R u84 Z920 84),(R u84 Z920 84)⟩,Z1838,(R Z2675 u124 124),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z1186,(R Z7010 u104 104),Z1186,Z1186⟩,Z2050,Z2942,(R (R Z5020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5102 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),Z7132,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2171,Z3041⟩,⟨⟨Z266,Z6062,Z266,Z266⟩,⟨(R u29 Z1468 29),(R (R Z7648 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2314 109),Z3413⟩,⟨⟨Z512,(R (R Z6474 u24 24) u88 88),Z512,Z512⟩,⟨(R Z1735 u33 33),Z7776,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2530 49),Z3793⟩,⟨⟨Z980,Z6801,Z980,Z980⟩,(R u109 Z1917 109),(R Z2782 u126 126),(R (R Z4924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5460,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1345,(R (R Z7234 u24 24) u88 88),Z1345,Z1345⟩,Z2188,(R u60 Z3066 60)⟩,⟨⟨(R u39 Z309 39),(R (R Z6186 u24 24) u88 88),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1495 93),(R (R Z7668 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u62 (R u45 Z2332 45) 62),Z3506⟩,⟨⟨Z564,Z6534,Z564,Z564⟩,⟨Z1799,Z7820,Z1799,Z1799⟩,(R u49 Z2577 49),Z3868⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z6843,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z1969,Z2831,(R (R Z4968 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5608,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1370,(R Z7370 u104 104),Z1370,Z1370⟩,Z2232,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z351 u103 103),Z6278,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1555 29),Z7703,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 Z2398 45),Z3619⟩,⟨⟨Z776,Z6586,Z776,Z776⟩,Z1826,(R u113 Z2616 113),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z1138,Z6874,Z1138,Z1138⟩,(R u39 Z2032 39),(R u128 Z2868 128),(R (R Z4998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5982 u24 24) u88 88),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1407,(R (R Z7510 u24 24) u88 88),Z1407,Z1407⟩,(R u60 Z2254 60),Z3320⟩,⟨⟨(R u65 Z434 65),Z6434,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1594 93),(R Z7733 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u128 (R u80 Z2480 80) 128),Z3688⟩,⟨⟨(R u84 Z924 84),Z6644,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1852,(R u113 Z2714 113),Z4872⟩,⟨⟨Z1192,(R (R Z7083 u24 24) u88 88),Z1192,Z1192⟩,(R u109 Z2110 109),(R u62 (R u60 Z2959 60) 62),(R (R Z5028 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5043 u12 12) u76 76),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1197 u88 88),Z7092,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2128 109),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u1 Z195 1),Z6002,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1412,(R (R Z7571 u24 24) u88 88),Z1412,Z1412⟩,Z2270,Z3335⟩,⟨⟨Z455,(R (R Z6452 u24 24) u88 88),Z455,Z455⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7745 u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2508 113),Z3726⟩,⟨⟨(R Z934 u81 81),Z6690,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1860,(R u62 Z2748 62),(R (R (R (R Z4909 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5138 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1322,(R Z7146 u104 104),Z1322,Z1322⟩,Z2177,(R Z3046 u124 124)⟩,⟨⟨Z285,Z6078,Z285,Z285⟩,⟨(R u93 Z1484 93),(R (R Z7655 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2319 109),Z3464⟩,⟨⟨Z551,(R (R Z6484 u24 24) u88 88),Z551,Z551⟩,⟨Z1752,Z7785,Z1752,Z1752⟩,(R u113 Z2551 113),Z3826⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1936,Z2787,(R (R Z4933 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5521,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1350,(R (R Z7308 u24 24) u88 88),Z1350,Z1350⟩,Z2209,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z328,Z6240,Z328,Z328⟩,⟨Z1500,(R (R Z7674 u24 24) u88 88),Z1500,Z1500⟩,(R u109 Z2360 109),Z3564⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6544,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1814 u97 97) u103 103),(R u49 Z2589 49),Z3877⟩,⟨⟨(R u93 Z1077 93),Z6854,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1975,(R Z2838 u103 103),(R (R Z4979 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1384,Z7498,Z1384,Z1384⟩,Z2238,Z3263⟩,⟨⟨Z360,(R (R Z6356 u24 24) u88 88),Z360,Z360⟩,⟨(R u29 Z1566 29),(R Z7709 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u109 Z2421 109),Z3642⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R Z6602 u104 104),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,Z1831,(R Z2651 u20 20),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R Z1144 u88 88),(R (R Z6971 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u39 Z2038 39),(R u49 Z2895 49),(R (R Z5007 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5063 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R (R Z7111 u24 24) u88 88),Z1254,Z1254⟩,Z2151,Z2999⟩,⟨⟨(R u65 Z227 65),Z6024,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u60 Z1420 60),(R (R Z7636 u24 24) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R Z2293 u76 76) u124 124),Z3352⟩,⟨⟨Z495,(R (R Z6460 u24 24) u88 88),Z495,Z495⟩,⟨(R u128 (R u80 Z1642 80) 128),Z7754,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3756⟩,⟨⟨(R Z962 u17 17),(R (R Z6719 u24 24) u88 88),(R Z962 u17 17),(R Z962 u17 17)⟩,(R Z1867 u104 104),Z2764,(R (R (R (R Z4914 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5284,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1329,(R Z7180 u104 104),Z1329,Z1329⟩,Z2181,(R Z3050 u124 124)⟩,⟨⟨(R Z294 u78 78),Z6118,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1488 93),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2323 109),Z3493⟩,⟨⟨Z557,(R Z6502 u104 104),Z557,Z557⟩,⟨(R Z1760 u97 97),(R Z7800 u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2555 113),Z3831⟩,⟨⟨(R u84 Z1030 84),(R (R Z6826 u24 24) u88 88),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1946,(R u39 Z2807 39),(R (R Z4954 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5541,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1356,(R (R (R Z7335 u24 24) u88 88) u104 104),Z1356,Z1356⟩,Z2222,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z334,Z6252,Z334,Z334⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7680 u24 24) u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u45 Z2385 45),Z3595⟩,⟨⟨(R Z746 u16 16),Z6560,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1819,(R u113 Z2603 113),Z3881⟩,⟨⟨(R Z1091 u81 81),(R Z6859 u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u39 Z1987 39),Z2843,(R (R Z4987 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5694,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1396,(R (R Z7503 u24 24) u88 88),Z1396,Z1396⟩,Z2242,(R u128 Z3310 128)⟩,⟨⟨(R u80 Z381 80),(R (R Z6404 u24 24) u88 88),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1580 93),Z7716,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2457 u16 16),Z3651⟩,⟨⟨Z883,(R Z6614 u104 104),Z883,Z883⟩,Z1835,(R u84 Z2667 84),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z1148,(R (R Z6978 u24 24) u88 88),Z1148,Z1148⟩,Z2045,(R u113 Z2933 113),(R (R Z5015 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5097 u14 14) u78 78),Z35,Z35⟩,⟨(R u93 Z1287 93),(R Z7120 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2165,(R u60 Z3009 60)⟩,⟨⟨Z244,Z6050,Z244,Z244⟩,⟨(R u84 Z1444 84),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2303 45),Z3359⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z6468 u24 24) u88 88),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1712,(R Z7771 u104 104),Z1712,Z1712⟩,(R u49 Z2526 49),Z3763⟩,⟨⟨(R u84 Z970 84),Z6743,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u45 (R u39 Z1873 39) 45),Z2776,(R (R (R (R Z4920 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5444,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R (R Z7231 u24 24) u88 88),Z1341,Z1341⟩,Z2185,(R u60 Z3060 60)⟩,⟨⟨(R Z299 u78 78),(R Z6140 u104 104),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1492 93),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2328 109),Z3500⟩,⟨⟨(R Z561 u76 76),Z6524,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1765,(R Z7806 u104 104),Z1765,Z1765⟩,Z2574,Z3861⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z6840 u104 104),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z1960,Z2820,(R (R Z4960 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5576,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,(R Z7354 u104 104),Z1360,Z1360⟩,Z2229,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R Z348 u103 103),(R Z6264 u104 104),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1531 93),Z7690,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2395 45),Z3616⟩,⟨⟨(R u80 Z756 80),Z6574,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1823,(R u113 Z2613 113),Z3886⟩,⟨⟨(R Z1119 u24 24),Z6867,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u39 Z1999 39),(R (R Z2865 u24 24) u64 64),(R (R Z4995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z5774,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1403,(R (R Z7507 u24 24) u88 88),Z1403,Z1403⟩,(R u60 Z2248 60),(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z406,(R Z6418 u104 104),Z406,Z406⟩,⟨(R u93 Z1591 93),Z7721,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2461 u16 16) u64 64),Z3680⟩,⟨⟨(R u84 Z921 84),Z6630,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1846,(R u49 Z2682 49),Z4829⟩,⟨⟨Z1187,(R Z7011 u104 104),Z1187,Z1187⟩,Z2056,Z2946,(R (R Z5022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5117 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1304 u81 81),(R Z7137 u104 104),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2173,Z3042⟩,⟨⟨Z270,Z6066,Z270,Z270⟩,⟨(R u29 Z1470 29),(R (R Z7649 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2315 109),Z3417⟩,⟨⟨Z531,(R (R Z6476 u24 24) u88 88),Z531,Z531⟩,⟨(R Z1736 u33 33),Z7777,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2531 49),Z3794⟩,⟨⟨(R Z988 u81 81),Z6813,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R Z1920 u97 97) u103 103),Z2783,(R (R Z4926 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z5464,Z87,Z87⟩,⟨Z1346,(R Z7249 u104 104),Z1346,Z1346⟩,Z2189,(R u60 Z3067 60)⟩,⟨⟨(R u39 Z310 39),(R (R Z6188 u24 24) u88 88),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1496 93),(R (R Z7669 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u62 (R u45 Z2335 45) 62),Z3528⟩,⟨⟨Z618,Z6536,Z618,Z618⟩,⟨Z1800,Z7821,Z1800,Z1800⟩,(R u49 Z2578 49),Z3873⟩,⟨⟨Z1042,(R Z6848 u104 104),Z1042,Z1042⟩,(R Z1971 u104 104),(R Z2834 u103 103),(R (R Z4969 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5610,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1376,(R Z7372 u104 104),Z1376,Z1376⟩,Z2233,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z352 u103 103),Z6280,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1556 29),(R Z7705 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2409 109),Z3632⟩,⟨⟨(R u80 Z811 80),Z6592,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1827,(R u113 Z2617 113),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z1139,Z6875,Z1139,Z1139⟩,(R u39 Z2033 39),(R u128 Z2871 128),(R (R Z5001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5984 u24 24) u88 88),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1408,Z7528,Z1408,Z1408⟩,(R u60 Z2256 60),Z3323⟩,⟨⟨(R u65 Z440 65),Z6436,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1595 93),(R Z7741 u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2490 49),Z3691⟩,⟨⟨(R u84 Z925 84),Z6648,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1853,(R u113 Z2719 113),(R (R (R (R Z4904 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨Z1193,Z7084,Z1193,Z1193⟩,(R u109 Z2115 109),(R u62 Z2965 62),(R (R Z5036 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5046 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1198 u88 88),Z7093,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2136,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u1 Z206 1),Z6004,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1413,Z7592,Z1413,Z1413⟩,Z2273,Z3337⟩,⟨⟨Z459,(R (R Z6454 u24 24) u88 88),Z459,Z459⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7748,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2511 113),Z3729⟩,⟨⟨Z936,Z6694,Z936,Z936⟩,Z1864,(R u62 Z2749 62),(R (R (R (R Z4910 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5147 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1323,Z7152,Z1323,Z1323⟩,Z2178,(R Z3047 u124 124)⟩,⟨⟨Z286,Z6094,Z286,Z286⟩,⟨(R u93 Z1485 93),(R (R Z7656 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2320 109),Z3465⟩,⟨⟨Z554,(R (R Z6486 u24 24) u88 88),Z554,Z554⟩,⟨Z1755,(R Z7797 u104 104),Z1755,Z1755⟩,(R u113 Z2552 113),Z3827⟩,⟨⟨(R u84 Z1024 84),(R (R Z6822 u24 24) u88 88),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z1937,(R u39 Z2795 39),(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5526,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1351,Z7310,Z1351,Z1351⟩,Z2212,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z329,Z6244,Z329,Z329⟩,⟨(R u29 Z1501 29),(R (R Z7675 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2381 u78 78) u126 126),Z3566⟩,⟨⟨Z724,Z6546,Z724,Z724⟩,(R Z1815 u97 97),(R u49 Z2590 49),Z3878⟩,⟨⟨(R u93 Z1082 93),(R Z6856 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z1976 u104 104),(R Z2839 u103 103),(R (R Z4980 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z5667,Z139,Z139⟩,⟨Z1385,Z7499,Z1385,Z1385⟩,Z2239,(R u128 Z3298 128)⟩,⟨⟨Z366,Z6376,Z366,Z366⟩,⟨(R u29 Z1567 29),(R Z7710 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 Z2424 109),Z3644⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R Z6604 u104 104),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,Z1832,Z2660,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R Z1145 u88 88),(R (R Z6973 u24 24) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u39 Z2039 39),(R u113 Z2921 113),(R (R Z5008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5090 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),(R (R Z7112 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2152,(R u60 Z3004 60)⟩,⟨⟨(R u65 Z232 65),Z6030,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1426 60),(R (R Z7637 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2294 u76 76) u124 124),Z3353⟩,⟨⟨Z505,(R (R (R Z6462 u24 24) u88 88) u104 104),Z505,Z505⟩,⟨(R u80 Z1644 80),Z7756,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2522,Z3758⟩,⟨⟨(R u84 Z967 84),(R Z6723 u104 104),(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z1869 u104 104),Z2770,(R (R (R (R Z4915 u12 12) u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1330,(R (R Z7203 u24 24) u88 88),Z1330,Z1330⟩,Z2182,(R u60 Z3054 60)⟩,⟨⟨(R Z295 u78 78),(R (R Z6122 u24 24) u88 88),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1489 93),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2324 109),Z3495⟩,⟨⟨Z558,(R Z6504 u104 104),Z558,Z558⟩,⟨(R Z1761 u97 97),(R Z7801 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2556 113),Z3832⟩,⟨⟨(R u84 Z1031 84),Z6829,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1948,Z2815,(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5547,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1357,(R (R Z7336 u24 24) u88 88),Z1357,Z1357⟩,Z2223,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z340,Z6256,Z340,Z340⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7682 u24 24) u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u45 Z2386 45),Z3613⟩,⟨⟨(R Z747 u16 16),Z6564,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1820,(R u113 Z2604 113),Z3882⟩,⟨⟨Z1095,(R Z6861 u104 104),Z1095,Z1095⟩,(R u39 Z1990 39),Z2846,(R (R Z4990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5697,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1400,(R (R (R Z7504 u24 24) u88 88) u104 104),Z1400,Z1400⟩,Z2243,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨(R u80 Z384 80),Z6408,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1581 93),Z7718,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2458 u16 16) u64 64),Z3672⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6618 u104 104),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1836,(R u84 Z2670 84),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z1167,Z6994,Z1167,Z1167⟩,Z2046,(R u113 Z2934 113),(R (R Z5016 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5098 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),Z7124,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2166,Z3037⟩,⟨⟨Z247,(R (R Z6054 u24 24) u88 88),Z247,Z247⟩,⟨(R u84 Z1450 84),(R (R Z7645 u24 24) u88 88),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R (R u45 Z2312 45) u61 61),Z3375⟩,⟨⟨(R Z509 u76 76),(R (R Z6470 u24 24) u88 88),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1733 u33 33),(R Z7772 u104 104),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u49 Z2528 49),Z3767⟩,⟨⟨(R u84 Z971 84),Z6774,(R u84 Z971 84),(R u84 Z971 84)⟩,(R u109 Z1905 109),Z2779,(R (R Z4922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5450,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1343,(R (R Z7232 u24 24) u88 88),Z1343,Z1343⟩,Z2186,(R u60 Z3061 60)⟩,⟨⟨Z300,Z6142,Z300,Z300⟩,⟨(R u93 Z1493 93),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2330 45),Z3503⟩,⟨⟨(R Z562 u76 76),Z6526,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u39 Z1770 39),(R Z7809 u104 104),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2575,Z3864⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z6841,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z1967,Z2822,(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1368,Z7357,Z1368,Z1368⟩,Z2230,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R Z349 u103 103),Z6268,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1552 u78 78) u126 126),(R Z7697 u104 104),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,(R u45 (R u39 Z2396 39) 45),Z3617⟩,⟨⟨(R u80 Z758 80),Z6576,(R u80 Z758 80),(R u80 Z758 80)⟩,Z1824,(R u113 Z2614 113),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨Z1127,Z6869,Z1127,Z1127⟩,(R u39 Z2001 39),(R (R Z2866 u24 24) u64 64),(R (R Z4996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5785,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1404,(R (R Z7508 u24 24) u88 88),Z1404,Z1404⟩,(R u60 Z2250 60),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨(R u1 Z408 1),(R Z6420 u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1592 93),Z7723,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u128 (R u80 Z2471 80) 128),Z3682⟩,⟨⟨(R u84 Z922 84),Z6638,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1847,(R u113 Z2708 113),Z4848⟩,⟨⟨Z1190,Z7017,Z1190,Z1190⟩,Z2083,(R u62 (R u60 Z2947 60) 62),(R (R Z5023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5120 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,Z7138,Z1307,Z1307⟩,Z2174,Z3043⟩,⟨⟨Z276,(R Z6070 u104 104),Z276,Z276⟩,⟨(R u29 Z1473 29),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2316 109),Z3427⟩,⟨⟨(R Z534 u12 12),(R (R Z6478 u24 24) u88 88),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1749,Z7778,Z1749,Z1749⟩,(R u49 Z2532 49),Z3799⟩,⟨⟨(R u84 Z1017 84),(R (R Z6818 u24 24) u88 88),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1924,(R Z2784 u126 126),(R (R Z4928 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z5468,Z88,Z88⟩,⟨Z1347,Z7252,Z1347,Z1347⟩,Z2197,(R u60 Z3068 60)⟩,⟨⟨Z314,Z6208,Z314,Z314⟩,⟨(R u93 Z1497 93),(R (R Z7670 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u62 (R u45 Z2337 45) 62),Z3531⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6538 u104 104),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1811,Z7823,Z1811,Z1811⟩,(R u49 Z2579 49),Z3874⟩,⟨⟨(R u29 Z1044 29),Z6849,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1972 u104 104),Z2835,(R (R Z4970 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1380,(R Z7375 u104 104),Z1380,Z1380⟩,Z2235,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z353,Z6288,Z353,Z353⟩,⟨(R u29 Z1557 29),(R Z7706 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2411 109),Z3633⟩,⟨⟨(R u80 Z812 80),Z6594,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1828,Z2626,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1140,(R (R Z6889 u24 24) u88 88),Z1140,Z1140⟩,(R u39 Z2034 39),(R u128 Z2877 128),(R (R Z5003 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5992,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1409,Z7529,Z1409,Z1409⟩,(R u60 Z2259 60),Z3325⟩,⟨⟨(R u65 Z441 65),Z6442,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1606,(R Z7742 u104 104),Z1606,Z1606⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3708⟩,⟨⟨Z926,Z6656,Z926,Z926⟩,Z1854,(R u113 Z2720 113),(R (R (R (R Z4906 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨Z1194,Z7086,Z1194,Z1194⟩,(R u109 Z2116 109),Z2982,(R (R Z5037 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22270 ok22270)
