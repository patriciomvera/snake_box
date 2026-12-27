import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 882802294390292528) (lf 57349)) (node (lf 26941055082509) (lf 11543273516) (lf 6789194534027151147028) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 1135023662652096528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144037465621446814) (lf 9371900852629469298742) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 81000833945388945089052676) (lf 3211601) (lf 1130534362313244752) (lf 81000833945388945089052676)) (node (lf 4362477585) (lf 12214362166) (lf 8707755005684329529380) (lf 4362477585)) (node (lf 59928820162629) (lf 139648446742556) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 138552156323916) (lf 7449927751) (lf 7449927751))) (node (node (lf 1237015) (lf 3539325) (lf 882795696045457444) (lf 1237015)) (node (lf 135802102669479) (lf 1597518) (lf 8560226106682844512324) (lf 135802102669479)) (node (lf 5839151123) (lf 7527136367765052981292) (lf 5839151123) (lf 5839151123)) (node (lf 139654017663150) (lf 130852286693486) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 15101075613) (lf 954852741669879836) (lf 6125057699778824273932) (lf 15101075613)) (node (lf 4094009373) (lf 954849988058529808) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 1008901980485697582) (lf 778333) (lf 778333)) (node (lf 2007273) (lf 137998642118676) (lf 2007273) (lf 2007273)))) (node (node (node (lf 873787397950750854) (lf 3326251) (lf 1107982275759226928) (lf 873787397950750854)) (node (lf 130304812916909) (lf 963877534318641198) (lf 8560027923010472411158) (lf 130304812916909)) (node (lf 98531217821732469624815622) (lf 8264916049926136627228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 954868679756595264) (lf 876645) (lf 876645))) (node (node (lf 43433863553039) (lf 3440987) (lf 1130534364192292972) (lf 43433863553039)) (node (lf 16308953267) (lf 963875884313002048) (lf 9002803832771928522790) (lf 16308953267)) (node (lf 130306155323533) (lf 8264961087021922041886) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621353597059760200) (lf 117661971955796) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118209782145159) (lf 107213926793232) (lf 891809492369981488) (lf 118209782145159)) (node (lf 3825655861) (lf 1144030862041055267) (lf 1108015258624950360) (lf 3825655861)) (node (lf 64327135043605) (lf 963864884029276204) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 1130511268005314572) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3557138469) (lf 878296495940796446) (lf 1107962482066653196) (lf 3557138469)) (node (lf 4362592287) (lf 864786790262095888) (lf 4362592287) (lf 4362592287)) (node (lf 1827027) (lf 139649654702126) (lf 1827027) (lf 1827027)) (node (lf 16980549869) (lf 1130517865746268182) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 936856485035114564) (lf 13355786375)) (node (lf 61026049777679) (lf 918833290969448500) (lf 8560181045397803286550) (lf 61026049777679)) (node (lf 57729796874311) (lf 819740899323330588) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 139650862661696) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398543) (lf 3342691) (lf 666610819303374862) (lf 44533509398543)) (node (lf 134702322573477) (lf 918844288233209928) (lf 7305739412282139934768) (lf 134702322573477)) (node (lf 61028197523471) (lf 1008893184392675358) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429645) (lf 85221547507724) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 237595) (lf 116559171977232) (lf 107761267048516) (lf 237595)) (node (lf 499755) (lf 15033172003) (lf 499755) (lf 499755)) (node (lf 65426915254343) (lf 9372080991117006307372) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443416757) (lf 747682759824424974) (lf 16443416757) (lf 16443416757))) (node (node (lf 1035927981531652258) (lf 963859941058854942) (lf 738668410120208398) (lf 1035927981531652258)) (node (lf 17114325167) (lf 918834384642424848) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 9298077846437966217268) (lf 8389369941) (lf 8389369941)) (node (lf 17114603713) (lf 90170356072484) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 9597722763) (lf 3227975) (lf 108862053744710) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1135006073083625524) (lf 792723700276658212) (lf 7010555477762724118670)) (node (lf 128107132035209) (lf 963856087936253980) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 138551887888456) (lf 16443580645) (lf 16443580645))) (node (node (lf 1946329107) (lf 3228021) (lf 936830095480979476) (lf 1946329107)) (node (lf 31339772698647) (lf 13690830883) (lf 7674737348549831868472) (lf 31339772698647)) (node (lf 12396644407632502292552) (lf 7527055302971760164908) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1067481769849749676) (lf 101165472743480) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12684861581) (lf 711654507528044572) (lf 135249057988696) (lf 12684861581)) (node (lf 1564827) (lf 1144052854756982908) (lf 1564827) (lf 1564827)) (node (lf 1108007568553951430) (lf 8265006131814288850990) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783975) (lf 1071941932995690510) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400875) (lf 819749701120606252) (lf 9076689875064563744782) (lf 1400875)) (node (lf 1581241) (lf 954873077803057168) (lf 1581241) (lf 1581241)) (node (lf 6510338135) (lf 8265006136212335362102) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 936839992360697894) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 936845489918836784) (lf 155659)) (node (lf 90671650296583557193433100) (lf 1135014320024813612) (lf 882786896731209748) (lf 90671650296583557193433100)) (node (lf 125908377215173) (lf 16912449552) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 9298167919530025418806) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093899) (lf 3391829) (lf 129752774836312) (lf 112710479093899)) (node (lf 105564995961004) (lf 1144014371850010678) (lf 8560226089090658467876) (lf 105564995961004)) (node (lf 100344827939109294114947140) (lf 7895981169550786134046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 14227767374) (lf 16040927463) (lf 16040927463))) (node (node (lf 3691241495) (lf 3441023) (lf 1062939681140604964) (lf 3691241495)) (node (lf 135801968418967) (lf 139646433083459) (lf 8560226107782356140102) (lf 135801968418967)) (node (lf 14295916691) (lf 9298023798844391161900) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 135250333204598) (lf 7986913395) (lf 7986913395))) (node (node (lf 123158188507292) (lf 1008913529384468508) (lf 7305649320498383061004) (lf 123158188507292)) (node (lf 12953559213) (lf 1144001175226662928) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 8265096203806836424750) (lf 761883) (lf 761883)) (node (lf 135256306679992) (lf 1130534358286712852) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 936849887965347896) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 11678277678) (lf 6789149499130388987926) (lf 6936768500368374268044)) (node (lf 127007083520135) (lf 6715398554930970476572) (lf 127007083520135) (lf 127007083520135)) (node (lf 942147) (lf 1144019866924728384) (lf 942147) (lf 942147))) (node (node (lf 81605370723245044590043142) (lf 3375457) (lf 1130537662861443182) (lf 81605370723245044590043142)) (node (lf 64324987412517) (lf 1008911876090257472) (lf 7674674288259443916838) (lf 64324987412517)) (node (lf 8707854109071898132676) (lf 105563719991326) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 138552693194836) (lf 1925227) (lf 1925227))) (node (node (lf 963870385950048390) (lf 98960543219728) (lf 1098975075229401136) (lf 963870385950048390)) (node (lf 466999) (lf 1008923970718318627) (lf 466999) (lf 466999)) (node (lf 117112149942421) (lf 1144008871808450604) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724904574675183108148) (lf 1130517865075179532) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 98967590576290) (lf 819744752982736926) (lf 666610816082149390) (lf 98967590576290)) (node (lf 8523341879) (lf 954858784151683088) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 7822239241346715402292) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529086) (lf 1062934734277804054) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 107760394633284) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 954862087988478004) (lf 9076843001849941131286) (lf 91277957943850287122169870)) (node (lf 57730333745221) (lf 7527136358968959959068) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 112163608428616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 792711608869978126) (lf 10035389090457605750796)) (node (lf 101716973625493) (lf 1135017065582231619) (lf 9076626843361478115376) (lf 101716973625493)) (node (lf 100949364644900102929432590) (lf 9298113863140357341214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429720636300764741676) (lf 85222084378644) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1286299) (lf 117653516083216) (lf 108860778676294) (lf 1286299)) (node (lf 516139) (lf 1135030262339436640) (lf 516139) (lf 516139)) (node (lf 47834326425623) (lf 7084369475098456277038) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298262528114529304756) (lf 882790748645785614) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3288653861) (lf 10940039198) (lf 6494001589552452780046) (lf 3288653861)) (node (lf 11806208975238779568176) (lf 1135007169977434128) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389369885) (lf 116560312827956) (lf 8389369885) (lf 8389369885)) (node (lf 139654889996480) (lf 1062939682415673380) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 13624270987) (lf 3457353) (lf 1062958374113345606) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 1144013269854871604) (lf 9002803831672416895012) (lf 8781505959783715618958)) (node (lf 1044945627757707400) (lf 1144000075715428380) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676933) (lf 1008918473160114252) (lf 15906676933) (lf 15906676933))) (node (node (lf 5704491029) (lf 3211639) (lf 792716006916489238) (lf 5704491029)) (node (lf 65424633258023) (lf 1135019264605519939) (lf 936849883469054008) (lf 65424633258023)) (node (lf 12396644407632368042000) (lf 9297942734051098345516) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 108862054137926) (lf 1957999) (lf 1957999))) (node (node (lf 10551816850382935736334) (lf 810737553593761820) (lf 1108013060809736296) (lf 10551816850382935736334)) (node (lf 2056371) (lf 783712100156669968) (lf 2056371) (lf 2056371)) (node (lf 1108007568553853078) (lf 7527172397661583638574) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 1130485979774369812) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745468587) (lf 918841537910636588) (lf 9076861011850404134926) (lf 11745468587)) (node (lf 614467) (lf 112155421147152) (lf 614467) (lf 614467)) (node (lf 6376054863) (lf 7896107283534492270646) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 1044926383417786406) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1044931880975925296) (lf 1204359)) (node (lf 97318390292621) (lf 819750800632234030) (lf 9076861015148939018260) (lf 97318390292621)) (node (lf 1026937276696404162) (lf 6715326497336932417564) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1585320401323098192) (lf 9372080996614564446262) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112160656171146) (lf 3424599) (lf 138005084799064) (lf 112160656171146)) (node (lf 3691421747) (lf 918839882200670272) (lf 9003074047650059616292) (lf 3691421747)) (node (lf 114912724082885) (lf 783713201815928862) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 14362001486) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 1597475) (lf 882796795557085222) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1008922877850550356) (lf 9076843028238220197958) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 7896107278036934131756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 698140415009931276) (lf 16577880275) (lf 16577880275))) (node (node (lf 319523) (lf 13087506460) (lf 6789149493632830849036) (lf 319523)) (node (lf 12685058205) (lf 864785690750451728) (lf 12685058205) (lf 12685058205)) (node (lf 778267) (lf 8265105211006091182126) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 1130494776001740822) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617368583) (lf 3522863) (lf 1044936279022436408) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 1144009973803499566) (lf 792716003695263766) (lf 8707709974640019669132)) (node (lf 1035937878814244998) (lf 7895990175650529263644) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 9371900858127027437632) (lf 1990885) (lf 1990885))) (node (node (lf 783713206178758790) (lf 3490145) (lf 675616919046504460) (lf 783713206178758790)) (node (lf 64324987297813) (lf 12885450816) (lf 8560181054193896308774) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 9298059819944828796958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 9298167937122211463254) (lf 15906726091) (lf 15906726091))) (node (node (lf 5972877333) (lf 105557613084688) (lf 936849886690279480) (lf 5972877333)) (node (lf 532537) (lf 14362001475) (lf 532537) (lf 532537)) (node (lf 1098999269653364932) (lf 9371900847131911159852) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662517) (lf 1130531059214909452) (lf 16443662517) (lf 16443662517))) (node (node (lf 1026919682631049378) (lf 900806791725080606) (lf 7305586271203111387150) (lf 1026919682631049378)) (node (lf 12953575607) (lf 1135002771930857488) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 864790089736650804) (lf 1663131) (lf 1663131)) (node (lf 17114783983) (lf 1130494776941264932) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1122438) (lf 3547567) (lf 1062957274601717828) (lf 1122438)) (node (lf 97318524477583) (lf 963877534721294388) (lf 7305658340891777351716) (lf 97318524477583)) (node (lf 128106595147973) (lf 9298023790048298139676) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 1135017065582280776) (lf 7047258149) (lf 7047258149))) (node (node (lf 10134659219) (lf 3309933) (lf 1044913188003184654) (lf 10134659219)) (node (lf 134702322458773) (lf 112163272900684) (lf 936845485422542896) (lf 134702322458773)) (node (lf 44535523155985) (lf 123155906297886) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639725) (lf 90170356465700) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286173) (lf 1335312) (lf 1044949471886901328) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 1144037459110920259) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103367511432038939215151174) (lf 7822239238048180518958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975162455) (lf 936826793187565582) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7046832167) (lf 1134993975838007326) (lf 7305703364793423233038) (lf 7046832167)) (node (lf 1441187618913452080) (lf 105558351282192) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101304989) (lf 123157382692916) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 792724804284579878) (lf 3293443) (lf 3293443)))) (node (node (node (lf 42332338626571) (lf 3391821) (lf 1130538759688732742) (lf 42332338626571)) (node (lf 35737416622125) (lf 900819985864613942) (lf 828752497295687716) (lf 35737416622125)) (node (lf 5302231115) (lf 9371900838335818137628) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 8265096220299510841420) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339626131) (lf 3187075) (lf 936831194992607254) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 116553870327875) (lf 1071957873766629432) (lf 93696104730989123407855638)) (node (lf 14027423944) (lf 9297969755648862617644) (lf 14027423944) (lf 14027423944)) (node (lf 69826438291503) (lf 9127526427) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546511) (lf 864780749122306076) (lf 639588118806249484) (lf 10671546511)) (node (lf 9224227824150015983770) (lf 10469212176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287348809) (lf 918829986730311726) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310192311) (lf 1130500273425743892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15772016811) (lf 954857684640227372) (lf 6789140490831622602772) (lf 15772016811)) (node (lf 1663171) (lf 1144026463994478608) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 918834384776822838) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 1071947981182058534) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 1071953478740197424) (lf 1335435)) (node (lf 103915728511141) (lf 918841538044854318) (lf 7231862349700968775702) (lf 103915728511141)) (node (lf 56630687948871) (lf 9297870667660967264284) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101305041) (lf 7822338327135587500096) (lf 15101305041) (lf 15101305041))) (node (node (lf 43431850270731) (lf 3211609) (lf 1130534363923857512) (lf 43431850270731)) (node (lf 12282405043) (lf 107215269249088) (lf 7674638259462424887334) (lf 12282405043)) (node (lf 130305886871693) (lf 7527082316872943042590) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 16912449614) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782145171) (lf 89620801110032) (lf 1062940780652232742) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 14228676692) (lf 1098992666073038928) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 112161729380396) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 792718755963994124) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 1144003926019784732) (lf 882782498684698636) (lf 1368227)) (node (lf 16980091037) (lf 11543085072) (lf 16980091037) (lf 16980091037)) (node (lf 1810643) (lf 123156980039726) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347516) (lf 1130504671606538262) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4765048839) (lf 3522869) (lf 1130534360702631992) (lf 4765048839)) (node (lf 61026184060967) (lf 864790088998453300) (lf 828744800714293270) (lf 61026184060967)) (node (lf 44535120453701) (lf 9371729701549977747484) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 123158187999296) (lf 1990887) (lf 1990887))) (node (node (lf 95668115988614) (lf 3195235) (lf 936825697434468364) (lf 95668115988614)) (node (lf 101716973740197) (lf 1135014321366990912) (lf 1044926379995103270) (lf 101716973740197)) (node (lf 44535523106831) (lf 112160789856286) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023324234301610) (lf 138553498501216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 153937533648916) (lf 112161125400592) (lf 1098979473275912248) (lf 153937533648916)) (node (lf 12953526453) (lf 1135024766928781398) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 9298167914032467279916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 698140415144149006) (lf 16980549845) (lf 16980549845))) (node (node (lf 100617059360903) (lf 86866653634590) (lf 6125057700878335901710) (lf 100617059360903)) (node (lf 12819292335) (lf 12080021520) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 8265042163909842763828) (lf 6510321741) (lf 6510321741)) (node (lf 2089213) (lf 1130504672546062372) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1638537) (lf 3260741) (lf 1130537660042870852) (lf 1638537)) (node (lf 96218744414351) (lf 12080021539) (lf 8707610890496253411364) (lf 96218744414351)) (node (lf 128106595147913) (lf 7822338307344378200092) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 8265105225299742343240) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161207443) (lf 3309935) (lf 738671711876317204) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 963882483530252364) (lf 1071953475720118320) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 9372080983420424912926) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 96766150443035) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038606860) (lf 138546787147792) (lf 127552476479576) (lf 10478164998020038606860)) (node (lf 1548443) (lf 16913031292) (lf 1548443) (lf 1548443)) (node (lf 118211661586583) (lf 9297978763947629002798) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 137998239465486) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7046897701) (lf 1144021518340046878) (lf 828740402667782158) (lf 7046897701)) (node (lf 1581247) (lf 12885426192) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 7379562420672666271798) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 882796796832153638) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 3359055) (lf 1044949473161969744) (lf 24740957921293)) (node (lf 35737416622097) (lf 963870386754863158) (lf 882795692824231972) (lf 35737416622097)) (node (lf 13758980235) (lf 123155772080156) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 8265105227498765598796) (lf 7986815079) (lf 7986815079))) (node (node (lf 98966516703378) (lf 3416479) (lf 1107967980832997398) (lf 98966516703378)) (node (lf 101717107957911) (lf 123156241842254) (lf 7674737355146901635140) (lf 101717107957911)) (node (lf 1728595) (lf 8264961094718503436332) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 127553751810152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8191210140077751713934) (lf 918823944650850332) (lf 6789077436038792790028) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 810734797835190288) (lf 8389140541) (lf 8389140541)) (node (lf 6510288981) (lf 9298077843139431333934) (lf 6510288981) (lf 6510288981)) (node (lf 16577896633) (lf 891797948303196180) (lf 16577896633) (lf 16577896633))) (node (node (lf 59926672416811) (lf 1008900885470511148) (lf 738671708655091732) (lf 59926672416811)) (node (lf 55531042086981) (lf 138546787237904) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 963870381587415094) (lf 15101321375) (lf 15101321375)) (node (lf 3391763) (lf 828759092217905179) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 1130511270421233712) (lf 90117)) (node (lf 59926672416805) (lf 13087637548) (lf 792714904183635988) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 1144030862041055248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 117659958689846) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 1130537660848177232) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 13087719478) (lf 8781541981979301953572) (lf 106114751783085)) (node (lf 44535388872717) (lf 9372080982320913285148) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 139651667968076) (lf 7449927719) (lf 7449927719))) (node (node (lf 2080563219) (lf 3359103) (lf 936838891574001700) (lf 2080563219)) (node (lf 135802102669463) (lf 138546787237955) (lf 1044942872669519940) (lf 135802102669463)) (node (lf 102158438002440724053245970) (lf 864785691690139692) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139654017630382) (lf 138004682309742) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12886196380) (lf 954870333855924252) (lf 6493992581253686394892) (lf 12886196380)) (node (lf 8389107757) (lf 963857187447488528) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 11677581358) (lf 761939) (lf 761939)) (node (lf 2007225) (lf 1130531059751780372) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 1130538758212337712) (lf 1409392645)) (node (lf 130304007577741) (lf 1008901984982138926) (lf 8707601875600417259542) (lf 130304007577741)) (node (lf 98531217821735768159698950) (lf 94568469331996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942181) (lf 1008911876090347584) (lf 942181) (lf 942181))) (node (node (lf 43433863667727) (lf 3473755) (lf 1130537662727225452) (lf 43433863667727)) (node (lf 16308920467) (lf 963875879145463872) (lf 9076590809066900946982) (lf 16308920467)) (node (lf 130306960629957) (lf 100066161770526) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257865) (lf 9371909876321398472788) (lf 15638257865) (lf 15638257865))) (node (node (lf 819742003734659206) (lf 95668450738192) (lf 936845488643768368) (lf 819742003734659206)) (node (lf 3825655861) (lf 1144030864524427348) (lf 9076861061328427384936) (lf 3825655861)) (node (lf 102762974726248130400632900) (lf 1008900880974069804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 891797947766325260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078338053) (lf 878297595452440606) (lf 9076861010750892507148) (lf 29140078338053)) (node (lf 8523358271) (lf 900815587817930768) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 9372080992216517935150) (lf 1827019) (lf 1827019)) (node (lf 16980484317) (lf 85222218203158) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 1130517868833275972) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 918833285130903604) (lf 936831191771381782) (lf 91276186993368266130636814)) (node (lf 57730333745223) (lf 7822239228152575868956) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925283) (lf 9372081002112122585152) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398541) (lf 3178857) (lf 675618018558132238) (lf 44533509398541)) (node (lf 134702322573461) (lf 109956397858883) (lf 828759094365454384) (lf 134702322573461)) (node (lf 100949364644900102929465414) (lf 10603839518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429613) (lf 137998105640972) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 253979) (lf 116553870237712) (lf 1044942874817134660) (lf 253979)) (node (lf 499739) (lf 15033720928) (lf 499739) (lf 499739)) (node (lf 48934106488855) (lf 7527082325669036064814) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 1130494775464869902) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1035923583015338118) (lf 963857187447791646) (lf 8560027918612425900046) (lf 1035923583015338118)) (node (lf 17114325151) (lf 100060793061392) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 9371864822732938641460) (lf 6241820701) (lf 6241820701)) (node (lf 2072801) (lf 137999715860516) (lf 2072801) (lf 2072801)))) (node (node (node (lf 11476770955) (lf 3260743) (lf 138001997561926) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 1135006070465912884) (lf 8560081973902582349860) (lf 8781505959783715651750)) (node (lf 1044949476249747652) (lf 1008892084881047580) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241477) (lf 139651399532616) (lf 15638241477) (lf 15638241477))) (node (node (lf 3556941843) (lf 3277173) (lf 81372987981844) (lf 3556941843)) (node (lf 65424767508519) (lf 13691543628) (lf 891813887195267128) (lf 65424767508519)) (node (lf 101553310987325458780586000) (lf 783720898397323308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1135037413930401964) (lf 138001058431032) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14832345229) (lf 774708756574732316) (lf 1062977064535949416) (lf 14832345229)) (node (lf 2056383) (lf 1144052852273938499) (lf 2056383) (lf 2056383)) (node (lf 999917328870719638) (lf 105564793733166) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783959) (lf 1130534357884059662) (lf 17114783959) (lf 17114783959))) (node (node (lf 3154485291) (lf 864785697394393132) (lf 936826793724870670) (lf 3154485291)) (node (lf 1581233) (lf 13422362640) (lf 1581233) (lf 1581233)) (node (lf 6510338127) (lf 105565330604086) (lf 6510338127) (lf 6510338127)) (node (lf 3457291) (lf 1130517866820010022) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 548883) (lf 3473693) (lf 1130517867491098672) (lf 548883)) (node (lf 90673421238059478307651620) (lf 1144008874291871788) (lf 891794095985967124) (lf 90673421238059478307651620)) (node (lf 125908377247941) (lf 17046683664) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 9371954895824997842998) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552835723) (lf 3424597) (lf 138004547862616) (lf 112711552835723)) (node (lf 12886352046) (lf 1144014369366499382) (lf 9002947946860493013028) (lf 12886352046)) (node (lf 100344237589254090412032012) (lf 94568603549726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 1135023662652096590) (lf 16577798375) (lf 16577798375))) (node (node (lf 5838725143) (lf 3473791) (lf 1098968478159634468) (lf 5838725143)) (node (lf 105015642742935) (lf 139651063988302) (lf 9076734941847163109446) (lf 105015642742935)) (node (lf 16309215443) (lf 9371810775139363586092) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 138005219180662) (lf 7852679219) (lf 7852679219))) (node (node (lf 15033958558) (lf 10469269532) (lf 738667310608580620) (lf 15033958558)) (node (lf 12953559197) (lf 783720896249823248) (lf 12953559197) (lf 12953559197)) (node (lf 778323) (lf 116559910174766) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 1130537656821645332) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 1130517868027969592) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 13087653934) (lf 8560036930209727168534) (lf 8707709976289488486564)) (node (lf 127008023044231) (lf 7084333436405832597532) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 8265096213702441074752) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81605370723245044522893318) (lf 3408225) (lf 1130538762373087342) (lf 81605370723245044522893318)) (node (lf 31339638464533) (lf 1008913531800387648) (lf 828753596807315494) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 900806792127774750) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 139652204838996) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870386419851398) (lf 100066497314832) (lf 1107982274484158512) (lf 963870386419851398)) (node (lf 4362543157) (lf 1008923970718318659) (lf 4362543157) (lf 4362543157)) (node (lf 134704470319253) (lf 8265096202707324796972) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936101521842143284) (lf 85221547114508) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1026919682631049378) (lf 819741998096760862) (lf 6051207674188580175886) (lf 1026919682631049378)) (node (lf 4228243487) (lf 963865983540641808) (lf 4228243487) (lf 4228243487)) (node (lf 2056403) (lf 100067638165556) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 1130537656955863062) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 138001863344196) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 954862082686738484) (lf 9076861016248450646038) (lf 91277957943850287122137102)) (node (lf 57730333810761) (lf 864776895597117468) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315726437) (lf 954873077803106376) (lf 7315726437) (lf 7315726437))) (node (node (lf 1225023082331250702) (lf 3195245) (lf 828740405889007630) (lf 1225023082331250702)) (node (lf 134702591025317) (lf 1144024264971190339) (lf 7674737344151785357360) (lf 134702591025317)) (node (lf 100949364644899552838074382) (lf 9371900839435329765406) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845393964) (lf 137998642511892) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1302683) (lf 123151745310736) (lf 1044943974328762438) (lf 1302683)) (node (lf 516123) (lf 1135030259721961539) (lf 516123) (lf 516123)) (node (lf 65426781003799) (lf 7379517380278345973806) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1130511268139532302) (lf 2023543) (lf 2023543))) (node (node (lf 3825524773) (lf 10603749406) (lf 6789149494732342476814) (lf 3825524773)) (node (lf 1441187619047702584) (lf 1144014369366392848) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305045) (lf 9371900851529957670964) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 1130533259848810532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7453250302387237781643) (lf 3244363) (lf 1130533262130511942) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1144021519816441908) (lf 9076590807967389319204) (lf 8781505959233624260750)) (node (lf 1044949476249747592) (lf 8265096193911231774748) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676901) (lf 13690847308) (lf 15906676901) (lf 15906676901))) (node (node (lf 5704687637) (lf 3252619) (lf 828744803935518742) (lf 5704687637)) (node (lf 65424633258007) (lf 1135019269370642508) (lf 8560226100085774745656) (lf 65424633258007)) (node (lf 123709085556937) (lf 9371729710346070769708) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324303) (lf 138001997955142) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10551960965571011592206) (lf 810733699330375708) (lf 1108015259832991852) (lf 10551960965571011592206)) (node (lf 1400987) (lf 819740897712504848) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 900815588220796974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 747682760227078164) (lf 16577650871) (lf 16577650871))) (node (node (lf 11611234443) (lf 94568939372588) (lf 6051207677487115059220) (lf 11611234443)) (node (lf 680003) (lf 954875276826345488) (lf 680003) (lf 680003)) (node (lf 8523604055) (lf 8265042165009354391606) (lf 8523604055) (lf 8523604055)) (node (lf 3162383) (lf 1130531060959739942) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1130531061630828592) (lf 1335431)) (node (lf 95119232770189) (lf 878301994572759086) (lf 6125057705276382412822) (lf 95119232770189)) (node (lf 1026937276964839618) (lf 7526983236581629083676) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15101321425) (lf 8265042170506912530496) (lf 15101321425) (lf 15101321425))) (node (node (lf 112161729912970) (lf 3490135) (lf 138005219033176) (lf 112161729912970)) (node (lf 3557187603) (lf 105558351282211) (lf 6789194543922755797030) (lf 3557187603)) (node (lf 130306155323595) (lf 7895990176750040891422) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911047) (lf 1144031961552699470) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546408279781031942) (lf 89620666875920) (lf 936839991085629478) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 14227767331) (lf 9076861042636729712710) (lf 9076653869361651925158)) (node (lf 1744981) (lf 109962706092076) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 738675560435449868) (lf 16577880243) (lf 16577880243))) (node (node (lf 352291) (lf 1134996726765027356) (lf 6789194529629104635916) (lf 352291)) (node (lf 16980091061) (lf 900814488306286608) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 117659421818926) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 792718756635082774) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764852231) (lf 3277107) (lf 1130531062167699512) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 1144021519413788718) (lf 9076590800270807924758) (lf 8707709976289488437388)) (node (lf 8486466154191170060422) (lf 8264925057125391384604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 8265105220901695832128) (lf 1876163) (lf 1876163))) (node (node (lf 86871016292486) (lf 3514795) (lf 747674513084563468) (lf 86871016292486)) (node (lf 93089501971846011145191444) (lf 13087801408) (lf 936839987864404006) (lf 93089501971846011145191444)) (node (lf 8707854109071898083468) (lf 9371846796239801221150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 9371954913417183887446) (lf 15906726059) (lf 15906726059))) (node (node (lf 5973155863) (lf 107215269134352) (lf 101164197281848) (lf 5973155863)) (node (lf 106115288719541) (lf 14362894422) (lf 106115288719541) (lf 106115288719541)) (node (lf 990909030104334484) (lf 117659287601196) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 1062934733606715404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368103) (lf 918821190502998046) (lf 7674521152677973508110) (lf 1368103)) (node (lf 12953575599) (lf 1144009971319816208) (lf 12953575599) (lf 12953575599)) (node (lf 9224371956932425629850) (lf 7822284277342989189172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783967) (lf 792723704772952100) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13422895238) (lf 3178821) (lf 1130533261996294212) (lf 13422895238)) (node (lf 131403519221927) (lf 1008905283517022260) (lf 7674593222366639472676) (lf 131403519221927)) (node (lf 110514274869385) (lf 9371810766343270563868) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 1144024264971239496) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013707411) (lf 3162479) (lf 1071934785767456782) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 954875276826345539) (lf 8707800048277673082928) (lf 6936804533563976614036)) (node (lf 53331750412361) (lf 9371954882630858309662) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307900154029) (lf 137999716253732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478020865789331144716) (lf 548880) (lf 1062963870396416080) (lf 10478020865789331144716)) (node (lf 1564861) (lf 1144037463741677664) (lf 1564861) (lf 1564861)) (node (lf 103366625961301253300994070) (lf 7896026214343152943150) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975162423) (lf 936833944174329870) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7046897703) (lf 1135014319085289502) (lf 7674638246268285353998) (lf 7046897703)) (node (lf 12953575609) (lf 954868679756480528) (lf 12953575609) (lf 12953575609)) (node (lf 14832804045) (lf 138550545711156) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 1130500274633703462) (lf 3318163) (lf 3318163)))) (node (node (node (lf 15944059559941) (lf 3457357) (lf 114355115524123) (lf 15944059559941)) (node (lf 26941189365777) (lf 918834384642531382) (lf 8560118002699601379364) (lf 26941189365777)) (node (lf 5302214667) (lf 8265105201110486532124) (lf 5302214667) (lf 5302214667)) (node (lf 9003074085041038983332) (lf 116561923440716) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108525670547) (lf 3219847) (lf 82472499609622) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 116561319460942) (lf 1107986671322464312) (lf 93696104703966975552176150)) (node (lf 15034097868) (lf 9371756731943835041836) (lf 15034097868) (lf 15034097868)) (node (lf 69826438094895) (lf 10402988120) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12819095703) (lf 864776894858919964) (lf 6051198665889813790732) (lf 12819095703)) (node (lf 4362575925) (lf 1134992876326060048) (lf 4362575925) (lf 4362575925)) (node (lf 6510288983) (lf 7822338317239982850094) (lf 6510288983) (lf 6510288983)) (node (lf 9372058511608756486326) (lf 828747553519894548) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15771984011) (lf 954870334929666092) (lf 7231862348601457147924) (lf 15771984011)) (node (lf 1728707) (lf 116553870327824) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 112162400469046) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 1130534359494672422) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597579) (lf 3522847) (lf 1130534360165761072) (lf 1597579)) (node (lf 97318390243469) (lf 107214061289518) (lf 7305649325995941199894) (lf 97318390243469)) (node (lf 47834057990151) (lf 9371657643955939688476) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843421) (lf 112163071557696) (lf 1843421) (lf 1843421))) (node (node (lf 43431850270727) (lf 3277145) (lf 1130537662458789992) (lf 43431850270727)) (node (lf 12148170899) (lf 954868685058244672) (lf 792724799788285990) (lf 12148170899)) (node (lf 130306155323589) (lf 98966650126366) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 17046683726) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488007) (lf 86865915133968) (lf 1098969577671262246) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 1135023665269669972) (lf 1107999865461997648) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 9298077842039919706156) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 1130500272888872972) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1400995) (lf 1144000075715338268) (lf 891789697939456012) (lf 1400995)) (node (lf 1564735) (lf 1135001672419213328) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 9298167915131978907694) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675216444) (lf 882790749182656534) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 1130537659237564472) (lf 9597689991)) (node (lf 61026184060943) (lf 878307492533633076) (lf 8560117995003019984918) (lf 61026184060943)) (node (lf 48933166964805) (lf 7527082315773431414812) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 9298167925027583557696) (lf 1892547) (lf 1892547))) (node (node (lf 783713206178758790) (lf 3228003) (lf 76974941470732) (lf 783713206178758790)) (node (lf 101716973740181) (lf 1144019869408149568) (lf 1071947978161979430) (lf 101716973740181)) (node (lf 61028331806735) (lf 9298077834343338311710) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 139653010145376) (lf 1941613) (lf 1941613))) (node (node (lf 1261056277933637652) (lf 112163272884240) (lf 1107986672530669624) (lf 1261056277933637652)) (node (lf 105565532897460) (lf 1144031964036055126) (lf 105565532897460) (lf 105565532897460)) (node (lf 1098999269653250196) (lf 9371954890327439704108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549813) (lf 1130485979371716622) (lf 16980549813) (lf 16980549813))) (node (node (lf 127005875364007) (lf 107212987547678) (lf 6493992582353198022670) (lf 127005875364007)) (node (lf 12819292319) (lf 1144013269854748688) (lf 12819292319) (lf 12819292319)) (node (lf 8389402717) (lf 109963242962996) (lf 8389402717) (lf 8389402717)) (node (lf 17114833089) (lf 882795697320525860) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1006739467) (lf 3293509) (lf 936857584546742342) (lf 1006739467)) (node (lf 131403384971431) (lf 12080930868) (lf 6789194542823244169252) (lf 131403384971431)) (node (lf 128107132035269) (lf 112160655638556) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 117661166649416) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161436819) (lf 3482023) (lf 747678911131074580) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 1008918477656555596) (lf 1107982273275953200) (lf 9002857884217955877012)) (node (lf 44535388905489) (lf 6641611587432091074604) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 96767426232368) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537312397) (lf 138551552344080) (lf 129751499767896) (lf 10537312397)) (node (lf 2056381) (lf 17046986878) (lf 2056381) (lf 2056381)) (node (lf 135804653068487) (lf 9371765740242601426990) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783987) (lf 1044920335231418382) (lf 17114783987) (lf 17114783987))) (node (node (lf 7046897713) (lf 783720904101576748) (lf 8560117990604973473806) (lf 7046897713)) (node (lf 1581245) (lf 1135012667535654928) (lf 1581245) (lf 1581245)) (node (lf 14832738461) (lf 7527136373262611120182) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 1130511269750145062) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143965709) (lf 3457359) (lf 1130531063778312272) (lf 42333143965709)) (node (lf 4362477613) (lf 1008906383028650038) (lf 7674737337554715590692) (lf 4362477613)) (node (lf 15772246155) (lf 9298167905236374257692) (lf 15772246155) (lf 15772246155)) (node (lf 7047274567) (lf 117661435084876) (lf 7047274567) (lf 7047274567))) (node (node (lf 116558702747794) (lf 3441021) (lf 747687707224096804) (lf 116558702747794)) (node (lf 135802102669491) (lf 123158389325902) (lf 891820484265033796) (lf 135802102669491)) (node (lf 5839167571) (lf 100067101294636) (lf 5839167571) (lf 5839167571)) (node (lf 139654017663206) (lf 138004279656552) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12953313437) (lf 918841536836894748) (lf 7305586270103599759372) (lf 12953313437)) (node (lf 4094074925) (lf 900806791724777488) (lf 4094074925) (lf 4094074925)) (node (lf 5973385289) (lf 9371864819434403758126) (lf 5973385289) (lf 5973385289)) (node (lf 2023657) (lf 1130512368053829652) (lf 2023657) (lf 2023657))) (node (node (lf 24741897609229) (lf 1008913530458210348) (lf 8560027921910960783380) (lf 24741897609229)) (node (lf 46734412128261) (lf 139646433083408) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 1008906378532208694) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 828759098861748272) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 891809493645049904) (lf 286725)) (node (lf 59926672416781) (lf 1135001675037114412) (lf 8560117993903508357140) (lf 59926672416781)) (node (lf 117111747322053) (lf 14362001424) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332555800657) (lf 9371909859828724056118) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 81000834017453136196747268) (lf 3293521) (lf 1130538760359821392) (lf 81000834017453136196747268)) (node (lf 105564995961004) (lf 1135007172595253302) (lf 9076689887159191650340) (lf 105564995961004)) (node (lf 59928820162573) (lf 6420241643651337650206) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798663) (lf 9372081008709192351820) (lf 7986798663) (lf 7986798663))) (node (node (lf 3691175955) (lf 3383707) (lf 90169081004068) (lf 3691175955)) (node (lf 100617327796375) (lf 138551552344142) (lf 9076861041537218084932) (lf 100617327796375)) (node (lf 14430150867) (lf 8265006130714777223212) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 134150821576820) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15033680028) (lf 963856087936163868) (lf 6789140486433576091660) (lf 15033680028)) (node (lf 8389107741) (lf 10603446288) (lf 8389107741) (lf 8389107741)) (node (lf 761931) (lf 1135002771931119662) (lf 761931) (lf 761931)) (node (lf 16443580601) (lf 1062934734143586324) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 1130511270958104632) (lf 2483134469)) (node (lf 130304812884133) (lf 1008913530592428078) (lf 9002749780780306956310) (lf 130304812884133)) (node (lf 127008023060679) (lf 9297933718055750565916) (lf 127008023060679) (lf 127008023060679)) (node (lf 942183) (lf 12885540928) (lf 942183) (lf 942183))) (node (node (lf 81605370651179753903570950) (lf 3539291) (lf 1108015261108060268) (lf 81605370651179753903570950)) (node (lf 8929043885775664726162) (lf 963877535526600768) (lf 7231952430489609371686) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 9371765731446508404766) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241481) (lf 123159530176596) (lf 15638241481) (lf 15638241481))) (node (node (lf 963857191810515078) (lf 107214061027344) (lf 96766150770736) (lf 963857191810515078)) (node (lf 4362543159) (lf 1144030862041055299) (lf 9076897092324469669996) (lf 4362543159)) (node (lf 102762089264516544363790356) (lf 11543363628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101522781798484) (lf 1130512367516958732) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 55528894341157) (lf 810737553727979550) (lf 5534689832924518449166) (lf 55528894341157)) (node (lf 4228309039) (lf 918829986595848208) (lf 4228309039) (lf 4228309039)) (node (lf 2056415) (lf 7084369478396991160372) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 137998776336406) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 107758045659163) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 98961281540148) (lf 9076734915458884042774) (lf 91277957943850287122169894)) (node (lf 48933703852101) (lf 100066027552796) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 918844280381472840) (lf 1990851) (lf 1990851))) (node (node (lf 1225005488064806924) (lf 3211625) (lf 738668413341433870) (lf 1225005488064806924)) (node (lf 103916265447589) (lf 13422362691) (lf 8560118009296671146032) (lf 103916265447589)) (node (lf 100948774286038799349235726) (lf 1144001175227056158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 85221681725454) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 221203) (lf 116561319460880) (lf 1062957273326649412) (lf 221203)) (node (lf 1007677) (lf 15033172035) (lf 1007677) (lf 1007677)) (node (lf 65426915254295) (lf 98967723868206) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 792718756098211854) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1035927981061849222) (lf 1008893184392585246) (lf 9002749776382260445198) (lf 1035927981061849222)) (node (lf 1581121) (lf 963870381587218448) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 963869282075787316) (lf 8389369933) (lf 8389369933)) (node (lf 2072769) (lf 1044925283906158628) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13624254603) (lf 3293511) (lf 1044943975603830854) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 1135014320561684532) (lf 8707655926492527198244) (lf 8781442908838841073806)) (node (lf 936859236700815496) (lf 10469621788) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638241445) (lf 9372081006510169096264) (lf 15638241445) (lf 15638241445))) (node (node (lf 5704425491) (lf 3309941) (lf 1044916486538067988) (lf 5704425491)) (node (lf 65424767508503) (lf 13690830915) (lf 8560181064089500958776) (lf 65424767508503)) (node (lf 12396576851988690042896) (lf 8264925065921484406828) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9298226494919463764140) (lf 107762542510148) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8117414155484147122316) (lf 878296495806578716) (lf 1071984263790706792) (lf 8117414155484147122316)) (node (lf 1466539) (lf 1144052856904466556) (lf 1466539) (lf 1466539)) (node (lf 1108007568553951382) (lf 9298023799943902789678) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783927) (lf 1130538755930636302) (lf 17114783927) (lf 17114783927))) (node (node (lf 3020251147) (lf 864785690951942188) (lf 1071934784022446094) (lf 3020251147)) (node (lf 565315) (lf 1135017065582231568) (lf 565315) (lf 565315)) (node (lf 8523620447) (lf 9298023804341949300790) (lf 8523620447) (lf 8523620447)) (node (lf 3178765) (lf 91269867700262) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 96767425839152) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 1144008871808360492) (lf 936830092259754004) (lf 90673421238059478307651596)) (node (lf 954875284611965122) (lf 1144052852273938448) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1585320401457348688) (lf 138550679928886) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552966797) (lf 3359063) (lf 130852286480472) (lf 112711552966797)) (node (lf 12886352044) (lf 1144021519950659638) (lf 1044925280483475492) (lf 12886352044)) (node (lf 100344827939109294114947084) (lf 7379481342685233922078) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 1144030862041055310) (lf 15638257863) (lf 15638257863))) (node (node (lf 3691175943) (lf 3506559) (lf 792724803009511462) (lf 3691175943)) (node (lf 135802505322663) (lf 963886881576763476) (lf 1044943972181147718) (lf 135802505322663)) (node (lf 14430134419) (lf 7527172396562072010796) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 698136016963354636) (lf 16577896691) (lf 16577896691))) (node (node (lf 15033958556) (lf 10940022812) (lf 8560027917512914272268) (lf 15033958556)) (node (lf 16980123837) (lf 810742494416699408) (lf 16980123837) (lf 16980123837)) (node (lf 778315) (lf 9298113871936450363438) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 738675561106538518) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3457327) (lf 101165472350264) (lf 1105927)) (node (lf 8707655931444491223180) (lf 1135002774548742190) (lf 6789194535126662774806) (lf 8707655931444491223180)) (node (lf 1035945575462789314) (lf 7379481341585722294300) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 116561118134336) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911371) (lf 3440993) (lf 639588122027474956) (lf 96217938911371)) (node (lf 64325255864357) (lf 12885426211) (lf 8560118003799113007142) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 8265042151815214858270) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960523) (lf 9372081013107238862932) (lf 7449960523) (lf 7449960523))) (node (node (lf 7896026205551422750854) (lf 100060054863888) (lf 882806691161735224) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 1008923977362178134) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 116559775957036) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549875) (lf 137998105247756) (lf 16980549875) (lf 16980549875))) (node (node (lf 125355869642914) (lf 864780749256523806) (lf 6493929531958414721038) (lf 125355869642914)) (node (lf 8523341871) (lf 1008901980485435408) (lf 8523341871) (lf 8523341871)) (node (lf 1728667) (lf 9371765743541136310324) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 1130538756467507222) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 1044942876092203076) (lf 13356032135)) (node (lf 97318524510375) (lf 954870335466537012) (lf 6494001601647080685604) (lf 97318524510375)) (node (lf 12101460473106039095364) (lf 7822284264148849655836) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7852597349) (lf 963880277192065096) (lf 7852597349) (lf 7852597349))) (node (node (lf 1225023082331250700) (lf 3244397) (lf 936826796946096142) (lf 1225023082331250700)) (node (lf 134702591025301) (lf 112161125417036) (lf 891809489148756016) (lf 134702591025301)) (node (lf 1712209) (lf 117658348077086) (lf 1712209) (lf 1712209)) (node (lf 13429788191944442740780) (lf 85222218596374) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1269907) (lf 123158389325840) (lf 1098987169857306694) (lf 1269907)) (node (lf 1007679) (lf 1135030264486920288) (lf 1007679) (lf 1007679)) (node (lf 65427317907527) (lf 7527091332868290822190) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975260759) (lf 891797947900542990) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7046750245) (lf 13087522846) (lf 747675609374965774) (lf 7046750245)) (node (lf 1441187619047702576) (lf 900825483422728208) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 117659824472116) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 1071946881670430756) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155085) (lf 3293515) (lf 1130534361642156102) (lf 1155085)) (node (lf 1450033) (lf 864791194952532022) (lf 7305739405685070168100) (lf 1450033)) (node (lf 1044949476249731208) (lf 116558702215196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443547845) (lf 1135019264605536332) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801187861) (lf 3277175) (lf 882787999464062998) (lf 46732801187861)) (node (lf 65424633159703) (lf 1144026463994478659) (lf 8707800052675719594040) (lf 65424633159703)) (node (lf 123159329734856) (lf 7527082324569524437036) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438324271) (lf 114359612276816) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10551960982613777399830) (lf 819744752848519196) (lf 5534662810227242549260) (lf 10551960982613777399830)) (node (lf 2056363) (lf 864776894657298448) (lf 2056363) (lf 2056363)) (node (lf 53332287348821) (lf 109962840309806) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421719) (lf 1130494775867523092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15772000427) (lf 107213927071788) (lf 6493929535256949604372) (lf 15772000427)) (node (lf 1614019) (lf 13690830864) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 109963377180726) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 1062940781927301158) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1062946279485440048) (lf 1597575)) (node (lf 130303739125925) (lf 864786796906020910) (lf 6493992586751244533782) (lf 130303739125925)) (node (lf 1630279) (lf 7822131141761518780444) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 109964048269376) (lf 15101321425) (lf 15101321425))) (node (node (lf 1171471) (lf 3539287) (lf 1062977065811017832) (lf 1171471)) (node (lf 3691405331) (lf 105564055650368) (lf 7231916401692590342182) (lf 3691405331)) (node (lf 130305886871749) (lf 8264925058224903012382) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 15033172046) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488019) (lf 85766403489808) (lf 91268592631846) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 14228414548) (lf 1044949469739286608) (lf 9076653869361651925142)) (node (lf 64327403610195) (lf 9298059827641410191404) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 1130493675819008012) (lf 16309182643) (lf 16309182643))) (node (node (lf 417827) (lf 1134992876326379548) (lf 7674638245168773726220) (lf 417827)) (node (lf 12684992669) (lf 918828887084204048) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608356753915930) (lf 9298122879135705120814) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 1130500273559961622) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 1062950677531951160) (lf 2617434119)) (node (lf 1433647) (lf 819754099167117364) (lf 7305739397988488773654) (lf 1433647)) (node (lf 1035945575395639430) (lf 95667980976156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 117660629778496) (lf 1876131) (lf 1876131))) (node (node (lf 95667109314694) (lf 3539297) (lf 792710509358350348) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 1135012670153392192) (lf 8560226090190170095654) (lf 93091568025198314593337380)) (node (lf 61028331806795) (lf 918821190637289502) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943819) (lf 138552827412566) (lf 16040943819) (lf 16040943819))) (node (node (lf 5973155861) (lf 109955994902544) (lf 1044936277747367992) (lf 5973155861)) (node (lf 12416639157) (lf 1135024764781297750) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 9371909854331165917228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 1130533258238197772) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691372583) (lf 918841536971112478) (lf 675618015336906766) (lf 3691372583)) (node (lf 12953575583) (lf 900818886352863248) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 105565196386356) (lf 1810525) (lf 1810525)) (node (lf 17114718399) (lf 1130500274499485732) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13422895238) (lf 3195205) (lf 1071964473856475204) (lf 13422895238)) (node (lf 105015240155279) (lf 1008905279020490804) (lf 747687704002871332) (lf 105015240155279)) (node (lf 128107132035271) (lf 109961632350236) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 7896161336625625464904) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161191059) (lf 3211631) (lf 1098956383531728910) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 954875284275494988) (lf 8781587024572645507120) (lf 9002857885867424759972)) (node (lf 44535523123217) (lf 138549069316126) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590605) (lf 91269868093478) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164980977407000588) (lf 1597456) (lf 1098992667415445584) (lf 10478164980977407000588)) (node (lf 1548467) (lf 16912769148) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215151126) (lf 8264961095818015064110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 1130517865209397262) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825606693) (lf 1144003926154002462) (lf 792711605648752654) (lf 3825606693)) (node (lf 12953575609) (lf 963875879145439248) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 139650057355316) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 828753601303609382) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740152582149) (lf 3490125) (lf 114359611883600) (lf 24740152582149)) (node (lf 4362477615) (lf 954863187500105782) (lf 8707691955289546227748) (lf 4362477615)) (node (lf 99740291179273090748661770) (lf 117658213859356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 9298113888429124780108) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283283) (lf 3375485) (lf 1044917586049695766) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 117653516173379) (lf 8781695115361749106744) (lf 93696104730989123407757334)) (node (lf 15034097864) (lf 7527091331768779194412) (lf 15034097864) (lf 15034097864)) (node (lf 13503516619794991923246) (lf 9127813208) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12819095695) (lf 878307490923020316) (lf 6051207673089068548108) (lf 12819095695)) (node (lf 4362575917) (lf 1144000075715018768) (lf 4362575917) (lf 4362575917)) (node (lf 5973401673) (lf 7896125293534955274286) (lf 5973401673) (lf 5973401673)) (node (lf 2023669) (lf 1130504671472320532) (lf 2023669) (lf 2023669))) (node (node (lf 8633859947400709554314) (lf 963864889196724268) (lf 7305649324896429572116) (lf 8633859947400709554314)) (node (lf 1613893) (lf 117653516173328) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 9298077847537477845046) (lf 15101321431) (lf 15101321431)) (node (lf 3490065) (lf 1130537658029604902) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335443) (lf 3326247) (lf 1098975076504469552) (lf 1335443)) (node (lf 130304007577765) (lf 954858789453594670) (lf 7674584207470803320854) (lf 130304007577765)) (node (lf 98531217821735768226848834) (lf 6715389547731715719196) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1843409) (lf 9298077853035035983936) (lf 1843409) (lf 1843409))) (node (node (lf 25840603766799) (lf 3359067) (lf 1130538761970434152) (lf 25840603766799)) (node (lf 16308936883) (lf 954868679756505152) (lf 8560081975002093977638) (lf 16308936883)) (node (lf 114912724033677) (lf 9371756724247253647390) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 1144052852273938510) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171532423) (lf 107212987154448) (lf 828759097586679856) (lf 118208171532423)) (node (lf 1515577) (lf 1135023662652096579) (lf 9076861048134287851600) (lf 1515577)) (node (lf 64327403610133) (lf 9371864818334892130348) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415221) (lf 828747552983023628) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1466531) (lf 774708756708950046) (lf 9076689873965052117004) (lf 1466531)) (node (lf 4362592311) (lf 1144008871808172048) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 9371954891426951331886) (lf 2056413) (lf 2056413)) (node (lf 14020088513050138345532) (lf 1130511268676403222) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 891820488761327684) (lf 10134560903)) (node (lf 25841409253391) (lf 900818892459933748) (lf 9076626829067826954262) (lf 25841409253391)) (node (lf 57729259987013) (lf 98966515908636) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 9371954901322555981888) (lf 1892515) (lf 1892515))) (node (node (lf 26939175854093) (lf 3260771) (lf 1044912088491556876) (lf 26939175854093)) (node (lf 134702591025331) (lf 1144019866924638272) (lf 9076861025044543668262) (lf 134702591025331)) (node (lf 61028197556295) (lf 9371864810638310735902) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478797) (lf 9372081019704308629600) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 153937533927446) (lf 5235040272) (lf 891820487486259268) (lf 153937533927446)) (node (lf 516157) (lf 1144031961552699459) (lf 516157) (lf 516157)) (node (lf 1761367) (lf 138550008840236) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 738675560569667598) (lf 16443547861) (lf 16443547861))) (node (node (lf 127005338427527) (lf 954852741804097566) (lf 6789140487533087719438) (lf 127005338427527)) (node (lf 17114325175) (lf 864791188308672528) (lf 17114325175) (lf 17114325175)) (node (lf 6510321693) (lf 918833285265195060) (lf 6510321693) (lf 6510321693)) (node (lf 2089185) (lf 891802896575283236) (lf 2089185) (lf 2089185)))) (node (node (node (lf 5033287691) (lf 3162439) (lf 1130517868967493702) (lf 5033287691)) (node (lf 131403384971407) (lf 12080144436) (lf 7231916400593078714404) (lf 131403384971407)) (node (lf 114912455598217) (lf 9298077833243826683932) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 123158724870216) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 792714907404861460) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1008918473160097859) (lf 9076861030542101807152) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 6715398563727063498796) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135037413930598604) (lf 96766151057456) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12684861589) (lf 139648916504592) (lf 130851011412056) (lf 12684861589)) (node (lf 1564851) (lf 17046683715) (lf 1564851) (lf 1564851)) (node (lf 122609976533143) (lf 7527136368864564609070) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880279) (lf 1130531059349127182) (lf 16577880279) (lf 16577880279))) (node (node (lf 1333096279248781348) (lf 878297596391964716) (lf 7674737325460087685134) (lf 1333096279248781348)) (node (lf 12953526449) (lf 1144019866924613648) (lf 12953526449) (lf 12953526449)) (node (lf 16980353181) (lf 864791189248278582) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 891803996086911014) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217707533) (lf 3539279) (lf 1062963871671484496) (lf 42334217707533)) (node (lf 3288702993) (lf 12214255651) (lf 891802892078989348) (lf 3288702993)) (node (lf 1053954476615417994) (lf 9371954881531346681884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274535) (lf 123158993305676) (lf 7047274535) (lf 7047274535))) (node (node (lf 116560313360530) (lf 3473789) (lf 792723703497883684) (lf 116560313360530)) (node (lf 105015777091751) (lf 1335374) (lf 8560181070686570725444) (lf 105015777091751)) (node (lf 5704933395) (lf 9297978762848117375020) (lf 5704933395) (lf 5704933395)) (node (lf 1144045712696983726) (lf 129752775065708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15100797085) (lf 89620667285532) (lf 675616915825278988) (lf 15100797085)) (node (lf 4094074909) (lf 918821190502694928) (lf 4094074909) (lf 4094074909)) (node (lf 6510288969) (lf 954858784151945262) (lf 6510288969) (lf 6510288969)) (node (lf 2023609) (lf 1130517865612050452) (lf 2023609) (lf 2023609))) (node (node (lf 59926403964965) (lf 11543085091) (lf 8707601874500905631764) (lf 59926403964965)) (node (lf 97926681115943860034904130) (lf 963886874261880848) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14967038111) (lf 12214452278) (lf 14967038111) (lf 14967038111)) (node (lf 3277079) (lf 828759096714264624) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 1130512369932877872) (lf 548869)) (node (lf 59926403915789) (lf 1135001672419401772) (lf 7674728321559367811092) (lf 59926403915789)) (node (lf 125907840344261) (lf 15033171984) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 123157516910646) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049483) (lf 3277139) (lf 138004279394392) (lf 95118293049483)) (node (lf 11879694508) (lf 1135007169977540662) (lf 936838888352776228) (lf 11879694508)) (node (lf 59928551661581) (lf 7379472335485979164702) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 963886874261880910) (lf 6912794663) (lf 6912794663))) (node (node (lf 5838659603) (lf 3408255) (lf 1044925282631090212) (lf 5838659603)) (node (lf 135801968418983) (lf 139648916504654) (lf 936857580050448454) (lf 135801968418983)) (node (lf 16309199059) (lf 105564659515436) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 138005084962932) (lf 1990771) (lf 1990771))) (node (node (lf 123158188507292) (lf 1008892084880957468) (lf 7231862344203410636812) (lf 123158188507292)) (node (lf 12953559221) (lf 1134993975837704208) (lf 12953559221) (lf 12953559221)) (node (lf 1007709) (lf 1144009971320078382) (lf 1007709) (lf 1007709)) (node (lf 1908921) (lf 1130533258775068692) (lf 1908921) (lf 1908921)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 1130512370469748792) (lf 4630618117)) (node (lf 130303739076749) (lf 11677319203) (lf 6494001593950499291158) (lf 130303739076749)) (node (lf 118210990497927) (lf 9371720694350722990108) (lf 118210990497927) (lf 118210990497927)) (node (lf 843843) (lf 1135012667535769664) (lf 843843) (lf 843843))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 1130538762238869612) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 1008911880586788928) (lf 7305739406784581795878) (lf 1482805)) (node (lf 130305886822541) (lf 7527136360068471586846) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541542600) (lf 9298167936022699835476) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 963870386419851410) (lf 98966985670672) (lf 1044931879700856880) (lf 963870386419851410)) (node (lf 4362543159) (lf 1144030866671910996) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632852) (lf 1135001672419491884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781667380) (lf 936833944040112140) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 125906229502117) (lf 810734798842003486) (lf 6789068429939049660430) (lf 125906229502117)) (node (lf 4228309023) (lf 95662746484752) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 7527091336166825705524) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 1130531059885998102) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 107762542116932) (lf 13355835527)) (node (lf 91277957880799342247591950) (lf 107214463942708) (lf 1044917583902081046) (lf 91277957880799342247591950)) (node (lf 57729796874309) (lf 9297978754052024352796) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 7822338331533634011208) (lf 1990819) (lf 1990819))) (node (node (lf 1225023080250851340) (lf 3228009) (lf 747675612596191246) (lf 1225023080250851340)) (node (lf 103916265447573) (lf 13423370312) (lf 9002839867066505691184) (lf 103916265447573)) (node (lf 100949364644900102929465358) (lf 116558836432926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590604) (lf 137998239858702) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 221195) (lf 117658683621392) (lf 936857583271673926) (lf 221195)) (node (lf 516147) (lf 15033983072) (lf 516147) (lf 516147)) (node (lf 65426781003847) (lf 9297969756748374245422) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 1130500273023090702) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8486322024707295297670) (lf 10603487262) (lf 9076536752677232869390) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 12214255632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6241755165) (lf 12080234548) (lf 6241755165) (lf 6241755165)) (node (lf 1843393) (lf 1130531060825522212) (lf 1843393) (lf 1843393)))) (node (node (node (lf 11476787339) (lf 3342663) (lf 1130531063107223622) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1144013272338382900) (lf 8781442902787499622436) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 1134992876326469660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 954875276826361932) (lf 16443613413) (lf 16443613413))) (node (node (lf 3557007381) (lf 3162487) (lf 1098959682066612244) (lf 3557007381)) (node (lf 30239992635415) (lf 13691805772) (lf 9076689898154307928120) (lf 30239992635415)) (node (lf 12396644407632502259728) (lf 95669054717996) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1135037413527748780) (lf 138001863737412) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1302559) (lf 783715955829489692) (lf 1099005861554978920) (lf 1302559)) (node (lf 1466523) (lf 774704900767711248) (lf 1466523) (lf 1466523)) (node (lf 1108003719927611542) (lf 9371810776238875213870) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781975) (lf 698140415546802196) (lf 16577781975) (lf 16577781975))) (node (node (lf 90068884478223274941366282) (lf 918828892922937388) (lf 1107963581578280974) (lf 90068884478223274941366282)) (node (lf 581699) (lf 1144024264971190288) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 9371810780636921724982) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 137999850078246) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 138000521166896) (lf 1138823)) (node (lf 97318390292645) (lf 810743601377476654) (lf 8560226080294565445652) (lf 97318390292645)) (node (lf 1026932878649893058) (lf 6641539521041959993372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1585320401457315920) (lf 139650191573046) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 94568470126730) (lf 3408215) (lf 138004682096728) (lf 94568470126730)) (node (lf 1466419) (lf 900825483422752832) (lf 1062939679261392932) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 7527055295275178770462) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257831) (lf 1008923970718318670) (lf 15638257831) (lf 15638257831))) (node (node (lf 5838921751) (lf 3539327) (lf 828753600028540966) (lf 5838921751)) (node (lf 135801968320663) (lf 1008922871206674499) (lf 1071965570348023878) (lf 135801968320663)) (node (lf 16309182611) (lf 900814488709169196) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 1130484879725854732) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 10469531676) (lf 9002749775282748817420) (lf 303139)) (node (lf 12685058221) (lf 819749693805658128) (lf 12685058221) (lf 12685058221)) (node (lf 1007711) (lf 9371900848231422787630) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 747682760361295894) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543626759) (lf 3506479) (lf 138001058037816) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 1135002771931029550) (lf 7305703369191469744150) (lf 8707709976289488486540)) (node (lf 963880284776317062) (lf 7527055294175667142684) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 9298113881832055013440) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911367) (lf 3473761) (lf 666609719791747084) (lf 96217938911367)) (node (lf 64325255864341) (lf 12886237248) (lf 8781478932684030279718) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 109961766567966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 123159664394326) (lf 16040960235) (lf 16040960235))) (node (node (lf 3825393685) (lf 105564055535632) (lf 891813890416492600) (lf 3825393685)) (node (lf 466997) (lf 14362001443) (lf 466997) (lf 466997)) (node (lf 134704470204565) (lf 9298113870836938735660) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 1044920335097200652) (lf 16443662549) (lf 16443662549))) (node (node (lf 125356406513826) (lf 864777994370547742) (lf 6789077437138304417806) (lf 125356406513826)) (node (lf 8523341855) (lf 11677319184) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 7527136372163099492404) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 747687708499165220) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 1130531062973005892) (lf 7305658333200028598407)) (node (lf 105015240155303) (lf 963869287243235380) (lf 6789149506826970382372) (lf 105015240155303)) (node (lf 114912455614661) (lf 105563585773596) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 13422411848) (lf 7047258181) (lf 7047258181))) (node (node (lf 82814444134824463330082835) (lf 3260781) (lf 78074453098510) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 112155421147203) (lf 9076689893756261417008) (lf 103915996881045)) (node (lf 53331750412365) (lf 9371909846634584522782) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 137998776729622) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269899) (lf 286736) (lf 114358336815184) (lf 1269899)) (node (lf 417835) (lf 1144037461594194016) (lf 417835) (lf 417835)) (node (lf 65426780905495) (lf 819750794927980590) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260727) (lf 1130512367651176462) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3825606695) (lf 1134996726899245086) (lf 6789194530728616263694) (lf 3825606695)) (node (lf 1441187619047669808) (lf 918839882200645648) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 9371909858729212428340) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 1130534359360454692) (lf 3219847) (lf 3219847)))) (node (node (node (lf 24740152582155) (lf 3375437) (lf 1130537660177088582) (lf 24740152582155)) (node (lf 3288719405) (lf 864791188510081078) (lf 7674674287159932289060) (lf 3288719405)) (node (lf 1663051) (lf 9298113862040845713436) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1144026463994495052) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 891795198718820374) (lf 83418980840616371454885892)) (node (lf 93694038668630720082395158) (lf 1144026468625399884) (lf 1044936275599753272) (lf 93694038668630720082395158)) (node (lf 123159329734856) (lf 98967589650476) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438291535) (lf 138002669043792) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10551960982613777399822) (lf 819740898585133084) (lf 6789041407241773760524) (lf 10551960982613777399822)) (node (lf 2056347) (lf 900805692213133328) (lf 2056347) (lf 2056347)) (node (lf 5973401685) (lf 9298059828740921819182) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323415) (lf 792718756500865044) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745452171) (lf 954857689941966892) (lf 6493992585651732906004) (lf 11745452171)) (node (lf 1630403) (lf 1135019264605519888) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 9371846809433940754486) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 1130533259983028262) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 1130533260654116912) (lf 1204363)) (node (lf 130303739125901) (lf 918829992434565166) (lf 6789140491931134230550) (lf 130303739125901)) (node (lf 47834058006599) (lf 86871887822876) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843423) (lf 918839882334961728) (lf 1843423) (lf 1843423))) (node (node (lf 17043571204107) (lf 3178841) (lf 1130533264412213352) (lf 17043571204107)) (node (lf 92487031301390908245950482) (lf 105558351306816) (lf 7305703377987562766374) (lf 92487031301390908245950482)) (node (lf 112713566560397) (lf 95668115193886) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 1135030259721961550) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532435) (lf 107212852920336) (lf 1044926382142717990) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 14227767363) (lf 1071971067906162768) (lf 9076626847213796245654)) (node (lf 64327135158341) (lf 9371846803936382615596) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 747682759690207244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 1135014318951071772) (lf 792710506137124876) (lf 1351843)) (node (lf 16980091053) (lf 94563234840592) (lf 16980091053) (lf 16980091053)) (node (lf 1827037) (lf 9371909855430677545006) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 828747553654112278) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 1130533261190987832) (lf 4764917767)) (node (lf 26941189316623) (lf 864790095440904244) (lf 7674674279463350894614) (lf 26941189316623)) (node (lf 1646665) (lf 9297942725255005323292) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 9371909865326282195008) (lf 1925351) (lf 1925351))) (node (node (lf 95668115988618) (lf 3162467) (lf 828739306377379852) (lf 95668115988618)) (node (lf 93091568025198314593337364) (lf 1135012667535679552) (lf 8707800042780114944038) (lf 93091568025198314593337364)) (node (lf 61028331806791) (lf 7822338308443889827870) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943787) (lf 139652339056726) (lf 16040943787) (lf 16040943787))) (node (node (lf 153935386165268) (lf 109964249595920) (lf 1071957875511640120) (lf 153935386165268)) (node (lf 12953526455) (lf 1135024762163740739) (lf 12953526455) (lf 12953526455)) (node (lf 1098995421161226388) (lf 123156845821996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 1130538755796418572) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811120685952352403462) (lf 89620801503262) (lf 9076473702282449567758) (lf 88859811120685952352403462)) (node (lf 17114341567) (lf 954862082686615568) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 9298023803242437673012) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 828752501791981604) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13422895238) (lf 3227973) (lf 1130534361507938372) (lf 13422895238)) (node (lf 131404458762415) (lf 1008913530995081268) (lf 8560036937906308562980) (lf 131404458762415)) (node (lf 114912455614601) (lf 9371846795140289593372) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 116561655005256) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013723795) (lf 3285391) (lf 675621317093015572) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 963882476215304259) (lf 1044931877553242160) (lf 9002857885867424759956)) (node (lf 53331750412305) (lf 139648580960286) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590573) (lf 137999850471462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164998020038606868) (lf 138549404860432) (lf 1107999866670202960) (lf 10478164998020038606868)) (node (lf 1548459) (lf 16912449603) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 100067235512366) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386390102) (lf 85221681332238) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7046832165) (lf 1144001175226966046) (lf 8560081961807954444302) (lf 7046832165)) (node (lf 12953575601) (lf 1008911876090232848) (lf 12953575601) (lf 12953575601)) (node (lf 14832803997) (lf 9372080995515052818484) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 1130504672680280102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42332338626565) (lf 3539277) (lf 138002668650576) (lf 42332338626565)) (node (lf 3288719377) (lf 954863182198366262) (lf 8781478931584518651940) (lf 3288719377)) (node (lf 15772262603) (lf 9371909845535072895004) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 9371900864724097204300) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136348821) (lf 3391869) (lf 1062931984559210518) (lf 117110136348821)) (node (lf 101717107957927) (lf 117660831105102) (lf 9076861034940148318264) (lf 101717107957927)) (node (lf 123159329734856) (lf 7896026213243641315372) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773485231) (lf 16845439064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14966579343) (lf 900805692213452828) (lf 6493929530858903093260) (lf 14966579343)) (node (lf 4362575901) (lf 774706000279355408) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332425) (lf 112161863598126) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577896681) (lf 1130511268542185492) (lf 16577896681) (lf 16577896681))) (node (node (lf 1417261) (lf 963877534184423468) (lf 7674584206371291693076) (lf 1417261)) (node (lf 46734412161093) (lf 638992) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114603743) (lf 9371864823832450269238) (lf 17114603743) (lf 17114603743)) (node (lf 3522833) (lf 1130538757541249062) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597587) (lf 3457321) (lf 1130537658700693552) (lf 1597587)) (node (lf 103915728511117) (lf 963865988708352046) (lf 738672808166719510) (lf 103915728511117)) (node (lf 98531217785703672605851654) (lf 7084324429206577840156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 9371864829330008408128) (lf 843877) (lf 843877))) (node (node (lf 43432789811215) (lf 3391835) (lf 1071986464089030764) (lf 43432789811215)) (node (lf 12282388627) (lf 954870336271843392) (lf 8707655927592038826022) (lf 12282388627)) (node (lf 130306960662733) (lf 7896026205547059920926) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908841) (lf 8265105231896812109908) (lf 1908841) (lf 1908841))) (node (node (lf 118209782210711) (lf 94568939094032) (lf 882802293115224112) (lf 118209782210711)) (node (lf 35737953558581) (lf 1135023667417153620) (lf 1108013059601662040) (lf 35737953558581)) (node (lf 64327672045637) (lf 954857684640317484) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329300565) (lf 882790748511567884) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1351717) (lf 774706001822973982) (lf 936825694213242892) (lf 1351717)) (node (lf 4362592303) (lf 819750793317302288) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 138550143057966) (lf 1810587) (lf 1810587)) (node (lf 114852565098911132447113276) (lf 1130512368188047382) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 1130512371275055172) (lf 11208302727)) (node (lf 61026049810471) (lf 900818886352986164) (lf 7674737329858134196246) (lf 61026049810471)) (node (lf 48933703852103) (lf 9297969746852769595420) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 138551351017536) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 3309923) (lf 1107962483274858508) (lf 44531361898509)) (node (lf 99517816152213) (lf 1144021520621748288) (lf 7231952435987167510576) (lf 99517816152213)) (node (lf 61028197556239) (lf 963857187447881758) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792478765) (lf 139654889193596) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 153937533927444) (lf 13086867472) (lf 936856483760046148) (lf 153937533927444)) (node (lf 499763) (lf 1144031966183538774) (lf 499763) (lf 499763)) (node (lf 52232775720983) (lf 139649520484396) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 1130493675953225742) (lf 16443547829) (lf 16443547829))) (node (node (lf 819750800901554310) (lf 954849988058832926) (lf 7305649321597894688782) (lf 819750800901554310)) (node (lf 12819226783) (lf 900819985864507408) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 112162266251316) (lf 6241820749) (lf 6241820749)) (node (lf 2089153) (lf 1130512369127571492) (lf 2089153) (lf 2089153)))) (node (node (node (lf 80396297311661228071944203) (lf 3211591) (lf 108857557303323) (lf 80396297311661228071944203)) (node (lf 131403384938639) (lf 13087703092) (lf 7305703376888051138596) (lf 131403384938639)) (node (lf 128106595131529) (lf 9371864809538799108124) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 9371954905720602493000) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3195253) (lf 828743704423890964) (lf 1220629)) (node (lf 1499191) (lf 1008918479804039244) (lf 882806687940509752) (lf 1499191)) (node (lf 53331750363153) (lf 7084333445201925619756) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135037413930598572) (lf 138000521560112) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14832345237) (lf 139646432993296) (lf 134149546344536) (lf 14832345237)) (node (lf 1564843) (lf 17047249022) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 864786791201767470) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 1062934733740933134) (lf 16577880247) (lf 16577880247))) (node (node (lf 1333122668064800806) (lf 810742501865848876) (lf 891790797451083790) (lf 1333122668064800806)) (node (lf 12953526449) (lf 109956397858832) (lf 12953526449) (lf 12953526449)) (node (lf 1826911) (lf 7822284278442500816950) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1130512369261789222) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3178833) (lf 1130533262801600592) (lf 42334217805837)) (node (lf 35737416605713) (lf 12215148598) (lf 8560181053094384680996) (lf 35737416605713)) (node (lf 1679437) (lf 138548935098396) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 9298167931624653324364) (lf 7986864231) (lf 7986864231))) (node (node (lf 116560313417877) (lf 3506557) (lf 828752500516913188) (lf 116560313417877)) (node (lf 101717107859607) (lf 639043) (lf 936856480538820676) (lf 101717107859607)) (node (lf 7718232147) (lf 9371765739143089799212) (lf 7718232147) (lf 7718232147)) (node (lf 131407344877742) (lf 138004548092012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15101075615) (lf 85767142006812) (lf 9076473701182937939980) (lf 15101075615)) (node (lf 8389107765) (lf 86866653331472) (lf 8389107765) (lf 8389107765)) (node (lf 12691792317210438565960) (lf 963865983540903982) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577798329) (lf 85222083985428) (lf 16577798329) (lf 16577798329))) (node (node (lf 59926403964941) (lf 11544059948) (lf 6789149498030877360148) (lf 59926403964941)) (node (lf 97926090784102505085681668) (lf 14227767312) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 116560447045686) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 1130504673351368752) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p39393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac36454b182b6060aa57c25127d952b631d863d004152ae253840e894b129424b85b2a953155c2d954a782b602423adc17701650c363ad8648860f0c1c1868370a94b114435354a387ba0a2aa50c8f3117218aa0e2c19903891f4e3e9885a91cf23c4473549f90ca1bd445388d8a93b056c07d549b87c6062aa4cc6af0dc1525e11c86f4a92b0c040e254938d5e1bfaa48c6890dfd523e4038812a91b07c41b8548b8d1e4fbaa44c15b2829521e1f386850a821082a42c25327d9087e38487588423087c1088370a907215442f5481859a03f2a3fc86528fb229c46486a0a8f7088c2538092a8f32174461547787ca196428c84028ad30fbc22984108acf159c2d08568a76b01349da54758a0a1592386c70d0cda1922a39c51b08051c061f68700a8e3056ca24546f87ba060aa36c6850a9e108218cc697008210ca18bc31706ba0c623f6c8eb0fd910b61f7842c8ffb235c3fe42dd808e10c216cc2dd06aa0b629c9c04d272551ae2fe8564825701440078092824f04ac00881268353065c0d446e781a203e2371c6e70c5e1b8aa34c4eb0b9a12caa33c78b0b8a01f4a0586c5041a519647e882791b6209aa31c1e3049106c633881b0a8c314a42d9545f80c2023a17dc2fb06e151761dc8310a8b70344092534784921e349a3545981a203f2a2bc0f705ad51560308092a8a706640e3c699038d50061d99400a8a302d40f580610461513e2fe8560a89b0bc4a25c909107b23bc41e544980c20242a23c14f02920242a22c5070e2d510e42f88df91e6237aa20c061016550fe0cd81eb004150f60098648a8771a1c20fc3e7083d50e61f380390841238e46b88e2a86f0a641b8543583321a543245433846e2e9aa18c1970c9122164538884a85f217443f53e980224fa2a16c4411dd550ae0f48260a853135c72754278a4623ec445c8ef11151c4632487930e2216caa12c4d71d21508e1a88845120a20fa47bc39f07911f5e47b87d7284322ac305440187ca100220ec3e708392176478885ca83f167c2d884aa8f331e2c3cc541d807a014aa0dc3e50c9e111c20054198dfe07a41b8541783d2019c058541581a203eaa09c3bf01715016a02860aa823174c20284aaa81f050c1d3810902d950360a183ab014605ba9eec39f27b91cce3a187330c91502e1c186c50f3950261bc85bb0bc2501e3069405879a500e45888b3109950060f4828304cd4ffe2db85770c0d4ff63c785d50e721e929fdc55527f31f6440a47cf832e19bc16581ae8f9b00343e787cca7ef1ad423e4435809610d29fac60d0f5a4fce48188a8900723bc401443587de157c34b8434a7e30f043db53ef83320bfc0e253ed83321a3c0e153eb80ce096405853e9802e02ca9f3c18b0ba2060a9f2c2a106e14f8e2e984aea7c31d043c453df85320c4a9eec37907994f6e06881288f6f1e443db53d987da4f5e0cb802091cb14142d948d391e2234a3e9c7d311c93d867b18f610b654f56338840ea7a7229c42d53d182e202da9e7c455279b1a349e353cb81a60dc2485c2d101f9093e0b8890a80d7053c035424d849e09341b8489b91ae226a9e4c069016510be1f7842ea78f0fbc21853c58d264f0e34d8262a75306649d453b587de4ed29d4c1c50d1e1a6c2344811a75220429e0c6e904cd4efe26293bd8fb6205a3f0c7e110214eee33586e0921702cc00b812290f7242c43d53b98d5e1bea9dbc791038e1a5434c87b6a76b1a6c21853b38d3207129d8c199038d4ebe06b8122a75b034409153ab82a206329d4c90511514e9e0798020a74b174c29953a38d2e4e861f78434a73f224c306539d87de1a6c21a539b83321a6c0e353998b9a13ac255539782fa32e23f4c8eb0fd121e64828878919b23ac46653959d721b6c69b48398b9a12aa3efc7df107121564798854a7271a6c0e25391919a23ac42b538f91522236482888ca71b201c45547db8fb621ea412c8f910491f863f088a90c19224e99f88aa912322cc44947d98fb222429c5c5d909614e261c4936aa70f20dc4778808a70b215447988c4a707052c0a780b2a7031abc36f537f906e23bc47d537d8d221bea9bdc1e904c54de631c863f0df54dde316862f0df54dd640688fea6e701b435d936aa6e30c6c9b7c36504d54db60cd819d06e14dae0f4822ea6d32f8c13f8d12a6cf11e42d9536585022f8a9b1c78f072e1b6c3d247038f161c0a9b0d34b07954d7e3ed87f301914d76423880791f2201a9add34b07911fd642680c90fbb1f743fa5359871e08a268ac37906ea345241ac8f910694d5e1f883f30b654d5627d8554a6a7037c38c8534a6a30a649a7c1e9071e0dc29a6c1410b92055a9a5d33f108d1c0e2e4879a8e0319b420840b98e0218dc38140b7816e003c05c5349921e0f24427c7df109d20c63ef8830916f1e342f787ac8f971f2c45b862aa68f4d143d6490b91b6242a9a2c90b105b236c416482b920a20aa9a1c0d100414d062828534a67f23e447b533d908a4cee4828810a673243440cc8b31031240e4828902a66f01b41175335871e08aa999c3cd2663240c4828844a65f0e7c1bb814104e20f3403c884d02b220363ee880ca65b050403c815901921fc640388f90fe10f462f1860c879f0f4419e83cea65705042de837702ad4ca60a185e7074205b2308c4770951183e30885810c1d4c9e193839d079d) (ReplayFast.packedGroup 6 0x1fb444188c30c0a139a5ead17528f6488a302c26d0c0618140c58167014a017402d86a109ca192c2478877109e0f3c2b98bd48fd710dc90d9541026247d43f591892997056ca6547eb806a016c5fa8031021602943f5887f09cd55062b98bf4910b2214274532b900e4caaa99c513082549d632686a0a4e749d49398051007a54ca93ad481006a49d425c81d324d949d602c948108c6014401e800f2a3210dc01a81d324da485ca80854310ba230c5fa80bf230a51ec93a953f8c961a82a9ec54317e954ee34993a0aa7304c48b95537859a14c2a9ac8c50d4154ce0999220aa63172c299552f826247d2a96c3e1031954ae2e684a8812711fc24080932a53088c947551faa3e47c40989270a3e747cc0989278aa4f03d406e48eb804e23aa10fc77f238e0bb410f55258cb2100aa91d261026247baa90d2610a8a49aaa8fc12f026647e2a8ec3530635546e331840eaa3319f4343927eaa2f04cc93e5515a42e484c0e79214aa27484c91081d12429544614d80dcaa1f35fc0888d4eaa1b00fc02a550b978e044460248d791ae49cc92781d124b5187e30f8400aa1314cc2d484aaaa0f00fc45f55058972150c72652858a86151494255039106215aa36d1750a86462aa33c8c30d41506e938928d03a64952941c4bb09724a0aa05c041085d4ede2ff8178a6e311e4035532d9f7a3efc2d9528b87724dc2482c4010c3e107a47cc0c1017e460a479d27f24a2074492f48ef8cf6107a442c885119123b633d841f285e139a475c4832835008e011851b09060ffa46dc3b90625235e4609263039e495a460c1d303b6493245fc253117b1a540e148bb85be049a459c69b086522c61c0932c914f0e0ca33424f8086093a452c199276d228e0228054914300ec028430f80920c3a386c3ed0e19227e1f3946c913b1e2ca0541578282055a0b4c14302d105be0a1816e8f3f1e2c3cf4159828205620a9c14102a505560a0815487fb0f941fe43ff87ca0ffa0b6c14302d905ae0a1816a836f06440db442187ce10823d4c78d0f511ebe3c687ae8f571e343d5479b8f161e6a211c3e708451e763c5879c8f5b1e343d6485188924a2a40dc8511035203e428880e8fef21443fb4875916622c2421c8b310e9079e42181e68fab210c3ea47d1914e1f42006c8a700192196453886480bf236c02f487391b621ca434c8db10d1207e46d881e8fe7236c3f9483791de20da3f1c8f90fc50d4647c8350819f23e4067487191f221c23fcc9050ff120ee482883a8a07235c281429791ae0a5a443c8d711d911d64758474910723ac44147e791e61f9a315c8c10c5521b645f862a90d722f43154841917618aa2cac8a50b2920ce45085949043228c2ca47f9913a16523f1c89f0b29140e443850288eb21ac23a47d190da11d21a8c84106a10a5e419829683cf20840f340cf8ff2033a02fc7e300bd00363e8800c8fab1f5400655018d0e00e425c841ea9ff1a4c21654c78066531a18cc3ef06310b761f782dc8363065c0d854458f265112a1dc03928754fde1f893f6a81b17c4a0653ef80924fba9f5c04527d503760a680dc8e2f1e4c38b41f5833607d20e1c199038507060cc81c088fb0fc423e4165829205920d7c197035d06ae0cb81aa835b065c0d641bf833206fa206c3ed0819104e1f684128d731e5435c443387de10ca152c19d054914461f9851082f3052c0bc47a58f1e1e92381c3850e05103e1f6840ea76701249d9548b8092522aa57c045295d4e6e026939aa7ab0fb49ea53638bb24d8aa7ec033007246e2a7dc36506be0c4a881c5050ac100d601a94f7220551f6945885ba8fa216a929c6210de9487639c87c8846700fc0cc8251038508b61168357046500d688194f1006914ee22993c6806b487492980350a76440ca40c04100a151ce34b93c6a51700a4a39528782b603e400b808ea4f71a4c9e3526f8d5e1b728fbc167031514ee881853b29ee487229dc53b24f64a1c221867b07ce440c34f8543026204cc21091f724de2194453805900a2232423180110d421934945852f290152ae33494aaa9f30a2c9a7828ca9ef00f4028535187724d42187c0d1061d53d601f9494903b210c40e54f3877e062aa78c03f00a10c3e1878128a9df11e425742f785ee0dc2a76c3e1031553ae01d8052a9d317ec9f853b383320c3c9d9430183320c0434c81c0a9cf0b1c0ae80fea92b0664a4a54e59156222647c8888a8e70f943279472a9c74d741e354dd87ce5372a70c2230519537e0ad946187c60632296c52d28c1100e1f28402838f01240cc830f038d536e0cc94daa9bb150c210539383320c049c954db85fe4e4aa6cc0472741525634c9494a9af1abc3d886faa9ab1ac42d9539d809a4e72a54c55b2951534e40e862b1086230245cc6f50c56235447988b8a7eb17949fa54d18d121a9aa67c151078a060a465c8f3119523c632c85210e511fae47887eaa97f081432a8487296520fe482883f06a14a261ee828c8a774a2429d8787297d53361c782daa97f49bc881803d297e4872a65c0fb080a0242a64c65f2931531e34084c1083d531631f86fe88630fbc34684590861530e0cc9392a9831dac18b453b80a2440a29bc5370b3214eaa5fc133250d52f63b5856688230fb420854bb883e52e605387ed10c152de2d485a30ac152ae1f694aaa96b0b1c15d8370a967)) (q (ReplayFast.packedGroup 6 0x1a6c0e151c18cde06ba8dfc29907720c528dcc5970ac946ae31693c6a34718b40d6518f871e4daa8c6c665035900bea7b802e859b146c201402f859a228499084150ace016401792dd231a4c8ca7881d125794636925854323d200bc96e8461263a12e40608bf4a313150c21f8420a30f1a3c3329185838a070c0d793510359460616491758ce206ba853c67103594296327947c920b115c02c4867843606b240ec041086100be990802f242253dc098924a89cf10dc02c402fa64200bca7b924a805f00bc166d481262500bea7892bd0d0e429402c84371176219c40e88631136014400883dd020210542b38543114247a4017890509ce180c02c843705be0cec166857f264a144c084851901f64c140ad817d08ba468c8538b82920b42941ee89050315429e05f931ca14b04cc97b4905820253c495e8687114247a401790a7214a014402c8011086e22ec433881d02664bdc1ee828b031a0a3411a83bf03d20e540ad81b702f209ac118837105be17fc9bc82c9054923ce22f80548967005c07e44ad895a166c25948bd84be22f2463c3bb062922ee01b94dc90b31c24a3b8759110e216210bc543242d008e10b86b30045181601384830c091ff630587e78fc622aa302c4e5110221fc42a885d1209138e01994c7047652e2110c6990385087e0c6815b05b1044e1509444815307c4324406380c61392053c5450eb1000ea788002814b14bc20940638cee21fc44188d3118e1bd431086a08047018c0fa4003800646e401191bb03a2470c0e787872379000e0019255006a008c001924d0182088425c94f72a7a484a004c7410a61000e1108033006a12e402c84370d0e540443088670fda207405280c1046e02a40db821f0006042490f4003844200cc02c8437006a5404433881d0d0e029411b81b70972030443087ed01520424110803300b210dc01a950110ce207434380a5046e12e406088610fda029c001821f0012117c42f88550046545490c94770f0a4892052c0590012117c21b8221006a540442f8855004653dc930925d242a029447c8131026601448f7925b001e00440ad94a701f203ec23f82cd0a2649a432c83fc814b0884011803529ee48549308543006312e45fa400980b210dc11080352a02219c40e88610fda1a1c01984b9004600240608237015206dc10f81092a25002602c8437044200d4a80885d11861a1c01194f72a26002447c8051001e498c20a843708c654fc93284a7294e548a004c02324c2008c02c8221006a498c20a94f72a26118c2a184372a0200cc42e88c310c6226c3fe88610fda1a1c25c953f24ca19a401884e302ce02a405281b50012044a271c1d324b60f841ffc603031500c6018857f08fe54ca10fc21f0151088601194810c0a23ca10fc167117606da049c543242502061dd818a8047016421b822108b2008c8dc91c1237e53f434394f72356150c2108863110e04cc8de821f0f0a4712018d43b285e138a011c22100464954a7b921302661e1c927402380b2088421b80350062460425c950110be218442a87e70fda220c8c380230102462c02894f7001e004490f809307fe056c07d808f0a26088c1fe8655251d0ffe8fc951f00520f74200828d0caa54a2040c0bf0101008e01a8059086e461ca80886111061fb442f87e710aa00c4a7b9189017e008c028800f00220ffc0ad80f901f60244047851308fe088c1fe86550cb21d0494843ffa2ea04cc3c39184804700d40188059086e540442f88550fce21843f68883230e53dc8c480bf00460ffc3c3951ea31300d425c8059086e02048c48051001e46340ad809108fe138c30194dea31b51b45fa518980b210dc01a80232a7a0ffe8f580290a360ffc23f84810256088c9114023aa7245d401191eaa30f016421b80352a02218c44d845f24f2462405f918700a253dc00892190a8646342bf91f30a2652728c6c60329be47ca8c4c05908be49e401a84b929ee54f490c518180b2088422c8605a9ee486ca8b878724d908861108605238145ce1de83708c0b0884a408059006a18142314bd587c60a2a040c05b004e120c052808109c6059c0a888858c0606123f5c3e30519139e27381b68c0b10dc92a928d24fa546401884b92a02506c430885d07ba01443f688c3001e54fc947947b231602fc02d80a709cf08d41454221a902016421b82212372470c8df951929fa53dc8d585430842219c40e81d3237a0f741458235036e1df417691c685f74de43b9422180b252042318437006a088492b9251097200cc33d841f10ba230ca9f925929ee484c17d80bf2302088c253812a85f754f4928422180b2520423180352a3249cc110927f097201440078011007a48842a18bf5017e463409894cb23f5088602c803500a2003c008803d09ce12e4941921b044202fc098917284433efc7de83dd086e04c48b9860504424a04a9f848511090886602828b051a043c94281e904ae088417d8bc68c0b15cc60244e7886e00d427380bf0c0a2f5409891732a02150c431885d1136230c2bf85132a7e1fac07d80fd02b60b3493a918ea2e74624a6591f497ab486c5ea95010c9651fa302c035017e0f74301818d0c0a540442e88c30d4219343258bd502621fac0ad8783231d1fae8fe947b22e5181690d918902b654ba273c3dd063a00c41fa8437006a1faca80886110ba) (q (ReplayFast.packedGroup 6 0xfbc234412d804a40440a6814b0862049409182ff06063f442d685a70ac20fbc0a6814f0042065c0964431a01a05340a78f9308620fb4479802103323f42218c4311edf05340a4859f0b5a03eca9b80f891e70094808814d029e4f64096443182623dba096c1cd1f65009678c80b10b6205342cf814f004a00841f69001025a40242558483201a0fb480086410cbe167c2d686dd0f424074298851915a904b67b080b10cbe1a9c2308eda804b403476d802508624012012cf610162197c01284370d4d009676d8f19032e3ecc01281991fa204b442981cb1ff623cc80094770f0a4072096c1991fa200e434381971f6605340a5885d1176521c2108f93204214f4096830303963fea7b0c14d029e52b24cec05b017a020a468c8d127a610024bdc0b304cd24862f3956a81630d641b5822f12ca24841ac836b045e05341b0814f12f626747b080b104c60664501802081633d840a7814b2b3a406484f823b01623d7a80cd59d029e052c05d814d029e27a40cc802107da569a7b0cf612b363cca4cec97b12420d641b5822f0b6205341b0859f029e12c41f680210332098c4f389e92b3a3d844ce8f329ec308041028fc893d327a411d82371fe127a62d885a70b3e16b47a082391ec1279e0a7814b017525ee490835906d608bc2d8814d06c2167c0a7814b202a3c6480c8fb313ce081c25883ed004206641318fd12b3a090405d8f4492430d641b5822f0b6205342cf814f1242405478c897b1f66279c25784b107da00840cc8fd10c7a18d40e691f52021279e7d98207029a053c4f38485090e402480083ed004218d4207845d1db525ee78c901506b20dac11785b1029a05242cf814f032e4f6401084b12002121c4f4897b00f224ea4cecf171e1a3c4c11b82032b3925960a6814f2b3d24864b2835906d608bc490814d029e267410182051e26065c01093830c8218ec1b5836104c21bfaacfc1ad032e18cc010499d86b20dac117892112ca567c2cf85b109624e0c4ce55a587420f2a4f3c14d029e279c4f48020933b0dac0a68361029e052c130959d2b4e00844f5899d2b4a279aad3c14b13da27a44d095a581463d242438f0cab473b440e48ed4ab4356840eb81d11f5d56867e281c91fd1567e0a7814d07da0084321863d06c24e0cac586fe92cb0d641b5822f124205340a78fed12ca00840cb959e92cb0d641b5822f12423fb44b2959f83923f224b2c633035924862d8814d0b3e053c0cc802107da18cc25889651e6624840d68fc892430524100892092cb167c2d883ed096225941018a0292cb18cc0a4959f040a24864f4896500f62482acfc1ad1e2556760a6814f13ba276c010559b84063c4aaccc10b02d5461634d804d2309565e03f8158ab2b0fcc1f78562ab2719a43338530ab2317f43b5811f0ac9563e1ce82ef079620f4424558d8f2a1ad42d9558b8336066413055898b7a4c8aac3c117023a0082ac2c5e50f1a05042de87e2ab071414299558183de099a3a2c3ed07e212a239ac7350e8a1922abfc27d01994d1e0f180a1268d38de2f085e51c6d55f623684650d1a4e829a3c273075a1bcc9a3557b8b7a559aabcc5bd2ace4e34305557789ae178cabac5bd2ace55ce9c6860caae3027c26b816f1022183aab7c60f01921fde3fb88b4aadb16a42d18564aad705bcab4c8110c15559e1c0807902b1506e27a84ac8a4f13ec2b7852684d3487c2d9426584d20d7c132489d8b72506c44e556589f61fe2ab1c74b062553eea7d8262aac324243d5555fa6621eaa96ec1e125b955764158242aab71a640e0555983c609cc45355578a1a0372aa1c045037d23eeaa188faaaab0ebc2f987acaaa719ac0d64831849220c426354a581be5292aa8c71324d14f0604a93c0aa9f0924417c819105d55364158248aa9719bc33587a4aa931b142e2879eaa8f171444e55458e464c82246c4710919550e4458526aa8306e4a2e5539801a21b2a99c3a30f5522461bf87230f3515564488554aa5f10542b0552985320b5aa92c5a3095d548e9a5879aaa3f19a4208535ba6b61e6aa8cc74b02020c5aa8bc3c92a2b4d2c3ce55138b5212baa25c2f128961eaa990c37f26421e6aa80c83d102953f634a81c0a9bf240c3d654dd8452532e33581aea98b0e142e486bb0f3952e62828562a94b1c6416b549d88e2131aa3dc0df05b151b60228020a83723fc43a8606a7ef012c9d653bda77a131a17dc69105f54e161d787ab26ff4ce40b753438d2e10b2992c6f30f594c8e0738156a6434dfc15b531d8f5a21ec263531386be08aa982c7550f554a46948848aa5ef4ddca6852dd8366098a418c83110f94af64008136a52321cc405489191222432421c84311fd4a3e23e85b2a50b23f4439848c9003201c400528382021d2c18a5281809610ba93ec7f3102d49e61dc82f704d549d633194a4a4e7010c9a1526981a60a92932c04724f545ae2909524917b011445e402f805e45aa92cc6392989495e33884108e1f1c3c15251858ce24612927c1c326a20712925c66f05a206ba912c88f0aa1488e3388412a43f01949fb46b78d6e07d290dc0d1059203f290cc2cb035d485e9c28400a4270f740c651c58cc64712908c15b28bd47f633291fb859206ba8fcc04b279947d622d86a6a3e711dc35c51eb85320c528f4c171008651028e3c68d0d4d4716228840ea387) (ReplayFast.packedGroup 6 0xf42d385ad0082158c0a4814b030a060c1b0836b007e09841b3854301620c443e080b913d2324c0848d52816305240a580b0884704c47b541879e5602f47ab4073804a00b41b581490b4e0d842d6814b1e32061c7a28edb007a00fc0208f931fa20984802900d0ac60644343854300e6324c0508cbe80e70f9c02d809f013a108c618885f020601cc3e644e39fa23e4c1b0836702963fec18882e1193e02746a9418780763b6a012c0250292052c80040b187c2060a012c0b10b62167c271819913de12ac42c8187004a21fc83c402589c6061c42c8695004a02c40e288810cd606bc0ed8335205122060c388810049061e271819913de234c47681870882111c81e418791da234c27188590d2a070c11a8025030e030c374819913de06cc479903d1fb219ec019805b097252ea479c14f029a138c0cc8021030e16c42cf89ef0956120c57348eda786138a469c0b109c616c42cf819913de12ac42c887f117a00940c380c3029a053c826848311a63d6c83284b917d121fe34a86af10fd061e27188590d2a02c435785b10b3e06644f784ab030e3cbc43fc65f10fd061e01284e310b222f478680c10d2a07140cc89ef1e3e02c40a68149029e052c22388f30cd606bc01083ef1e4612e401988ed0c06076c0c383331e3923ce0eb8f1291a70fbc010488183ae00d242cc4e306d60d840a7814b1ec225ec0e144e3a7060dac440802501620d8413084e313d2216446981d71eb608dc7f448d39f5e08dc79e48598d5e5242271c02511e60d841b5826111a60d64440822909c6052442c863d13b6259c100807f1f7a285c29d941e90b3216401288f301860d841b5826111a60d64440822913de279c21b89ed171608047dd84471f8927b62d885a70b3e16b49e689ec93df05340a783ed0041279e01288f306d6234c1ac88810452138c2d885a70b3e16b425595a113ce11644f6c9ed1fb9279ead085b10b4e167c2d693cd13ce27b60e4932c91e722040128f1703923c4a469c859004a0dac1b0938304c2234c78b8f0d018212e4a1948d3a706234c42c802506c20dac13080c3029a053c7b080210c86248c37f89e891a74e0c1ac836b110208a405885b10b3e0fb42558859004a0d8413088d311e627a4a6495a09103216401280b10b620dac0a683610b3e053c0cb93d909563d8401088812706098446988f3292627a2479ca191436120c25c8f4891a73c5c78684b9046e286a440c3ef004a3c8c81e80c3090624ea42ccf27004a216405e93831ea521669c18fe1004a0dac0a68361029e09847a98237124a248c01044e390b2138c776487f8df61ee436e44e389c611fc01288f323ea3be4058836b029a0d640a78ec11dd2120c77293d904523b44a6482011e0212dc69244e381620094479885923ea3be42d8814d0b3e053c76089ed1da24f642558ee509c61a2435781971dd21bfc43f84b91d8a097c76a8ae71a1a408243fcee9029e05349ec8ee508725672271cee90872009c061814f02963c0425b868109c652b4762888110fe02ec42a88d3046a494c20049ed86b20dac0cf82291d82009410080b111e621648fa8ef90cbe16c40a6814913de3b244f6868929921a9ca0880fa93db3ba40a6814f1e0212dc4f589ed004127be1ac836b033e08a476080250402030c8fa8ee913de3c0425b8b9693df0d641b5819f04523b040128201016223cc42c8ef90cbe16c40a6814f0d5e1a24a6486df283e0fb435394111de600844f7851d0f423c127ecd0551fb23d22acec4651c893f6645e8fd8a95b12dc272472d8e5a1c5a9e9c1490296061a8fad1f52787053c0a683ef033200828faced510b23bb476093c30d1a02c41f780250b620dac0a683610b3e16b40a781cf2b463b840cb93d923fa12ac7728ec90a663bcc241851b1a1a098c78082391ae5343632f83670b5a1abc32487850efe1c5a4f3cfe11fb23ebc24182011a1921664798ef923ea0094058836b06b2197ca5682291d823d84ace8ee91e021a040a7814d27b23b94013836b06c21a9c21b84e31de63b144f38263038a0b7c9e986a7086e150442c8f050f0a492c77081351d91567622a86a6ab372ebc5ec956b84e22e62a9bc14902960612a56c02512ca4f3aa4cc33505ad4f3e76881d5279d4f4e3bd8f08a79f1e1c77051f581621abc8fa93c30cbe1b7c34487b90df54f0e4798ef8a3eb009447980b106b20dac114814f029a065c77c8021279e1a2433591f51daa07140d783350ef605342d3836106ce16b40a58561024a0c528facef31dd2169c2d691f51e1215842a08b32a3eb1dfc810c1cf1dc123ce058836b029a0d640a788f323ea40849e193d9045240629e1c43724f63ba421e8ee4a04323cc012814d029e408477684471dc947d68fa901d004947d64798437004a0dac0a68361029e4f64772843d1dd247d413381d123863b528fac36b06c2053c0a580bb27860b7280cc669203123ce4798ef289c7016c05e84c109c5427e34894d691e700940a6814f11e63b94810d3d9203b075c768501989365262479c8f3004940260a6814901f523ce0ed864f1d823b8401381d703a23b4476a88f310a251dc764924b1e0923cea4a8f090cf2216a096c6af2869009676d8025202204b47fd9009032e23ca804c025029a05240a7814b00420fb41f7805308c6400630e818491e707647d9443187da)))) (q (q (ReplayFast.packedGroup 6 0x19fc7748033290e218c44387590f021c2478241c180e63b843e9868f01763b1477983590b4e0d9c2d6810106c20b7c19082e5298607047848ee90ac6094c3bb854312f63c0416a84e286c304043e9868f00e602ec7628ef30b4e16b41b094c303823ba42b182530a863c042608df886c304041b08367197d1f4e039897b0f0e1f4a170c93913de01cc4bd8ee105c23be23f2cef91daa074c77047d39da23b540e58ee08847108c77c459f8fa623c2211ced5039a3b42170c1d91da10aae34787e4816319ac11381ac80e753dc0588c9100e601640a4814d01f203ec2cf85ad08be0022039cc93016205342d385ad029e327c039846108be11642b182e1033200fc0108423148e00fc2d6859f0a6602c47b38fa31f36146c1558f93004a07544b28f8c85570d641b382aa884700fc2d6859f0a6602c41ac83671ef2418481e851b17060aae4bd842305a60aac5264b838b62169c2cf85ad200a00940ea89652659291e0a7814d007e066401080b11706291c806802503aa25947e04a479efe0d641b3897b2a0e52bc21182d3211a3d5c15584c1148d2e0e0a7814d007e066401085431665108e4bd94af00050b866888423039e072c099900d12f63f02039c0b1193e197c1ac85a706c20d9c2d6950d00aa0c4401d80410ac634441708f6b1fca3d047ee854300e625eca6882d31f5e3fc415584e389823712039c65f02963f440ea8faf035a089c039950b17050b8668885a70b5a158c058836706c20c441b581cf05c2072c5d582611a1a33dc7a2854309c62f125d5c65f06d60d840a5897b29a23ef479e826b17563f32688cf8f039e072c7c9897b1f19343680681cf1fc933de7ee81cf200932fe3bd8314993f3e5c7b981312059324e0588c91992240c4649897b1f8a072ca788fe8992702c481894f12022073c7f44c9181623244a788c931fa2074c7fd4c9383b607447ea4c91816225ec64881d9039a53c47ea4c919f6e074ca788fae97570904260950f19212b362908d7c92cb089c4b24a198cbe471a4f7c149029651ba4bdc21d2aa5108e2118fe4927324e483e897b086e27bc8288a191f9200ac32e8efd08c2115c844909520d219ec0ec903529ee3ea445d885f10aa0b347b78f84943325ec49c907d143242542308efc943327bc2cf85ad143214c4804893920fa25ec77e9089143227bc828845720d219ec3278197086e05341ac8367029e052c7c28029059a214c42e88bb1f5200f40108633035e0b5c19a8122943342243e79035143204d47c24a19829a052416880f893df24e483e897b08ba3bf249cc93912f7016477e49399dfa24e44bd8fc908be425456689ef007e2862566cefd1272117c84a897b1f92066450cc1cd1fd9285e0a6814f033201340104939899a167c2d884a91272511c799497b92723ccc26685b1029a167c0a7897b143241a450b8fed12723ccc1b58361159a3d7c25c8bab202a09840609432975705240a7821b011d2b3601d8efc9433010477e4a17942e00fc77e4a1792723ccc0a784cd0b3e16c40a6897ba7b212a4a23493992723bf205dc251017524e649c897b1ebd24e626685b10b3e01b4257814d029e02fc77e8a17097241a41f780411432414424189390041286602089ef08a618d42074a179dfa02fc2d385ad142e010401e90691f52158ca9e9088942f02fc26685b10b3e01b42578a1720a2120c5f44a1780da0dac0a683590292053c4f793d912fa2b34118807f13d527b690c89e9835e0b2429a49e78be605ba05dc14f0296011405d497b80764e0a479c5c9070a1e72476d33d0795234e02691c2910317243ce487f904e212a42cd4950ac91f3640789010f3900c60128edb00623b1402287cd06b20dac42c87cd004a00c47628047008a010c76a8edb06d60d840e78ee111023c0413182390efe21fa440c013002a1a2468647cd804a00c47628edb0f9a3be243fcecd1daa3ba42d3836106ce16b4784831b0ad6153c1768d528f9b01140e88ed480633b6c01280311dd2013476a87cd03a23be23e6cedb004a00c4774804d00960dac4408ecd06b21f3443f82289103408476a487fa3fa3bcc0988ec890b308bc3e6d18d2b4500c60188ef28e6b076c770461f89722e9a018c41500e600942d385ad0f9a3b540248ecd0ac6150c30f80311dd9187e01287cd1daa012476685430b4e16b420a85631d823b6c1b583590296187c11a823b1e021cd41178efd040a32240518d208e6b1a54a49461f804a1f3476a80491d9a169c2d684150ac621640dc861f0e691f9632f86a68e6b150c7608edb06d60d640a5822f1dfa081467b81091911187e1b5809506c2099c01280491d823b6c01687350c3e0804aa98ed08c3f4064772843b1d9a150c2d385ad082a158c688861f299211a239ac36b012a0d8413386af004a06f40248ecd0a863b0476d802d002600541ac83670b5a07dc114866b286a06bc30f86dd0e6a535c38b461f88fe126c7728027087626743f287e910ba215c30f842090b300940248ecd0a86169c2d684150ac601cc5d547cd812a3b6c039836b06c2167c2d681b3046e0984ad181d1039e3be4770866523fa06bc76482cb1e0a14d428e8ba8830f1d8c2b04073830e3b040c380730292052c06190011dd9061e0398025007a010401d87cd030e3c8c05e8f4c8f9b3c4405e8f38830f01cc012803b030e) (q (ReplayFast.packedGroup 6 0x1c63c58b4516823a5473e8e0719a23abc238809f0b8a1344088814302de19744098419083621c499f87e3091a12243cf850109fe009c03886592a71087e0f4838f1bf6069c118873f043d52963b194e89bf750c40c6879107820a040f4838f06f205249a8936d168e52949f890470bbe17ec9c283cd108a4cec668816f02da37ec04f81111d1d52963bd87610ec60c3435c85a91e025266279841320f1524614d80208ce7069c352873f0ce552160f4838f0292176c046934f04620afc0b2546d968e50caa18c6f70df20f043c887b12861511e333865f0f1150c61c78b47288e1e0435294330b5a0d9c38b943105a9511e9e99433287b1cfc3c45433871e4d3c9b6829d0c913f362e984051f9a14c2a0fd40d0756553a3e6c3830b921f347d753fba08e062a9fac5db02c94f660368164a7af02c416d53cf8e320b6a3eec7dd10994f0e131932d04cd07d623b847903e94ede1e1818a81534db405483709bf737ec04f8ca0a70b0e841ce8ca0a70709e413f8ce4a68f37ec0508d54a4a70e7c92950218f9240846e8532d808a0712991d35d079d4c1613f88a6a4eb089c16d5253873a355290cc29d06e147d604e816e9b030dc49b681ed0c9133066608d81013e3252660c09d014233028e1c8ed281d4226a2890892313011c235516ba9ee128a84ac8c310ba531a846d33d078d422601d9450a043408471c44a1894213ca83ec03b094541e6236846300824e82832c03f037d408681086bb06f20c7414083cf108e4cfc3cc879d0e3217142e485c120c939c61c786bb0f3a17042e485c50b6a39c407b905b02c941a61c7814902ca0aec9a750659cfa31e47dd8ea4a0c302340c6505b9cfa023463c5055880a12a2828c09f0be205ba81ac27f1a6d3f262e98fc8a0430cd481090351fe30a0418e83cf108a20ac99d8d371c0e36641ce81e3036a3fc41228cd10efa413637490478bfe0f0c3db503d81ee059281ac3c105020c741e788471092200c42587f3100e1e4469b88a71f5e39f463c81490722176c3c1877d1f763a9474a903502ca062c06f82bb0bfe04dc1b893f1020209740bc5035968e2d0c0368089018a025404f8cd10bfe05e40809587027a15bc757502185020cd41bc831d079e211c42588070fe640841459031031a0e3c2ed808d02ca0b2411650319cfa0a041e7884b103e211c99f8807071e0de42e28bc50f36381c6cc8c790e3206d40ee819f045a08ac1b2815b05b540b637c8648a0431e441e08e95205239f48108c790b923c5c0ab8ea501be1d047cd502183d20e3c0a4808d204140a60f4838f178a134463c80cd029201b4810d34f057208c280ec27927b9406603e848d89a212327bfc6c51efd405603e80c8a02307b48f9500d81be1c647cd5009873a4d82802c84f0795400638180df0e3214da7fdc395011a08ba7f8c09d021205a27f6c6f723e53fa604f816e9fcb3ebc40388471f2d229e1bc9547114e24041a48fe1909e0f327eec3bb06e13f660f686b89fab0c747e8c281079d3f362d484a89f9306347e2c38f01ee02340b24fc1909e3ef61408f969f7703dc7cd4fb7815a02bc0104faf8b92559a7d4c901109e3e5a7d1c6e9048919ce20386729f37101429b4f9786620f3a7c9c6491f0a06ec1894f8f86ca08c238dc71b29413e36116823103d20a2a7c2c75f0ed219227bfc07d04193de61248f73905621127b7c15b05a5231e14c88c69ed701f4abf4605887218127b3c78d27e93d7e230950c9eb7178cab84f1f8e823c7a780c5d71e0134462f08d109eaf19dca9f4f5384f255aa7a6c5ef268d3d262f695989e8b17cc9c24f4186fa4c8a281c03723110b3601482cc828f0fac28140cf828a033a02fc14700bd23060ec88c0852f065414b41e78326079a23ac3e908e91f461f487d09e470e047914f1d8be63c72789c3a91e2532fe1c28cbe912317044484f3d8d1a49d279cc02922d53cce1c195489e5f19940d7489f806e227a069c2c301a5029633680a49e57117ca8d48b3809a22ca793c3af2676240c2f98f1d02da1d2c08085649e47171cacb4f1f853203dca4c4f1d875e1eaa78cc3850b92201c99f8157294a1c0a78bc5c101d20e140ab4f138bd64c12788c37504fe0f1a786c5c32acd3c262f9933b120605b417287aa978b171c5e24f058bca182a780c0f71dfb1d0429a4ee1853633da76ac5e10b7a182a768cf2d1e5616ca3d4d3fb02d9164648187ad0f521644174883e9d9b05bc93e80ca9d9317b4085816c9d8b15cc3074ec18c1637169f987aa9a2315b49aa4d0d88e216fc2ca4cf784c6099c030946c997f17240ac4c9fa36e324e2a091b4992314b4a8f4bc580f60562186c7610619128e1e193b685eb125425185b285e70bd41a382f28cbb17c49df816a81a7034c387402b805619742014bab807a4f6a5c1c14d029e4f5a523c6af142f1a4c37d49ef8c061f224b2c96520c2416c222903c92cb2594823843f2081259621d843920e9187e060861e91e30114a2047d3802a50f21b0c7710ad50706227807281774e7c3ce407389364f52018c9390176070403980311db63be4058901c83830704058807300610b8619a8126838301cc9e78eda817724e417087870fa61a3c155843700e602ec77985a70b5a070476680492766071478482df06c21584271c3ef142d0d86762868f27423ba42a094851e02) (ReplayFast.packedGroup 6 0x444aae55d396a62cb44c483ad0bd6574aaefc6f31d294af61c292bd2699577615f8370ab6f23fc4068f16a68b1bcc2f795b7268a1ebaaedce232b6e4d1499255d9901a32fa869c6f30142434aaebc11b2ba30454ae8818cabab54e47c255d38f563c6448355d182960e3ca1f802106e2021c2d7817100d5573e0da8329221d573614c87650625572e01e812885e720f417955bd8f7e3af2ad8c1e904c24dec04a86e92052279aa7cc03d007605e2a42c26704c21a5489cc03f038940a699c95549ce30f147388eb89f530f04ad84e71ab7a3ea4738818d063a0a041e7884b0fe6211c99f880706f205241c78ebb0f220f049a782bb27ea39f42e2879d1d2a1aec8144fa985023ea4198818d054e01c41408e7106f20f3c424880300b2052475d86731cba1e441e09139223a53e4a4282d901be03dc09f857b1d49521688e838f0436087415f903d290a437c9118ea50a4244b2adec7a70f91494e35d84aea49f04042514e7186620a2c354818d029239c419a82991ffe1f240c583bd0eca17fc3db831506261a5408d924e9ce31aa41e78847054e01c402c828b06f21e2c92995bd1ce2078476c818b06a21f243be81c7225644341748e06a06315ec09f4e718d520a2c1e78847267e0de40c695cb1ce240c2ae5c38f27ea02341648228ab930efc9a75355820215bc9aa40e5820a039406755b78de656daae3c76b023e0c5281ec5d7207957162f9940eab871714242879cab831d3c3a994678f96519aadfd55b273606fc0248566ab7b016488e55bb814256e626a80caab6f02841254ea7853254e49a887931d4d56d61ce832707954f3e06f93ceab3b027c2f88ecc9edf56747044c6386f21e6a610c7710f6d1b360a48f6f06e11b2e6108f4d18c5188636686210d953c362f787aa9d4f0a649a883b90f2a3e4a414d0a705b1208e03c8141104608240cf82d305b20a3c3a0883f1d4e201478648238282208c414883f101a0a3c78682d70e823a9aa1ed43d041156ce34887729f1f0e3c7c782d2ab631be437b9432ab5f01b403e81650bb639fa82dd05b2b5b134474a535f813e4d7aad5cf73178956a60cf82d4ab4f1b543d255a387821be41318699208d071e1e185ff29fa071c82355a186be08c2acfc377178956760da8d9aa64b17bc992559987424142acbc1ef06e155c6802890e9dc30d741b28ee0aad73c74aaed33902d94a0e78e928302d9554e2cc85a9096153a6403827f29d1553e0ce9490aa170e8ca8553c1aaaa4f044f355498f3a4dd465f55258b2e5492a9ec79503da0dc2a9cc38f034e1cfc16a51f58be647d22c8c5910489543e3ee80caaa1723d44808f0920094fd604693f4a9d3211c1e654d7a87e0dc2a64c1a70e7e0b629afd35f102d33966728faf1865531e26a8417098952ee03693e2a95f0a3c41f54ad875605baa4cc0a11c4551b60a6829b269d210e2e483852862055a3d9d54710861ecaa2bd4f702f150f60cf82d2a8634dd438153fb904e202a9c8c4052b054e1638484fe9edf0e3c1098f6e84d3058c0468268a0ab01240e15019873e4f740f1955d10891b269c886c89fdb03c40104fe98b2e05927f2d33d02d13dce9ae83cc9bf7174c82a4b43a67a0f325a0c39128ad229699e816e8f6b1aec3cc47b38b8a1b1480c441b871e0d9415f822880e301c43e4841b27f61d943a587630f65071e0e388a5008a128a3d9c6a906f2494c1e6884510763abc6cc8e07043e043c0da82f28d5309e46cc441b8f92374481080710f6a1ec4374841b0d5240d41bc9253079a21144158d371b32078c124879f81423a52354d0350dd20a6418981b31a6e36641cf81e327ba3dcc122441b8f6a1ec43c8838f0dd2366413c839f27ba2114423882b08360a2ca7e83248ce71c643a0879b0b823a9220dc29906263c640d98c79048a05241abc1e106e10c966cc8e07036a0c94949407188361f246e8902127f601c40c5430f86ca0d5c1b580a880e31d943b0877b0eea1ecca528071051a0c3a32ec36506ae0b52187c3c1061e0f049e1836506ae0b54853865c861f02bc18781788cbb4e840288468861f099c132836506ae0c3c16b465988d6126c23445a7853a1c5a20dc7c91ba240843d8841b0b3f1a94a1e44ff8b3e3ce220dc7c91ba2408420d449f835a0b5220dc7b10dee1be40c4829d0e62511438b8ea50b5a142c75780711a6e40d4146841b1c0e0c942b792c288371ec41e087910626096c1b883911fca31e2186c32719f1087e1938e0683132d0c5a3864880e350c4038838f03120c3436c86d306f21e4410f876105024fc42d385df26a24e141e688452676106a186c6d90da652941e08791029617fc823936d0ef61d8418683ed26ae127c83c41898ce60de40c481e91fda1e441e094850502087c351876127e2169c9a89385079a211c99f84190f11106e74a8fe919a1106638c87410f361c0c2e08c6a843f2d1c1e08791043e4fc43ba838f07821e44a19830d06ce065c16a421f8b4e51b20c4c1e91fda0e3c1e087910296411c9b68b47061901c6a18821f00e218b4334865f294a13cc83c4071a862087c36e86a90c6e1ac420d8189294a1aec3c8814926a201c42ef93f10eea1dec20c949880e34e141bc8070883752940f483c10f22052c2ff904726a21dd43bd84f320f2526429682d9043a4f0a20cc38f01ee175c0b2822705b1))) (q (ReplayFast.packedGroup 6 0x4e1282dd345051606fcae886db0dae4d14ad8818d0bba54dc155878f071e1cec19a878724ea289482d903d0826574caae939b2a8611a4aeac4f71b39574e02c8051008213cc231505ba68a56c4ae7818d05560c741e7884b0fe60544036905b01995576aae9126a4eb0e3c1ae835f24ea08a41648164a4eb0e3c0ad9274aba34d140df818d0bba0e3c39d87a4ab9f4d1471c531d8bde4c72a4cc5c306ee0c960748156855706fcae795370f1e4d4470381bf29324d140c683252b9e54dc0c587b90bba38e4198934504da06fc3c7838f26da07a4a36934f053a1cec3d286d70da238e41ce83cf108a240c75d8f1305564d5c2fe8b2c855719247db8e950bde1eac3d6874b0dd21e2413586a30555573e9a2828b064952669a2818b064a0efc14550c983d20144366c03b007e0982192d345037e1e3c3668325268a53ca192c325268a06fc3c786cdaa6e06342ee90c90f420e3ca4c86cd2ad70d94160822aa9330e3c11682d102c943262ee878f071e1e94a4c83652ad6432416c556b871e0afcab55499871e0dc410a82d4864b4d1404093452b623664192906529320cc488e4325ab620c94af98de0ab630a0413b8d60aad7089c0b24a25871e0ae4512555da1fa0734886555b81d2149aaa4c63b0c821beaa7ec05129af004407d54c98d2a1bf29dbc5fd023a05e29a2c7c5037d473e2f983af05320c4c6c8874b020255aa711c07b02a906fe0df8e23076653ca89bc3851789434e0e791109ce31ba4aaa4e23837e388c1db93b69c4706fc73891cf268a388c17e8e3d1ac253f4aa1906521a5388e9a28e71239e06fc469818b29e20eec0ba8de129fa0ca489b90cb225e13047115499a9e2062c1dd911d27d70ca46f05347870a4d329a2d1cf1ce206fc0c583bb1bc24d141368d61073606d4aed8e3ca68b39c48e781bf268a0eec0ba8de11ac209dc0da949923914d168e7818aa44f142c3ae87310b4d473e1ec81bea1f31d5408790f89db71df48234ca1875e17ccaae95548e6b118402c41bf9ce238e41f081be88333be439a8eda837f10640df8ca1033206140a491cf037e07a41418419030a489c0a88ca129e21efc9a28015008a099c9bc812d231e3fec279905b1c0e0ca48985345837e328420c818503d20a0c913814929e20e3c0e286370d2a1a3ca00944126d61b749fa841b216a4d3a913c38f034e5324864c15b045110660df8283194205ec0a5819903d23ae43df90c904ce10648e7cb471d4d10663748418a19306fc1418ca129e2052c0b890c905320c549a8877b216943260df80ad1942011414194f103324cb431d868f004242d4a364ca187c206fc65082830f7e473c75d8e07219233428e7c2990626574c6c850c9874e56c2650c3e1037e07a4141826102e232846c8c299062132860df8eb9050605ec9bd86e90f7e10667038ebb075231e474a84190bde537a0dfc1bf07c2062c73881bf19420f846b083012bda0bfc6c88e3d2bd2411a6c8c277036657ba650cca11b22062a650ce711b222f540df8d61066a37846c48ca0a0fb00f483e4d9187c206fa6c4c277036a325401e803b244e05e48e4810f0bfa02847474d5580da5762660d33b2b8932860288c94993f0e142e49548992b09dc0da910c944b08541b841bf97aa39c40df8a2529e232540c582991ac209dc0d98c9f008a012425183151c4638f43a583ad2689327e14c8aa71556070c34c95d1062932566b082772a8652648644a259ce206fc5128de103160a641888aa71556575a512ce71037e35845ea81b504ee57c23cfcc9f236106fe8e78199071e2f543cf94f1030a05240df82992a7a28943478d55038528961c7879f17aa473c0c2814929e206fc14c953d0332325451290b50d9a0dc4650838f207a36249f58a250532070c34c8315287e04646c8856f1982433a85acedf1dc6076c77d4d55802a328602495d5062932560c2838f29e206fc14c814904ee3b7c1b893eb216906fe0df9543009232846aa8c95065204248754ca184ee432404e9347194142d666090c88f3f1e7c6cc4d9da19242d405f91228f3f2f548e7838f02961e7c14c953d0332367418a869903860054aea4d9d97aa473ca78879f009204540e1863b04ee0a640a5838f1dbe535a3cfd55b20ca06fcaa181c7009205e42fe879f1aaa36746c883290eaa44ea3cfc2770f3e43228e7d1cf05320c4c18895cf2ba628945118299071e052ca9e95d4ab9f473c14c831106263ae4ae795d385320e3ca9c87690ed61d7c3ba82d728b606143e981492a79573e14c8311071e052c0bd811f2a7a0a64189874b071e57343ba82d52ba6065caea51cf97aa473cafa95cf2bc510662e48385071e201447a934d197e10643ce80df00da0b5c35d8365045d573eae78e06abef1a2c3db55f584ee3662af1cd55268f0ca488e51cf97aa3ae48e7805900a200f401d93471aaa32541948109235e48b491480c103a248dc230923aa68f09dc70395e32be1473e0bd8051007a00ec25181790bfa473c6aa8d9d1b2230cc194810f1e2646bc9168907017a201c65f51cf84ee473c9a395f3836a57c61949292a39f473c8d6813323a957be1d695daabdb550c83294fd1ac2062c0e38e3d21a7434c7114fc58bae3f12aeac2992ba957ae1b885af00d557a645e84a2abcf241c78955e58a2216caaf1c1b51c0d57862f683af1e26) (q (ReplayFast.packedGroup 6 0x1cc60df903505d20e440a487191a56087c1b881e11e661f242ff95e922ee1be439f87311fe145de3ba9046843f087c7ff4d2b8e321d046954d9b837e34e4174809502ee366c71ec29b06d2067423f95e91f6d38ae14d819d13f63eda6f0cde11c5638f2814d5710f593fc6635864901522a9c53d827f064e3ffa695cd05061a33e4695839d06f21704a9183ca9edf19cca7982e89dc3066c0cc82628ce70ba41ab839107660524339829918d605ec3df8ee105ae0b54078819705320ba40df8b471d7633448e781b900a200848c690b52b2d3b8614c873f0e621dd418981bb031119ce3398eb89d7b0e4407b882c9d6354041774e7faaaa0ebc2f9937e91e3099c4788262931300eca20467386ae05ec3df86730dd2381c75d8cd1104740a4ae2467386ae3dbcaed82e907661efc0bd867306ca099c1318045275e0a3c0ce83830f160e445a38e071d76334441183af0286571408488f51026551c1a88e7d0bb63b840b29177057e07ec90a467386ae19ccaed838305d20ecc1c887bf02f6262263dc66b0dbd262616b80df05d2381c668882302121ffca32467386ae576c1c182e907661efc0bd867311ea208e7038ebb1ce233421abc18d1ede0ba40df95db1cfe06144c4927518f60d5c374838707660a640a58c6b07022d345a487bf15be31cc75e8eb105ae208c2f580df0692054cae887ac86af0ba41c383b31cfe0a640c2814b18d6262463d8b4d1692576c7b781bf06ae31ce14c873f0e623e4a635c795291926264c486e9030a39fc14c95db070e3dbc3df8adf1fe231e403c8f1910463aec7578907069217ac3d64989abb606140a58e7f05320ba41d983871ede06fc4c48c7906af01e41ab836d1e36517c13349899cfe0a640c28adf2bb60ba41d98f6f0e321cfc39887410eea50c4635831506262624639856f02e206ec807830f04cd39feaed8f6f18f20ba41d981bf1c0e01e473f832923253fc638c8ff0abf31414afac5d3080a14c2ae3c6370dbd39c64818e710f1a0e9c0a1933b1206279c1758095107e0784133558182360454010552d9ac201241305219874e41427b7c1bf1edd0bae1d485f31e3a0bac0b650158f2648627f8ceb9286231e27b7c27d1a6d35866b082669cff517c047800f1c6707bcac08d6184c21a540e248e58ba6239235bc0670d6d0ba6ae382e9066a35826cdd0151cfd05160a28295107d362683e80529ac357d471981c7078606fca96817b1ac20a147f88d9b1ede38246c4805122193fc60df952d2bea05ec17482851c66071c153902100b236647f88c951bc138cea968e332beb53b4174552daa5a0ba617495c78f72571aae7c50d0b650c361868d04ab8f3664aed8ebb1e9a3a52addc2e502713e8e1ba83cc85d306fc1748d992b9e57d414495bb1a7238ec0f1839f06ea0f34422882b2b8e17fc1e195f90eca57343db81b31f4557e60e38e09064e3dbc94955bb9b3257d40df95cf054e38e403893dd1cba212c3f995bb1d2957de40a8803027557d63df82e8ab8f0ba4365c7bf03150ba636582e91c6705ec3e44adf8776571a56dcadb15be0082715ce2b1c6617ac3aa8f130ade13ec0878554abd305249ab85db15bd334e3a08b40905f1d042eb95e8905b57cc0d682d285d306fc3e48d371b323ae417483b11d760ba40f18cd304e620bc66842e99c0e334c75d83830f16078c1398cd1028602748fa8f451026205c1a8882d05d2090a417c09d105d4a0e2f983af2676240c94155f385a619bc16b55ef87760c4aadec04b025150f61d680a10de617bc268847110614e0e1c8806d02b650f27eec2991fb935869c195bd1ac140562689014abdb0b541b8819f03c2082aaf4c0f72681578e16a866b093d576640a8803026d07d60fa8370a4fb49f406255bd84f209cc68246cb831a1f14365435786ae208aad4c90d10323b229fdd3fb04191b2e3658c788b230eb44158590a95f0f140c6534587460f32365c6cb0319208e1c082d505ae067c06f93448d9736641c386cb037e573c411829905aa0b5c0cf80df295e34e493a83812bb152beae78385269a202c4138d3700f2078c1044823837e3664ae783870d96576c0f194af1c120e94411878d2b79208e03c83810282208c06f8153100a202c41f8827051e56a410454af83c601e41c081bf2b9e05043c58faf100a202c4138209033e381c16a83a5295d576e0df8d36abb3078c9a2d34502a5575e2fe8178a8cb0ca409b4f7f8eca0c52365c6cb0319348e9a583cc98fb4d2c38146cb8e761b2a619c80302711b2e3df8c331a4631f40df86ca9e670e0c79994651efd34ee2fe811f02f1348e6198d230e3250c475e8f4d1d2d348e0df8d391a760eb40df87190e0623d448193251a455746406890cab9f09cc69b482fa39e47d40d9882ea86350c47d75345a7f60822619c719037e30ca672c1d9253930ce6cd8c3328623392669c3ab075a334a417c82f048549d669c807918f5485e88790fb03b2445a894c5ab0b3a14ca864c487242d41a62ff9356a0b71a24afb4801814203223d4d35d07950c962f687a8857b200409f42ab8b860c920dfc2ab063a4d140df878f071e573ca9b818d0316177482d81e9077e0dc49b6906905020aec15e82b90efa1e1c3d283cf0dae088c42590c90fe601b414e82a72aba44a41f6812d1dc144a686e911f224e44ac89480cd088e) (ReplayFast.packedGroup 6 0xdcc15b47ed878a062a055c7ed0155580e1bc879cac031d7428585608e231a5c38855ff81d6149a705c3a7075e382aafec1e306f60d42afdc6f327b157ae06f82b685530c8c15b420b904a0d44154820aabd30cb49918f40abbf0e5c1b855db88ee56b62e984b12b5a12baaeac66b0db903b61be80ed1d79574e00b8011016957063b19474ab5f1d943db53afa75e0c5aad6c40509e90bc619182f0ab57174c2d984970a71565e35d822cab2b3784423558f8e2a14341524ff185060ecc1c48ff0ab170e8c9f54cf9875e33e2aa2c291056940a61d19028aa470a4418f958ea5c3105c97042a38f260a8c1b855018c7a190c37d548d802e0242734d33b120639a2a3dc7230b8203ac990546584f2517e1bb95aaa69b4d3438180df239d513675e937511212d4e1c28b52a7d70cb43d48f40a75f02549d74b53920e243c5a99004a7b311c426884c68e634f6475d40ed81da1cc29ecd5df1b3145de0879176a7830a7c18a53af8366091a9bfd33b1206279caaa809526fd1fd63fa83cea49f4cec927538785ea14c29c1c09f1e914dfe374826aa6e7171c2464c21877a308293ac68d0c9134ee1dd8d3aa49f211478851cf8e324d025a9c38516a51ade12e86b6a32706cc177517787521d54a268f12a06b06e41305031860a0982816c1e91e5e08aa810c2a11ffb1cbca224ff9a676240c94183651cd13fc60f48de1120e204c734424b81ce4af2123c24b0692091a7b7c4f500693cce39e872f02ed3c262e48f409e031a3c9964ebd86fa170c07681569d67172407695449d3f201c4238e789c7b141471e4e79873a0f2a6f0c3850b92201c99f8de09cd30ebc9e04e3d8e9615926f0ccbf26e61e726cdc6e927852d4e403933f269a0abc3814b29906e2052555c2910b92039c7a08731a70e0ada395c01100a11c9e39e86488c474704115430d83ae44d2174c3f307da14c20efc72b0c461c9a0dfc375041505de37b902c80e33a7c03882e91cf2062c0df828d02ee1cec19a8d9a82ef0ba4038878f1d3e05241c98e7903160efc9b685dd037e0c340b280f102ee1cec3d2828d0f72077c1b2826704c21abc10fc6950df5077e03887b905d21e3c74f8149072639e40c583bf26da17740df830d02ca03c40bb80df207a1cec3d28b29051a087c63583711d2e07bc3c38e3d15560f3c424880303be2d4c705873128ca043c75941df85d239e474f818b029201c41c9878f077e4db40df830d207a17740b287b906e207bc10f828d0e761e94078817718d63a5c3c38e3d15560e8c59483cf1092200c425881f0fe62114481847f0efa077c7034aab95561cc46f04e3d89e61b846ce86692ba50c361c985dd0e761e94146821f03160efc75e8365053a1ee471e86cf0daa0c347344e3d89e638f409591229d7b056c9eb420d86ea083274fce7903193a5e1c995e30f493a3ea0a882c9cf31f140384e6984c2099caa4943482ef05dc9ab8fb69c7b56b473e4e3b8036023a719c5f3075e05b2715c3930e8e17543d24e09875e3c224f3c3af13cd34e62e984b10b5214e2695d35d1e2133e61e5933d2b892ca619893ea80e301c459481bf05192d36212846a965b07bc044937083fb07f43cc4b2b8e3251ea594c3e300e127ee2f7955e8e63561c4fd40719d7201c43c381bf0e62087c153902100b213d489291272246112c72e41df85d20efc1c8831d1e262d342f787ab0f5a1ba437581df020205c409b826504ce037c0d9836505b6067c0ee41df85d20efc770839119f239e459685db03be02547db80c501e24f620efcb2916560efc1c8817904ca099c2d081b306ca3c040ef81dd1d3e067c32882db2b82037c8184cf9877e17f4aca856502f214347db4b4d877e2be457d8b4d1d1e05c4ac3811d1c652d3657d8e8f1cd227ee1df85fd02f202bc0568e3d004203c4aab473187c201c2339c0df02c90d5e28282e7880a4e92038c2e9037e0d5c0a483910ce601c414c83b918d60b9c5a48b4d031631cc6cd42e786ae19cc03882e705d20ee414c8391029206fc398818b1b361c6469c87910bfe0dc40f08cf913f63cccaf44cf983160a646cd8cf91a55366e67c8299114e0ee41c8814905ae03c40ad8d9b0c66127a6cdc0211f6e07bcaf54d39853233e41bc87191a722d4c9a28847267e1e6c2e08ebd162134e614c8d2b87220ee40a48c6b18e533e61dc81992b1605c46c8473186ae19cc03882e705d2062c14c88a7154e2aac1c883b9029231ac63982d701e23edc01081ef0e61229e08d95408e630ee41b882610372014476f42e7837e087e140827d1a0901c6339835705d206fc7b780711a72382471d839d206a062c1938f11108a212c41d87f3043e0a3c1b287c91d2e366c13084a303660404177421f8ce601c471d8e09073a06fc69c83271e2221244018847104a40d47fc8fff1ffa0dd45a68b491ede0d5c1c8814905d20dc40f081ef06a24e0c8c995af01be03c4010911d026e00fc173929280e33dbc339835705d206fc038819d06ca0da414d818b1c7240d410f87310bfe229caf48fb704c2128c0248d608e6319cc3e4430d82ee38f210fc1bf05d238e41bc8365051e0c3467c8e2b04c206cc3e4924f2b1d01c67b7867306ae0e440a482e9037e0a9c635818b1c7240d43988b4105ae0b54078815f02b6065c63d821f0f9217fc038935724ae36247db941b2ba9))))) (q (q (q (ReplayFast.packedGroup 6 0x193c8d5871b0e22192433a86932e2a00b40258047008210ac767831b04d63b1c76b8f0b1e060bb412081911aa6353c6ad81b70dd61d34a695715ae2210dc22480571ded5c4e76b81d11dbd46aeb888449086e46ac0208ef6ae235a6c77d84372c815a6e0cb866524e90abe38482ae8e371e543c983ef2d351b1e465871b0d8d001635e800529415c3e21e8f389e6f1e543c7802f1e6e089c63d570d8c3a41dab85c77b1e1549d63ca879307de49d2b84c3ef0e215c1e09a8ecaae0b121c20057038f2a1e3c10e8c7aae033bdc773843b1dd55bfe8178443204d5bf67f1803920b95bee3ca8793032e0fb43388648adf3194c28c848107f95bde33d867d1fbd5bd6327864d20b15bce92b84eb2445462e101918aade319b4b6656ef98121b145f656ed8a821a143ac56eb857e49a2157c2af09fd5ba616481a882d30e841b98291078e05a4422503186ca40c27d4c7911f515b9e1c48de0ac53027c26b9628adcb0424a0783232bed1bfe1c7934f2a7a1bfa2adc55b26855b8e23b84aeadc31dac09154bf8436429aa1cc68728712346243802711a252fa963d2c70a324afaaafc3a30bd6557cb3756df900e4d1aab8d5712a655a3e2f2968f2a65583eb078dd0adbb172c29856db8b52166c29856d98bea52e226cd6d717c613645f656d789be137472456d5865e3742b69c5d30a615b4608483a72ad15b3e2e88164ad9b172c9a054d5ab261b743ca94d4a91f4d1ca47816cad973d04a478ec8ad930a448bb56918e765a42b63c5bd16e15b161e29636ad871a3421656c18d9e47ca3a1c6d50e861e9247dc8910e4623eaae6c3ad1d81562619a95cc9c47171c7114fbb8e823eea992c3ad26493c7e1c88f1e86d70df4ac4435986d600c435d8359045d33de7708cf6817716ec05d56bf87223fb4aa782da9a930ea46a456b586ee5ad2151c14d05455af63b58560a9bf1794a6f860aa5b30e8c1cf839d1ab54aee8a0844722b1473695d91cd23ca08e48ea52bba5764b6494d56bb87061e6ab5cc38102b15ade0ed81d5220d5ad63d48158a1a7434c89656b3900e3c5ab58c66d08255abea078bca9dbb027476e56ad8bca179c5c456ab8bce5082b54c0490d395a9e9ba9546ad4b0e8476456a38092516ab50c807197e01b41c7822f06ca3c6299bcf19197e0d9499b54ad813a52b285ccd9d017a030485c569f91561832856c0c321595a76007808eac7b58f4306569b8d36192268bc57d1a2d5a5eb4b92d0ad274494b4990ceac87129cb2156218afa5882b4cd3b30ac107ce0f986b8ac5758ac8675095a12a3d5ab33d66722495a5eb1591e2ace34504b389158ad2b45640e89114886718b42195693817a42eab48c3930f495a3eb16890ca9bf537c454568d84e6342ab45c5e52a655a261ae835305a95a1e2f283a3280d5a16a0183cead07035407d56818392444ab3ac1972ce959fe1c79449045d59f62ee87a4acf70e8c7b35543808a550ab3cc36505324f0a14dc29b01ea20b281ec3912079549e28495269fbb052c7ee56578b7a22c249bc93b09b224dab1cd6572c7159de1bb8158aceb066c1155673a28259c621e9148963f16ec2db8b1eacdf0de49a2566d8cd61b92b12c3911fda553cb12566b8d7600c2aa1d543044247aab34c5b90b6e2faab33d13303b64562330c6610cca0b52b32c0c32175598e3318410acc316ec2db8e2eacbf15e4638565d8746348ab2dc8930f3531662de85b90b6e3162b2cd0b7223a030c898556b871e55aa760c5e51d81595eb2b81d103b6443ab2bd117039e44d2b2ac78305b5594e1c8954f05ae0b540cb8fecaca344540e49104ac9f176c254564d8bce1f840b5564bac92248c138891eac9309fc13c89daaa4f0a6ca935635859258d2b23c5bb0b722fba168d0a70a660b442984d81871e3602637c5bb0b7a16dc6375645900e056280cc2712031590e3348412ac83010402b563d902205b2ab4c5e72ad205b2452c3a1114945ce3c8829922e5485eb1e963f21fe073490b563fac7a074c90b563da20e44d40e59216ac77456488281cd222958e6886912703a64472b1bc6030319364602180451b21588e2dd85b9197509beb11826eac6b4f541658536ac6716ec2dc8e1cac634ceca07562f87220524a48d36d29220dc2b16c8750c1958ae060914e84df09bc66f827d17414aee11d82372575588e1409622a5b3090496c4d2386f2348c6315197a32e081c93056298bce0e84b13c60d102205ba76ec3ab12413b6676e8ed9107d39d62dd85b90b6e39d2b12c1650042166406e562384ea09ec5c556218af22f82b0fc57d09be1132a87d50f079d58762f0855084df09dc1378b9082d30eac0a181688e4f1cbc39355979e464d747d1424584de09128f8c14b23e205e2122c1e30489220627c856a847b0e14403933f197e2204036959682d34cec41d883f02d208f4177561b8a0a3c9aaf5c7192bd5586614895fca76301249d851f1a3e20dc2902c5d70a6547c61849618a3b706bc00886310549472e8ff9205039a47c28ded1cb237a07348ed561981ae1c4e38982a4abf717bc05095faac2f17542985349a6923c4a9a5d34b11ed4fd61ca93f4ac2b047ca5e5613839a45428fac3ad23e958462fe94749ff30ee47fc560f834234dab06d33b1d91582e0289609802203f2b03c3a90be60424aecd5d902d903b614880ecac0b) (ReplayFast.packedGroup 6 0x2196000841500e62d042318e488d031a043ca836d06c61e4437d80b90d2a0982340c8bd0d02228476b468183a2228476f4605806612e405f860489cf3d747a381d11e85119e340800107be2d0403987950f26065c72290a10902119c84c866515ce139c724446787be1a040008b411c8a4284240841500e61a7c7358e490972119c4508f628d0300045a084b71cd600045a083df082a225c25b807310ca3914727846709063cd40db94f10d0139163ca878f2ba923261539384912f12dc3ca8793032e199444b8665096e01cc3ca878f0d1e1b74432868110ce3cd424186a31c891a061b6836304c61a02432c4811cd51a067f79017083f08e46c143df80022d043ca878f07be413c332841f0dba414a20fc00120863b3c82b84b71d9e415c340807311922364432841f005a391a767c3df209e19943c987950d121f4c723c0511dcd23261ef904f0cca00048218b41032e39ac2428f2110ce400c46486750d121a3c82b8fdb0d56525a464c7950f26225e580864890bf1a2437d43df8002410c5a080730cf6217c7a583df10ca232444b9003043a54fc8294899890a02fc272421d8f2a1e3c335821d0dc9225e03981db204a1f3cb7a86a090bf228477343df806612e447742cd8cca087e3ca878f0db906de10d812a8053009cb824001836e000477d80011dce087c00087930f1e3b8c01482338cde492c16591290e9100a6000867b043e3b8c3278073005219ac8fd8f071d96216c79c40298052000433d821f1dc60f9c0398f070a321df40028f0a843f06dc0148415000211a403985af0b3a0c740e981db216a3b9c76b84012e06087c337924b10ce44a476584b11d86146c2438e46843f0c740998ecf27661e22000c029036e01cc000866f24961f3c0d68233059a193c10f8f7503a6076c7b68f712e06541c10d8f871f123c3c7ab802721910b360db802900021f3c119902503a653c47ed421f80e606dc01480010f9e08cc33d90a4800300a40db859d0b5614c4000821f046708cca7b8fa6846704cc819421f9f023e0ca7b81311f4d000601485ab0b3a14c4039867b2dea000482c821f117653dc7d5421f80e6217c432885511920b347c58f812076074c0ed8ff5203e5c0ca8390a31eae42a2000d4f10002087c3be802900e619ec45d8865119216ac20a85a50202158c3c983630f220da418887730d2208cc0e981d120723ffc7ab9703206d08ce0998fd6843f53c4b7a85ab0b3a14c410f94f71f22074c7cc421f8cf600a403983df29ee3e04a3e8f68800353c401485ab0b3a14c411980010a3214747ce8f772436087a000d4f1046600a40db87891eb200041efd4f71f39000603983df1132225c42a885d28ee0004a4343df80e60f7c0284f59a9ee3eb2488c5411fed0f7e3c78791007a3eb47c881d10a823e542bf860307be1f22119c0292dea19ec039947f117500a603980291f4a2444817909303a6076c77b8fe7201e1a64b8195070466422c84790951eb13e96014877d21253e06164960a880701cc35040058c9e1c2435088c510aa237c20183fd0e4a001477f4f2d918a3d5a72ac78f0f220f8430e87c8843f3f6c0e99024805300a40db80730f22421c825908f043e1f3c848870926ee47ec0d78f81054e13fa10fc7950f2240bc0e9821f1fcd1cd63ca87910d0b094ca6444019dfe5c0c76f402992221d2c37481b7082a1cd434e868500e616942d5904b0ac2193c01486a1118a230c42a885d113e3e9402482ff27b63e0479c8783212100a6488902f00525c0c72a40298e9606dc3c480731222422c7ab88c510aa40bc825864f0e6a18b43c9835b0f1e0da49258f81225200a43a48401090e3cb4416821b1cab076c8074911836e421a39ac6850e9606dc20a83e700e616942d590872096158432787350cd619bc84590910d561c2435088c51186528442e8191113e3f9c3c493ef1f491cd632780730f2a16bc3c985a50b3a1e3c3c885ab032e192439a908b01621b74768847f004e216c20047358d5624445af8b330e9a519a0dbc735036e5c2c7838ee70cca105403987950f2616942ce85ab032e1d2c2988ef70ac214642a08e55161a139e3518648836f492c7658ef70f0a04d4771407389ce10dc03993d5036e5c02039c4e7036e10dc03992572e012d062d7859d095602c4254407389ce06dcb80971129a63cbc1b491fd24962d0433281ad09ce06dc21b836d06b65c54039849d045e1874a3057159dd63bbc21f8ef6ae23139c0db971122ea5c02b88c59d0b563bf2a69d4d309ce3beaa69c1b709ce3bac2218ef6a85b50b477751ab83824f52763cec72356418c21c9076a357111421d905c9d8f40fc821843f209506de21b9641036d354e1b6835b0352233e0d7866b045d07062d7859d12f652fc25741b7836e5a6c21b8efb1dce45d492b81c10c9a1d0478341c1ad363bec0e08ec71ddd07060e08629036e3b9c0cb86710e363b5c21b92570a2645d4153969b1df6354c46788e303a61ca477182cb1e0d07060cb81b71dce19c438d8ed703225bec3498f030b4a0fbc2ce87950b5e0dbc3888f0b0cea10dcb4d8efb1d8e3bbc0e08d531dfe233435588410e123c1c92587cf1dc63b2c09a8ef69d8f112c77b4d53adf61a4c78193d508fe429c0fb81c129663bfa0dbc3ef0f2a0db42d7879306de16941b1859d0f220da40cb83e52e22)) (q (ReplayFast.packedGroup 6 0x408c7ca854105da37e2168c36d004e16941b182d11142099c10e8d8317ee09dc7a3809d28ae330a168d48120da009c04180010ce216742d582d108a6419c8039063036e076c81387cf23f641bc7bd853507fb147474441b780020b4422981b685a3590432a40838002009cb7d867500e65a6c344868f01060b3622f8058843b12e425b8f6281073bac76f8f031dae1aac25b8239293e50ea013c4cd00025bec8d594bf0382009c22f969b0d123bac7618f03090a12dc7354027804e000426681c1244646acb7d917506da0d8c002846b07c60a2c9f0805129e21a4401d826a804f000426681c1244645d433883ed0f2a16bc1b785a50b3a065c3888026805312dc2a08e90804f4f84002c0010ce216742d589ec800300a42668b410002065c00286652d3640fc775802720d61204041906d1cd606de450821e81071e543c9868915ce1922013c029099a2d04166400580020014775906701063c940288001043a41ac01d80271e9d020e0db83fc804f00a4000903f090201cc3c8802711d602fc02d88570fd2220c04182d103ee41b49bb81ac87fb0004833900729e208ca10fc4bb1e9d0876000903f0c9e00a42668b4100e602c410e821f1e4a401c0fb8027090623ac42b88550fd223144ce8f4f046622f483686770d4108ce0e88fde800b00a42668b41032e001411994811dfe19ac10e871b2e250f7e0e88ed6836f00a42668b41036d08ce00283ef005213345a080730f2a0db43c983630b3a16ac0cb9097209e02c4335821d1e621c6c324901309063fac349909904c608e46b48425039e421c6ba90330ade08cc2988d72800b520400240858b4a16aca6d8858800b00141f7802900e61e543c981971df63c0c77386930c9219bc78380852a7e231442a96f91ded021677d867d0cf23b5c785804d117e525485a4005805201cca408efb1dce19dc0028edf010a3b0c4758855118a54fa042c0291dce01cc433866f1e0e021477b400580525204773848107ca3bec33b864b0dd21aec1f784cd168201cc1b683630f1e0da42d5826d0c4a23446bb8ec31d020f7c13190b5008e536ca4a8cf7046603747858f07059200143918dbe87bf09b4374836d06c6099c4698d770476139a168c4bb1131021634296f8805300041ef8029010a119c83340858cca5a6c775846129a219548364029805202141ef41dfa9ee3e7a042c001010a0b44836902703b6074c0ef42d18f2a1e4416840858f2a1e4404282d1920a285c7814085810a192c00080731dd613fc42a88c50d4219e4b7b94f520e1077e80387351fbd00a61ef869f08020b4420190b507be100433b82d1010a192c03995351dce021432580730b3a16ac42a88df00523b0c10d8867035219bc77b82a71e0e14640ef853107f9100e1688677010a192c0398403118a215476f82331dce3c1c0148f391d863b2c10d96e884671e4c3c7823288070214325840285a30214325800100e616742d58905207e401c8318f57118a215446f802910a23c947bd821b249606a4168906f054e14640ef83fd87fa1b14696468590aa3cb232ac6e900e60db42d283632a1a53ac02a8fdf1e9e09ac01e82411ad62e8c0bc809f191910061ef8401120a3b9c1ef8401010a1aec32a87cf1e0e0f9433b80731dee14640028f0b03a24e4c76b465584da1a7c85a4625846a08e44698ed689ff000481f80730b3a16ac3e7906f1e723dec2988f80880300040e88fdf29e23baa042c00100e6100481f906b0cd65c0c80384ff20ce06bc15381db204e1f3c164906f010a3dea27fd7031dd6401c7af8fdf039e1e1c8134401ad361004233c9051df510060cb84010e3619ac9da84571dfd100623389050801119e0e889051dad0f7e000905d29023bba10fc7950f1e59b2042c64f1e7213fc42a86252a690006039800116820f7c233821f20f619ec327865521061a1404286c91e5206a442982c91efa216cb874853a056076c77781b720151b260008b4107be119c10f907b0caa420c342907f0cf601cc327885b00511a1603980b10cd6087480581db03a23bbc8158fe329ea47ec6a9908511923df2042c1f707be0004233821f20f6193c039907f010a420435586c908ce000410f907b0436402c0e88eef29e23f8a042c46700020f7c10f907b0c9e19ec03980851e52086c80581db03a23bbc8158fe329ea1a5484293ef1f421a84a3c889e810b119c000907f03ee0f7c10f907b0c9e01cc3ca836d06b616941b1879100da009c2438029045e215c34287e91fc6074c777902b11423d5402d808502a253dc0bc946e8cab193c03987950f2219bc429900b043a219c83f8f29090e00a442b88cd10be07dca5990810d0a3f8c0e9865490bf19bc0d6485383b619563e7902a843f00045a08665043e199423383df00021054039879506da1e4c1b1859d0b56065c83f885f21022194324868b0d1e42147f196fd0caa3ca48c6821b2016098c11c81cf1dde40ac45087cf23fa3d548418f7d0a72130456646558caa00a4429885d290e41da432c467000241fc42f90810d560f7c32a866500e646340fb886510ce1b2679484870d9200a2432c4670002217c432878720552196805801506da0d8c0e78eef1fc6228413393ec90bf1e5434486818f221bea233c7950f22119c42f846707be2194240848300022d043c88e45212e3cd4340937710cd) (q (ReplayFast.packedGroup 6 0x13fc31283850b922c4456a864d0c1a22ac4038bc512891a1633783fd09fe189456385c907e61a1438188ff101a21d49a380df05ce2c44364c64d0c191a163378719163219f62e982e88cef201c2e481511e820634526833907c65a82337c3fd09fe18942e4944d09ce19343068655ad6622aa1fec4ff0b92165c2ef83fd0c1a22ac4038f1707e20fb42ef84ff0b92165c1fe860d11564cfc47986bb100e32fc03684b108ce2b5403d894487fb13fc31283ed07e6139ca268b1107fa0ba2326c3ef07e617842f185e515ee061c58546258c3a0fb4821904109c50b8e27582e289ff13fc563461f9012222c29245f787460f2a27fc4cd07da0fbc232801500a10b8e2e682e289cf25340388a5689c7185c30d9356893b0e14242c807267e570c65f44819602133c5734467900e4cfc8009346883f0ff42984403a6ea23ca200c807267e4d1c290870285fb0fb41f985cb05fa0ff629983df8e32037c42142fd87da0fccb6e42f78f2217dc9ab42e387e20fb43a284ab0d760b460368c9e8597146428d8842846f434c88f4233a5b6153c91841df85fa0bda0e0c62d0c6e1b82088d3a907724fb2039d159220a075c892402985065b9a013c00109c64612002d4f122a5000600080050052077c81580270a26488c0e0900b00e6076c83d40738052001400080270a26488c0e0900b03be40acb7d868f039e3f8a013c029000a077c815907700025bec2d2836306d216ac013907b2d361a2c3478561062604cc09a8fa11efa2eac7774027805200140ef902b20ee009c92581351ef9009e014800503be40ac83b80012df645d4153807321061934088908104663d5c0ed802720fd08ce002802900025bec8ba82a7210619340ef902b118a237c3948709210a1a640e98fe283bf00140149077000245d433890a70b3a16ac16591fb210614d47be92230a3a07049fa900b063a0d6c3c78339066a3aa46368e2d1bfe09d41c28e792b2a362a088c6930d2a1a4482e96fd04664212014c1df046e0444014924b2e0d08de000917500520b2c77181df8002117402c4111805200048ba87410002495c22e8ef68053000485380290ce247ec2ce85ab0a6a5bcc91193f5093a126c1b6835b242608ba014c0010052495c22e845b1df60004014925708b61174b7d8ee303a63b5c031c6990f1100a6000802908ba3b8c000802908b61174b7d80630d32044477d4063800200a422d81de805300048ba805900523bec03193e100b20004b7d86990223074c76b406380b23b8a014c00100b25bec039969b1dc60da41b1868b0d1e0c4c2d285ab0ac23b5c7858eeb1dee0b8c2a08de8804f25ec80540058052009c00096fb000a018c34c811112f61002031c00500c600a434f800103bf4f848ba41b7870a4d8447941119fde074c81b4005800a018a041d06b0a8200ba031c5a5000219c404185690b565bec08886990ac200a4266922303821e541f68793286a018c0ef8ea1036e406c84781db20721f3c8fd90a90a3a3e220dbc08300c612dc0db41df846e12dc83190710a8a077a031c5a5000219c404185690b565bec08886990ac21e541f68793286a3a440318237a0da42ac2a0908e80c700a40008671010615a4266922303825bec08886990b4a16ac2b08e91046e1e4474d847f004e01cc1688235037637f43aa8f370186018a168cd8304ee2fda11bd007204615048074111899a000491181c10ce2020c2b48029022208dc8038fd32036403c0e984b71ffe3a243e791fb203e14747b84237800200a40888671010615a40e883df1fbe3f9c7f987cf23f612dc7fa83fd1ed904462668001244607040148111201e07447f34111800219c4b7d8691099a488c0e080290d3e044411b82d1249647ec3c441118b4a000433880830ad216acb7d86910ac2133491181c1005245d415380730806044211bc001099a488c0e080290a3a08dc201c7cf08030f7c7ff81d31fa50f7e0e881db1fad0b467b881d11ed908de80f81d11fe9044611b8111203d08de3268111200e3f4c811803904671c24a4394430e51044675081d112223f7a014c083004e0004b7d867107da16942ce85ab2902044422f909720ce421c058897b1e62404c06180290f9e47ec84d85351f06147411982370d2242742b0854117f908de7f5901306da0d8c13190990472362a119d08720ce1e543c985a50b5650d434c9099213a158425b85411d0d00a604180010222117c013909712f6404c843948120ce5bec33883ed0f2a1e4c2d285ab2066073c7f594350d32426484e85610051044602c80838002020c0138671032e3bfc775897b2d3608da041c027010625ec77f4083882a133400096fb22ea19c42ce85ab01061a3c2359257216a0b2c4f4408380025becb89836d06c63b7c76b8efb0d12098c78184b7083d009e0008671032e009c0418111046e08cc77542379dbe3bec38d83de8467009c04181111df63b7c1ef84150106044400084cd0ce20fb403987950f2650d478184b708d6393a088c0830002009cb7d948105a21a5408890670466401a088c2d10002009c45096fb0d2a020c08884b909cd044600096fb05a21a4434a802729022284a7b836306da09842d283690b5605e42b5831b0802100c233861f018208dc5bf8bf502223e42233cf431e760bb47b244039a9e09dc5e1440186c60da418d900f1fa6) (ReplayFast.packedGroup 6 0xf8c133423b8f1e190431986df0b3a1534619861515f600041b6835b06c60da45a3826b0f0e1e043bd82e9093e0a1c58c823b13ee05ec7e7893f1e7d27de1f983ef0b4a15844fb856d1fce072c81740838f1e190431986df00020d6c2d2859d06d20fbc1f987870f021dec24f856113ba15347e5908b010627da4eec01500362772723c2f7158d2776059817b186508ee1f780011f7e3d3c57d906d06da0d8c1339007040608ec4ee4ae78fae1e72372c6410f1e18cc372859d15ce153483f4bc386da2f0a722c4c11ea924fe26089bb1436027449f4e3b806a5a048914df98392075c88b4ac1a52607349624a518c2a2d1a4fbca51034227da49bc93709ba137c5604de981fa05926bad08d2d492c9e198968494d72d945358891164d35a61d48f6690a7214c1b54d53835e08aa69cc31d23d532362f186088a9b15345ac4c3387e20fb400d808f09612ff61cf83cc97eb59144554bc3800208aa5a0c0e91c452cceab98f2296230e041028158960300041b6835b050608aa57dc615168e061caa44af787e20fb42ed808d09552bce14185169507190431983f107da38ec25584ad0bb21b7a52fc5d705d125162b88954830f1efc0c38ab30d9625142da83c30bfe052c3c8863b002a2ccc2f0857315061d943dc8b590c160de456a88ab12ca175c99f8b190f3a22442a68a5f26a20cd40e193de95072ccc5598a830ae6178436589450b6a182c45a884f10b21ee45ac4aef86f250124dac5bd13692baeb52933d2b492b9e1f883ed099a12a42404adb8af22c62365c6030d952b6630187ec95ab007c4c8495b803e256a15ec2ab01d20af2568c609159b21cc4574a998ae6042cab44a57a8060f2a526c4cf0c1925160a58944945716ec2dc8aea93e7178c2f389ba93db02849ec49e981d65b924dac609133b4e341b549658292176c9ab45398ba614e2499ca9909ae24ca4a6c16f20a2027450d49458f2241a249dc13f100621241e54925865a0f2a48ed32112020d1c802491183c6028ca0f49058e9647aa468c3ed07e64812464c39902c9216e1c3885a917f1cec44fc39305ad226614c83bd1efd225e1bc935a90cb1e3c0a485dd26ad217e9ae815690b70a6419982d690b30de4ada485785320ccc42ac3b10621214e9c6860e90a30eb4a6f47e987463b023f3c1010e96159a3adc91d127e503449246c992aa135c580467d91564cfc4484677877a5622322c4dd0c1918969f986068c370df4ac5461985064e2230ac2f70c3a0fbc00a83ed158e014423245778bea15822b8c9cd013a28aa2a6cae70d8a280a290c1d703924ae2119c2332599147e2fa85628a2f0ecca1544ff802a006c3ad44038a9e45f217bc2f7080513b6a72852489cf17ec2d944bd8876110c8a144678e72145a201c3ef07da100c23396730f024562233c40308ce0fbc21d84490f02452a201c4e70c8218ec3198645097a100c2b8818888070fbc8a484bd09fe105c201867d15e5100e21b840309ce13b228bc3ed07e6585a27fd15f08ce14841f683ef2ce6456425e9149082e100c26684e70ef645842a7854d15f64ffc61988ac897b2ccc2bb863b09fe0fbc20184cd22be45247788ef508ce139c32083f30c2a15842ef85fb0df645745a38b190a2e147c58084bd0fce4ffa30ac4ff07da0fbcb39877b22b115de27f83ed07de59cc8ac83f30a62165c2bb8b3289ff2ccc1f78467087611248a5914d07da0fcc27f85310b2e15de3bd856089ff119c28c84e70afa2c420c3c5fb030d119e21b83ed2282119c27a84e787da0fbcb8084ff08ce15dc21d8ee509cd184e224914a8aef13fc23383ed07de5c0477484e689ff0fb41f797011de6100c273c3f107e6139a271c5e7074e58f2165c3ef07e65af200fc01f05960fbc1f684ff09c618744b244ff87de0fb430e8ec689cf1864243c6150b65119e1f783ed08cd0b2e00f8437002a015c165801f07de0fb42018467883e44f421f913e883f111421d91468807453c1f7840308724522201c3ed22811006201934685ef10dc17b42cb8596190431d86330c8a06221fed6a71e450b2e26682cb07fa10044558807197e01b499f88f30d764d1c06f83ed0e061c6469c8807128a3ebc4f9933f11e61aec33b4401803e1724307860d0ae2177c2f28625161a061c59343fd803e10dc27742fd8e2244da17bc01500a50b8e0c9819506a10b2e266801f05c615dc32a860e803f119c165801f16220b8ea2684e68597186c0a8801b158e0b8c04883fd09fe107c20082cb10260bf4243893b2e1a184c9ab82f70bf22bbc56889b50d0b027c4f346138c3a41d2243c3fd090e56dc479441f803e2c6217ec3f107e63b44309919e803f0bf420f846709ce0a9c4a68151003e00541f6801b0ba62b6c89b880f12021c0c38c80f90a6d19be1c3864d85320ccc78c441f87da0fcc20f462587da0fcc9d283df0cf9061e1f783f3030d119e27f85c90c4a193423383fd07da22ac403933f08024d1c65f870311e6037c03687190d7634e458c464d87fa19344558807267e32fc24388f28c9b13fc2e486258c1a177c326446789fe1724233860d0bbe1892233c3fd07da22ac200846715a918961f783f30c1a17842f28ad9030e2bba1fec4ff0c4a0e142e4801f002a0fb400d83fd0d0a19bc23388ab0d922bec56d894d08e22f14388c07b252119be342866f07fa)))) (q (q (ReplayFast.packedGroup 6 0x16002927293bb0014b2949d9800a5afa4e9c0051b012736002954e93770014b1249a3800a52424d0c0052c5d265e0028fec8e4f00143934991800a56024c1c00518e505de002817692eb00147994965800a3eda4adc0051f512556002943281530014054430f800a0c3a4a6c0051d4d25160028cf6927f00145c1412d800a04b249bc0051f2523ee0028f8491770014ac3480d800a4e9a399c005287d1b2600294348d4f00143994649800a1922010c0050041194632891e509724c3a328c4b70976477a29dc0410a7514662dd85e515cd0ab62e088fa810b0ab4042851900023f0c0ec902e8a331a9c28c82ad010a1b24406865103b2409c33d8ee30d4219ec461885d117650747cc480d8002543476946c9a76a1462353c085055a146440680010d4e1b24406d3b52dfd1b262218001276a07647df46a783b23f0a28cc2ad010a14622cec8ff101a0daa28cc0010b3a14647dc459d800207640e98fb08a3307640e68fd6855b0164364808500020d6c2ce83690b563b8c7698ef70f020b5478382ad126e1a3c35386630a623b9c28c8dc8926f00047698ee303963b5a499c171030524960008ee303aa3b4a48bc7950f1e197c36e48d1864e33e2459c0011ffe3ed4156901e840300041008fb51e36081c80b48a38d1e44e2432c1d503923f5a3f3c78105a91cd63e38184810b39540424203a8460f22042c0590e6a021400082028e6b1e1c364c0591df5087e7da81cd1fa508760008efb04073b4c0e68ed6810b1b243c3821d0e6a404c34a82032016403c22585a50b563d1c04293ef200e3e542b19504843b1e1c9da87e7043a41748408eef11463914727421d8f0e4ed43f3821d1dd6393c25b8f02843b393c451821d043e41b2042c04d010a22ca3f3d3b529e250b477d475b8b925ad236fc1d70dbd1c166718b8b013e3212320c0011da5080e3ca87910d2a097c3824201800208043208fca8403080c1008f348dbf07247f546c98f0e1b240008fc71df60724a868fea8d931b2400081d703a254347d846c98002075c7694645800207440eb8fb08c83081478a463b9d22364c3798eb687a3135c1e84633865a2baa30ac5050a6115c60b285330a6a19b424b840e82ab03a40aa4467a03a4cf48fa43f3800a0ee40f4935128da053c0108d9120690fbe002866b02590bde2bc8d3085d34c9499c940c85970e8c0c3c27f1f45005614c9282800b29442b88991002a001452f8ada800b001400a874115b5001600a85730af2061c4328467000a2c320c3c719030d001630180050c65061e0c38615002a0fbc1f98573059629945b28b3906e60cb42f283a30796211448182e92a66274c3a5944e8597061c30a85bb18c623fc4808875109e216431d85df0bca0bdc1658a8c8c771b243064615802a15c400289750ae615e40c38aa5153e2afc417846714be179451d8ab90e320dfc2dd879b11fe21d430a860c8c6717f40c54615800a24ca00ac005156600540c38b5e802b00544aa448186620f2a00ac3a30bca0054501827f06ea1854a0285b716b2119c58c4015850215c400a8b271e0a183c2db848108ce260a240c4cd15ee120200ac6150ae2265c7cb884d10ea3c143078015145518561d185e50b762bba300c5bd1e0a500c00d45718c0600149d544ffa65622aa1b0c37312490ba699d890326521f9ca99401f8de6537a00dc3770bed00164aa8615168e006c3e280050b762d6200dc17b1322007c3e28b58802b133457b4005800a18545a38afb002a006c36480b313e61834a0088a92676240c1748571139a1834454933b07de0fcc4a6964d07560e9c0808a131e9228842fd836081070ec404143f186664f7a1f6c3b305064dea174c00515f6005400d80b328021d6c1748b0b146650344ec42e985d226ec8fa8a1a85d31a1499289a2850f179432240058f8a001430a8b4715aa0a1c4cb8a092aee2c12041c33323d500163e282e9076618540028601168e061c468808312ca2bec1f883ed0bb6190431986df096205ec03684cd0bbe2c7c30688af0fe60f8c478836509fe0994455933f1152056c1c5863b002a071419b882d14d62554941957f1341235e2bc956e85d3234400286150c022d1c041896507e20fb42ed86410c661b7c258806d0bbe2c7c266817b05d1180630088d18c2a13cc0024745875e3b22300c74502f6052404185d726ae18541f883ed07e6234430095830a62056c3d0938a91a31eec3a2c5d70c8218cc1f883ed0dbe12c40ad88d08dcb16ecb5d454d813e09f4766443187c6449a1c0c8d7070207540eb81c925590e0656081cb19c90bde2f285e1167d0a1e4ad8916800b0014320863307e20fb4541964f0f8a1b7a02ac3810555001630a8b47000a24dc0028015050e0bdc02a915285ef190431986e0850f1f142a6400587da0fbc23186410c661b84143918d006a1f142a6878725da072c00292b6850f18542408b46810718545a380830b3a1e3c32086330dbe1d14372408385ee185456384f307e20fb43c786410c661b7c2ce84b100da185404184cd168e0fcc2188c33050e05ec0ad89f30a662c642db82e98c1a22a4457933b0fe61d6c4a280c6850f0a1c1b6836315f653c413542878f1e190431986df0b3a277430a84f284770eb437980a12639020e72384610f1e190431986df1dfe020c11d836d06c62bec31d80150386) (q (ReplayFast.packedGroup 6 0x10c4046808b26c6268c28b8955005232042f28822805316f401485e51ece183419e8bf4805316f463988ab13ba00a47084c738c1a179cb5683d11989277645488ab267600a466c8c0d24323a724aac3b303d21ba44b28261009205e42ef8823904616f42dd8c7e90471834455880710463afc0148c8090473d9c19e83a902b2311228bc1e90766145c4b28261009205e42fe882309ae302c5e389551809208e74d8dfd12aa3a4228bc51709ae2e145b88c0b1fe2302228bce9b18ca330c7f88e9888632d941d981e90cce4cd40d3806328da25144ad86e90e6a4d4463984310a2e133c65c8e83104637ca28bce9b1bfa208c661443183d22d949a8806307664d3c333956b0e6a180c1ac843109e6021c4ee86cd190a01241278516990b43c4870812f226131ce1d9817b0861199e39a860300c60ecc5b281e9070e40541ac946d044e0b643338b83128a089c16c86670f424db4a3686af0dba259404681849707099c09682608e6b1f1c39a4955865245da39ac071180d10c6a248b431ac1018e1c381e9045210c45b2918f00c619ac1d9918707da1abc34489548583135c66140cb81961fdc306406396ca0ecc1c381e904524d442188d61269e0b0439a806326591cd65b283b3070e07a4114934f0582463c1f6909f0f1110c61c381e904520ecc5b2934f0582463c3358b83280201141f6435983d22d941c383b30862106c1ac837088632d941d981e9070e056c2189335057e0dc40a58734986712f489e443198660ecc0f48b6528da25143df9376861b301c2678bf683b7076c21890fd03b244720edc30d18e6076c8834c73a1fe0c360ea830c98670ecc5b286bb00624d3c16181e928da25145c1c6af12aa1a44344878896cb0da41c3800105aa1e0439f8b6503320e025b2c00107021e543c98649037a014485a4b5f84ce3b844b24b43801e0242476c8ed02d92cfe14c9540963f172c20293990b5214ca563c5c700f65ad255fc78b0b821f8a541c3a104f22d0ca5644c98bd2135420b84c894d707c4b60459d8b3a2d7c651459d9bfa2b1c7038bc709ae2c7c6f185e3167e29ac6ab83bf0b3a22a445a8b651206213c70783a30f5a1ba41b08dab072240f46ff85b7150638343c785dd02ca2afc0c38cfa95072b1c7038b3f0b3a22d44278b1f1bc62d9470783a306c236ac81e8dff0b6e22ac99f8a6b1aae580cb3786bb150516766fe8ac71c0e2f1c26b85e30b392d9645a884f11564cfc5358d57163e378c5638e070f7238342dd96030d763e5c541cbc7167e2c7c6f1826d04fe33ec1ca936a94d737f45638e07178e135c58f8de30bc60e7c13c8a831c1a16744548903264a29aa541cac71c0e2c7c6f18379079a50244268e0310ea183c5638e07163e378c2bc8a831bfd2d7e58f8ac723ed2d6682884d726bd2d1e26f860e967f37f45e38b1f1bc60a040368bc7158e381c26b85e30b3a22bc3f980cc900309e44004ac7958e1f0c7064b399e4e2112563cb1f1bc605f465183a1178e2b1c593c3792676211419895a491ef09c447b4b1f963e1efc7074b1f978e0604703817b19461f1470685bb1bfa2c66342881107a12c363fb80ca961715cc3054b058bc2284a57dc4dd0c1d1676307860d0af216746ff4af78a1a045c2b2476f802e00444ee476d8ede1db43244aef8ae63b52573d33100352b6e2f394ac95ab0de4a8a83cc959b0ddc03c94e92d7116762dd8e0d0ae6380c3e2859d1bc52b1e8288dfc957f07a42f1860d116a213c0a48371178e58a46518abf08362b061368f96957f36acaa890471c1e2ace1d1836094d71ee470743ef83d209849b583ef0451167628283310b3a38343e187b90baa1ce47038e0f0a6a14c42be85e501be37b42028df30b72217c62283990f4a1aec535485f86ee217c00d459d86622a0c6228ab30b392ae6403933f26992ace3cb83c50eea1d8c70787c900365b3442388ef81be5b7a2cecab90f2e0f142ce8e0f0f9229946d5874111de4f822cec7970b922acc28287bd0bf6381c2b0857d0b3a37b43c084510a612ae62e483790f2e0cc41e285050f061df419d8ab30a6a037c15d9347100e211c00d95a507960f3c7078ca307360e7c13d87910296355c9a78cfa95670f1428285970ba6172c2b285611be6381c3e48101082a37f42f184cf08e21834454933b10f24ca4261904d19452a7e37385348b3b16ec3c493e10e3236ac2ce8c629507175c54147dd8fba0332546c27f2cdd2a0e546882f1b560cb42828a7f1506383c2fd87bd0ec62a7c70385650ac223d4480810100964cec427932906c2328c1cf90471aae1a4c4ba93c70a622a962288788953f14140a48a7f0f2217ec3de87630b6615942b08e07009616ec6318719268214c43c4880d08f24712546c82f078a0cea541c50506f21e5c1e287a707461f241e585f5108a3c9c0be8ca294d715e42be8dff1bda14142988dfd07ea10146f985b9099e11c43068acd091129961d18a5f86e617249f54a51abee05b251dc807267e4d1c9a9879a8f531ea41554225842a08941b848ef8b96280c79e86148c9f19ec327843d0d41138622084e1285e23ba002c061000928ce31b8335053218e43168936945709fc99195669443011c2174a1b8d5e1a4c3244a138b6e182a504c3690f1e0d6c00082d30e91280e2fa910293ef590c209866d0f4927ce358806508f9) (ReplayFast.packedGroup 6 0x65ca6640798f7a0cc403c43218332066c13683212a02098a413c5c92cba59bc38c884711de0b623d7d325145101e6076898d0c7a0664323819d104e1d2c3b98335127e0d4c188807916c21724076893f071e32345054079803a004c09280ed127e0e3c4c6819712562cd42f58a05032e2634076892b074624fc1c783530332066c00c8079011e255c8c88f1102e221148b789030f5e1ba4120826b145901e603c895692570e8c1bb85c91655209e076801d0026209c094898d12560e3c4a38a85166a2d8402890f8928f03b44ae8947167525761d189f4928f2a2408792bd033a065c06f80e905b61d04591492b81da00740098827025226344a3801300a2257449590f9150924ae1d183770b920f2c42289031e262784566892a92bb2d845448a0b12ba0e746958fae93eb0ddc0ce81970b9229d49e7885e928f03b4413898d166a29e44fa85c9073a2b344a34b2b94ea2cac42f482783320cd44138316991b28ac4ae4c7d80a6453a639c37920121e6a4adc95b068e51ea575c5e7281d2aae2dd8c6294eb31f41e548b3829622ca3d4c3770f51299e452818c93530e841ce89a894c30e445204a4f8b76182a524c0df2d9929060ce819701ee0b6a51ec903146b17943d649df82ea52d24c9c579142525161c896ce919316ec69148b38f220f0c9b6486589ae32323f3c5dd11911b7e557899312a119164a28ce514690c8651489ff04e22aba012c3d907c21914012821f033206743c0877b06260c8436f88b314b51b7e13e8950864306640cb89df13c222cc19088651f711916012835b033a065c32283390fcd1916012821f8332065c322821f202519160cc81970c8a1b7c7e3402587b6066c0ce802506e1287e0e89106941f49540e8928c804b004c00c8149011e00924eac19b033a0e24b3a966b06e1270636d83972ce926961da838d26d923f636e8230904f0664009801d033a0494af78128841b23f44808827109e08341a483c8932709fc4ff49818332066c00980192a0202cc13583b914fd236e0cc819d11b525e62e5850526821de42b2496d863e0f3a493c09f12a121560b3818281db1f1c07647358b925b2a100c199033a2152076ca5b0e6a03b43e1801d155e0dcc196820102fa392407c87bd124e172c9a0871912da26645b08aab151125b62e593410e320cb41b985f512da264c54280e705220adc41a8847003525b61d18505065a0dcc31e801314ca25b41e58291108e4cfc63185810b8a27744bc82e7278d249e58d898114ca2c8a100caaf065a0dcc07687c304022c6c4de89410332066c3de95a5164621142338cf9143a391453a42018e6a4f9c49385050c7a06640098197278e0804299853508a2114c3c1921684031cd42fa93e70f862abc0c189270f7a540431e8013278e0cb41b987490796212440185050292037c0ad815d0402101430a87750aca1c1608081368403004c00c80b30c8618d40cc819b032e1b7423e82310b660d8c135964b05123d1c7e9901b0402090438249278bea004c00e94b92dc2280a39ac7c30e6a05f43de8927155e0074009812503320dcc19687490796211499d8903134a270459d955513ce33e478e86e9012a29e43a58b352516251c2338a1e934b0dcc31989c8924f00740098125033206744938a37134a29845278a6706f22bac23395e1141e28d418e945c92d31c6415b474987420e8c4ea47358f862d544c68735155e1ef45328b5a8e6b060c00e80f901da29244938969146e293c3a48a350e6a1ef45334735873a17240cb8755159a1cd44ef47498b9206640ce819707761ef453383a3159a277c39a874b06360c4c080831d1fa22b1cb5a8849148201b44018b1f027a15d451e47358bd6557ca99826d047a241a076c7c30c6a066400e8647033a144c3a480fd1b2236740c18c7301da0eec3de8e490e6a17047238969149e299ca4c85eb100a217c481831d2ac654ca723c0131c8d1cd6530873513262cd41be856f057903b63e18d911b3a060c63980ed1d0e0de43918969146a52644a28e9e9d0f1f0c6c88d9d030631cc5308993150a170c1ce8b6481db3a1c530899301da2a12743ce87108625a2743ce87108625b2743c32d1cab0a44a3d4c738a2628dc4b88ab518e6170c39188091116149c5508e4914da25141488eb29c9306640ce83bb023e1dac18d4d9d9b22007428980fd0c6a191c3e18749002605f452d8d9d156a391e391805121cd36766ce89cf12ae391c3de8b609c8f17cc1d0832d06e606640cd836119f22a0c4228a85145a39161dc937e9b3b36743de89d51bff0e8c4ad4d9d8742256e4ad88909b2303ac52d4d818f8a060a67bd24f20a133961958a6c98e725c475e8a9a97eb1ce49a04b6586fa4faa4eec5610ac61d2c080944a92b72404427836092ab17ecae0494586460c9c51b493f803a06740cb82d505a61d0407d48a582921e3c1cc936c904722941e7473594c20cb455a42f185220bc2076c31f01d9199e1dc81e904ce05241ca8371053e0a841f780870041145e3b885fb288a05dc9f8445b97c6137c2698bf68863367485c90ad2199106626b8d2486cf01f403d8c2686b35bbc5cc406389e613d422d84b0805300a41d981e9070e0d9c1ac82d705a61e0449f86cd083100a65b283b328da07a41c3936d269e4d44147806300da1cd433393352ad6069c4a286e912b6))) (q (ReplayFast.packedGroup 6 0x3304542407982c21ef4076826d116601e454a87490fd60f5c2e0870516461d04530470584da05841eb858106f20f34422933b152a0804382816f124e2602382c379136e2462320c1991dae19040e581cd1dc61e1c77d42c7813e17c4411420187c6058416387c902c2080453f826d0e0a2aba163c26d02c229fc10082c70e0a22ce1f18aae8e0b2a544d4870512ae28b44e78a85013a4c9c0848fe48e0b01e454a89a906f20f5c2c085c50b8203b45718fc5137a25045418a1c87af01e456a88ef1a450b1e53f83e3293622cc1ca818c84030f8c163820103190b1e1f18a7f02920e54163820102c21f22163c791077a4db2100ca7f01da0cd4382828b01da0cd400983d7040205fc163945a94f305241ca936c91df1c6435d8a7902b623bc0764a9582fa01e2544c82702fa2d2253fc3e3050927262dd83d0936f27244c0c7a7130223444db4a7b871e45ca53cc19b032e0e541184951a676240c71995191e3905860b0895094cf17d471e4a5b877e244a4a3c9472239295e3938a4094a70de44684a418bae20349a04a37a9865a62185c5d90f490c16185830506e1070e0cb802103de1ccc8d181c294630a7caab4a258c7e1b82511c75f05420c5250ac5c508e21652508c3992cf9282e60c889118290c86190836a94130ddca024a0582ce2b624c1c33513051b7e26b86de93f31e4c504422580020892319c3730c6505562e1815493eb052cae449f386ba40c24f5c3232d91278e04a90b893c3249476f49db8baa2fd24eac5fd15ed0fc61d883f08c2b172c30a4899866a22623a1c5d90e850c3e1af830e938316746224499893227ca1adc35b17851c6e0cc871a935b1b4c80849a580023ed2105c37b041526661c2934c8b231e342c84269829209a249bc3b9126d260e1dc8982931b0d74b3c497d86e6548a4b8c0011449259e2f494c6929b0cd44a6436d863a58fa187c36d061d248e1cc93630db602349fa924b1f19247e1d0818690fb1f140c548318a6e52ac3f344c78a1214ca11ec39f0b021614263883110fa0d047f0409194ae182a00cc91f033606741368019071259d435d803101220f644894091871209b4b3a819b032e08a4048808d0c8618d436e409196aa09b40cd8197071208a403696750d76327c4c64019803208f404849138f1e577a340c07b193d08f613a82811245024600c801d942a09dc497401992fa247c0cd801d032e0064136868102a2244c1c68ab5047a22ac4b3880f120223cc38186bb0e3208b499a8091146e03e4a268a9b0ba603b49a08aa715de2a824b3c5c90336065c65f8f4100da4d6451b438d83320fb41c687912a01244e3c7838d13811a0648f86810f1e0e344894681923e190c31e819912ce0fb4340838c92cf25f448f86430c6a066c0cb826d12ce25c24bec91f078a25f40a889c112fa05441e28079031925f61e286430c6a066c0cb826d122626344b3c3952cea08a404686dc92270584520891292c70f041b8495d874606da48fc26d004a27d448f49478332065c0e4d0ff0392443a452c9d50049200618f82912c091ebe1ce83b78bc6501a1c6c3b3050627520b0c7c30f1e05841cb838d26da4f4c1f189d4871b0f643e1818d14b60efc1dd839b071a0edc4a389e0876f1f0c53d838d169e01c45298aa706e6288c18f8279078e211448189a4871b05841cb88b30f860e341db8a78871b05841cb88b314b505863e18019071a023c0b088a512ba1ebc459818a8f5f25f43e187af13f22be45118f4d169d1ebe00c838d011e22944ae89f5073601b43d7896712c51ebe00c838d011e22944ae89f5073620043f787f31206212c3d78fa31415200600c838d011e22944ae89f5073601b43e189990f5e243c4278fa313d620044ed49a595f24c945114999969e2c1c518880189ae20024bec019071a023c452895d0f8653ca4b1c9ad16b22a524aec3d700491b7e13980a12cad0e361c68aaf071a1f0c533895d071a1b7c4d281990026065c1cd83bf07760f0c1448963128e01445088327140a55724b3c7c3154e278c55d8a9514fe3d3445283bf1429258e4cc85e514fe5924544896312fa3d344b34a898b7a0ddca038acd09ae27aa53fc97113c655dc54a499994162664abb8b06934b296c1c6c7c3134a0e341eb8a79914a061252dc7c30315292645783d094831f0ca7988a494530df45e24a058f0e44724fac28104fa278a4e0c01904da27d436f89c1012127fe1dc831a93eb066c0cb826d071a1b7c1cb8228871b066c0cb838d045200924e4d051139126960a5878f13492576321863d0c6a191c3e18188928f22941da89f5155e09e45ad85e5128e22941dd895d14fd27d645283b5155e22941da83990b6e2c541dd8739148219142dc85890b0e0e6c13c83cf14fe2b8c52d884726c60a44afe89fe93c30efc514495d8c1a22d44279326928f135c57e493f8b762b523d7c7af15f9209e03c8b488e0b06740cb838f05a50c8640388ab15dd01e603c8b54858f06640ce876b062501e64c680ed00f224fc1c78353078a03b43de8321104d01e603c898d0e0a1e0c3de82c701d91c163be870492571c645244705863a26341bb80ed066a2a141ce83cb01da01e42fa898d108e21244038803125614143a096cd0aca037c38242c796b60c741d1895d0f520b1cb668b149257526458d4827832e209c5ad48ef833a) (q (ReplayFast.packedGroup 6 0x3f323ccc5c907ca0fac074861f1e2d1c463e387c3000e2adc55e89af152e1c442f7878b07ca0fac1f481410b921fe443787b5152213443cc47b58b920fac1f4878b02821fe4402847f070a172465f815700da037c07489d88f3301ec245471182fa25ca314c3e507d2567c2e3871082df0f9c1f485f1277e05ba005c5f3075e3b242b7800a8c4f0f9c1f484d10989001e3e180068b6b17b40a183eb07d215bc55f89b681df0c9c3d44007800e2d5a005c8150fb22602003c7bd13521f1c3de800710aa050c55880ef07d20fac55f83a106f2002c2da88ec8017185c0a1878b01de210c2e283e907d62afc99f83a10202042c31389bd108a4cec005905112be2524b0d89428017240c578837913c2002c57a4627828603bc1f483eb157e16d619682ab962e03dc52e40ef87420de44098847281e05bc0b68ec9079a26f4080813302b618741f282ab01de4bfc8cc80bf12a50aae1f39307233602fc4a494bd125903be136845313c6254a005c4050c2a1c640ad87990d7651a2003c7bd05561e2c0a183eb07d2001c55e83af00161f8c4098a970d0a24c2005c9730ba217142e08a91153a1ed49c888f52c1a2a8a003c7bd000e059c077800b030503be1d0878b02860fac1f487f90fc6211440989bd01de05b2005c5c1162e17142e883a10f7a001c005881902da3b2408080ef137a211448189e1272225248288af481df0f941f381332416482422990e280170e84426885906c2297478f8fbb14e5001e155878b028618a4005800707d6189c1f480df0b6a25144e78813102a4cec40c933f157e210c3ec8845121a17143da8379074221644768361026a03bc4c087fb11ce1d64a99899b164a29a44178b3c8f6b25cc54e89d9152213ac20282e7011a14dc2d489e50e3237ec1c187b4928b0aac0c0898e8b6b0aac098812f13760f84098812f1376042c084810101be25142da8a6f154625e454e80eb066a28e24bcc5f512f116d63c5814307d60fa41bc95a5108a211c48187f9157e16d42e28a0b13c20f941f39391080a0b9c4c292fb2282142404480410031282e99d8a0e928b04bc085810101be1e2c0a183eb07d2251455f88430b8a27641bc95a5108a4cec4818a0b141f2c9457886851285282e58f89e195da2b5c533953293b32a7458f8a90928b04bc085810101be241c42389bd157a2a8c4a28f1d0bea03ac3a59475153926f61bc95a4928b25cc4a28a3885571e2c0a183eb07d217241c287f90fc6201442288f510264d1c1558f410f36503c06f8719137a273c085812f2b4a2a74b668aa2939f38cc0b683a1157926f606f89bd1c6629a442d8a8a937b04c409783e113770f941f392e325be114c89949b7911e26024d4c5f10be62c224cbc7192bf126465928a9d13070a04b37498187d60f9c085855292eb17f4a5c4965865e04fa4abc387286d02764ab80a1013a330a4abcd83013e325a1a0c6970a7508f6050839f09ae178c11e940707a20d04aa688a88a431484507494d832e05e24a3c60f0fee55fa4a0ce2b0e8e4f5a101c3a30f1a078c1ba8202926f282c60748318e7228447cd8830913f0a6444f492f9232161411d492791b64e345144243874a06d413b8242850f1714143484387d20fac3f140bb870a02ea2c5c5d310861c0c06f88ff1aaa5422156c57911220ab447f858b10ea264a0fcc34903fe07e47b9815892330eb426b88fb8de63d9a477c39f04f2501a46dc5b9050d22ee1f0802891670dd4b4348b18b8e22c2452c5450a8248d2413c13521b9208e89981cb220920360f4826a8edb0d749b74727a46a48f42a09238814f1c2405340138026295a386c0131481001600980048a2f004c28b46fd8026286a353c0130ed9199e00986668c93004c51943f380260fca322c01324e9190e00989d88c7b004c4dd43d58026265a1c6c0130e4d087e0099708833b004c4c8419b8026260a0bbc01302ed06660098974832f004c4b240ed80262532040c013126d01e600988fa80af004c45d402b80262032012c0130e19008600986a6803b004c32440198042004e00c8197003a066403c801300a21e1caae401d8032087c4594019804a006441388b3005500660cc8019003a190c31e819d06260ee41de86fc804b01e400c86430c7a00943df838d0df9006600e80790332066c009819d00ae098c18980190056209c452805113c1015e03c8199032e0e043c0968901da0f5400c802b07b20204413402b80f206640cb83810f02007400989472586496c94992c900ae117c22c92c7086e4afc411802b0072520ca4343d580f206640cb83810f025a2400e801311b60ecc32283d4803b01e40cc81970ef60e0200cc079003200740fb802487ab01444a3401d91de007210fc07907aa1e1c10f43d580f20f5445249118de624420eac1cf03aa43ea477c27b003122ce00c827b04fa24ba413c331065229b2411c0790332065c92f929703964b023a4c131026a48b2382c13121d1191e1b996868c8317d49d046358ec6411a1ebd10922c6073488c4201864e27020c4c7392bf1058626b940680f322cc03c8603078a062c03c83c50c0605843e4818904020efc1e2879114f20a320c4d6c500f301e431e86350c8e190c0c4407987c6058403c8ab5104e2a244e78149051a058403c87bd16c20f8c55a80ed040209b40098051066219041e79351108a) (ReplayFast.packedGroup 6 0x183c26b8af089db0f941f585b709da284a4b9c499142125be2ee934092d7015cb0849618bba14143a380f70a69252e2f1893c928b2b3c57895f9158524a60058b5d12521efc558492d8f7e2ada494c95302de24a4598423d84f208f2494c763125a411c37485510c1e22a443c8928925b0f14410492995fe0f9c1f485e309852456aa38271269520ce1f583e90286179c3fe47d98a1a045c07895108e231e3c2828739270e4ff2314c7b916b9189e003818c8b7f0f9c1f485e3098910ce003834d161e16fc56e434d8b6e16e456943459606135c4a2416b87d60fa40a187fc801705bc2f0816b0202042c087800b12c225bc1dd834512e61f144ca878b0b761efc19b899b08661d2c8f5834d06fe25aa219c5e107d60f9cb0e87110fb20d2cab0434d92e60cdc2dd860b0b761e2c1f283eb07ce0fa445488ab115e1fe499f88690f361c641a689772c3e24521a6c3e507ce417c5529044868b002c00394ae817b0fac1f4860b069a22a41a283430ff1002e005816f02d618a44198ab10202043c05e84330b762c5c5ab839927fa1ee44a98ae50db62d7450083a304fe3e8c42688750aa2183a219c5e108660f941f3860b112a22bc43486272c3e24b478f89288c4f189c78f8a731f7629c2313c89507ca0fac1f48a43147e1014313891ba08a1ff2313c3e5209110ce2f0894314ee0eec44a8a4b0bc20fac1f3860b115222d4446884f2c3a1d2c21940bd8bc20fac1f385b90c1622a445a888d109e58743a580bd153a250c53b88950776292c219cfd523d502f62dc860b115a200c219806d207a246c44a89290b722254036903d0c1622d442788a910f2291431380bd1f2d246e036903d0bae24c451c807d13ca0e540b2889f81be2592219c5b9086624c44968f1f125222561b9832d069920ce005816f02d618a4410c00703151eee38c9362869b0fac1f4809106960d343fe4629821605ec26589bf0bae0e2c3dd816501be40f44d386290aa6183a3ddc5e100da10cc4d9808d133e251c314c4d71371154e456848f90062592219c3e507d216e426e848e82d705bc4c7816b0866272c0bd8ab08aa3135c57f443382de0f9c1f585e10aa61f64456860f0c1616ec21987b912b2135c581443380162c5c0b785e107ce0fac2a987d9131e242444a884f16ba0e8c789836113823c7c52e416b87ce0fac2f08553112a206c0a1862902da0d3441085bb1c6605ac21989cf0f8a2d8a219c5510866027c3dd8b028aa31ee455b44338f8a25620b7c0071689002e003800b02de10cc4c3855113891c8e1cc85dd13ee1f9c05284130cd228422a8c00702f620cc5548a5507460dcc075832d127510ce0b783e50aa241140b785510a2614f41f3872320be10cc778472382de15441f38569a0be114c7784433808210cc2b445b5866a227a2a8c5b70bd61e341f583e90ff9132e0bd891a891f2b44245416f8016001c1f583e707d205bc4c3899b12c217842da8b050e9622a48238879111a1ba42a9810109460254265897e82df123c2a8816f13ae001c5a885e10b820fac1f387230b6a2c14534874b115222342a98101021e2a2c1dd833523d505be2e0800707d60f9c0b789c50bc21c8c58289a7115222342a98101021e22644d5492b952e135c49845b587d60f9cb0e938f160905be0bd85c10e460f941f5816f0a4a22244558b05000e20cc52a416f8b821c8c3c5800707d60f9c1f485b5147229541bc85e114261ff445488b506962234427816e8b6b20cc2f085b5142520ce0038071129516d61f583e707d222a445a888d0ff2213c2a9834b06860404087812f079622645374551800e0fac1f383e916962d8c4e885e1142622a443c888d0aa61544080874b0946411c04a86e909962c0a247c3e507d60f9c1f485dd073216d42f085b70f72275c41985250a46037c38c8165142205ec03686bb157a257c50988a9115622d44468871109e154c247812f15da0f3c9b1827f141920ce44494208b6b001c3dc8b508017001c1f583e9028618a42f6810b130216d444a87d91036002c0b6834d106616dc5a88aa90f762d2a388c3eb07ce1c42447d5550976279a003c0070f8e2ac217ec3e507d20bf2437c477003920861f583e7111d187e99f8807268e24ac381444d8bea51d20b7c553025e0f2a003c953000e2b140b784d515fd05be4a987bd16ba0e8c22689cb02de2bfa226c7c316ae1ef45ae878d000e2b141f583e902fa263c30f81410b9221bc59885eb0aea2084434844c90df1724282886f2b220c9c54049a9885a18b4207461f962e15ec30f498580964f1a4a4c5c716c925164e8816f1605239e34b82dc8e470f941f588910e46509a0b7c09f02dd210e3a585508e23210c912444d87ca0f9c226461f931e187c58b46298bda26049fc96a48b170ddc19694e31e81001e003858b0e2213344a984eb15ca18a40be898e800f001c4e5458b8b161f0c5ab461f87ca0fac2e180e90c3e52622c5c8e7128a25243888007162e272c1d1944d14ba162c3d4832716620c74540897985322b7a4a2c95311ce25144a4c7bd16b9251638883a305a22b94140945e91cf263c003817d1395162e2b7879885a310142c587191f9a5b6c35d82d1282121be1d1837910be24ac53a471190de05fc388488f9086223c2a947118e22001c48d486f92621c463de87108ff71c643ce87b58d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31d46f088ab126124be3df8eb509c63014497817b1279251626e8e7a927b24f44a1c4cd09ba137c6e68c751cf6396ca2682d11d4124f62dd893d18ee373c4ce8930927b179430688ab100e37341b58c74925f50940bd8339070e24bc3e68931115622bc403933f1e32207c65f934711e60d9414c806d01be1aec7c7822f033e09b46c98e03065206d40ee49318b76272430685e51d251f3669987cd0bca3ada497c5bb186231dc48c8c60925b135c49744e389c6062a495c32723851fee3fd879a9173001c1c183af0b7618347b388a911564cec481933f0d0a3c74b5d879d0e1219fc32986bf11711f3663a957528621f341fe9579099a137c38c86bb1cf615e472d8fcd1d4124a66f088aa923b0a6478c491b811a1862271c4e30f7e3ada271ceaf09c6301448e828303d20ecc75a8ccd1cd222a448d491d9d6a333448d88a9267647d43428d7e9237272474844e39d5e0f8c60281851d6a33342dd891d1a66138c48d8e031c120c8cb6888a91b9a15e42be88db1d42396c7dd8e7a92370c742f28ff911520cbc4c98dcd1e3e3a82271c383180a16ec1d9891b1c06042473896d109c623d42bc857d09ba1b947508e5b1cf64034b03491b870630142f285bb066e3fe413e88a911ea44744c988db0c1a1b943ce80591d42246c73d491d999a364c1748e90923713341f54895965a00623dac74b07e3020cb5183f08f33179426786a788e2503405186f32779189e90e93628253035c09445bf87460dd499282712665165606b828315e627cc094c0490251154626786f32cf50fae38c87b485d70ebc3c681432676240c175883e87d3172440288f5162223ca173c0f305cd0f9e14188ba87cb204c4838f1d1c661d2c080808285fb1a5c2df42ab8d4e25aa0b7c3772b69001e003816f02a2189a0b7c59502de001c3e2889507ca0aac3df85730afa2cf4565850505fa2bb4afc83df05cd0bf63df85950f8a225417e895e87cb1efc1f280070f8a22542ca879916490f963e28895125205bc00385bd07d60fa43c581410ffa178c48d851307ca0f9c2a8860f115622bc99f88690e06587c38c891c925305bc00385bd07d60fa43c5814112961ff248ec16f0bc617844a28af4923724f417ec00702de16f426e82fc912b16545b183c512590aae2ca82ab02dd20863b580828b2b05bc00385bd07d60fa43c681410bca1ff42be8ac510420fac1f4816f000e56142f285bd0f1a05043fe85790b2a203c7a088ab15de2cc452e8ae5162e20ce3a095f8904305bc2f280070b7a0fac1f49585115618342678afe8c531d0442d4595800e05bc2de814107d60fa43c685e50b2916fe9d084350ad3011c25145238ece1d7400e44ed86ee134e1d1848089972b9ca9944338a0a17fc2b2434d873e51921a5c0df0fcd08ee196895a817b0cb41d08cf6801717f402b8178800f001c5a2898f001602f42bc8b1682d7022400c40bd817a05ac3148b5682d702f4005823b0ae615f41a5839927fa1ce43e2878f0bae05245988505105e14c40b582f5080a17f44d8416b8bca1e340b5434b8f8a059c4104345adb612aa0b5cae515fe297455885b902d6293211dc3e9068a27444ac817b156e0e8c2b98b37105e246c5318361108a2134481887910ea5a2c46d8b030e962ba411d85bf2c2228bc04a8b2d00ad0d161d7816706890aae2bc87bf164905ae1f583e9069502f605e85bb0f16002c1f583e902d6246c2bc85730556275c4df89c3105e1efc4d389af1372178c306834b915222d43fc884f06960d82155c2ab12a50d0e1bc85bb123a2aaa155c17b001615cc2bc85bb162e2cc455885052b222bfc54083d1280621620b5c5e70f1616ec0a183e907d61fe44548167000e062c0b589c90f7e2c220b5c00703161efc4af40bd817a002c2b98b30817b002c2bc85e50b761e2c1f583e91236183445488ab0ff24cfc1a1879b0e3202f42eb85050a6a17942dd860d11520fa41f5878b0ff20d2c0a188b5109e272c155817b06c22ac205ec5bb07d20fac3c585e50c1a22a43fc8143116a213c3d389bf02f626444a1400b931e24a40b7800b0b7617943c683eb07d220cc05e87fd0b76182c457886907ca0f9c265817b2c3e26c42b49044817b1e342dd85e507ca0fac1f383e90ffa182c4578869017a24c4b0f8a8f208a417c227892b20e502f62dd84328017002c59880bd0f8a263c05e892902de05ec4e883af068902f6494816f0bca1e344c7834d156e134c57485b902d6225405e89d114c60c741938979150d134e1d185e50f1a13b458e84d301be03dc531837306c20cb44228849109a40a499d8903100621d4b45813b0c1e1d2c08085232c222742291c9e709762c0a269c5db07ca0f9c9c88ac91606134c30788af10d2587c4ac44ed87d60fa42db899309da1ff445a80df0686213c9fa83cd140e09fc4ac434d925205bc4c7834d1562148c48dc91b0aa224f248dc4d712a5148e29185130c1e22d44278ab30555148e30780df1156222458b83e507d616dc29244338bca0cc405e434d9562263c0b789290f4e001c1a68433243a25ba219c7e70bca1e341f283eb07d210cc30587fd1156222448d8a110e32148c58b491b87ca129c822434d925205bc4c785e50f1a0f941f583e913b60d34391891a886716dc2194345868a2562219c94308664fd44f88375074609fc1e6884d10ea) (ReplayFast.packedGroup 6 0x180c0c585fd0bb614144ff808d27ea03cc4e88a2dac2225d434b89e293ff56344d649e38a0a0e34291840b2da5274608e817100ae2466399937080434fd40c580210a674d8c3ba849993aa03f2010d3630f1e4fd42ed85fd029214142d9847908ee015c0158021085625d2034c6030316246403485b90b7612642f28603031614cc6e08e1d06e60cb41d183cb108a240c3d5874b2c2114ce24c85050c06062c2fe83950a6501a6301818b00d2246608b811f0292126408e873302e60e540b88057010e01ac2d783710e1e17f48f885d70a0a1de62b08531238a0cec3c440698c06062c2fe806902f20efc1cd84990a0a17942b2874b0f562434481887511b60f444f189188a674ff42b280b58dae1b4429140698c06062c24c85fd145a14cc4ba85d70a0a0e540a48047016a01a42d9800129aa5142299c5d70a0a17f41ca8149015e02b40cb802b01ba0da42d989ff0c6e1c344ba85650a6615c438c874b0ef214ec2278a2f13a23212517d68b120e243499f887518c6236c1e88e6c945b180c0c584990bae14142fe839502921e3c2d9806908fa1b449fe4a258b6e16e47394a1d8b56158250dc50b0ac9126624c89ee941b07a41ca814901fa4dac1148165044a16642b2876b0e2527862f283d113c1242e9da926526f51266301818b0932045c08e8a0a8933283450886d70da2180c0c585fd121605e41ae85230e2e00741df828b06be17743c78395029206bc11484990b6614345058a0f8856159a506c603031617f44858179077e0a2c1af83950f42188a485c603031605c44858a110dae1b4429185dd0f1e05244ff95d31416011c2b3490b82e2242a4ffc5fd015a27fc0cb490b92161dd44ea8196941703f400c80870fcd281e4d58a1092170e543ba87a10ace275402380b528a2021c48587e68e2f142c38b4a01802e27fe286928e93ef0a0499349f3810e00624f8c29f122527962dd85b91d09278e42288a906c2236c6de49e191b6264c73349d984da59ba1dbd2d91cea27841bc89d90af2363c73b83b71d19278674e8e111b460f4419382792d09276696c837913b2361c6ad85e3064e02424ecc37904f24074a02884d0bc621d457d8e6e93af0de4b4349199c2e24646ae49d189ae137470b43b784f213741db49cf884e158a4e5c3231ca927160699269142218c451249c3892613ca4dfc5791d4526ee38f89b98f8a1b3a4dbd4251d5d26ce0dd89fe933f4c8ca4c499589d6101423249458f861c7a484c1b925151b3e38f87c30d9d1d0e0948260834b15e4a0241a3834606944bb46cf9d5e06340c58c05284a301438f89951c6a267c4a28399121234cc75b85e5074622cc7d185b7108a2134750890310ea48749fe87430f5a183c367857d1062396c07984052da618ec2d08507077e065c0bc801d165a06743518bab2b7a11a24a2c909128a34cc75b8e7b0b7222ca173c50905cd26c62518b2d0339269e075813a932b30144ca818d1d5e1c7c4d38923180a267c71a942502923adc73d85e50746236c2dc9407116a0dcc4278dcd264e03b470149af865e04f24d5c6d70da200724d3ceaf133e30146c98eb7125a3a424cfc7b90e3d24264848d3293374de41524995850238d24c8c27d1a65261e3298958850f44dc9c68286921309fc71a42f385e624224c1c6bb2aa525664ac94b292ef003443648938b761834449954692df201c99b495b89be55d2497d17509610866107821906e11f862f387e115b51c7e75a871f11de301427189770f7a24bc602827f12de3e8c422933b12b524be69a8983108a4cec497497789c61c7c4778c050f7a34cc0be8977108e201c7d78c7492ef09fcb378eb692a71704b01492f925e322238fcc0509c623bc4a987bd12ee0f144c38183029625dc63a82810b9257a438f83a301da373a38fc5c92bd20de41e68d23108e1c64403934701be37341c7935105321c7a4c7c5ef2051261e4778c050502138c47787bd130e0e8c1ce8e04930f138c60288ef0f7a25dc1bc83cd108e4cfc403884512062cbc75b8e031d2231d42f795330f5a1bbc2e48b6529321c0c479874f0dd6260632988e38e52238c435497f8f264f924bbc17d12de0de414083cd108a4cec4ad896f87460e8466747598eb2257e443886a92b73a448288ccc92b32334420495391de138c6c987bd180a407442289031d6e4c9474846c7851608ba003c0070d8d1f5600387d49083001c420486d800e21b2315c0070c5521ae003886a8f97001c3e5400d800e00324a5c1eb033923be4778e34925f34d43428d2091df1f1c27147f18fe2031a271c4e31d5d1f3614f819689c73014a128eb50f9a0de460285bb125e138c4a5827f260a39ec74888ef0bc62724a0388ab116a0e7499f884f0b3a2aac1e78719065a250c6e6494b9d6a1f341bc8c050b7624bc271894b1d2234cc4e488ab116a4cfc427960310b21aec2ce89531d6e0e8cb4383cb06c209b418e8dcd06b60fca4a9c8590b3a07a40a58a7b1b9a0cb47e8494b86f230142dd88ef9d22364c2f188ee8f9b1f3471a471f80020b6a27ec3a505e1039600387090e3e21ac4368887001a1d6427e80e492870e4414c83352a52229c3b783d5032e2cb249ec279073e078c7bc8f10926309fc459492f831a1f363e68eae90f757ec43d93248f9b1efc4978eb509c630140bd87cd07ce250c3e682830712)) (q (ReplayFast.packedGroup 6 0x4ed4213806b803227cc0354aa78bce1834454933b2c9a38cc04f8d86954b16ec2dc8d789547179c30688a92676503c6ad8b191a9d2a865308a9d0fc216ec2dc8e80953b330c4968cd69537004401e80410ace1c4e29187132a792a5e469868f20aa52f254ac1190e660c12548d39b0ef61a3c9d88566951f05ec01042a98522039c1544a8b81d615e42a986089513112489f4a8787422a1a3efc57901d6182415987df11692a1e13c908d15b500262828008950b15e471646558caa264a540cddf1bb60fdc6ec4a7f89ae389253dc0fb190922fea0a88be94f3048408c863e94ef0e741cf8b9e94e302e44d6468b8d2e1a2c2354a6f8a0a1584025947494cf0e8c1ce8ca494b74cc480e4a4b8bc611c426784c4941f09e45fe43dfabf20f7c1ab49e38a0a56424efc76713c527460f48a5a92c7258c60149ab999632744e18cd892c72dd45dd944d181925865dc8bff16e2513460448d78e2614ea36bc14d2b9d008601096368d8f15e4663463f91ae022c00c459b97ee133c5f645718bce178c5bf453b8f2207a44b142c38c5a0b0a24cc57917fd0b0e318862f054a5062034c04327590086010860300d225543b185fb0a0a158402581490f22175c2d983950f720b0c212849901e600ac39989f308f211ec1c694d50a6214ec5524499872a277c0b242c38bf614142b0804b02921e442eb85b30ae249ec0798c21208e048a15dc5e72c4d01a601087b90c06062c0108763208e275403482bb148a047493d89aa85771b5c2b3406980421d8c4ea83950c0601a452282bb02ca166c4b042bb80421d8c82383c30c0601a450786930d8e047452289d50f220e540a489d10586029407e91c50f120aec37f42c38ec6275482383c30f220b0c3528459093218fc91386dd1e5e3e32161c73301fa52d41b882c30f112746301802100d229143b189d513a1283e52289d5135752dc4b0c17114951b1e522876313aa274427940698ec6275482383c30bf60e542b285670946142c21389f300d213cc0288499129a295224cc46d0d4a28fc37e817703da1b1a034c395141e05942b3806909311c8e26f9428855f455489f9157055e438236bd04724ca128a186c12102320062027c5e7196900860278c0b009e00844f78a670dae258418685b917d91b5e027802113de299c53787230dae59a4186c5e50c062fb4538884d10ea0c3430646d78bba5a4491386d70da258844d585230d46109423494f70acd29ce1528639038929be5378a67009e0084b348f05116a213c538c3a306c22ee2537ca67009e0084b34860303161f6478288b5109e0e8ca6f86e917da29a456081e914db0efc5af4a6997ee15445d74a67809e2f6251ccf05147222d24bcc33512f122465c0889116f128e6427848187460de42404a2f8bc62fea507c5992371277e522818a855b300c5dd80eb181a300c1568bba925f0a6418d49198db21b4c00e48d7923200623e9c5bb0b6e3002010c6030fa6008243bd4cb125d0ede797917508d101a69fa80f1072a052402383b70e664052027c069009e1f4e4f785338e764d8a1dbd3f5011a176c1ca8149008e0f54399847914ae08c436c86d3003a109404284f5073712ac64884ae834f38a40508d66809f14cc0348a2f10ee058c301818b0fb2021c00c8a0f1cea17f44a6806d009e02540238567297a1d2c4ef8a39076e38c46b3827711ad013e299839500d228bc43b816302b6180c0c587d9010e006450785fd02f20d7453381a7043602c4027842714ba159a027c603031617f44a68d3b2b7e05e41cd835f1cea489c00c96d700b2013c21587d314d2277c7b3874b0dd255b435c4a6980b2180c0c585fd129a56fc1db8de7192a359a533c2db0f060b4a507d2272d221b5c36889ab0a46283a531cb0d0c1d298626b84dd1cd5295620992230cc619a484449df94aa277a52ec7750efa0b5a52bc0012bb921de0348a2f0c06062c43b87c893bf17946e289e090ef1774b4886d10dae148c91389ab0fce1cec3c787d90bfa052443b956d08561a341ea87330f12277c0354a5587462952517c60300d2062c52287d9023a05cc0b88a2e94ab0eb46a44a4b823a015c399806a945f28bc3e44a45810e015a517c5dd2d221b4436b8523244e26ac39d878f02921f9c1ea873300d652d4a5b868d0f1114ce41780698c06062c517806927ea14cc3e44a2f945e01a2521c4df09ae394a520c5990a1a37a251fc6a30d4a007251cc4d709ba39ba1dbc5fd003225341db8d3b008e52f24a6c3bf1299282e193832d1b59270e07582ac80d301a44f7497389ae3a6a29dd181046112268ba91c10a6101a6301818b00d20e542ee8165010e015c2fe89db0912282c43b80470a76504c0bc48778ace58043ba8767140d14ee04380570bba1e3c2fe81490856011c0bc835f0a761dd44b994a88a7755b450d89ab14221ae439b87d2816b1dec2b3406980d2180c0c58395016a582450584898bba1e3c2fe8149002e14344ea85b30eea11f43688a10816b584405a93fc80d3056c301818b022e04745058603031605c40b9811d022e047c2ee878f00d217f41ca81490a0a16cc399846f122647c4152870f0ac218e450885310d76270c1fa853b238a10c43c4826d063a3a0c26e85b9091221dc438884f11560f3c1e88e28804300844f74a33aba603f2034c60300d200843e44a2f8292) (q (ReplayFast.packedGroup 6 0x6142fe802107c20f8c3e2845511421c5c55e445580421efc05c86032c72274c40c84f308aa26b4b008a3e93a7019401087bf2c7202e42cd89ad147e489c4b046b980420f841f180650c060164b10845b09ea2064b3383d9952e56fa15fc6032a6e00841ec83e107c601943df80b9071205ec05b8a710f324fd40468adf0d720afc46995bf14f252f215fd63907020144b058001057e109c913953915a6274a35cc77b147e1ae49138f2e95bf2ebcb10845b0c1e2e14454933b281a2fda538ca710f312b763e296468f332e145d78c0b17ee1e645f64ad793e6056caab4ad38ece1a72335d3f5011a19aa568c5e329392b3e94c943925952b2e8dd91d7039a472254dc3b112fd29062b0850514810fbe1d982830712500457983ef03722a6a333c28315e606e433347a38f461b449474ac984be0c5a562c13521c12b0e0dc8af289cf1e442734abb8bf630823fbc60f0fee031a55acaa700a52aa67428a291bad2a9e01e80412971295652a8e76953734ec0c28a7b93e6056c518c119146129566e189c31d09291e3ba8534904f512430c41ed871207a41f383b302962ac42fe82830f7e07b412785650ac61d9c9e19377148e354a290c52124c24a6c0e692d69047005cae9800a903344c454d91228e271e4c48c835a89ef13dc4cd87130396436c28d91108e27440428d90d889ef13dc411912d0a36437a27bd2ab23fe146c95244ab806a12ac0ec81cb256912ae97581cd25510e36afc89ad0719106e8fc856083db0a0c69d81ec876f23cc3ce82a386fe30f2032c41b0c0601940c2423785060eda032c02100ca0ecc14183e703d21efc1c482370956065c28689d5054656443b393c312324ddc6a944ab80ca08dc0578051046e0194010860309e629841f08171095651c464244ab85060f9c1dbc1e9071212aa11bc5fd0296008403283b307ce1efc1c4940115e634ec0bc8695022e4de455386fa80cb019405b80651142019401087bf0172106c11b83b51032180c38989ad07c213dc1db877b157628fa1dbd63903b6234caa183b68e270194ae9841b004208dc1da814b1032180c2798a6107c205c4389877b155229ea389c41b2892574c01083890c0611ac236842711a6295439994c115521024114871314ae321238bc11d00a11ae63c086a30e2d019603280210836180c26fc1850bfa0ed4a2b4227953a325a032c02100ca106c30181850bfa0ed40bc8117023a18fa032c0211032180c27983d907c210c43df80b9046e106c26f81852b7e209c10982270016019435c96391e5e242e9138a3e904f298471d45ada24a209c88e44df9a760612157c5ad156108de010823707660a0c1f3808508360e24301890b05060f9c0f487bf07122bcca9b8abd060a07b211bc60309ea206402c82370836180c15784f7083e137c6b68277223a449409990e889ef05c40c2441f883e56fc46994bc883f58e471d877b0cca471c2b342af87c2008211bc0210836180c02c823710322ad211bc0590042106c1c4860309ee136440c843107c20f64a9b8185168634ecadf91312c7238ec3c0877b279a4f547978213046e295cb4b841f055d2a9e1528c6a921707a4a9b81850bfa05c44858aa68e2f08b4114891906ca1c5a55ec18507b2575a55dc50b030a05c4a354ab7829a4f2a55ac4f50862022c0c283d900152aa60c281712c212a9e2b194bd1561106e01087c50835287eaae8df9143e43ea551d0bd03a242ca550d203258604bc9184a9b839e444a4cdc823222907b61d9838928022bcc4cd937926ee31ac364406b83da006423d806a93370ecc0f48d61280200444cd4821881211a224dd123222607448a8441b80421efc301849b07ce489c19c8819017220840bd808d27ea26b405b80f1083618fca9c8523003a2a3c27a89e508612a3e2158a3f2d52159a4f2c42b007a159a410ca61093620bc73a802107ce1efc0bd8aa1192e2a9c5518101104120661f180208cd708a48fd822f845e19ac114449b80420e2440c808d07c6126c0f484aba9ba186224dc02110320f841ec93f502f602dc24d84ab01e629e431f94c1009a52f2255c76b016e4fd407e8a792781126e40c80210f7e02e44d6817b016e0f841f183d927ea176c04681490712180c25580f313be18fc53785a32b5a1b6454d843109ea126cafc84270f0211a24d5c9c31d1112ae25596090ef6514c0289638895758249d680b70c0655b42b3939b095613d422a84572c7112ae25584af0862114ca8f481980422aa41d9828303d22a3c0a487bf07120f844d585d7103225fc09088cf28022bcc33393770f2a1b22090c1b90242530240cca6101a61ba450685e713ca0ebcaaa8f67121a16ec2dc8819281e37d24f2c5e714c22adc45489e50c19283666b9623155d034e1d9828303d205241c488f1045208bc0b28f2f044a034caa887889357180c2798a61004226ac1d9828303d20e2455a93e901fa233c36681211909233e0f49441119e08a24d5ce7514c200843df8a0d0dd226ac2f3860d11522ade99d940f0b3926ae73a8aaf135528361d9828303d20e24a0088f1049e4fa450680fd1fd12ad60f4814907120ecc4bf828328022bcc1f781b902b627cc028811919092ac62d5958f06e12abe6b4859c9553008454787bf07b20f8453080b71542325c5528aa30ed62a9c0808315298255b42b38365053e) (ReplayFast.packedGroup 6 0x19aa2a8c5b90aa122c613f88b091f70e4c4a048f78f162852477c5b91499076e1f081da86030c04adf48ed899e2b42391c72308b50aa61be82a88b3729842cd42cf859e295a2d2c5a5143915b62b68b04919f1e5c47748bb8762255a459c3a114cd224603289ba80530a0c014464987721922430c3a913b91ade1c28ab8800f194c0034169863e05a2106c375041916361bb8a7483b70f8c0ed44df874223b2242c5bb06f20242010c4850042137c26b8bec8ae30de41bb8c5c89bf29845f4401f8af2007a242c021099e13745fb441f870a121445543fb80ca107a1fcc3fb07f225da20fc891179d008601083fe82572e2c5d286b71765034e44995470d8a163494240abac6638747218c511a121794599405b864e006a010c12b00b602ac06980211af635e455283a30bca183445a884f06c221646a189791a9900860108e6f1cda09d420f40218bc6008426f860d0b76346c2df8e8489bf22a445a8903109e4c9426c8d1c81a702ac095805b09be35e45528d710bc6183445a884f10b235340698d73138625e46a144df815604ac02d80211cd6178c2b885bb06f2137a2b8c5e3073e17f468d837504e21364a0388450ec618d42c28e7510f21ba4282952f0985137e1cf940704e23462055c12b00b6008426f80ab0ae2338c6c38d850d6f179444945718b72178c52688b5109e15c41bc889310b233ac66e83a32d1e0d841e583bb023e1d2c69c8cda8ae3368c45983a306c225e46a340ab8b721adc2b888cf0c1a17940558bfa8ae33a742b88d2689bf008402d812b10c2137c6718d85260a2e9a26fc5b90bc6293445488b510f2213c26f88b3112622ea459cce91ab20dd4ada48618042016c09588b31d32233c307857910c22fcc9828d1e919f22ac45a933f109e551c80e8b96916716e42f188b3149a0de41ba88a9116a21e44278b9b09be09e49938cfc871b0e3c1c648bb90b23372459c39f0b72178c5269407115222d41388879109e137c1e5832719f51f4e42c89c08e2f09d47cb412b8256016c01087171aee3a0c73585bf125a2e5238bc7170b720084095805b1b42339c459827f175d1c5e2dc80210256016c35b8e9b0bca183445a884f09b2349235bc39f0b72178c2a88a4d116a213c1b084d9173a33cc13c89790e2d13661cf84d88ae30dd4138968689b309c47d1412b8d6e58da02dc05b09b201942b88bd080b71364b19805b02561f4c6ae412b80b600842f184d9025622465ed88931721016e2f184d92c661834454887900b6137c70d486181a6016a3e9c7d31c3d137e2fe8c211a761ba426f44d9ac6e008435b8603017213cc7128d630512218496a84d92b351ade1cc85fd0296019402d8c2101a634ec35b945522e628cc3f348618de6390240cc0e91b651f4e1d688fa8f330dd447b46b986f22452312c6252649137e04a8ad0883f16ec4eb405b80b6166c02d806517b229dcacd841f0f722fdc2f18bed0b7229a4a0383751739016e530805a89b309cc683405b80ca1ae43e9805b0f32137c1398d62825704ac2b8892d09b1016e35c805b012a20642dc8e1a903338942f180ca8fa71ae402d80b7012a01943dc86352c661ba42b883d1115221e45688e1a8ae3389c2b88d5e8d73180c032805b051213cc35c88a12245136626c8d648f335a346b34717a64e33fa26ccd5f19be13646ae45719c2e556468144df9a0624b466f44d98bc6224a0f9d2270e7e00720b1c47b03e504ae7218d671a16556470f40ab9d3a34a49828e6e80b758dc1ff84d900ca058c2b8805b0b36419426f405b82c613642b8806502562984301816309b215c405c8167086e13cc03282890a7a1c5c832826f23a64b548ca92cb25322b3c019805b0982090405588608e2f1364371c42700a115c630184f300ca15c42cd84df27362a4423545718c0613cc032828914c215c20b1c4d90c0613cc03282890f221ee42518635023a107c02881630861107e30184f30512166c20f41638bfa052c0b1921f0b6614142ac846b08ca1a9420944d980b2136235ccf5304fe339a26cc0650c0613cc14484d90ae309bc89144df8172180c27982892b36474c94c92d504822eba24cc77d0acd107e371959b06b24b4a1f7c77d0ac90afe8ed8d60855b17ec6108771159107b655884e680cb008415f828311760192069c11f0ee210ca032c2ad0a0a008415f83b3050607a41c4860300ca0cdcac881212a6e25fc46783ee80cb0ab401087bf057e180c0f680650ba60ecc14181e907120f84a9b818527ea02347fd80d304524de4b75822480cb07b415680210f7e0afc032857115ba166c30688a926761f1430183e1030a175c06986e9141a2abcb5741ed804207b415f42ad80420afc14188bb00420afc1d9828303d201943df87c50fa60ab42f284df083e126430544df80ca00843e2817b12c1107e45488ab1cd24cfc20f438da67e0e3222ad4f900a1107e4488b868603234c18082ff0acd0e36a62896e857f0afc28280210712180ca9b838d11a656fc3b594bd0ac201242d28a94871b107c01083e107c6019415f860308aa228426f841f057e00843df80b900ca05ec538879900a20e344ef89e488ab180cb1c87812bf213cc2cd8818883f180ca9b802107c20f8c032838900b2116c27a80851032107cadf804915290afe30182bf030a115446996152b7d115635c8603057e)))) (q (q (ReplayFast.packedGroup 6 0x1ba42cd804f0b3a0c9c1ce8e79109a21d415a85851cea0b2c282952e859724541e58845109a21e443a82b50b0216ec2618e6c856b18342f18e6a809f00840d28065149222c4055804f0bee34ea0d2c065149222c405585170596069432486b106ea0ad474146b180ca346215ac5e500ca289415a4649873217743c781490a0a20bc39c89db27fa298429895930dc21ac429685fd1562192215ac92b0ef1069605580651492245428b82b51cea06923bcca5528090696165877917e234747378e7704fe178c0d247798ef20c9c5e08cf51be2135c49847798bca278215ac9a70156292428b82b505970e8c1ce8df6856b02ac5248517116220bc3d78065122a0f2c4268875056a3a145f889c91cdd0ad652480ab116220bc3d78065122a0f2c426887510961fcc423933f106a211448182cb0f1a5a2c3a587790e322aac6fa8bef1a363704736829104fe135c1e882b50b120d440fd80cc94ab02441938a668a2f019452488b1059602ac01086030232145c0c58d3b015a02bc52a8a9d07463a0a54ecaa51d05295601589da8a2f145c0558a4900ca0084458811914c239d452a85e507460cc44f0c3cb012221342bc887513c22faa28bc2cb0c061414ac8818a809f013c3dc81190a2e2a741d08cbb196e08ec64c4a9d9cea24546df832d1539013e2f1804e8a2f1d8ca5285fb0a0a175c4aa81990ac229bc298927b238a10243c482f90a2d2ac62ce88d119712a962f28a611b7e0cb45128a9d812224ae2bc8e728c93192465e8df70bce24aa3d7c32d0f5d19261d183a1197904663b583b902920e4419a86490532489c53a812118d6007408c819b2be629e600c82d503de0b3a533cbc104fe33d2530c37506e633b252bc3a11255292616580ab1c3527de13e8a6293af575c08083fa8ef317f428285d7105e1de24d3c6030596062a45dc27f1a3122c616596368feb3d046d747cd9892387c6808e190bca295a3d7c3271b4d0fee194813c85970b2c055817b00ca34645f68c5b2aee39aa165c2cb0f7e02ac74142cb804202ac11a8065197234645708bed0bca166c45c87c51d0108065f695671a31034e19189a68157166c055802105961ee43df80d307f61ebc04a85f70f9a22c403e827f04021fd23d7c0d306ea16e43018d3b031a05443e6827f260a27043d78e988f9b2fdc2f18a9c87f7529437487b90f7e01941fd80951a4a178c4eb88ee8bef529412f8763077e047c269c7cd06350fee03286031a76063469285e311de22d44278a6681a7019468383fb00fa034c71f43fb97a2178c1fd40ab8b3602ac16585b909a617dc5308375181609fc707839d280e178c74d45f78b7234ec04a8a61181609fc03e80c91d361fcc52444d3815616e42f2860d116a213c26988bb06ea24c42fb8327178d22ee26980ab0b72179430688b5109e22ac40388bb2b3e27dc4e04a678b3a216469e48bb80ca2e62269c0ab059616e445d837509a522ee2dc85e50c1a22d44278ab300ca25e467744d38bca183445a884f09a502ae2cd82cb015605ec72082cb015622ec5338a7911b5299e0bd8bd8917705ec0328d06815702ac12cc6030f8a063205dc8bb04b2215a055c0ab0c061f240bd82ca8157019405d80ab00fa034c63f95750bca3afa055c0650176299c0558c1f050e342a533ca6700ca34f41438c2281770d6405d8a9d0bca0d9c0698c0c953b224c60440bb96ce2e6c5ce85e5017529e6457807d0fe655fa1d2d13707490d265b38f41171901fe1ba9597069201fa396c50b0e590b2e3658a9d14f22a7466b80650b72179430688b5109e2e145528ca90596322a552c0650b72179430688ab267e1f144ee4a9d8b362a940328c0b0b72179c54e860c955f1f145ee4aa5954a16e42f3860d115e1fcc7b585b90bce183403288a926761a146924aa58c06062c03285e70b721834455933f0f8a28ca54ec4dd115e1fcc74d8d3f013e01f40634a979a7e224c75f4a95877250da548c3fd170d29e62678cc294ef224c6834a75866a46fa1f9c33507e5257e2f3895e874b3d047918cf086670ccc0144245874a06d41224a718dae0062534c6c51d7d29360bd8cd893d332fc7918d4080ff3c8c03f93fa92bf15e44f4429586525762095c3ad0f1a5862010c021052a04ac3e28aa4825704ac14a802112be1efc6bd495f82560a545268ba512be0082526c12b00ca0a546708ba5185e55dc6b8495f82f6323c58c8d70852b257c2dd812b004229342dd8add125a1f1473640e581ca0a543ea4a5793264e3402a495f825600842cd895f0f7e3a0a4afc3ad12be3d9a526c7bf0f8a3a124afc6f31cd504ae2cd812a92af05ec5c240a78e12257c053412b92ae293452b812b00fa367c069c5b901a504ae526806512ae00843df812a94af29340328ce6949b255c0108a4d14ae1efc53395591d7d299e3df8a6180ca34fa52bca4d0f7e302a526c0650b72179430688ab267e28cc3f089dd149a5564aba817b18fd293669e828702f6308a519cc092a8e2e62095c12b1761287630788ab100e287244ecb8f113a2f2250ecf23113a2dca50acc0d2a8e2e72506c5e30bca33124f2c6f31985277666a95471915275e454887911d9274e2be8e5292ef3c6460d42a3870a0a8a4b7c69520a925862bc8eaa92af1f14010436786ce2dd403f8b9c928347d454e491586ea0de468d466b872a) (q (ReplayFast.packedGroup 6 0x22a443c963709e6145c06583c30f221e2c11c86e901ae51b4712847127b2130c04a84a32b961ec444884fd22ad035e37b86e9072a052c29d88910bc217fc1e187911c4a4f6404a84a301ae0b0c15286dd0e2a09a40d78f8c847315cc2f085b9208e4c5c17e9073260e389423884c10ffa478c24681712485032e2b985e1038e358c2dc84dd0c1222a443c84ed256608e412080ca8a2f16e4448857309ba178430488a910f222b4401814b0f221d9482386e909da358c9a88e2508e24f6426180950946040498d84fd0f1626bc6db44fd8bc2151c83987fc89db27b4712449d821e13f2246c1010a92128c04a8a4a883f0a6407b88fb207904ee06f80f3027604044a643e986ce0ffa1e5c3672c6d0ede5ec83678f7e04521a5ca0b06960f3c73c827f19fd05560f78a94822b055408a8021078a1b3c26e834f1d8902462b9809086970dd41b98cf2866722d44278716822b045460541c385320eec0a5891303d60e3ca9e83e8822b05541b3834b02aa16e419983b70ae61fa43aa83cb0b3a16e42b98f05116a213c1d183f305320e440a485b90ae61fa43a582eb16ee0cd41dd88c727be045408d841f171631ac0cd82d52a52070c167441f8aa22e5a1e5c5b90ae63c1445a884f07460f2c1f9c27b1f450f2e2dc85731e0a22d442784ed16cd0e9639d83a52d210ede0108c04866705542dc8021066630142b987e90eaa1674b62433386661e3c1a581550b72008460285731e0a22d442783b702924d4438b8bae876f16e460285731e0a22d4427878f0e2e0cc41e7860104da0fcc61a436f9296231a199c34b02aa0e8c2f285b9004230142b987e90eaa0dbc1998bc886df30142dc857305d616e478288b5109e1c5c1b78b871762052c076436f8b7228e21a5c15506960d9e46d834f9f8222d21a5c15500422ee41d185e50b720cb41b98ab3012221342b9887511de3a42199c379066202420dfc37304f606840df834f056505560aa8e4100420554367834b06ce0dbc5ec88db1152240c78983331bc61cec50883930f1e0ffc1d2cfdd066a1acc9dd865c86cf0d2c01081551c6e0d9cb1b8d0700421b3c5ec88db00fa22ac44488710b7236d41cc8e25091a1aec50893fd0e3257fc716436797b2137453b8e3e869716e401081550d9e0ccc5ec88db1152240c789834b1bc60e540a48335053254e420f83bb2a7a01e49ef91eb009204544f987331fba244c00088fc869700840aa86cf17b2236c45489031e26378c0aa80210d9e38dc2b9833317b2236c4568803115e1fcc26e83ff06ce358c1b78db5077605240f48913053e25941a581e9077601b44f980cd032e06e4136826086df05544f743678ae60dba1a4cab701f90cce0aa963685a71cec2da42a387760cd414c9539071e052ca9e807923d6045408d810127be04e406f952905a61d044fc81c31fb90556010815513760a8c19987c50bc2137454b4333854600844dd85730bc216e43e287d714290a8e01082a3137616e419983e7004226ec0bd83ca866705ec2dc85e10ae6182c456880319ae042c09e832f1ba90ad608783fa8547008460584dd05460d9c1998c77184e178444982b4866726ec57788ab100e1f144f442a3981613742dc88910bc215cc30488af0fe60a8c64083e700f6033413b8da0854722ac40387c50546320215ac7c519050a8e89b8aa8841f1f14606415582aa1f1410742878eaa1552107c17b041e00844dd85b90bca15cc30588ab267e0bac4ee420f82f6083c01089bb0b7217942b9860b1152240c78982870b3a0f9c2dc802113760bac66a84dd0b72179401089bb0ae6182c45787f311564cfc1758c9b06fe1e7435d8619160201b43338095018d0a1e01089bb041e16e41758c970bca00844dd85730c1622a499d8940841f00844dd85b905d6255a0aac7c5041e133c2b985e50b72182c455933f02aa13741438b672a8e2dca143c807093a3c8c5cd4155899e16e42f285730c1622a44818f13041e0a8c0aa8c7f1126308a0aac5b90bca15cc30588a912063c4c455880700f60e9471182872aea055406f8cfd0c5234ba151c5b90c1622ac403889d143a0d245b3866f1735083e3e284cf041e137460482b516e1083e26785e50ae616e430388a912063c4c1078bc713820a1c706420f8bca133c2b985b90c0e22ac44280210c06145c1078333066e0a8c2c086bb18fe4cfc2dc83b68b030ccc0f48389076a052c5808619104e0dc45a1948d00a2165407c84f319090a8e14389271ba5083e26785170bca15cc2dc8607110a160410782a318fd083e19b88ad10060e241da814b053254e4a9e80790dba231c080811b022a161410780df0271083e14c83372a720e2416b862905a627e41078fdc8b0b0d6c3998fdc854716e461a85e50ae6181c455933f1152240c1d687ad187a0a8c3cd8607115a200c457881f04ee259419780cb056209040ee45818bca16e430388ab100e01ec7118287124e055406f8dd30c523aa228bc3890bca15cc2dc860711562dc44da8337181224745dc44cf804226ea20fcca905d638d21f4c3352a7201e40ce91ea8797335c0fc8da086df38942dc84cf0c490bae1d78a9885971d4447142b5883e2bba0fcc3ab153106961d180ab06f2542c17581f911e502ae42283e91f45013e076836f07e5008645880ab0042292403281a50bf61ee4a528763122a) (ReplayFast.packedGroup 6 0x1ee413786b11aae368499385e5044a213436788750bfa264c3888d8a8d631b744268875078a1ac43678aef1d8a270426b82251d351ac62ec814b0bfa1c4435846dda64e136467d46b18d623aac2db83d11d351ac62f2892d0d4f264c744423d85a638346cf8279264e213443a81931cc2152475f823d15de15b463f8fbb1d5108f61e286cf0c6a1ba411e8e988a9324b474c424589ae3b1208ac245022a2ebc3538d4483231d942a4411586f216ec3cb8603073e06445dc897909c617841db85731156501499f8f53022a2aaa0c8c39f05a611fc2dd87970c0609e480e88c9127e2114423884d120620ac4128875076e0644271889112f234ec2fe8cef1baa02542a886e928c51a9e2dd87970c0625e4271834f076d19de3558958848b16ec1228bc71382355c80e932f109a33ec43a83b7112109162dd87970c062164048884d09c621d433b86350dd209145d783d11b051a56080813c848b2164422882b0122224434a824517311a5642c884d10ea21144158091112216ec1e882451a4919de1e2879713dd13966a888331a95064e2be8b468323194c1bc85bb0bca4c943d6968b1e0a18344c986f10dda1c242be872911ba23843e588cd1106064c0c8818f2966139480c8271017e0822048c3270bc20e741bc85bb012119be1d08d748ccf17eca5287630df229bc009458b8b92162a0fec29106f6211c0fe88352a891936187826283fb1e2c4228847107e4cfc0fe4649a92618b49c04625900e3c22311c6bb2975182625693e3081621ba303c609221517de30385f68c370d54a8e4609a2ce073488d46078c0e2a248a84607888a112c8a14601a2a2453c22191468bef4aec8a74587809604922aac379065a155215bd1250e0a4372105c5f30d4d07ee2fe871082a70e741ba83c7108e05040a941f183e24df20a9c0e70522054a0abc4af08f200620a9c835100e055c0a982b3056e161c10381fb041516e646e87248b030c9c2c0458f908a163cb1841ab87321774aa581aa8b6b0d942c2c29d170516061d193488ae31e84af145558b8a545a2a8c3bd2b5d15261de93df23d625bc3db41958326065441f45478bd2559229dc5cb0a69145e1c28a3a89ff037c0df441f883e10b211bc8f1046d080e138831f0522080a27ecd3b023e4eba276c27112211376ab58622899f171c42f441f9442107a261c1e9077227c2246cc332ce1107e34993b504c90f2e236868d08c90d9e0a483950a750b4e10087b901963a0406582d30c060084271828706ce16742dd83b7116a213c42c8e1a86b3180c3df818c85a708043dc8021050e08041b3841f06b21b3c2b985e107221e447ee8f1f019639d41e587650cee0b4c823825b04de2454261940487970a1c1e543a584ee298a1acc2010f720a1c20f83670402032c010871f074a22ac45a933f109e386c1ac8e810b76580a1acc4cf06621aec1e7826d091a22ec1ac448d8bfe05241ca853b26d60a7c24644cf9b7e0d84261c39f1aed130613f9684883f0a1c1ff43a589ba0eda1b3c2872c6d0b4e3b290470cee1a5414c814b077a1e4437f42878f7e08060658e830982080406580210d9e37cc112c5730bca0ea43aa82870b063b02100c4c104021e3c11285dd07320b4c1b3841f03860e9220fc4c101960b4c1e58dbf1566213443a859b1d890f2e0658e1a86cf032c70d8367083e32e451282ea86cf032c65c86331b7d0b4e26080210d9d08962678573098208043c780cb05a6052c1dd836707260a647ee8335038608943e68c59117e24143f4436781960d9c2de8c5a86cf0edc45588b5100e213c1e58ab31b7d0b4e26182d301be0d9c2de8c13140a31221b3c36705d60edc27f8ca68987130c2de8c13189218cc61d44c386ce0bac653861b1931089671587470d660b5411293ba89831f14100c0cb09ba180c3e4820102f6130a100c0210196130c38f83b71152240c78988ab0ae608047408df3267e386c62d857114ca13045558dbf1a32045638c811484030084065871f076e22a44818f131be6032c010871f1d02032c1db88ab100e316c1008f41071219346df44c38196130c26ec5bb1d01130e06584cf05d632e2143cf13021e0a1a09cc573076e22b440195cd0e9647ac080813889830e8c2f294051e0a1464455880716210fa60f7801887971fd4624436f866a24721b3cc5f05d6304a120c3d502c904561c7814b07760cd414c952905aa54f4a9c82cf00f20dba065c5b90042032c1e28115109a21d41db86ce822b008408a80cb06ce09043dc85b9076e22ac99f8fbd14650d9e06585b900420d9c4268875076e09021b3c021022a032c1e583e90f7217fc1e18395029216e412085e10ae6182c45488ab10f24cfc1b381e90a7613042618f9704da568c16180951d32366c47644c3872a052429d81e90bfe0f0c3b2897f053e411c2468177158208ba260c39502a216e43e99603053e1aec2468ac126d51236043819d12990d9e2dc85e10ae6182c1b388b4876f17845854367909e1c5c7de8bae85870f0c3a184a284830f143674239871e3f7206bc39f06c1032e08a85b900420edc26e80cb06ce1b3c2f085730c1222ac99f87b91a0e551c71f40cb822a1ee43018115076e0fa444885e10ae616e426e8609115a200c1b384f30a2e032c15a8de48197008408a83b707d216e4448857309ba178430483670c06))) (q (ReplayFast.packedGroup 6 0x2e1df87d9032e2cb400541158c6218b43b940a3814615cc08a8015003e1f1409c81f90b7616dc27183b1064a1efc314867889c707e42dd87c50f7e38341128ebe8273045400f8015014613943df82990f8a0ce42b983870a7a04e43148f1f07e219cc3a583b719aa57344bb88aa82731efc14c83b105a61f1419c83870a7a138c1db8cd511563c6409c8c1705320ce4a9c83b1070e05249fa953d00f20fc209cccd7076e22ac99f8c8b02725aea272c115003e028c1f2c7bf1946089466b432581be0eac2f0853d03f2042c2c18a51064a0c743a591eb2d464f7a065c47f0195028e4dd86b1022a005400f87c50c0606143df882f07ca028c2bc84e481470eac76e892101462fda358c115002a007c3e287bf0d62180c0c2882f19ae1b1c4f288508d63138c41786728cf319e474543e58b7616dc1f2867985d23ab2339c5bb0b7a3062324c5bb0b6e3aa231dc5791d51139674482e91d55138e2dd85b719910f962dd85b71d150a1e1608b84810715cc0414015802a3512041c63b2705005600f81150f8a1efc64b8015010615e42be8573050e1f1400a8d9f070e180c2718da10c9213941f2836f186919262bc857d15d6204c6c587410ba61adcafc8c2c8107367c2dd85e70c16192445588a906720e1c1d8829906de4a0c61c4015850e1f143018015010615cc2bc84e3105e362a041c5bb2da2179c2dd860b11524cec6d083af1d8238cc3a581010106355a00ac5e70f8a0ce46d18bb1002a22a44c986dd1b1a20bc6ca4015a6762bac6ac83b1002919262dd96d11aad18ee4088864854716ec2db8d8c822b0ffc00fc01f1a8a045400f864904022ebc0bd87c5070e19cc03288910c7622a445588ad1206200c33c82a306de1d7a151c5731b4608941518d588cf315cc61c8225054630a2339c6030cf215cc2be857909c630d42de867307a2362c4198d6a8cf330d42de86730c1617946d046739156201cabd8ce68c931efc08a463b986a2bbc6c94115803e04546b145d9ab7208143fb4593819636fa22dc7150549007e00f811508b6149e3df8db489931ba431a4475882e587a22dc01f0d622ee21c9c603072617844db42fd85fa54ec82343a5882e13244b386e90b26210c8234191997e23cc0368982803f007c3df819087271064abc86e0860358e483e8050848730245b8865517fd071e04a800a8323007c2ff8191022a1ee4301818d038e090c7128bbd09ae028413b857314c5064619a81908487180c27187470b39071e08a801f0516090c1808573038d0c0613b8bd8838f06d416f81c72535090e00f82df038e180c14587b90f4e138c44886350ec609bc32481b5253e4a8c94d82430f061e1c950929d0e12194c33c875711d2237c2bc8728848706d416f81c72be108263798e24834f1d546f140e5a64a319200fc393022a007a03ac1712a4d007e03a87c5003d01d6720847517b1007e22d82d3034e0eb41d28527105e598403a8bd3003e2f4203ac82f2cc225e403283ad0bca24b47138a931bba388468185791326078c1c195cd29be22a445588ad0a321d4c3a786e90dda20ac99f88030d865aec31580750bb2025412140758fb205d41af8719104a0e0c13981e30a7a01d4104819f2d120a1418091cc80eb01b403a806f26e2006401680e48bb325e44eb8ddc8a4f1c7c2938bdb0b7615cc1d694df0de62f42293c71f125a389c112892d0ae60b4c2ed83910b760edcae688ab0e9622242ec8ddd1c420eec19a88c7033a04e404486730a4d04e62dd87192a52037c09c45d99e3e377223ac92d1c490e965b6892d1895069e22d860317ba314c1d284e3105e38c42bc81a6874b2f742b981a79c52069c26b83a488b705ec22d8c65125a2dc222dc17b190107d62d781f4872704541c9820108ea16f42ec8aaf075a1bcc992890d10ea178c7b383b71326116c60245d988ea1b7c49685330f8a342a23ac20108ea302c1d686f3264a243443a85e30b7a180c1db89931ece138c22dcbff1066116a23ac5bd07a222b440188ab267e201c49686df1a7e22442b987788727080408a8392828f21ac420814708ea1ff21c9ce9b0c761e842bc85731d1217641c9814b03f626ea3d0c7a10a66349231dce9b0c0618ec3d085790ae615f42718e891d320f7c72747a18bca55e45fb463b9d36180c31d85790ae615f444884e31a5a349c1ef8d0e8c770eb42de94df1c4a3a64692838700ca18ea3bcce411d7e0e149a3879b01be1c6442d82b51c1d0aae20582aa8ee315f4305475f9b423c4c6ab4747878634ec55d8771023e22f4497472583d64dc231dc5bd0de618ec1db822511560dbc6fe471189ae360a382cc3719d255dc6c246ff89ae371a378c5e5145d1b8626b8c6489b3135c744433399062724634430b984e3c4c60e423d8ebe40820e1c4d71d31045608a83c5029608f41dd833318122ee45d7878f0f720cd414c83930e76070c100830b04de2e6435d837509b221fcaf64333847a0b4c19987b90dc23514358c6b11ba91b862ec833505321cec2998e968667045411e86031ba6367c4bc839f04f2138c2f085730dc231fc78f8ea90666264a370c5bd14111b760c9856d15de35bc6c68fbb186d08f608a823d18122ee45d782d30a661ee45cc8c0b0b7e2fda11ec115047a374c6a286b10f723752358c92d1b8d08f611e8393078a052c16985d90a66) (q (ReplayFast.packedGroup 6 0x133430688ab100e4cfc0c8448d8bce2fe42468c0c8323064428b4521899a0b442cd44a1970e0f7c25044ff8342372a273d197040a462a272c2a501510116022815489c7068413e828d24c112a62548e2c837f0cac0df44a9895238fa25ec6ad0dea1f4446c44a98cfa15b2250ca9116f91236402880707f65a7a15dc2bb2b310fee99d8903111d097612e8b2087e30cac27f43e9877a0c6a1f3d20d05624c620ccc7750332411a1f2c40b02ed0f5637f8bb88727491498d854326150e1e69895771d190cf663384d716e50c065118317062a22f40dd835514d6007439b95a685e7039461a42e585e63c4a0fac5b103e90b8e2cd8f9b0e450b6e40389c12af62f1a161c9dd19710aee99e891e856b05ac0b2429b947e1e2212ec78d05c5096e7ad8c6683f3135c04f82ba82ab530c0e2868f08d5028e2f38a0c8017053c0aa40078016180c0c58007054e0f9c051419b8ae626fa09fd5bb027d001e00382d2805311dc51f400780160ffc00381f904b6002c01489bb0ae6042c12e85bb05d62a641db96d1067a22a4455859d111a4cfc78f87bf0f363aac38c819a84bb0544604825d0c923c7c7dd89c11cc22bac408819284bb0bac3df8ebe833734443da885a805307e4003815104b60a9c05187bf105e046432489c12da215e44b08bff16323a22003c6030016062c0fc825b00160a9c0518cd5191616ec0038ccd076e22a4446802907c9001e1c185bb00162e144e3847f054e028c11a87bf105e046466b86c7198e328c2f28a130a320ea445588af115a1afca6f8ec1267e207c401867f0dca001c46a86f509ae066c17282ed128e09f410381dc833704641fd8ca2805317841d983390722052414c8f1f18d6331c0cd885b00521dbc1f881ef00321d2c9aa954084b71f14301800b0315096630886fa83f709440dc889483f3002c442402985322a5400082d480170b4c15380a300520f9c00586031f9101d6b38848d097a184a014c2d300160a9c051802902f601d414681f880eb01d40cb41f98c060a9c051800b03f200a47dd84f503f620bc04280f7207a05ec1c885d30e82052c4f785ff1db60b0cad586f705b616a463d90a7095107ee417817b0e821dbc669819705861f22014c603031a0f8c301818d00160ce415380a3070e1d0414d8029070e0efc0a58299114e29e442d4029854e028c1df83870672002c14d87bf0c0600a41b281fb032e29b49bb85b483f70a741b2829b077e065c536826107d24ddc364969d2bb500a615380a300160ce41c3829b03f61efc3a0849f005204543c441fb877e065c33941f98f8a0a3400587b91c560a9c0518259207a03dc0fc81c12772263447d41f981ee20c20e8c5d5029607ea005c00b05a504a69e294d881e34584879854f229102eeb15912480c71664a8940298cc2127a005c2a70146180c00580bb00520f8c031818c81771efc44c818d02e226c2014c02902f6018e4a1873b0f9100a619a89790532052c07683bf031a0e1c3e28c6b0336216c16a941501f6000463d8a750176005c0fc877b0e56429c04784692835002e15380a3077e052c301802907c606341c8800b00c607a4299808d27ea405416787c901e23e342ff8367129a246409481390df21d8482d869c80c71fac014c2a70146180c01487910f7e063400581d1058627d403141d187221e441df80ad015e0f544d089cd14ba09748234063854e028c30180290f7e063400584a302720b0c59689bb0ae6128c15380a3077e0e440a5879106e2180c8b580630f0e3b6c12d82b5214e11a427a872325664b440e89314856b15ccb1d40638ae60e4441683d500920c048c6899a80530a9c051860300c605ec2ed87c90e765a4429986d50726180c031817b0f92176cb4886d5005214cc39d8679054e028c1df82a7014616d41c8805909c606b418e82db02b615cc3f3969301be090c2b68bfe848722b4401813e80c700a43018679031a1f14301818d054e028c1f385e10ae6018c0368243012a0ad2121c0592d26090a1c9c0ad015e06b432140298cf214f415380a30c0600a405680af02e20e4c0bd85db0f9218f4b4884a1094e0144abe4393854e028c01480950cf2180c0c683e70f8a0ad615a85730bc214f41c98242856b15cc27288ad10061784121857313ee0ad467d40298cf215cc29e82a701460efc301802902f6176c59687c90e765a4429986d509ce1e1c0d686430ae200fc2904571877e07e432c44e78e760e44271c1ad0ae219742c240298cf215cc15380a30c060634014877b06720e1c1df966729fa52141b28a5c80530a9c05186790c0615cc014406398de0edc45584e309ce27041128c80805306343e28339070e0f9c29e83bf005205e42cf80632cce53f4a4283651059018e2d185970b421e0435185a7093e263418793811ac25a7403195248cf326ec30182a70146002c0c683390bfa0efc33c87670ef61154358932d2c711ac61df95d7023a045c1f4467993aa065c4ea83bf0ce7575c08e83e987d23582314d2430a9e4c1a2c1c4cd28221c8a0fcd39d03f20992271c8072d8e138c5b844e79156201c45489030b7a559c65f8cfd1e263502161c36505320b0a272c56d1daa31b2014c029070e0efc0bd8e8f06ca1d0a271ccbf2d722e6a155c5050296174c273847705550c961f1963883f309849bc93770d260c3a09cc04b05f9) (ReplayFast.packedGroup 6 0x179405e801f06d6201c455860b0afa0c8400a80130402008c0b08bb1180a0f7c5d1426f81ca008c5b442098026008c5d940158f8a0052072c0bd02f6005605e801f002a08245598847100e0dac072884512060bca104c0e5004602f400f8d5f185616f41b5880711560f445d0401581ca008c05e801f002600546b38d971872361c2de836b16ca178c40392d91156047c4c9876b2c22363a101c02305460f446be40e5840603940098201004602f430188910d9e09bc5d783d500461c4405e801f1b1616dc3238d6281cb080c2b98023017a007c5d7871101ca183a101c013004636820b0c023017a007c5d889c31751039645a884f1566358a011c02302c209cc49685e5017a007c10180e513263a243e285490b7618340488c6481cb22a44558903100e0dac0724203817a05ec011c16104e624b405e801f0412319405e801f02c21794139892d075a264c74480130402180c011857307c9008e05e801f02c21794139892d075a264c744801304021e340a5860b0c1e16242dd8a7f1d322acc3c783990756211c692802304060eec6fe43ad916a213c5598e2484e709cc05e817b08e908261d685bd06d62d944028209147909ce0b083ad017a007c5b8827306d6574451a447582c20eb405e801f04e628d4487884f15662f621d5c0130c06189a139c6f317ed058605e801f002608041d5879713860dfc09d816108ea224438f852704e60dac1ef88071156064c4e48e5284e716ec3cb801304020ccc6348c27115622bc0508273267e1fccadc879b132e315a293c013070e31c20b0c0bd02f60582290c0131d5512a62dd801304021bc45ba832106d6233c40383df11561dc45f343e791220f9a1d5c3ab02c111d6009832119010fee009897287cf3504abb8e9c848b135c74e41618c0606340b08013040202f4301824507cb1b3c1eac7c907320742122c13b017a007c00983c701ae213474d887504890f1e0098e4082c304ec05e801f00263aac2db8e411d360dcc0b043ab80261f1475f41618bc60e7c13c816086b30f7c6b5422787f658b20c4c01317123274100836b13860c844038ccb199e22ac1ef81931965005600a8013064230e205ec013017a089c0c441f986e6283a0c4cb85017b001c1ac818903f2289c1e3889119ce02f46cf87110b3102f600a8d83017a0eaa1e3c3c71b3e16ec58c8d82878f005431983ab8f8a358a0fcc189002636820c4c35903f206242dd892d076e3a620c4c35915b607e44968813267e0b4c76e87e1099a0eac2b9818907aa3a64391837f0ff506264dc81890e450eae56d892d267622a42f386a683f30d640098dd503f216ec75f83c70f8a39020fcc3ab002607e474d43b78c0621f21accbaf027607d61748bf68277302c009c0070276004c3dc8dd30b762ee46e3834f07a106c6a5286f702921e4447284790ccd04ee293801380260d62048c5210e45004e25486cb0bfe07d41b981490f7e1e44009813b05a60cb44e183e703620b4c2dd87bf0c060edc04888ab116a167499f884f0eca16d43cd879d079e1c6435d826f02260f9429c43e7838e0f3c426887505572724744413b80261b2c2ff81f502921efc3c882d3065a270c5ff813b03631b3c28288e508f20aaa09dc1f50952004c365832d13862ffc16985bb0bfe0dcc15387bf0c0615cc1db88ab115a22d499f8803109e1e6c3ce83cf0e321aec137813b0a723e6c17181b109ea0f9c01a401389521b2c3dc85ff03ea05243df879108ea0b4c1968583002634f413f83cf109a21d40e18ec48b071ee43248d3d0c763a6413f968510c9154e1e88e9880271b3c3b188e50c6a29bc23b8479296e1a4c00944a9912207d425483478b7617841b982d3065a15cc1db93f5011a121445588b501be0d1c41a933f109e0acc3ce83cf033e1aec136822c895312a444886cb0f7217fc0fa837308ea0b4c196857327ea3a6426b8ec5115a22d4401884f0276283c6cf44a9912212a42dd82d327ea037c2b98553076d12a63dc88910bc211d47548e9909ae161223ac7b918110e9613f8c8a83eb05243c886cb0bfe0e9401081f511ca255423c805683eb1ee43df81f4874b1b2c3dc87bf0c061b3c25482d3074a2f647128e3f0b760dfc4e488ab115e4cfc434879d0d7614e41fa840508ea38521d2c6cb0f721efc36785e105a612a4153860317b2389471f8d630b760dfc4e48573115222ac43c888d267e0e943cd879d1c2a1c6435d84051f3618f404692868a73066431e815b0a723e6c2d484f52c9d12a63df86cf0f7212a20face2d138638fa011c4190e4610142668711073e57f4147837103ea160c011964e838f2ffc13f8d2c819301b404481c701910d0e4c98e2c8557052c2fd879111ca0aacb6d93a501be1c641a143a581420e9232ec0071b8e30f4abb8cee846f07a414182368cb33d6c74c464399621a14728448f891e202231ed6db2b59049601e8124878f0dcc1968a8686570dcc1958281078d184e40c80e701d631322eacc25034230fa2dac5ff0aa116c6023846485cb1d5417241578ba6055a26ec3b929f50d961b284dc8ae318dc2b845a78b86556a10cc0010431130e0a684c28b47052c4e8459f8eba1cb222dc0db08b5166e04587248b3317cc45c45978b6e1f7a15fc365057d16563c787a28b0b16dc54545718c722a3a2b6c14d140114ce0b885948323))))) (q (q (q (ReplayFast.packedGroup 6 0x4c63889c3190502262de8083933a182a037c7c500bf58dc00fc0150026080403780bd003e001c02f80830ae615f44dd85fd019636ea041c0830112007c00386ff069e183a065c2e700ae2532064c5791b91017e06485e50112020c1a7805e811301bc0bd8007003e36d2037c06f003e001c04180c9193616ec00f80070111032600f80070147004c6ea40899632371a041c01f000e2ee2037c01f000e0edc6e9405f803e001c4c98dc880570efc0ce81bb09a64a2a00fc06f0056007c0098201002a017c04485e515662114426890310ea54cc3a58083014625ac05ec0ad1659028e2f282870c1a16ec66a408980be0194009801f065a020c09d8ebf1a7e3a6c13f96851391020e02f806f002608041cc81d10105017e00f832d137617842b9805f07462acc242884d10ea3b1404481c31811022600f89bb00be2acc42688751d8a211c41a88250ae601bc1e28007002608041d581ab0112138c20c4089878a0eac1cc8b990e724ff417186bb07e1020e56c801e80bf15cc2f0801f065a004c02f8c0b1d7e0d1c52784c11a7d017e00f832d00de0f1400982010756017c76288b5109e0f3c605827f1a7d01be00f806f0bca2acc42688751326020c5ff82ab1d51020e03785e5003e2acc42688751326020c03281c7065a0dcc8148845120654cc33f884b0fe6211c41a80070026080400a86030f2e1fb41df80e517fe2c4c2ce8e8905221d3c26b86eb01921f9c06f88010566196c3e585b8810701bc2f2801f1566213443a899313763b1426c8bfe80df01bc009852113863afa037c083003e0cb40158089002a0efc03283730026080400380e500be01bc423884b109a20d43f988750c1e15e417b8e011806071c14880c90fce037c27f82b280df56d403740898026335a041c01f065a004c4dd819b0bc214840758243132501be003801306962f2a02fc01307f6302a015ca05003f017c04185e50026080400f80a30b760dfc04485730afa26ec0bd802b0d8e0b0430688ab267e1e6c38c95f9195d00ae0448573002608044dd857d01460dfc2dd801f01062c6401580bd0b3a393c191829100dd02f604180a30b7602f400f402b80be02242b98013040226ec051837f0b76007c1c580830bca0054065802b115223d4306879b0f3a13341f58722819716ec05ecb1913550226051837f138616ec00f805f0106179400982010bb6182c28c88ab115a4cfc401879b0e321c8438e8089017a26ec0bd80cb198e328c1d48ec1027e037c9a040cb8bca182c454890326761e340658143075e3d6c4f38e332aaa3c740ca8097020619fc3558146817b022402f80a3010617942dd860b11524cec4f5874502f6328a044c0a306fe16ec04185e50c1622ac99f879b0e320054009820100be146435d85db0c060cdc06989bb0242041405e95f926821c3427a80f30112055a082c05f0026080404180a3002a0cdc2dd85e50c1622a41d9895125063fe414f81fa81a7017c04180a3002a004c100837f0a321aec2dd85e50c1622ac99f879b0e3222a499d80070e8a02f4069891b0bb610147cd96db250e12c2069c0150026080402f80a3010617942dd860b11564cfc1bf85190d76246c19b879b115a200c00381a900b20cbc4b282b121fd02f64e1817b198d028e00f805f0106028c2b9889102f602f2037c06f15d502f62f287c519aa34f474c83af09ae1532037cb2900dd028e00f805f010605ec3e28cd5075e1962015c9032676176c4f38e332aaa3c7404a81010dd21d2c5968909005628c415a401f80be05ec5c28013040202f42b989bb010615e40518bff06fe16ec2be85e517ee2f8cafc8719003e1e6a05ec05f010617940098201002a028c2dd837f0c16146445586bb267e246c3cd87210e3a05ec2f285bb0c1622a44818b990d7e253c5c28bf705d65b44aaa8f1d0dde1d62051c05f0f8a3022037c3572bd657e202fc6030026017c3cb87c880bf028c02f8e3f002608041cc83ff017a07444dd405f81462f640b0889113762a141ff80831a0e0dec2f28343115a200c4578a7f002a0efc5568de31c5a38941d483230522034c2db94df1d82165c080810d020a1bbc375874f2bae068c04a847303ca01bc02f40bd810627ac2ce40a3817a05844dd80150c06062c69d80af015a028a0b0c0bd17b238fc2b98013040229fc30788ad1006259406f883081cb34ec057876b13aa05ac07e87e6817b2f6404185e514fe161471640a3805628c40cb4083817a16ec00983c7010604ec0bd83fb01461834454933b19ae383c90c8e9a81070f1c05e837f138616ec0098201002a180c09d8083119e22440bd852107f6028c30688ab115e4cfc3f9879b0f3a1c64afc84f501ca335c74d8e63013e15f42ec40e580260804afc8d17066e048463e40838b76004c0bd8cd701063a6a05ec0bd078e0fec00980e50f8a384452682910646004c10085db15d6257c409933b1d5a20d445481930c1e39942b98405112226ecac18d412bf2037c1bd896881cb004c00380150f8a0cdc07288911376350409081a900a20cbc0d090fe81cb004c2b9860f11524cec0bd8cd927063a7205ec013041e2f72011c08d12461b6c30c401f91ea089c47f4015802602f400f80230402039400a816104120c841b588910e3e201c38288ab1386064c4e483590405082601180e51869058613785bd0412) (q (ReplayFast.packedGroup 6 0x6542f682b118460ad468383770742042cb5281671026032c40387c3293234f4696948f0e82037c29b82bf14ae33ea15fc33510510ad63e381948563065415881811a0d0ac669983a117320a8e0828ec882cf308c0b38d2d0f86513469e41679846039c0b38d330f7a34fc1d785f30546523c155c7c31a790a8e0808109089a1dac67d416782ce1ef469f4167821617b40b38c2301ce0ebca478d811a790a1e073848f268d05a6084896d0b1e05a2139c62d2b8d09be87590f3026a435a12cd3b904b1096e69f8a691d050916085810f1945066e0c984d1031104f62f8816c8207117c20840cb8336032c3e18dd28197032c5dc40e58aea04f2065c0cb0336039464d817d187a05fc6da8103120e187412d40cb83361ef46ea80e5193605fc6da83a302fa30f42e48acd019637342f58a592a661eb43a8874d066206dc2c68ac70d56261a081c0e51936066c6e481031baa05fc0be8db5187a0e8c122425b8336172c2e48807267e145cb3b959f11e616a403692531b7d032e0cd87bd0336039464d80cb02fa30f2065cdd501ca326c0cd817f1b6a0e8c0658dab2b2214146e4824586621ea2065c19b064e05bc3d480cb108d043635587090ca60b2a072c10d01ca2152003c0070e61090e00384e08457001cb6a4227800e583a112c0071c15085e00395b0841f001c9ca420d800e2eb2104c007180d080e0038eb88403001c5eb41fd800e13a20fdc0070afd07960038dea838f001c72c41c3800e3aba0d5c007195906a60038cd08347001c70941a1800e38e20cdc0071ba106560038d368327001c74a4191800e36620c4c0071cf905ae0038c7882c3001c7524157800e381a0a3c0071d7504fe0038e5c8277001c72f4121800e36e2086c0070f8e3742072c007177237440c08db501ca2ee4082d33b108a3ef2081c0070f7a3742072d5991b8d032e30f8dc8819317cc1d0832702122344a07833f1d6102f605e80c90196073491d854325c9034e83c842708c5032e95385432451032697781cd255502f6938821724d9028e1d1875a8123158ca39856481130c3c13340838cbe49ba03ec7930f2a0072038c007050209dc13e8d371c7250046cc405d8bd60e8c3c681410b9202ac1fe933b120638cc4f38f1d2aaa1d442a587f900ba12fc25e406f873a0c7c00f4065800e341413e8bd680bf44c406090ca80ab0e5439989f30451008600386a8803f0dfc1e488970b1207f200ac27f0d8a01f41069546802701c4003c0070042004c00f80650bca005403780550b2633bc4ad80cb1b75015600a801f00aa017a037c0211771015644885730209007e010806f1ba5004e00a801300ca179401086551b910056010801f1879004e01080c9010616f403285e50042007c00a80130c06182c45588890402017c6e980551122089404440558b7a01942f2860b1156201c010801f0cba2e3402a8bb681134d8c06987190b4e36a2041c021003e01bc61f406581460086037802100ca0b4c0418089017a15cc38f85bd0bca03942e986b71156024430640e5a89a0dac40388ab0555032e2e985bd080a064416840bd81060084037806505a602242f2944d0b7a0dac40388ab0c1a02445ff4089811216f41b588071156154a044c5bd002615cc2bc857d06d6224438f8c0117ca20245cd85052bf220dc38c848d05521284ac88bc881070b4c03285e500de0084041837f01ca15cc38f801f0af2022405e857d18a902f62dd801f2bf21c64370939f0f35022600f8c6c8107007c63f406580de008400f801305a60194041944d011215cc448871f0a4e0f7c68b957713a50226010806f05a60194041801f0026258c2b9857d0e3e0f7c5f34083802630342b983e680cb0b4c00f80132cbe2dd464185730afa16ec1bf871f18ae57e438c965b0665008601085e5011200842f280bd00de019404185bb06fe182c45588ad267e200c3cd871901961c7c16985d3113e4d02065c0bd00de019401080830b760dfc2f2860b115622a4481851900be007c0098f1316d60bac60880cb05b60c2a065c14b0d7600541d9801f03d20e2458083711882135c35d80150c3201b40f48389050608ac1d987f7012a0afa041c01f188e089438f8083067a183a041c01f06460ea42f288a9115a4cec481880315d61eac60c874b0d2a5842010c0bd00de007c009805f078a040c2de80cb06421c7c010850507be174c28b88ab0c1e290c254406580ca16f404180bd00de01942de80cb06421c7c01085050ba6564428b96ab0311041600a889105060e244948ed48107179404140cb80263034122885280cb004c02f80bd02061794032837f0a32032c2dd860b11564cfc10083370f361c64456880303520cbc4b280df05623e6c02c90fe81cb007c5b840cb8d76007c00a860301960b4a032c06f00be040c00f833700ca17540d4832f24e1019619b8013003e080400a860300ca07a41c480cb01ca54dc36c86d3020a2a6c03c80810a660c5a082c1e907122a6c0dd89190195040e00f80131901032e58080ca81cb007c5b98c19075e096a069c78f0db6032e0658184817b007c0378c6f017a179430588ab100e0dac00f8c6d00de007c63780bd0bca182c456880301d62592065c14b077207a41c4861906e2022c14f81971586006205ec06f017a004c00f89630642224404485e31d3a270c1c340bd803e) (ReplayFast.packedGroup 6 0x9c40f181f5287a064a062c1890342004c0ab8071032a0c8c35c87b9040501c61c380ca80430f040bb864c802700840c581f500261efc0a38021035206141c581f50f7e051c06b83b1004206a41c380c503220f8c115807102020c5c0dc80510326447404f827d1cfe0654374823680e307d41c3822b004206a4062814919421ba426e81b900a244748758ee304fa01c418294170329035e01081a9075e1d2c3b58f1d2b52070a010c0f90f7e03e43dc81a1022606441c380cb073e03e410185b50476297c374816102d6031408981f5004206441c380cb01ae211441580f90eca13f44dd884b0fe621e419681930bd20284adc89ed127a091c09f82cb032a06cc18b82e727a2046c31f4113818a03e40cd811303e9066e08f82ad1a75044e1c380cb01f2066c0d0832d0bfe03140e187b90eca154410186f70476064c0b0819902260a6c09f84f529fe1354970419b82f6066a07cc0f90337004c0fa40f9828e0e1c065817b03420e8c1b08845120603e40bd81a1070e032c0fa832d0f9217741dd80c5033e1b3c08f8d3b0ed60c5c18094f1033613cc898419f818a0e1c0a3817b034207d43e480cb06e60cb41d18361108a240c42488031096207c1cc878f029617ac81495330dd21d2c0cf81b3037653c4140834f03ba44740b08227049a48741508a06833f0eec18b831302e21db20c2c2e9032503e60c893250325004e0b580130196039c1978185002652bc0d083e307b60eec0a580c5033e1b9c07c801700220a7c395819d062244744928221060e09f40f48194833f0eec06290df24020144a7888a129ee09dc83e831703e20642062c3e1031a0f840d081f5018a051c1d1833501960cac4238835104a0a043c187c90f2e53b418e8a110d76067c69d89e3012a0584a8780eb033606fc107419f87c203143e4878314220e640d08147066a032c1b9877d0f1e53b40a5831d0d9e17ac81486e92996067c17c81e90986065c93c42f9834207d4140828d044e548487e824ba9ee48520cfc3e1034203140a3833501961b3c18e83730bd6001c81440c5818a0cdc0d040c5878a062c0fa801301960dcc12583c5063a17fc251818d012a1ee43b287870aa2080c45e823b05023ef41f4861b02c2211c425828f053e175c41a87f3018a01b40b280df0566065c450819f2946287a169c3a120a2064a125c1f50026032c17f82f9060604041de831d0f721e1c3c1820304760a047de8161049621144248ffd02d64cec40185d7135e04dc06f93410a6e14d438f91750b425a942ba82d3035204fc08d840900a205dca51955c870f004c0fa436ba2ea08c2199c47109a2122a187c601061e0ccc8a44359a78a4f1a0f8c26103e20992054c07d01510d3e075856f12c907f624188eb2a0607f21a5d0af026242c21a3caa10e9247b409992008413032c073820884eb43d409890e4842f4524897813321dd083670c807b1899080610b820104ea08321a1cd8917563e6a19ed4d504610c8636c8320839b434486381cd21890cce187844122b10c862039468863f00d4b099112861f1804225843f22950c2e97a81cd255d0bde45292e685d715042a1924885c70d4cad042d38efa1eda0c4c2cb1c361f1c0c442cb83120b2c62d939705a639ec0fa81052d490b4e0c482d30596316c0c4939705c614140c485f50596316c41787c301963a041968b3913790b8e73981890596316c1718e8106f21ef411d8e8301960bac6f988d1272d0bae1658c5b03ea25e408c8cb908ce35da171c7c303110b2e0c482cb0f863a02165c1890596032c53282d38f7a3a0a165c151078a060c1698807108e0b2c4bc816f1be50b4e1658189268e526406f82db1ce50b2e73d81f503121ef43e18e831d020e8c53285c90596032c566826d04f234646bb838f009e3784af38df28597299406581f5074617245668d19071e39ec1bb83cd2abe211c3aa836f1be5082606580eb18d907d610481f50f863022160c3a32ae107d60fa8b8504120bdc16988470582189406542c185a6211c99f8807108a240c1718bd906f21e2c4a782a705822e641758b71028232fc9a3870311e607fc32986bf17ee0b2c60583a30bde0d443d587ad0e1619fc3e588dd01d21ca2160c2d3108e07d45c28209071e0b045e3817d06de2dc2160c1f5170a082416082f782fa2dc2160c2e317b20b4c423933f100e2114481820929322ffc2e58999180a3c4c16042eb83ea2e140be820885a7082416082e309022f620fac1f505d63014169863317b10b4e10482f705d630141698c0903ea0ebc185873516e10c2e0c0820885ef1f0460542eb85d60b8c5ec42f38a0a143407e42eb841217d41698c0903ea0e841b0823b108a2ffc2828f2705810b4e3e1820883eb032c10482eb0f7a0cd41698c0b0202042c602876b237e07d45d742eb978e082416082090f8630241718a5317b10b4e17182d317b10b8e3e3820885b71d04b6642d38596302c719933b108a08243e18c09066226f2165c7bd04110b063de8c0a857f513415ac2b503421f1410142b58f8e0ac63e18e3e833b06749e0801885570e3442341679a66059c64581950562341c155817d18461ef469f87c31a7a0a9c4fe8b99021b0de41d185eb06620a043d481b720521634086955e855706540be81950562341c06587bd1a7e308c53282aa856305fc0ca41679a66))) (q (ReplayFast.packedGroup 6 0x2dec2f784ed02862e8c0708c550b9202ac02e81a52676240c3678ded13ce38cc3d685f5012a12fc08086e925161fe49da888081c3001c5bd805b027e34543d380e1176a23446f68119020d038602d8153027e34540038dff02362f8206bc00701922f7c0be805b1726054c2df8ba30bde24d409f8d1507461e3462a81410b9202ac48187ad0046299433f86eb176a09ec090833115aa597442380a310be1b0c38481ff01c221ac14b83508193016c689800702a60e8c0c38847100e3ebc064405b827e3984003805b18aa05f4657837900b631540a480850256035c0fb85f31506295c0ab8dec80b705846f6805b108e001c1e281611bda21144818f130d9e187c4038f171cad058609580cb071e0de41d1836f108e4d941e6412b8256035c09f83a306c2211499d8643025608ec65783a306c2211499d837301ae001c08d86851c9504ae0958153827e3982095c007074605f452f8c5481af04fc0038be506f2035c532823b18aa2f840a9811b87460d844228903065a0f142f986331e3a04ac26f40d7976a04fc5f2837903ee0f140b080d716f617cc52b8ded02362e8c1748bde81af051c4bc8c55027e2f943d380071bda216419388470c3e035a0b0cbb5000e0f1436785eb02c22dec064814b071e04fc5f28085126a008c6f6935106de2e8c423871682c31e9c083800682af344c06593511ad9054e0be8b7a828f05f4003413f8f86001a011c32707460de452f87a9036e16341608023205104ee34287451c99046e16f8b93176a046c5e6412b82021d2c22686ce8243046c9b483cc823737b40429351029231540f48239299d041e1e28e630d9e0cc41d78ec9267621144de8107075e0a8a083c7c317c903e685f8545216103ce19783291b49039652d9324815b0bfc02480ad0389038e20796f1081903260be8c54815b53c406780ad29160bfc02481b3063a2d3434d8699061e03242fe85610a0a0f84003817d1c2a315407187a91cad038e1ce83a31bdd035e5f38bbf17c22dbc1d487a88193040418e812301b215842ef85f5035604ec0f28225281e205441e82ef0522048419c80c9034502b69ce80ad019f1ef400340ada91653dc23580ad05fe06cc080831d019e522ca7b846b015a0bfc0d98101063a25146f682e51cc5033e0e381e505ca04ea056d48b086e507418740a180a20164020846280e3074c46090a725290196083829301c6140406740238e121aac3a98980803f0a04032401589f23432009c75522ee0cfc1604007800e0f1415a878b00e2007c0ca801302ae00540d483a70286001c14880a12bfa204cae2802281431e2c038801f032a0dec0098157002a06a408483a70286001c191829103220f8c1d987bf028e328471986e91026205441e82ef25ba0d4200fc007003e008e3df8146803f004c0ab8015035204241d38143000e0f14038832305221e346508e330dd2204c40a82b5107a0dfc1778351036608fc1f68190802b00543df8006802b004c0ab814700e2001c0bd816b0282064c00a8191264a241c403883502560aa40ca871900e23c247a082030b8e007a00ac015028d007e9b18188802b001c038801302ae27ac0e183e3032617bc2fe83a90f1a05ec0b5837d02820ed41e2832305220ad415f8f0902c220142828903107e21843d681e1278a366a003c1f500e206840098157073a0d84422933b000e0b4c0d440078026055c03881a10046065413f832302a605ac00a839d06c2211c41a800703220dcc14882a70f72051c4f581c3003e058407580a0803f0e642ee878f077e052c9fe89db03a214140e09593138a03cc2cf84e4802b004c0ab80710342008c0ca827f0646054c0b5839d06c2212440180070322080c3e48015003e272c2ff81890e3205840d881c3021e02b47cd80e5027d02b6009815700e206840118323073a0d84423883506e60a4415380df0143089c1594023800e06440d080710026055c1ce83611092200c422883b06460a9c01181c3021e27ac17881470e961e442ff87b9208e080c52f89cb02d605841ca85d706ce116c134816501be04da011c007032207a41df814b0026055c0d0839d00e20a9c2fe80230142080c52f89cb0ec605ac0b08433072a175c28281b1033229140f696db29aa0daa050c7b90047064c0d080710026055c1ce8361108e20d4003819106e60c8c15381470f9217bc2d1902905821ba43a580a102d6177401180ad1422275438740ad83d20efc1cb82af0b461e3c2fe814b0da216542b6800f015a29cc3b640a1873a0c8c56382a90f760622003c07103420dcc0098157064608d406b81a90142051c0c98007131d035e038801302ae03140b440a183420284062c27903e902860fa81a1018a03e40c983c302961e4411a80710142208c0fc8845105618d411a801302ae0e7403882a70dd2496412482a503c2244c1b88203072a035a07cc0710026055c0e1810f036a25f206bc58b02d503160d0801302ae01c40ca827102d206a406b83c30bfe03140f1823506e60e7419182910f322114415883b01f2070c24e874b208e1ee4374820328c6272c00f809502c21c640bc834305123b6207cc84510560684009815700e2065413881690352035c1ce81930992518c05081f481af0684009815700e209c40f1823506e60c8c0a38799108a001c2c840c5832a062406281470342) (q (ReplayFast.packedGroup 6 0x8cc0d44073820e04fc039818d03da0a0470c8e1d18920e1413d41a9820e04fc039805903f6040c04a818d050206a47178c4d041a0e143f88bc4820f0a0402c818d03f6040c003817d00e61034083913f049e08cc8768ddb0212329a083c059031a07ec081800702fa01cc5408247049e43c40848ca7020e331a123c2330456385a039c073000d0806127816880e701640fd818d03da01cc19d913104660622039c05903f6040c0c681ed04da01ccb2c91332892089441786ce80e701640fd8103031a58d403986cf0bea1414417893307dd01ce02c807283f718740fd4073844a09b4b2880732986522c3bf828883f713bc0c6c1ed00b209b40fd8201003e07a40c684f503dd08fe0468182846f0efca96817883f7187401c819103d207b402c826d020607bc0c183bf02a61ef408d92f71e024dea0f7c66b011a59620f6c28103470ca46f1419b850203ca0afc281195104c61df85f928ad040e1368431032200e40f4813b0306056c0cd81030676017c09a80ba820709b42188039032207a409d818302b6066c0988103024e20bcb158035026a147402f80710f064352098c191007209b421881e90276060c0ad819b026202ea09dc26d077e04ec0aec179025b17e40034103834643c2052d1dd0a8646ca047d0bb036e42f2038c2811c4a027c654406783de07a40474039850209f46834035850238b2019c7b1142d009601290fc805b13ac0034025804a040c0f68453049653dc09f84990e3d009608181ed08a6497c22f92630cf6092c930925b026604d490a91ef046e00f40688863113607ec28980fb004a051c9d64025a4b600cc930813523de04cc90a80d103da040c22f92630496114c92f867b046e218c44d81fb0a2603ec0af815d007a0154a2c9489110e00641fa802d006a0b7c14c82d50cda029423f94ef05421abc012926b2dda1c1c09680708067498409a91ef0266485406881ed0206117c931824b08a6497c33d823710c6226c0fd851301f6057401e8019134a3ecc01c8033249a46ec0b88067060a4eb211bc24b005a00d40818237047e12e425b80392376499c926825f27a107b692e824b020649840f691832902497c12382a310c6226c0fd85130a3647bc0ad94fc8547092c0168035020649842818237242a12e48f491ba848f520492f8687048d07b692e81ed114246ea0f6c02d006a01b447c802d006a040c30281ed24be1164931424b805a14f44508002848f53c4926402d8206117492e845724be118493182470c9e040c230926308ae497c33d88c310ba08fc0168050848f49842a1824a82074984b20925f0206080c7b74103a4c2590492f822124c607f492e8f2b0206080c01a8491134a3ecc14d824713750a6e2fa88e4848f0a6c29e824724c10a869338243896e090a14dd41d24290a5e0ad94d68527378c0848ca885231c9c14892e30a9e4bca148c54305ed0a2611280f0814302840b5427b83860af2138c4eb28210096348802484df3f4414087dc849315148bd4191832207d2123c5432a420c6492f4241886e1a820fdc43703f508fe21b8420846f10dc20e405b8892016a119c4db00b508ae26a805a844f111c02d42258aea016a110c44300b5083e220805a840710fc02d41ff887a016a0fec43b00b507e621c805a836f112c02d41b1836e06c20b2c14902c906761dd819c83e7054430941ed888e07f20f2c35506c9078e3b385708207198c08141e1888a016a0eece2d03a3032c71f944d189d05860b09130838f51d4282841a838715ec02d41c18eba286a0dfc2330a86150491941b785d6491c2a7931e836748bc1198545259d06c6920930d0a8a4c420a6c14d0b9a16cc2fc93e8835753dc06881b5009600640d89415096617440be945b024617d40d58788836353dc0da804b01a218742368019036214bc0d98788836b187408d41b3801e1b9c0be8122836353dc9f0861d086a046a091c0d102461daca2d41ab8e7e053c212855903e601f423d85b28353016c02c84db0af6453a0c2c5590aba0bd20b4c169030905961c882cf02c9069634d804d0c81017e02f911c83470304861419f834604d40cf41a3a1c2030c857416982d209ba0cfd665229d04ae898812b2195066e86e90e1018243020ccd609278d06461408190832b469c09891ae83270c2c93b419184ee358a0c2c26f226604c486f417ba29e438409890f082d717dc236805a82d304bc09990e282c3453c09990f082b300049ea9257092223920abc41700b5054e1df93c506b2107c16e93b682770efc127952c825702fc85b41218182030c8b740238bde008a08dc46b061e016a03ac07500b5041e1fb805a820b0e4412040e185564f7206bc5d30b920e14403933f0a2e056447985a90c45016e055805b1c29032608f8d3b12ea239cb0840ab8f8e001a04bc07b26e5017628294d48017002c259405b819e398c04b805b17260e8c02e8bdf0bde1eac487884f07e5025e02e805b012e3c747a2890f013e213c48f8d0e812f032402e805b0746321c65589fb030d017606b8caf00ba001c3a58153027e016c68a83a3028617cc23380ab260a2a3415d8845108e35ac99d8903027623444f38e330f5a17d46f68095012e0404374867f251612f422693b51c9615ac27c8abe8157017402d8d0f020a1a1202ec0d70e96054c02d83a30f1a001c1e28b9317be) (ReplayFast.packedGroup 6 0x113c07c81f503121b3c26880cb1c4a18cc66140f982f6161c14f8eef06e1025600383952d9e4fd404a804b0c3a057c0bd407588d201d207bc097014102561dc839503d205244f9829f010a0dc2040c0f9000d010e00380f728b207bc0a481e907720e544bf818102fa020479781230a523cf404a945b008609ac3448247296208ca091c0070f0205240f483b9072a25fc0c0817d0c2a516c021826b0d12091c041820c8103001ca7b839503d205f40a480810f1214bc1174081877225fc184812318d60dc4040804b1042021207bc00703de05240f483b9072a25fc0c0817d062e0c443b4877b06d203dc12394b1000e187405091750a5208ce00383950ba205241198230848f001c04689190c3a182211bc0bd03b2072c91541ef800e07bc3c3822f8c3a02820f7c00703de06041ca81e902fa45d411784130cd20832117c0070a5207bc0a485d1045e08ce30b94d4845f001c0f4839522ea06040be820da96208c20f7c007029207a41dc839512fe0234106823112321da411781ef080a14a4042861705e908be07b945906d226ca0f7c00703d2023411785af03dd08be0038395011a08c42e8822f0f0a14ac05080070ba205242498486845f001c30e8344841b001c04683950ba2052400087cf22ea21dcb6d80f683f707a4a6e936a83df09c404241b5836a001a0f6c995000d079600383950ba205242fa82f309120cf20eac78702d107263c381c9004a079488e41c983aa07220f2c1cb221907468ba8f2f02d5073e06b8846838f141cafa418d835e06320c0c181000d02ce02393c8800b01840598005139d06fe93e89e6836710c40fa41a9836e448a0d0c20303c244f20cfcef31dda06dc77c4053a9ae014a0cdc5eb07464ccca99407980f20c6a0cbc1bf036503ce19880f28017005c28282f301f60e4400541958b9a53ba0c6c3532625062e89f914703fa453a0bad4a92685057e0c4823303e9044e207852d001f18b4089800f278d056e2fa81538ac204ee3bd811a82731dec0e3413386e619ba097c0cb0aaa0622094c5f5298628dc28f4121866209ea089c62f081611f2081c1390ad20bf207bc1e907724d441a440c7877207a436640958bea5af2038c0390502031c0be8c4f0502031c0c8826d012a01c471f85cf0b460e5c07b40718d76025414081910296007c71f878f0db64d440c480cb1452202c0388e24812b064404a814b003e09b478b880f1202044c08193508227031c0be80950f2e0a040e84103a98a0d6a07bc1e50f49031e0c88113003d025614081a1006a064401c81e9020617e400f826d012a054c063811f2971031e136801f0322031c02c817d05021b3c112812118960a1c6d840c7829602149a84095803e278c136801f0322040c01c85cb0f1617e4140814b0d9e04a42f480f70282172404a82d1031201ec89b84710d022014405880f0ff21aec439890109f20d6c19987030b660fd438c96da812b17240a085cb02fa1e5c3c585f90776052c26684eb031201ec89b8471100a202c3fc87f310e613e4063833329aa02541fa835b02f254c49a886e682530a04712412182ae107c8a4410385020ac207cc61d02d503de0be8c4e803f007c04bc61d000d01c64398096803f001c00f807100a1029605291e281e3019c0608073872618a42a28541247d019e03380730a8a153c8ef4073992646c2038c01f007e010401d872b00e6572c36787bd04da00e40c8826503d20bec09d807102be042c3cf407384da01cc3de801f0072064437181e90bea014401d803d154e00fc11b82650ace4ddc348877b213e060c0698ffb082501160288021a9ee010424c401f80e609b40818021003e00e40c8824f008a1df42264045849e0cec1c7831d0bea1df42b285670f0e1434213816b03d200640cb8061030608bc0f784128043040c039826d0d9e007c0c8803903d2093c02280c301ee008407890bb0252011c0974021818603e42b78021006903de345877f29b2046a022c26d00e6040c00f80450676093c71d82c902f5007e081801f049e0582033d1e123ce150c8db4021899a040c0308073003e001c136833b007206440f48021059203dc07a93352892006425385b08043172c77e85090f0e462400c401f899a040c03380610042007ca53818b02e205a2010c4cd020601cc01085cb00ce018413680390242101423283cb02d6011c3898019098e142400296d3029a55f43bb956c82431334081818d00cd041e0ad816880430084033c26d099a596408180c300e601140e790b28043041c00f84cd020601cc083826d0042066c01c808d032204840468061139a019c232964306b602be4fa818280cf01844e6808d00ce02bc9e2812f877e5102057c71313ea02ca010c4cd020601cc02281070b9a09b40c88021079600e43de808d030605d412c937a8043125c0398407099a44cc7718103008a018413680af0032053428780d90a1a43ac367854522761a2c0108772815f133408180af0306023401c4121815e060a00fd061003d041e06080c3020e048402888a1007a06545a1812f236a04d40ad91a4825f04cc097815b235106568b8813322d9048608380c3099a040c0c6819f217604cc858817100d1041e266826d020e04840819659031b51c41004121818206344508120831b2284028803d052e0652083c0c1226622848ec407380e6)))) (q (q (ReplayFast.packedGroup 6 0x6e40db854521e9023e18f808f039902460598090811f02fc0474119827e011e055804703ca060a023c1e5031207840fa8e99198606040bf81ef0e3e4c1469280cf1d320de40a88e9b08ce23446c189c10232011a0f7c18903c20794661818102fe3a6459396a483cb051c0fa808302fe06240f08c652b3e201c4238fbc83c313440fa41a7834e39020e8c2451c06042466641c5a2622b148a741bd88ee11e400e842b003105d6146880d0515056611c818282270b5c16c838f2319038e3bd956c805f00bc8a291630cc65b0c0218410805f45148ad81b722a63bfc49c8159005e156c0ba93430226038a0bac06b092205d20acd15b036e454c34f8939276a06f4059815907ad06f64dd92810a8a43da089c113081906ee8ab81b9836e45a20d7c377205106ae1dc81f0834b1414b41419f836e09d2004c0a90011016e903805b241d003ea8d840d1352021428280b30152067c2d9800f081d06860598ab4832708940ab930682b7064c0ad419980b2062e0c581a1031645040fc9148813b02740fa4195812e4ba2019c0b30b5255b435a80330ac5064e0ca81b7032506560ca820303c24bf20cad30103fa4c220c9c15b0442016c97c4163ab1a058a0c6c22b03e9053e035814f26cd05fe0c481f502fb1344712405d816601720afc14d068203da02ec0a900b9056e0ad92ff25f6083c981415b82b64c1c0ff931482b707e4113930c800f065400341318262001a0a6d6d9000d04e628f800682670a6c003412f834a001a095c14d000d04a616d8006824706ac00341159072001a083d52b000d03f629d800681c7038c00340f98c3e001a07bc44d000d03c6501800681d7185400340d1ad9a001a066d6cf000d031e9cc8006816717d400340a98b96001a04ac7c1000d020e0bf800680eb185c003406b8b9a001a034d4d9273a0992021c0070bea04e2020c0070b9a1a2412c403f8aee001a002c007029205f40f4839503020014023803f00a20104b6789f300860ee44bf81bb053e02a41b8861d273a0214352811a80870cec0938106808300fc02880050302010419d8007072a07a40a481df037605f4a58807d000205240f483b9072a25fc1188919122e19a40404041800e05f4023803f28b60e540288005030207a40a4807501e60ee44bf81bb00820c1c55b89f300d2094402182310c3a0742021d44700d60072020c369000201f418a877b00820e543348043046101d6003817d008e00fca2d839503021b3c00281e902924e741488699038a0c1c813902f0a863e6201fc00700ea060400281b901e60cec0de803f0092013402386cf072a05f40a480cf00860a4403487732aa21e4c1264075800e001401f8049030206e419d839502fa010cb674047800e00140c0839502fa011cb6794f100ea06e4024833b008501d600389f314f614340944047800e0014023804d00920bcc28f4047800e011c00281e913e601a412880fd0c7e1f0c0f24069872a07ea023c005002214340688047038a1dac00385f50ac9011e00385f50d321a6c2b54043a96205a2020d39d00e9001600380410106011c30e93f5000a031c04a8043030203cc0348f2f0166057c89840b3800e1e04b6683950c3a05a49fa96cf0bea1a94351807d082611942ac826904ca09b427b8e2d03ea0b1c7444069800e18740b59175242d011e00380950bea0104021817d008e4fdc179861d02a5011e003800501060104021818101e618740234005800e02540418041008605f41008069000a0bcc00385f50ba2052428f80b30b650016003804302fa01040418095040201a42fa813f03d217440a485ab0b5e1e5400080850a3e159410f800527d20c8411980fc818f001c067817d19ae001c0638095027e010c0c0817d27ea03cc66a8ca9000e17440a881891382032c2e28dff18e6473c66340c7800e04fc0be8cd5000e031c0c0817d2962010402183950c3a033c0f481d1045208c413686bb195222cc09740c7800e06040be94b1012a17d402080430ba2052430e80c7010a0e6c2d4847702b64fdc2b2869713be0662063c007012a17d40208043072a07a40be832103a208c43698523148210942138919275a070204ac00702fa010c09381810106010404a804303021b3c0a8810f1381025607990ea8107010c0c0833a8083010c0c08395029253dc04186cf06761cac028804101e60a4446b833b0d9e0a4408a81af05221dec05e408781e207d2041c00729ee17d404182f32902158a041c0070bea010ca7b8181072a07a40be81512d9e2624041821b00a2088c02c8041154e147c2d482af0a16095c7ec8a3f000e0cec30e89c101960c8c8de91cb0956064c25d80eb1d11020e00383952d9e05f44c494f703d20994130835d07822b5c0208567213e4ddc0c64047820e04ac0fa4043800e1f0c003804327ea0e54b678087077207a43de80830bea29ec186876b0ace29bc2138041008e103413584f125ee05aa041c0070f7a0e5402193f52d9e01b40f483b9030205f43678095010640b413681f501ee03343f787f310963ef4654937f1c81020ea70808304c5025600381810d9e0e5402193f52d9e05f404a94f700a2031c020826d043607d407c80f781960cbc07b40f9800e1874039877d095503de0c484d1019638940998cc2812b001c0a4817d03d20e541dc804327ea03dc0da8181012a) (q (ReplayFast.packedGroup 6 0x144450840715e6099401e81ad02ee07c42b3800303ae06c44c88c04809b0ecc025800100b253c402888a1080e099401e817703e2159c0cb89ba8097010402c800108c600c602082cd0061010601680588063010401888a104ca228c34783b9011101063528058806305dc020402b8322065a013d1252242150c8744025a24215048954011817a00440ec81d324aa024c9284011802208dc0e592b90a864ac2008d28d24fe150c9104001802202042038027009a0004016806b0056007406e8477095e1acca40840503b60a34012802d00d612bc35d8031080e01f402594c303be4fbca7380c303e9012ea4080ae80570044a408027009a000434d9217011e04fc00884290d36109434b86932902009c0268001005a01ac02594ef07ae006402a802b051a5574551820502cd00ae90b821d045a0b8c1458183005651b419d4055815e0e547c6404b810252040088027009a000434d9217043a10a47b0840504e6012c0a38395019a015400c80d500ea0bd202ac01703d6166c2598055296a095405b404b84e60044013804d0102520434d821d08523d842128637080a000403c80170a22012a03cd217043a00640c18407025a0bd406c80d501b61e0ca66833b077601e2040c011004e013401680a70022009c026802d01a600b40c5404d88a200a4063404b83ca0bd2013c011005a012c00080270102028c0b58497080e0a34012806b015e04bc9ce804d0d36234c38d93ef003e1b5c4a69441165a060a057c28d04025572051c02d012b114c0504081a9020202047c3dd143d0206025800103b5012e055801108a21a3440e8027000200b403586a50c8a007423b86110d661aec3578031051a012c097939d009a234c08885b304ce156490881d4809720740e44027802200b4035802700961a3448c8611147d012ea408027002200b40b5402781160044016806b2902101c2288497003e4e7410e948100020044228806b005a022c2038497003e4e742118405004e10a403a81fc804f5204000801108a201ac016808b080e125c00f939d242e023400c80270b4204b409581cd28de0302013c06b002200b40459481080e114424b801f274219d49d180190002129c9ce83d706da485c21189bb080a02340fb806d08fe16cc0ed80d901aa036c09d864b004e04fc067824103ba07d405188c505023f4416388cb2aba211c310828b0422201c99f83bf197e24da013c001071e595200fc0b3169a109c03e8a70800300440358001011e429c05884970116007c059842714e1007e04790a70162084ca5f8497002202040259175058a0ae48c084072902009c000801f005e536404a93f5019e02bc05c409595e6025405c401f811601ac2148f6103ea00644d183d3066a007c07182b68163023c8538011080e00b406e8425085202c206ec06b003a2464b7140b1811e0044040804b29024e847b09181214e4fd48ba82b9005a01ac058806329de00641f080dd030605cc0b88219036502c6853918122ea0ae4202800112f612544b882150162005c288810580ea053a058d3f5003202c41d88158816301ac05880e381b2049c09685b281634fd41e9818313ea064415b408f80220204016808f014f10a40c5408f802200b404080d303150206016806b0d1a1144332801d08ee18440588114809752040258001002200b4035816b004e101c8ba90a70fca58e4433897b00c653bca9289ff003a10a408289cd015e0a2a025c011290200b40b58027064900be00e89ad03590046017801100b20202017c0970022286407140119e7a06a401786930406025c047801100d612bc93d804b006653fa008d481276a485c93d804b002253fc05983dd29460a344a6823e811f19c492b88670c1100be04b81a900d60544017867122ea495c433903d0c1212bca92869707c6023c217801125020f8c0c1894d0515023e0de89d5030500be0a89481276a0c7c042963b036e4594106948107ea00bc35593b5063e58ec0db91170d06441c32b9217084602cc0c280a70aae1a5c25282dd011e07d2053c31f2c7606dc87a80b3220e063c88b81bb28ea0bb438080a70c0d06160598657031e06dca40847f0abe15640dd84a5217a081c33b87090f06459a0a8d481276a25ec18f92170d7600c4a55963b036e3bec0c2819f14424d0c04781511809067ea4081b71df60614a55849500d652a494486db033d06160c29280833f06dc77d806b02a21c7c059839b033d06a6a4093b5012e126c50f93b5290258e492b87cf230203440d4820da6864a040a889ba8183557418f80c103e9080e33486fc840300e40fa41a9ad2a06a496b41ff80fa101c042418b80a205aa012c18b2d6e00940ec9126831743fc89a81d7223905fe232818a81870adc0bd80c302fd06a60d4912483fb01ac03e93a1003a004423b95e4827758ec87a854522d1043e025811a806f48e497492ef25c64bc401b8242821715bc06f81370ffe4cec7a48cc7028e53f409d8290820715bc29e853f0a8a150c085810f198e020c0a394d70206014410b4103a9ae4e8c9ce8103062e310c6ef84cb1c0107ee13c8da0801f05ac007811a83f318e44c281c081c7041c0cc96c323f2038a0f7ceab19021ea472040a398ca3a6474d80a31c4907960968182837306e40f28403233507962a08248837345fc8d08543233905fe1a590ba82a3) (ReplayFast.packedGroup 6 0xa743678069093e0b84014403f819e335c1ba83c5006616742c086cf105e03c428280f701964fdc07e871900dd00ce11e8000804f0e8c013401583ea01d400a83a1078a04fc067803f1a4a3a6c48f85f3108a4cecb52816d0d9e0404019403f83ea566415d933b1a7e34f442280572cdd00560fa8143031204640678095013e17c4acc82bb08e2205c40d81671a7e1f6c3c68f45098a1d2c20a80f1007e00546964095827e0252002c3c5000a060a046c907121e0e3442789d880570e8c3d681af120e243c5a9831d109e032c4ec838c800b07d40158cc3000a325c0678cd701ca04fc66a4005805607dc11a808d000a009c2ce813f19aa2164423933f10e2211443c8903109e0de43c5839d1986271c1e28f0d116e17bc789874b0cfe1d3c37586cf105e331c2e0895318c6194c33b862b08e2078403684c5082a00fc2b384f9049e343404b8f5080db07d404c81e7028a07d404c809b07f21f5403b8332805707d41d08039108a4cecacc80cf00563a6c08489e70b3a023404e40399f7a07d2005c0ab0306028c0c080cf1c8232a401c859d014e578406f86cf00ea07d465480011c4a489c0e0809f067653dc127800a807307d40c080a51a0e04fc71f83831952033c72085f3075e1e340a1828d007200047128631047a027c828959d1c5a39fc0df8813096a1704036933f035a1f8c3ce96bb0a2a139a053cca9019e39042f983af014d02960c08ca9019e39042f983af27ea037c052808d014f16741498294814b06046b182e91c49028e0fa8181031205f4051408d82920232051c2b503ea06240c08ca9019e39042f983af0f1a050c0a485c51c4a027c105847120a21ecc7a28d631026205c683874b000a1f8c3ed80ed09f213140d38415007e1b3a04ac1f51d324c1469240939b0637f40768d24811f07ec0fa408d81da0012045c4250d1a01860d0802e800f006431f8061000d02260b78097039d021e0c680970325020604b80d6807700ec01e815c80f302a45234073805a0b42033c0a9153d00de282803680c7118c0ad4057878a00e202ac0a90a61013603582588097502c8a7404982021d2c2a280f70d9d011e0fa8a7d1bc638340868e0e808b4a04510815c80830ddc0904037825a053c02b4031827e00c40238035816600ce0e080008063003c0188095093100c605983ef02f60bcc19a811b298605ec164831e801f1e1c007809700b2046a007c0970062003c21686390001003e3c3800f281600c604b80b3006207e400040318f0e0164007402f89e2003a015ce33027a3a6a013c0cf19ad009627d856f0a4900466fe80ef1d11002e86590cf026a4302001c1a5027100060018001002200b408d817f0cc602ac351800b004a00ac0c1800300020044016811b015607d40bf86630d4601ac005802501ba022c0678a3f135a02e40f6814b025a01c41df89ff004e1b3c02b80b4804f046c51f87950a7a144406c80db0422009a012c11b02fe0a3485381c88017000c0008011005a046c51f84770f2a07d4055806b0f0e009436780b3016a1b5c0a983d9009200c400c8155051a00e400585ac804b0004055800303ea00bc9d98031051a00e4012912480630044016800300920554000811b0d464ecc055817f0cc61e1c06e802b011606740c1402f800202ac0088003005a046c0fa8a3f019e07b401789ad0172094c45e80bb004e15bc01a402f851a00e4013402b811a0372014c28d0072065a008c0110156000c00080290d9e08948a481570f0e44cc1988e248053000c008877b0002025c0bf80f12cc5004600180010369000e008812d00b2000c45094f702f20eec832836306be128c020872b0106051c0a580010516064405c802908c60144202840701f600ac17a85110ace078c3be802f070100ae8f9801d0d3a1df41a34029816a1dec01540118022016400080410052118c20280030e562284a7881f5013a049406780b917aa00c409f82770e3e362c6c180a50ade1942018d1d5235a474456581d10a8645d442b86ce805300a402c402b851600ac4dd4029859a010401494f7000602ac3c38037032252c41a3401180020044010d4f70169004602c80ab00060a2c01080010082118c20394f70ace04e4031909f002226b429140118002010402894f108c6429c008402180020104231800300a252c40c194f127ea429c142801180420e02001c041000201ac001803300220f8c0188183114253c4a7b8567027216a402284af011a0a32022c97b213e1dd414681752d120012018c0b300610046022801080630efc22a402980520452008c00300b2010400882cd006200dc256828d0d46246201bc23f051900c61f180028023000c395812500660164020800108c653c40188283214e00444dd40318002000c019872b024a010402c846329e20144203840500d61b3c146801103d245d44338b3f03064fd40b2825703ea00c423f80370206042c8bc80bf246d00ce00183dd051a00cc022c8a1026100ce020800307ba1cac00088a1008a1b3c09281f50efa01cc0338183017e02340dc40318662068a001c00300960004018804100b21caca7880511142101c132803d02ee00cc3678055009a065a019c265000201ac0598567006625340c1909f095e023485384990701015613286cf010e01360d595b28007012c000803100820ecc026805929e2))) (q (ReplayFast.packedGroup 6 0x1aec003801913aa045c3be8168800f00b403586a30f0e11440ea807100ee04742d6800705190066016803d006205a2000c005001a0044004948100ee0002005c005001a0044004800f00160064016802280332074010400b805a033c1e5817f02d60134352807d006a1e1c016806b0106052c0b88173023e1564a61800b02ea11dc02f890b01e5003e004814b010a003c0998477006e28b2007c097031a003c0a3801900b2071200cd4d7282a03ec2868090801300540a380830232002400780970032006c2068199004a014ca6b93cd005d00960e2920d103a016a00cc04300c1002608c81470106025c004801901fe141401280eb00ce057c0558160804b1e0c3ba8781024603da00cc13f02960774282805d01a201e439e872f13aa0064078401b81d238b2004c14b012e002408c814700360094911802700565ac416c402b806202b4a7b831e804f1e040154025828e046404b814b0012006c013802500571e1c0e2811300a20d7401d4025812e0092013c781004b05ac011c6e300c5006e00d8003282a1144a40803102c1006e07d89d50ef60282001d41500050026913813f00ba0024094840901ea0064078814d0efa1dec09140198a0a02a40458427003a01d400c4015828e020c627401380461dd4afc4011800a020c36785e9001a051c62781410026004471680e90b8600540c480cf005a390415a878d1e2e100440288090d76151c445846f010e009200ac4fb000a051c0418c4f028217a405a880f11ee0ad2008c00d000a051c0418c4f002204640c48471002a04fc71f40158b8e009c0a0878b00de2014405880f0ff221cc48084f909161c0c1fa871900a9004e367818d012e012a008c005028e020c62780730569003600281470106052c008813f001a033c00a8c7f190217bc0578c350036004c4e0802b0d9e00cc63680810ade032c19a80ed1846015c1468331258500ae4f189790102032a009c37919020c9c00982c10d9e1d2c0118081019600a69138000804757e41ab80f70f061e04091401b828e005409f8c7f019e32040578c35077e003c0c6801b004603240d089c1012e0c9c8984023801e051c63680810386032c4bc89c1064e065200dc083008900560a380cf08fe04fc0418023005200540a380cf010604fc0118029003600ac1dd89e3008900ae0448e0e8037172400783a30bde299400d809901961d2ca998907011a03e40b3402986ee04fc0418ebf0bde0104754801b0e960cc4160401b8bde0ddc01487410196039c19682c107460ddc00d8849100624ec0248136805306340078789012e010c02586ce8047033c0118ebf07460cc43d48ea900021cbc0e3402388fe01cc00ac3310102032c2e483770282027400a83a30bde06bc4ae801b058216343d486ef0ca6211c384825d0ced005669f8eab03de267c1ce826d011e013c707400d800a004409f8147001a062400a80691846059c4fe80cf012625e469f802319f500560c48d3d18fe015c03f95970746033c12d400d819e00140a38189001a320404a8807108e00e2006c189000a020c008813f023200ac367814702960e8c052804700da31fc4c58c3506f21714076807101964d14b2e8ad503360cc4423871d0e421af43a8807b01660194436803f00520054006406d80e2027a023c0050022020c09f811900561b3c2f480131c1a2704532804680270c9c009402b800a051c067809312f2062405183a3005631fc05c8e0c805700140a380cf12f2062405185ef074602bc03689c11aae02c4015809f077e07a435d86e904da59fc133406d800a051c0678979014602bc2e283790f1617bc1d18471054e07dc19395b518e6026c160898f108a211c4c58c350e9619fc3a786e90dd621e441d8871267e1e7436088e30c5601b426284150b4a159c4fa810102e20a3c8c9876c8147320405d8e0e8127033c04989e30126062406580a30b8a029c6408e0f073a2522053c0cb065a0dcc28285ef058229943a589c101ee31cc38c806681470cb463f8ebf0b8e039c42f409384120624065832d010231fc2678ebe810308ec6368a651d550046002814718ca001405b80a3027e024c74c80a7108e020400840a782de37f2008c3a30021024e04180a7027e02dc0a582df03ee3a6453280cb01260cd407680c505160382051c005016e0e8c05381f7029602f416f81890146252404980ca817b0e8c0c480b91bf902ee1ce80b9864e026a053c0a7016f033c74d40a7874604fc69280990b923a62043c3f5020d01163678045010d012e112853d0096021a01ec02d007a05ac08d8b4d0ab207fc0828018807b00f40874007880e07fc00380dd092e029a05acb4103e901d603a8162816709bc0fa407180e207d2058c68103e902be07281f480bf017c0fa40ab80ea0fba053c0750dad029643d81f481470d340fa409fa8be07d204eca2b03e9026e56381f481332b340fa4095ab3e07d203dd50f03e901de03a960080df44dc0fa4069a60a07d202bc27f03e900fe04c81f48053026c0fa402780f607d200ac07703e9002e03a85b2800b002c0fa8005002a322c0138187108e4cfc014813f058500a60fa8005002a322c0138187108e4cfc4228903074a330c1e294cf182e04fc0678cd519ae17bc7a695330f5a325c3a586e9007e331c11d85c101965aec1c88719051a00043188639244e) (q (ReplayFast.packedGroup 1 0x51c0418011002a00240078013001600040018007005207ca001c407005a01ac07f800301f6489c2128451002e007423b801e800f001404182b50802) (ReplayFast.packedGroup 0 0xd000a020c712800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39393 : (runProg 6 (evenMask 217) (s39393,get4 s39393 0) p39393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h56 h64 h66 h72 h76 h80 h84 h103 h108 h120 h124 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,Z6454,(R u1 Z3 1)⟩,⟨Z1107,(R (R Z4355 u56 56) u120 120),Z7227,Z1107⟩,⟨Z1735,(R Z4887 u72 72),Z1735,Z1735⟩,⟨(R Z2433 u103 103),Z5692,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z269,Z3690,Z6616,Z269⟩,⟨(R u20 Z1218 20),(R (R Z4499 u56 56) u120 120),Z7534,(R u20 Z1218 20)⟩,⟨Z1936,(R (R Z5189 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u49 Z2587 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z512,Z3879,(R Z6796 u4 4),Z512⟩,⟨Z1395,(R (R (R Z4636 u56 56) u103 103) u120 120),Z7742,Z1395⟩,⟨(R u45 Z2096 45),Z5455,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6014 u4 4),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z819 80),Z4162,Z6946,(R u80 Z819 80)⟩,⟨(R u29 Z1508 29),(R Z4777 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2297 45),(R Z5561 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6208 u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3525,Z6486,(R (R u65 Z34 65) u66 66)⟩,⟨Z1136,Z4400,Z7314,Z1136⟩,⟨Z1789,Z5097,Z1789,Z1789⟩,⟨(R u49 Z2491 49),(R Z5725 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z310,Z3737,Z6676,Z310⟩,⟨(R u93 Z1293 93),Z4530,Z7575,(R u93 Z1293 93)⟩,⟨Z1966,Z5253,Z1966,Z1966⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z5839 u56 56) u120 120),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z558,(R Z3992 u72 72),(R Z6820 u4 4),Z558⟩,⟨(R u20 Z1415 20),Z4669,(R Z7825 u108 108),(R u20 Z1415 20)⟩,⟨Z2156,(R Z5482 u103 103),Z2156,Z2156⟩,⟨Z2964,Z6064,Z2964,Z2964⟩⟩,⟨⟨(R u20 Z894 20),Z4196,(R Z7020 u108 108),(R u20 Z894 20)⟩,⟨(R u29 Z1556 29),(R Z4815 u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2318 109),(R (R Z5583 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3195 128),Z6264,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z6538,(R u65 Z118 65)⟩,⟨Z1167,Z4434,Z7364,Z1167⟩,⟨Z1824,(R Z5130 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2516 113),(R (R Z5749 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z363,Z3774,(R Z6731 u4 4),Z363⟩,⟨Z1342,Z4556,Z7634,Z1342⟩,⟨Z1996,(R Z5287 u103 103),Z1996,Z1996⟩,⟨Z2751,(R Z5954 u4 4),Z2751,Z2751⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4022 u72 72),(R (R Z6841 u4 4) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z4693 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2197,Z5508,Z2197,Z2197⟩,⟨(R u124 Z2988 124),Z6118,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4230,(R Z7088 u108 108),(R Z984 u84 84)⟩,⟨(R u93 Z1594 93),(R Z4840 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2335 45),Z5623,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3300 128),(R Z6374 u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3645,(R Z6574 u108 108),(R u65 Z221 65)⟩,⟨Z1195,Z4462,(R Z7505 u108 108),Z1195⟩,⟨Z1863,(R Z5166 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2550 113),(R (R Z5784 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3845,(R Z6756 u4 4),(R u12 Z460 12)⟩,⟨Z1368,(R (R Z4605 u56 56) u120 120),Z7697,Z1368⟩,⟨(R Z2051 u56 56),Z5422,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2783 u120 120),(R Z5986 u4 4),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z711 80),Z4123,(R (R Z6867 u4 4) u108 108),(R u80 Z711 80)⟩,⟨(R u93 Z1491 93),Z4730,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2236 u108 108),Z5537,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3030 124),Z6154,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z1042,Z4322,Z7143,Z1042⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z4861 u72 72),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2383 45),Z5658,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3341,Z6418,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,Z6462,(R u1 Z12 1)⟩,⟨Z1116,Z4364,(R Z7250 u108 108),Z1116⟩,⟨Z1752,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1752,Z1752⟩,⟨(R Z2457 u16 16),Z5700,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z282,Z3708,(R Z6634 u108 108),Z282⟩,⟨(R (R Z1251 u72 72) u120 120),Z4510,Z7540,(R (R Z1251 u72 72) u120 120)⟩,⟨Z1945,Z5216,Z1945,Z1945⟩,⟨(R u113 Z2602 113),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3883,(R Z6801 u4 4),(R u12 Z518 12)⟩,⟨Z1402,(R Z4647 u103 103),Z7770,Z1402⟩,⟨(R u109 Z2116 109),Z5462,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),(R Z6022 u4 4),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4172,Z6950,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1528 93),(R Z4783 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2301 45),Z5567,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6220,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,Z6502,(R u1 Z44 1)⟩,⟨Z1142,(R (R Z4406 u56 56) u120 120),Z7321,Z1142⟩,⟨Z1801,Z5103,Z1801,Z1801⟩,⟨(R u49 Z2502 49),(R Z5731 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z325,Z3758,Z6692,Z325⟩,⟨Z1316,Z4535,Z7580,Z1316⟩,⟨Z1971,(R (R Z5264 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2681,(R (R Z5848 u56 56) u120 120),Z2681,Z2681⟩⟩,⟨⟨(R Z562 u76 76),(R Z3999 u72 72),(R Z6826 u4 4),(R Z562 u76 76)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z4673,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2171,(R Z5487 u103 103),Z2171,Z2171⟩,⟨(R Z2970 u60 60),Z6072,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z4206,(R Z7046 u108 108),(R (R Z930 u66 66) u84 84)⟩,⟨(R u29 Z1566 29),(R Z4819 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2322 109),Z5591,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3233 u64 64),Z6274,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R Z6543 u108 108),(R u65 Z128 65)⟩,⟨Z1172,Z4442,Z7386,Z1172⟩,⟨Z1832,Z5139,Z1832,Z1832⟩,⟨(R u113 Z2521 113),(R (R Z5757 u56 56) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3799,(R Z6736 u4 4),(R Z377 u16 16)⟩,⟨Z1347,Z4583,Z7641,Z1347⟩,⟨Z2002,Z5296,Z2002,Z2002⟩,⟨(R Z2757 u56 56),(R Z5962 u4 4),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4027 u72 72),(R (R Z6849 u4 4) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),Z4702,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2204,Z5521,Z2204,Z2204⟩,⟨Z2997,Z6130,Z2997,Z2997⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4238 u56 56) u120 120),Z7095,(R u20 Z990 20)⟩,⟨(R Z1628 u64 64),(R Z4847 u72 72),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2339 45),(R (R Z5634 u56 56) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6382,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3656,Z6582,(R u65 Z233 65)⟩,⟨Z1199,Z4467,Z7509,Z1199⟩,⟨(R Z1868 u108 108),(R Z5171 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2554 113),(R Z5791 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3852,(R Z6767 u4 4),(R u12 Z472 12)⟩,⟨Z1375,Z4615,(R Z7705 u108 108),Z1375⟩,⟨(R Z2056 u56 56),Z5429,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2787,(R Z5994 u4 4),Z2787,Z2787⟩⟩,⟨⟨(R Z745 u16 16),Z4138,(R Z6872 u4 4),(R Z745 u16 16)⟩,⟨(R u93 Z1495 93),(R Z4754 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2240 u108 108),Z5542,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3034 124),Z6172,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u93 Z1070 93),Z4336,Z7165,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4868 u72 72) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2393 45),Z5666,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3375,Z6426,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z6470,(R u65 Z25 65)⟩,⟨Z1124,Z4374,Z7285,Z1124⟩,⟨(R Z1762 u66 66),Z5061,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5707,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z3719,(R Z6644 u108 108),(R (R Z295 u66 66) u72 72)⟩,⟨(R u29 Z1255 29),Z4519,Z7558,(R u29 Z1255 29)⟩,⟨Z1951,(R Z5227 u103 103),Z1951,Z1951⟩,⟨(R u113 Z2612 113),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,(R (R Z3958 u56 56) u120 120),(R Z6808 u4 4),Z531⟩,⟨Z1407,Z4656,Z7785,Z1407⟩,⟨Z2133,Z5467,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6038,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4176 u56 56) u120 120),Z6960,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R Z4802 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),Z5572,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6244,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3543,Z6510,(R u1 Z100 1)⟩,⟨Z1146,Z4418,(R Z7336 u108 108),Z1146⟩,⟨(R Z1814 u103 103),Z5109,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),Z5737,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3762,(R Z6715 u4 4),(R Z347 u72 72)⟩,⟨Z1327,(R (R Z4539 u56 56) u120 120),Z7599,Z1327⟩,⟨Z1975,Z5275,Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z5855,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4007 u72 72),(R Z6831 u4 4),(R u12 Z569 12)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z4679 u56 56) u120 120),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R Z2183 u108 108),Z5493,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2976 124),Z6080,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z934 u66 66),Z4215,Z7059,(R Z934 u66 66)⟩,⟨(R u93 Z1580 93),(R Z4824 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),(R Z5600 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3242 128),Z6352,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u72 72) u76 76) u84 84),Z3620,Z6550,(R (R (R (R Z188 u66 66) u72 72) u76 76) u84 84)⟩,⟨Z1180,Z4448,Z7492,Z1180⟩,⟨Z1847,Z5146,Z1847,Z1847⟩,⟨(R u49 Z2526 49),(R Z5766 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R Z6742 u4 4),(R u65 Z434 65)⟩,⟨Z1353,(R Z4592 u103 103),(R Z7660 u108 108),Z1353⟩,⟨Z2034,(R (R Z5303 u56 56) u120 120),Z2034,Z2034⟩,⟨Z2769,(R Z5974 u4 4),Z2769,Z2769⟩⟩,⟨⟨Z671,(R (R (R Z4034 u56 56) u72 72) u120 120),(R Z6857 u4 4),Z671⟩,⟨(R u29 Z1483 29),Z4707,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2210,Z5525,Z2210,Z2210⟩,⟨Z3016,Z6137,Z3016,Z3016⟩⟩,⟨⟨(R u20 Z996 20),Z4247,Z7109,(R u20 Z996 20)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z4851 u72 72) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2359 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,Z6402,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z251,Z3672,Z6596,Z251⟩,⟨Z1203,Z4475,(R Z7515 u108 108),Z1203⟩,⟨(R u45 Z1873 45),Z5177,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2558 113),Z5797,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z491,Z3866,(R Z6771 u4 4),Z491⟩,⟨Z1383,(R Z4623 u103 103),(R Z7714 u108 108),Z1383⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5441,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2805,(R (R Z6001 u4 4) u108 108),Z2805,Z2805⟩⟩,⟨⟨(R u80 Z755 80),Z4146,(R Z6894 u108 108),(R u80 Z755 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2247,(R Z5551 u103 103),Z2247,Z2247⟩,⟨Z3044,Z6188,Z3044,Z3044⟩⟩,⟨⟨(R u93 Z1083 93),Z4343,Z7204,(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4875 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2397 45),(R Z5672 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3393,Z6434,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,Z6478,(R u65 Z29 65)⟩,⟨Z1132,Z4388,Z7310,Z1132⟩,⟨Z1782,Z5071,Z1782,Z1782⟩,⟨(R u80 Z2476 80),Z5718,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z304,Z3726,Z6660,Z304⟩,⟨(R u93 Z1281 93),(R Z4524 u103 103),Z7570,(R u93 Z1281 93)⟩,⟨Z1960,Z5238,Z1960,Z1960⟩,⟨(R u113 Z2616 113),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z554,(R Z3982 u72 72),(R Z6813 u4 4),Z554⟩,⟨Z1411,(R (R Z4660 u56 56) u120 120),(R Z7800 u108 108),Z1411⟩,⟨Z2150,(R (R Z5477 u56 56) u120 120),Z2150,Z2150⟩,⟨Z2946,Z6054,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4186,(R Z6994 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2314 109),(R (R Z5577 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3180 u64 64),Z6252,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,Z6520,(R u1 Z104 1)⟩,⟨Z1155,Z4427,(R Z7346 u108 108),Z1155⟩,⟨Z1819,Z5114,Z1819,Z1819⟩,⟨(R u113 Z2512 113),(R (R Z5743 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3767,(R Z6723 u4 4),(R (R Z351 u72 72) u103 103)⟩,⟨Z1335,Z4548,(R Z7612 u108 108),Z1335⟩,⟨Z1984,(R (R Z5281 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2731,(R (R Z5864 u56 56) u120 120),Z2731,Z2731⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4014 u72 72),(R Z6836 u4 4),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u124 Z1452 124),Z4688,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2187,Z5501,Z2187,Z2187⟩,⟨(R u124 Z2984 124),Z6106,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z979,(R Z4223 u103 103),Z7082,Z979⟩,⟨(R u93 Z1590 93),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z5612,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6360,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84),Z3637,Z6560,(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84)⟩,⟨Z1186,(R (R Z4453 u56 56) u120 120),Z7496,Z1186⟩,⟨Z1854,Z5158,Z1854,Z1854⟩,⟨(R u49 Z2530 49),Z5774,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3824,(R Z6750 u4 4),(R u65 Z447 65)⟩,⟨Z1357,Z4600,(R Z7669 u108 108),Z1357⟩,⟨Z2041,Z5312,Z2041,Z2041⟩,⟨Z2779,(R Z5981 u4 4),Z2779,Z2779⟩⟩,⟨⟨(R Z695 u16 16),(R Z4043 u72 72),(R (R Z6863 u4 4) u108 108),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z4716 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2230,Z5530,Z2230,Z2230⟩,⟨(R Z3023 u60 60),(R Z6144 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u20 Z1004 20),Z4252,(R Z7121 u108 108),(R u20 Z1004 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2363 109),Z5653,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3333,Z6410,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z261,Z3680,Z6606,Z261⟩,⟨Z1209,Z4490,(R Z7524 u108 108),Z1209⟩,⟨(R u109 Z1906 109),(R (R Z5183 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),Z5802,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z3875,(R Z6777 u4 4),(R (R Z506 u66 66) u76 76)⟩,⟨Z1389,(R Z4630 u103 103),Z7733,Z1389⟩,⟨Z2083,Z5449,Z2083,Z2083⟩,⟨Z2831,(R Z6006 u4 4),Z2831,Z2831⟩⟩,⟨⟨Z776,Z4154,Z6921,Z776⟩,⟨(R u29 Z1504 29),(R Z4771 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2255 12),Z5557,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z3082 124),Z6198,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z1099,Z4350,(R Z7208 u108 108),Z1099⟩,⟨Z1729,(R (R Z4881 u72 72) u103 103),Z1729,Z1729⟩,⟨(R u109 Z2412 109),(R Z5681 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3403,Z6449,Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z6456,(R u1 Z4 1)⟩,⟨Z1108,(R (R Z4356 u56 56) u120 120),(R Z7231 u108 108),Z1108⟩,⟨Z1736,(R Z4888 u72 72),Z1736,Z1736⟩,⟨Z2435,(R (R Z5694 u56 56) u120 120),Z2435,Z2435⟩⟩,⟨⟨Z270,Z3691,Z6620,Z270⟩,⟨Z1229,(R (R Z4500 u56 56) u120 120),Z7535,Z1229⟩,⟨Z1937,Z5192,Z1937,Z1937⟩,⟨(R u49 Z2588 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3880,(R Z6798 u4 4),(R u12 Z513 12)⟩,⟨Z1396,(R Z4643 u103 103),(R Z7748 u108 108),Z1396⟩,⟨Z2107,(R Z5456 u103 103),Z2107,Z2107⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6016 u4 4),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4164,Z6947,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),(R Z4778 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6212,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,Z6488,(R u1 Z40 1)⟩,⟨Z1137,Z4402,Z7315,Z1137⟩,⟨Z1791,(R (R Z5098 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u49 Z2492 49),(R Z5727 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z320,Z3738,Z6680,Z320⟩,⟨(R u93 Z1299 93),Z4531,Z7576,(R u93 Z1299 93)⟩,⟨Z1967,(R (R Z5254 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u124 Z2662 124),Z5842,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z559 u76 76),(R Z3994 u72 72),(R Z6821 u4 4),(R Z559 u76 76)⟩,⟨(R u12 Z1416 12),Z4670,Z7835,(R u12 Z1416 12)⟩,⟨Z2157,(R Z5483 u103 103),Z2157,Z2157⟩,⟨Z2965,Z6066,Z2965,Z2965⟩⟩,⟨⟨Z900,Z4200,Z7029,Z900⟩,⟨(R u29 Z1557 29),(R Z4816 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2319 109),Z5586,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3198 128),(R Z6266 u108 108),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,Z6540,(R u65 Z125 65)⟩,⟨Z1169,Z4435,(R Z7370 u108 108),Z1169⟩,⟨Z1826,Z5131,Z1826,Z1826⟩,⟨(R u113 Z2517 113),Z5752,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z369,Z3793,(R Z6732 u4 4),Z369⟩,⟨Z1343,(R Z4559 u103 103),(R Z7636 u108 108),Z1343⟩,⟨Z1998,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1998,Z1998⟩,⟨Z2752,(R Z5956 u4 4),Z2752,Z2752⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4023 u72 72),(R Z6842 u4 4),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z4694 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2198,Z5512,Z2198,Z2198⟩,⟨Z2989,Z6120,Z2989,Z2989⟩⟩,⟨⟨(R Z985 u84 84),Z4231,Z7089,(R Z985 u84 84)⟩,⟨(R u93 Z1595 93),(R (R Z4841 u72 72) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2336 45),Z5624,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z6376 u108 108),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3647,(R Z6576 u108 108),(R u65 Z226 65)⟩,⟨Z1196,Z4463,Z7506,Z1196⟩,⟨(R Z1865 u108 108),(R Z5167 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2551 113),(R (R Z5785 u56 56) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3847,(R (R Z6757 u4 4) u108 108),(R u12 Z462 12)⟩,⟨Z1369,(R (R Z4606 u56 56) u120 120),(R Z7698 u108 108),Z1369⟩,⟨Z2052,(R Z5423 u103 103),Z2052,Z2052⟩,⟨(R Z2784 u120 120),(R Z5988 u4 4),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z712 80),Z4130,(R Z6869 u4 4),(R u80 Z712 80)⟩,⟨(R u93 Z1492 93),Z4731,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2237 u108 108),(R (R Z5538 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3031 124),Z6156,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u29 Z1044 29),Z4326,(R Z7145 u108 108),(R u29 Z1044 29)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2384 45),(R (R Z5659 u56 56) u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3366,Z6420,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3455,Z6464,(R u1 Z16 1)⟩,⟨Z1117,Z4366,(R Z7258 u108 108),Z1117⟩,⟨Z1755,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),Z5701,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z283,Z3710,(R Z6636 u108 108),Z283⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4511,Z7543,(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1946,(R (R Z5218 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2603 113),(R Z5821 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3884,(R Z6803 u4 4),(R u12 Z519 12)⟩,⟨Z1403,(R Z4648 u103 103),Z7774,Z1403⟩,⟨(R u109 Z2121 109),Z5463,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),(R Z6024 u4 4),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4173 u56 56) u120 120),(R Z6952 u108 108),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),(R Z4799 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2302 45),(R (R Z5568 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6224,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z6504,(R u1 Z45 1)⟩,⟨Z1143,(R (R Z4408 u56 56) u120 120),Z7326,Z1143⟩,⟨Z1811,Z5104,Z1811,Z1811⟩,⟨(R u49 Z2505 49),Z5733,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z326,Z3759,Z6696,Z326⟩,⟨Z1321,Z4536,(R Z7581 u108 108),Z1321⟩,⟨Z1972,(R Z5269 u103 103),Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R (R Z5849 u56 56) u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4002 u72 72),(R Z6827 u4 4),(R Z563 u76 76)⟩,⟨(R u20 Z1424 20),Z4675,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2172,Z5489,Z2172,Z2172⟩,⟨(R Z2972 u60 60),(R Z6074 u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z931 u84 84),Z4207,Z7054,(R Z931 u84 84)⟩,⟨(R u29 Z1567 29),(R Z4820 u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2323 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),Z6284,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R Z6544 u108 108),(R u65 Z129 65)⟩,⟨Z1173,Z4443,Z7390,Z1173⟩,⟨Z1835,(R Z5140 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2523 49),(R Z5761 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z3811,(R Z6737 u4 4),(R (R Z378 u4 4) u16 16)⟩,⟨Z1348,Z4587,Z7652,Z1348⟩,⟨Z2003,Z5297,Z2003,Z2003⟩,⟨(R Z2758 u56 56),(R Z5964 u4 4),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4031 u72 72),(R Z6850 u4 4),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1475 29),Z4703,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2205,Z5522,Z2205,Z2205⟩,⟨Z2999,Z6132,Z2999,Z2999⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4239 u56 56) u120 120),Z7096,(R u20 Z991 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4848 u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z5637,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z6384,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z244,Z3665,Z6584,Z244⟩,⟨Z1200,Z4468,Z7510,Z1200⟩,⟨(R Z1869 u108 108),Z5173,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2555 113),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3854,(R Z6768 u4 4),(R u12 Z475 12)⟩,⟨Z1376,Z4616,Z7706,Z1376⟩,⟨Z2067,Z5430,Z2067,Z2067⟩,⟨Z2801,(R Z5996 u4 4),Z2801,Z2801⟩⟩,⟨⟨(R Z746 u16 16),Z4139,(R Z6876 u4 4),(R Z746 u16 16)⟩,⟨(R u93 Z1496 93),(R Z4756 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,(R Z5543 u103 103),Z2241,Z2241⟩,⟨(R u124 Z3035 124),Z6182,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4338 u103 103),Z7174,(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4869 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2394 45),Z5667,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3382,Z6428,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z6472,(R u65 Z26 65)⟩,⟨Z1127,Z4376,Z7307,Z1127⟩,⟨(R Z1763 u66 66),Z5064,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u128 Z2469 128),Z5712,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z3722,(R Z6648 u108 108),(R (R Z296 u66 66) u72 72)⟩,⟨(R u29 Z1260 29),(R Z4521 u103 103),Z7567,(R u29 Z1260 29)⟩,⟨Z1953,Z5229,Z1953,Z1953⟩,⟨(R u113 Z2613 113),(R Z5827 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z538,(R Z3978 u72 72),(R Z6810 u4 4),Z538⟩,⟨Z1408,(R (R Z4657 u56 56) u120 120),Z7789,Z1408⟩,⟨Z2136,(R (R Z5469 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6046,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4182,Z6971,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),(R Z4803 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),(R (R Z5573 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6246,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3559,Z6512,(R u1 Z101 1)⟩,⟨Z1147,Z4420,Z7341,Z1147⟩,⟨Z1815,Z5110,Z1815,Z1815⟩,⟨(R u113 Z2509 113),Z5738,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3763,(R Z6718 u4 4),(R (R Z348 u72 72) u103 103)⟩,⟨Z1328,(R (R Z4540 u56 56) u120 120),(R Z7605 u108 108),Z1328⟩,⟨Z1976,Z5276,Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z5856,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4008 u72 72),(R (R Z6832 u4 4) u108 108),(R u12 Z575 12)⟩,⟨Z1440,(R (R Z4680 u56 56) u120 120),Z1440,Z1440⟩,⟨(R Z2184 u108 108),(R (R Z5495 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2978,Z6082,Z2978,Z2978⟩⟩,⟨⟨Z936,Z4219,Z7060,Z936⟩,⟨(R u93 Z1581 93),(R Z4825 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2328 109),Z5601,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3243 128),Z6354,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z3632,Z6552,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z1181,Z4450,Z7493,Z1181⟩,⟨Z1848,Z5147,Z1848,Z1848⟩,⟨(R u49 Z2527 49),(R Z5767 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R Z6744 u4 4),(R u65 Z440 65)⟩,⟨Z1354,Z4595,Z7662,Z1354⟩,⟨Z2035,Z5306,Z2035,Z2035⟩,⟨Z2770,(R Z5976 u4 4),Z2770,Z2770⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4035 u56 56) u72 72) u120 120),(R Z6858 u4 4),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),Z4708,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2211,Z5526,Z2211,Z2211⟩,⟨Z3017,Z6138,Z3017,Z3017⟩⟩,⟨⟨(R u20 Z998 20),Z4248,Z7110,(R u20 Z998 20)⟩,⟨(R u80 Z1638 80),(R Z4852 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2360 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3326,Z6404,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z258,Z3675,(R Z6601 u108 108),Z258⟩,⟨Z1204,Z4479,Z7516,Z1204⟩,⟨(R u45 Z1886 45),Z5178,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2574,(R (R Z5798 u56 56) u120 120),Z2574,Z2574⟩⟩,⟨⟨Z492,Z3868,(R (R Z6772 u4 4) u108 108),Z492⟩,⟨Z1384,(R Z4624 u103 103),(R Z7716 u108 108),Z1384⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5442,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2807,(R (R Z6002 u4 4) u108 108),Z2807,Z2807⟩⟩,⟨⟨(R u80 Z756 80),Z4147,Z6903,(R u80 Z756 80)⟩,⟨(R u29 Z1501 29),(R Z4766 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2249 12),Z5552,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3051,Z6190,Z3051,Z3051⟩⟩,⟨⟨(R u93 Z1088 93),Z4344,Z7205,(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4876 u72 72) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2398 45),(R (R Z5676 u56 56) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3395,Z6436,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3467,Z6480,(R u65 Z30 65)⟩,⟨Z1133,(R Z4392 u103 103),Z7311,Z1133⟩,⟨Z1783,Z5072,Z1783,Z1783⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z5721 u56 56) u120 120),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z307,Z3729,Z6664,Z307⟩,⟨(R u93 Z1286 93),Z4526,(R Z7571 u108 108),(R u93 Z1286 93)⟩,⟨Z1962,(R (R Z5243 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u113 Z2617 113),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z555,(R Z3983 u72 72),(R Z6815 u4 4),Z555⟩,⟨Z1412,Z4666,(R Z7801 u108 108),Z1412⟩,⟨Z2151,Z5479,Z2151,Z2151⟩,⟨Z2952,Z6056,Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4187,(R Z7002 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R Z4811 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z5579,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3181 u64 64),Z6254,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z6524,(R u65 Z115 65)⟩,⟨Z1158,Z4428,Z7347,Z1158⟩,⟨Z1820,Z5118,Z1820,Z1820⟩,⟨(R u113 Z2513 113),Z5745,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3769,(R (R Z6724 u4 4) u108 108),(R Z352 u103 103)⟩,⟨Z1336,Z4550,(R Z7614 u108 108),Z1336⟩,⟨Z1987,Z5283,Z1987,Z1987⟩,⟨Z2734,(R (R Z5865 u56 56) u120 120),Z2734,Z2734⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4016 u72 72),(R Z6837 u4 4),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4690,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R Z2188 u108 108),Z5502,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2985 124),Z6108,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z980,(R Z4224 u103 103),Z7083,Z980⟩,⟨(R u93 Z1591 93),(R Z4837 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2332 45),(R (R Z5613 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3294 128),Z6362,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3639,Z6570,(R u1 Z195 1)⟩,⟨Z1187,(R (R Z4454 u56 56) u120 120),Z7501,Z1187⟩,⟨Z1856,(R (R Z5161 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R (R Z5775 u56 56) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R Z6751 u4 4),(R u65 Z452 65)⟩,⟨Z1358,Z4602,(R Z7671 u108 108),Z1358⟩,⟨Z2043,Z5418,Z2043,Z2043⟩,⟨Z2780,(R Z5982 u4 4),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z708 80),(R Z4044 u72 72),(R (R Z6864 u4 4) u108 108),(R u80 Z708 80)⟩,⟨(R u93 Z1488 93),(R (R Z4718 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2232,Z5531,Z2232,Z2232⟩,⟨(R u124 Z3026 124),Z6146,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u20 Z1007 20),Z4314,Z7122,(R u20 Z1007 20)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z4857 u72 72),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2364 109),Z5654,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,Z6412,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z262,Z3684,Z6608,Z262⟩,⟨(R u20 Z1212 20),Z4494,Z7531,(R u20 Z1212 20)⟩,⟨(R u109 Z1917 109),Z5185,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2578 49),(R (R Z5803 u56 56) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z3876,(R Z6793 u4 4),(R (R Z507 u66 66) u76 76)⟩,⟨Z1390,(R Z4632 u103 103),(R Z7734 u108 108),Z1390⟩,⟨(R u45 Z2084 45),(R (R Z5450 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6008 u4 4),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z806 80),Z4156,Z6923,(R u80 Z806 80)⟩,⟨(R u29 Z1505 29),(R Z4774 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2257 12),Z5558,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6200,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z1101,Z4352,Z7209,Z1101⟩,⟨Z1730,(R (R Z4882 u72 72) u103 103),Z1730,Z1730⟩,⟨(R u109 Z2420 109),(R Z5682 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3412,Z6450,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z6458,(R u1 Z6 1)⟩,⟨Z1111,Z4362,Z7242,Z1111⟩,⟨Z1749,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1749,Z1749⟩,⟨Z2446,Z5697,Z2446,Z2446⟩⟩,⟨⟨Z272,Z3694,Z6624,Z272⟩,⟨(R (R Z1248 u72 72) u84 84),Z4506,Z7537,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1940,Z5208,Z1940,Z1940⟩,⟨(R u49 Z2589 49),Z5816,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z515 12),Z3881,(R (R Z6799 u4 4) u108 108),(R u12 Z515 12)⟩,⟨Z1400,(R Z4644 u103 103),Z7761,Z1400⟩,⟨(R u109 Z2110 109),Z5459,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),(R Z6018 u4 4),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4167,Z6948,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),(R (R (R Z4780 u56 56) u72 72) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2299 45),(R Z5564 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3093 124),Z6214,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z6496,(R u1 Z41 1)⟩,⟨Z1139,Z4404,Z7317,Z1139⟩,⟨Z1799,Z5100,Z1799,Z1799⟩,⟨(R u49 Z2496 49),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z322,Z3741,Z6682,Z322⟩,⟨Z1304,Z4532,Z7578,Z1304⟩,⟨Z1968,Z5257,Z1968,Z1968⟩,⟨(R u124 Z2668 124),(R (R Z5843 u56 56) u120 120),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z3996 u72 72),(R (R Z6822 u4 4) u108 108),(R Z560 u76 76)⟩,⟨(R u20 Z1418 20),Z4671,Z7846,(R u20 Z1418 20)⟩,⟨Z2158,(R (R (R Z5484 u56 56) u103 103) u120 120),Z2158,Z2158⟩,⟨(R Z2967 u60 60),Z6068,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z901,Z4202,Z7037,Z901⟩,⟨(R u29 Z1564 29),(R Z4817 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2320 109),Z5587,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,(R Z6268 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R Z6541 u108 108),(R u65 Z126 65)⟩,⟨Z1170,(R Z4439 u103 103),Z7375,Z1170⟩,⟨Z1829,(R (R Z5134 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2518 113),(R Z5753 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z3794,(R Z6734 u4 4),(R (R Z374 u4 4) u16 16)⟩,⟨Z1344,(R (R Z4575 u56 56) u120 120),Z7637,Z1344⟩,⟨Z1999,(R Z5291 u103 103),Z1999,Z1999⟩,⟨Z2754,(R Z5958 u4 4),Z2754,Z2754⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4024 u72 72),(R Z6843 u4 4),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1472 29),(R (R Z4695 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2199,(R (R Z5517 u56 56) u120 120),Z2199,Z2199⟩,⟨Z2990,Z6122,Z2990,Z2990⟩⟩,⟨⟨(R Z986 u84 84),Z4235,Z7092,(R Z986 u84 84)⟩,⟨Z1606,(R Z4843 u72 72),Z1606,Z1606⟩,⟨(R u45 Z2337 45),(R Z5626 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6378,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3649,Z6578,(R u65 Z227 65)⟩,⟨Z1197,Z4464,Z7507,Z1197⟩,⟨(R Z1866 u108 108),(R (R (R Z5168 u56 56) u103 103) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2552 113),Z5788,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3848,(R Z6758 u4 4),(R u12 Z463 12)⟩,⟨Z1370,(R (R Z4607 u56 56) u120 120),Z7699,Z1370⟩,⟨(R Z2053 u56 56),Z5426,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2785,(R Z5990 u4 4),Z2785,Z2785⟩⟩,⟨⟨Z722,Z4132,(R Z6870 u4 4),Z722⟩,⟨(R u93 Z1493 93),Z4732,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2238 u108 108),Z5540,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3032 124),Z6164,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u29 Z1050 29),Z4327,(R Z7154 u108 108),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4866 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2385 45),Z5661,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3372,(R Z6422 u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R Z6466 u108 108),(R u1 Z18 1)⟩,⟨Z1119,Z4367,(R Z7265 u108 108),Z1119⟩,⟨(R Z1760 u66 66),(R Z4903 u72 72),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5703 u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z293,Z3716,(R Z6638 u108 108),Z293⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4512,(R Z7546 u108 108),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1948,Z5225,Z1948,Z1948⟩,⟨(R u113 Z2604 113),(R Z5822 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z520 12),Z3885,(R Z6806 u4 4),(R u12 Z520 12)⟩,⟨Z1404,Z4652,(R Z7776 u108 108),Z1404⟩,⟨(R u109 Z2122 109),Z5464,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6030,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4174 u56 56) u120 120),Z6953,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1530 93),(R Z4800 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),Z5570,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6238,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R Z6506 u108 108),Z88⟩,⟨Z1144,Z4414,Z7332,Z1144⟩,⟨(R Z1812 u103 103),Z5105,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),(R (R Z5734 u56 56) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z340,Z3760,(R Z6713 u4 4),Z340⟩,⟨Z1322,(R (R Z4537 u56 56) u120 120),Z7582,Z1322⟩,⟨Z1973,Z5272,Z1973,Z1973⟩,⟨(R u49 Z2693 49),Z5852,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z564,(R Z4003 u72 72),(R Z6829 u4 4),Z564⟩,⟨(R u12 Z1425 12),Z4676,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2180,(R (R Z5490 u56 56) u120 120),Z2180,Z2180⟩,⟨(R u124 Z2973 124),(R Z6076 u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z4210,Z7056,(R (R Z932 u66 66) u84 84)⟩,⟨(R u29 Z1568 29),(R Z4821 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2324 109),Z5597,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),Z6288,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z6546,(R u65 Z130 65)⟩,⟨Z1175,Z4444,Z7489,Z1175⟩,⟨(R Z1840 u4 4),Z5141,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u49 Z2524 49),(R Z5762 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z3813,(R Z6740 u4 4),(R (R Z379 u4 4) u16 16)⟩,⟨Z1349,(R Z4590 u103 103),(R Z7653 u108 108),Z1349⟩,⟨Z2030,(R (R Z5299 u56 56) u120 120),Z2030,Z2030⟩,⟨(R Z2760 u56 56),(R Z5966 u4 4),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4032 u72 72),(R Z6853 u4 4),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),Z4704,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2206,Z5523,Z2206,Z2206⟩,⟨Z3011,Z6134,Z3011,Z3011⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4240 u56 56) u120 120),(R Z7100 u108 108),(R u20 Z993 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z4849 u72 72),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z5639 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z6386,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z247,Z3668,Z6588,Z247⟩,⟨Z1201,Z4470,Z7513,Z1201⟩,⟨(R Z1870 u108 108),(R (R Z5174 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2556 113),(R Z5794 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z478,Z3855,(R Z6769 u4 4),Z478⟩,⟨Z1380,Z4619,Z7707,Z1380⟩,⟨(R (R Z2077 u103 103) u120 120),Z5434,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2802,(R Z5998 u4 4),Z2802,Z2802⟩⟩,⟨⟨(R Z747 u16 16),Z4142,Z6885,(R Z747 u16 16)⟩,⟨(R u93 Z1497 93),(R Z4757 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2243,(R (R Z5547 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3037,Z6184,Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4340 u103 103),Z7176,(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),(R (R Z5668 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3385,Z6430,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z6474,(R u65 Z27 65)⟩,⟨Z1128,Z4378,Z7308,Z1128⟩,⟨Z1765,Z5066,Z1765,Z1765⟩,⟨(R u80 Z2470 80),(R (R Z5713 u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z300,Z3724,Z6654,Z300⟩,⟨(R u29 Z1266 29),(R Z4522 u103 103),Z7568,(R u29 Z1266 29)⟩,⟨Z1956,Z5230,Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z550,(R Z3979 u72 72),(R (R Z6811 u4 4) u108 108),Z550⟩,⟨Z1409,(R (R Z4658 u56 56) u120 120),(R Z7797 u108 108),Z1409⟩,⟨Z2139,Z5471,Z2139,Z2139⟩,⟨(R u113 Z2939 113),Z6048,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4183,Z6974,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R Z4804 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2312 45),Z5575,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6248,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,Z6514,(R u1 Z102 1)⟩,⟨Z1148,Z4422,Z7344,Z1148⟩,⟨(R Z1817 u103 103),(R (R Z5111 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z5739 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3764,(R Z6719 u4 4),(R (R Z349 u72 72) u103 103)⟩,⟨Z1329,Z4546,Z7606,Z1329⟩,⟨Z1980,(R Z5277 u103 103),Z1980,Z1980⟩,⟨(R u113 Z2719 113),(R (R Z5858 u56 56) u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4009 u72 72),(R Z6833 u4 4),(R u12 Z581 12)⟩,⟨(R u124 Z1443 124),Z4686,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2185 u108 108),Z5498,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2979,Z6084,Z2979,Z2979⟩⟩,⟨⟨(R u20 Z941 20),Z4220,(R Z7061 u108 108),(R u20 Z941 20)⟩,⟨(R u93 Z1582 93),(R Z4828 u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2329,(R (R Z5604 u56 56) u120 120),Z2329,Z2329⟩,⟨(R u128 Z3246 128),Z6356,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z3633,Z6554,(R (R (R Z190 u66 66) u72 72) u84 84)⟩,⟨Z1182,Z4451,(R Z7494 u108 108),Z1182⟩,⟨Z1850,(R (R Z5153 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z5768,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R Z6745 u4 4),(R u65 Z441 65)⟩,⟨Z1355,Z4596,Z7663,Z1355⟩,⟨Z2037,(R (R Z5308 u56 56) u120 120),Z2037,Z2037⟩,⟨Z2777,(R Z5978 u4 4),Z2777,Z2777⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4036 u56 56) u72 72) u120 120),(R Z6860 u4 4),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z4714 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2212,Z5527,Z2212,Z2212⟩,⟨Z3018,Z6140,Z3018,Z3018⟩⟩,⟨⟨(R u20 Z1000 20),Z4250,(R Z7111 u108 108),(R u20 Z1000 20)⟩,⟨(R u128 Z1639 128),(R Z4853 u72 72),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2361 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3327,Z6406,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z259,Z3677,(R Z6602 u108 108),Z259⟩,⟨(R u20 Z1206 20),Z4486,Z7517,(R u20 Z1206 20)⟩,⟨Z1894,(R (R Z5179 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2575,Z5800,Z2575,Z2575⟩⟩,⟨⟨Z495,Z3873,(R Z6773 u4 4),Z495⟩,⟨Z1385,(R Z4627 u103 103),Z7719,Z1385⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5445,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2810 u56 56),(R (R Z6003 u4 4) u108 108),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u80 Z758 80),Z4148,Z6918,(R u80 Z758 80)⟩,⟨(R u29 Z1502 29),(R Z4767 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u12 Z2251 12),Z5553,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6192,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z1091,Z4346,Z7206,Z1091⟩,⟨Z1712,(R (R Z4877 u72 72) u103 103),Z1712,Z1712⟩,⟨(R u109 Z2409 109),Z5678,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3397,Z6440,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3506,Z6482,(R u65 Z31 65)⟩,⟨Z1134,Z4394,Z7312,Z1134⟩,⟨Z1786,Z5090,Z1786,Z1786⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5723,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z308,Z3733,Z6668,Z308⟩,⟨(R u93 Z1287 93),Z4527,Z7572,(R u93 Z1287 93)⟩,⟨Z1963,Z5246,Z1963,Z1963⟩,⟨Z2626,(R Z5837 u103 103),Z2626,Z2626⟩⟩,⟨⟨Z556,(R Z3984 u72 72),(R Z6818 u4 4),Z556⟩,⟨Z1413,Z4667,Z7810,Z1413⟩,⟨Z2152,Z5480,Z2152,Z2152⟩,⟨Z2953,Z6058,Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4194,Z7007,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),(R Z4812 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2316 109),Z5580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3182 u64 64),Z6256,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z6534,(R u65 Z116 65)⟩,⟨Z1160,Z4430,Z7351,Z1160⟩,⟨Z1821,(R (R Z5123 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2514 113),Z5746,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z356,Z3771,(R Z6725 u4 4),Z356⟩,⟨Z1337,Z4551,Z7625,Z1337⟩,⟨Z1989,Z5284,Z1989,Z1989⟩,⟨Z2742,Z5868,Z2742,Z2742⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R Z4019 u72 72) u103 103),(R Z6839 u4 4),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 Z1468 29),Z4691,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2189,(R (R Z5504 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u124 Z2986 124),Z6114,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z981,Z4226,Z7084,Z981⟩,⟨(R u93 Z1592 93),(R Z4838 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2333 45),(R Z5617 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6366,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3642,Z6572,(R u1 Z207 1)⟩,⟨Z1190,(R (R Z4455 u56 56) u120 120),Z7502,Z1190⟩,⟨Z1857,Z5163,Z1857,Z1857⟩,⟨(R u49 Z2532 49),(R (R Z5779 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3842,(R Z6752 u4 4),Z455⟩,⟨Z1359,Z4603,Z7680,Z1359⟩,⟨Z2045,Z5419,Z2045,Z2045⟩,⟨(R Z2781 u120 120),(R Z5983 u4 4),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4046 u72 72),(R (R Z6865 u4 4) u108 108),(R u80 Z709 80)⟩,⟨(R u93 Z1489 93),(R (R Z4719 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2233,Z5533,Z2233,Z2233⟩,⟨(R u124 Z3028 124),Z6148,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),Z4316,Z7137,(R u20 (R Z1010 u4 4) 20)⟩,⟨(R u80 Z1649 80),(R Z4858 u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2365 109),(R Z5655 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3337,Z6414,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z263,Z3688,Z6610,Z263⟩,⟨(R u20 Z1213 20),(R (R Z4497 u56 56) u120 120),(R Z7532 u108 108),(R u20 Z1213 20)⟩,⟨(R Z1920 u103 103),Z5186,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z3877,(R Z6794 u4 4),(R (R Z509 u66 66) u76 76)⟩,⟨Z1391,(R (R (R Z4634 u56 56) u103 103) u120 120),Z7735,Z1391⟩,⟨(R u45 Z2090 45),Z5452,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2835 u120 120),(R Z6010 u4 4),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4158 u103 103),(R Z6925 u108 108),(R u80 Z807 80)⟩,⟨(R u29 Z1506 29),(R Z4775 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u12 Z2260 12),(R Z5559 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6204,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z1102,(R (R Z4353 u56 56) u120 120),Z7210,Z1102⟩,⟨Z1733,(R Z4883 u72 72),Z1733,Z1733⟩,⟨(R u109 Z2421 109),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3427,Z6451,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z6460,(R u1 Z7 1)⟩,⟨Z1114,Z4363,Z7249,Z1114⟩,⟨Z1750,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1750,Z1750⟩,⟨(R Z2456 u64 64),(R (R Z5698 u56 56) u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z281,Z3703,(R Z6632 u108 108),Z281⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4507,(R Z7539 u108 108),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1943,Z5212,Z1943,Z1943⟩,⟨(R u49 Z2591 49),(R Z5817 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z516 12),Z3882,(R Z6800 u4 4),(R u12 Z516 12)⟩,⟨Z1401,(R Z4646 u103 103),(R Z7769 u108 108),Z1401⟩,⟨(R u109 Z2115 109),(R (R Z5460 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,(R Z6020 u4 4),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4171,Z6949,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1527 93),(R Z4782 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2300 45),(R Z5565 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6216,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z6500,(R u1 Z42 1)⟩,⟨Z1140,(R (R Z4405 u56 56) u120 120),Z7320,Z1140⟩,⟨Z1800,Z5101,Z1800,Z1800⟩,⟨(R u49 Z2497 49),(R Z5730 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z323,Z3756,Z6684,Z323⟩,⟨Z1307,Z4534,Z7579,Z1307⟩,⟨Z1969,Z5259,Z1969,Z1969⟩,⟨(R (R Z2677 u84 84) u120 120),Z5845,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z561 u76 76),(R Z3998 u72 72),(R Z6823 u4 4),(R Z561 u76 76)⟩,⟨(R u12 Z1419 12),Z4672,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2159,(R Z5486 u103 103),Z2159,Z2159⟩,⟨(R Z2969 u60 60),Z6070,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z927,Z4203,Z7042,Z927⟩,⟨(R u29 Z1565 29),(R (R Z4818 u72 72) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),Z5589,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,Z6272,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z6542 u108 108),(R u65 Z127 65)⟩,⟨Z1171,(R Z4440 u103 103),(R Z7377 u108 108),Z1171⟩,⟨Z1830,Z5136,Z1830,Z1830⟩,⟨(R u113 Z2519 113),Z5754,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z3795,(R Z6735 u4 4),(R (R Z375 u4 4) u16 16)⟩,⟨Z1345,(R (R Z4576 u56 56) u120 120),Z7640,Z1345⟩,⟨Z2001,(R (R Z5294 u56 56) u120 120),Z2001,Z2001⟩,⟨(R Z2755 u56 56),(R Z5960 u4 4),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4026 u72 72),(R Z6848 u4 4),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),(R (R Z4696 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2203,Z5519,Z2203,Z2203⟩,⟨Z2991,Z6124,Z2991,Z2991⟩⟩,⟨⟨Z988,(R (R Z4237 u56 56) u120 120),Z7093,Z988⟩,⟨(R Z1627 u16 16),(R (R (R Z4845 u56 56) u72 72) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2338 45),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6380,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3651,Z6580,(R u65 Z232 65)⟩,⟨Z1198,Z4466,Z7508,Z1198⟩,⟨Z1867,(R Z5170 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z5789 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3850,(R Z6761 u4 4),(R u12 Z471 12)⟩,⟨Z1374,(R (R Z4608 u56 56) u120 120),Z7703,Z1374⟩,⟨(R Z2055 u56 56),(R (R Z5427 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2786 u120 120),(R Z5992 u4 4),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z724,Z4134,(R Z6871 u4 4),Z724⟩,⟨(R u93 Z1494 93),(R Z4753 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2239 u108 108),Z5541,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3033 124),Z6170,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z1065,Z4334,(R Z7156 u108 108),Z1065⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4867 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),Z5662,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3373,(R Z6424 u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z6468 u108 108),(R u65 Z24 65)⟩,⟨Z1122,Z4370,Z7266,Z1122⟩,⟨(R Z1761 u66 66),Z5060,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5704 u56 56) u120 120),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z3718,(R Z6640 u108 108),(R (R Z294 u66 66) u72 72)⟩,⟨Z1254,Z4515,(R Z7547 u108 108),Z1254⟩,⟨Z1949,Z5226,Z1949,Z1949⟩,⟨(R u113 Z2605 113),(R Z5823 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3886,(R Z6807 u4 4),(R u12 Z522 12)⟩,⟨Z1406,Z4655,(R Z7778 u108 108),Z1406⟩,⟨(R u109 Z2128 109),(R Z5465 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6036,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4175 u56 56) u120 120),Z6956,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R Z4801 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2304 45),Z5571,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6242,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3542,(R Z6508 u108 108),(R u1 Z99 1)⟩,⟨Z1145,Z4415,Z7334,Z1145⟩,⟨(R Z1813 u103 103),Z5106,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),Z5736,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z343,Z3761,(R Z6714 u4 4),Z343⟩,⟨Z1323,(R (R Z4538 u56 56) u120 120),Z7584,Z1323⟩,⟨Z1974,(R (R Z5273 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u113 Z2708 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4006 u72 72),(R Z6830 u4 4),(R u12 Z568 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z4677 u56 56) u120 120),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2182,Z5492,Z2182,Z2182⟩,⟨(R u124 Z2975 124),Z6078,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z4211,Z7057,(R (R Z933 u66 66) u84 84)⟩,⟨(R u29 Z1569 29),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2325 109),Z5599,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,Z6350,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z139,Z3619,Z6548,Z139⟩,⟨Z1179,Z4446,Z7490,Z1179⟩,⟨Z1845,(R (R Z5144 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2525 49),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z429,Z3814,(R (R Z6741 u4 4) u108 108),Z429⟩,⟨Z1350,(R Z4591 u103 103),Z7658,Z1350⟩,⟨Z2032,Z5302,Z2032,Z2032⟩,⟨Z2768,(R Z5968 u4 4),Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4033 u56 56) u72 72) u120 120),(R (R Z6856 u4 4) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z4706,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2209,(R Z5524 u103 103),Z2209,Z2209⟩,⟨Z3012,Z6136,Z3012,Z3012⟩⟩,⟨⟨(R u20 Z994 20),Z4246,Z7107,(R u20 Z994 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z4850 u72 72),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),Z5642,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z6388,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z250,Z3671,Z6592,Z250⟩,⟨(R u20 Z1202 20),Z4471,Z7514,(R u20 Z1202 20)⟩,⟨Z1871,Z5176,Z1871,Z1871⟩,⟨(R u113 Z2557 113),(R Z5795 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z484,Z3861,(R Z6770 u4 4),Z484⟩,⟨Z1381,Z4620,(R Z7712 u108 108),Z1381⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5439 u56 56) u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2804,(R Z6000 u4 4),Z2804,Z2804⟩⟩,⟨⟨(R Z748 u16 16),Z4143,Z6890,(R Z748 u16 16)⟩,⟨(R u93 Z1498 93),(R Z4758 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u12 Z2246 12),Z5549,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3042,Z6186,Z3042,Z3042⟩⟩,⟨⟨(R u93 Z1082 93),Z4342,Z7203,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4874 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2396 45),Z5671,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3392,Z6432,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,Z6476,(R u65 Z28 65)⟩,⟨Z1131,Z4386,Z7309,Z1131⟩,⟨Z1770,(R (R Z5069 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5717 u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z302,Z3725,Z6656,Z302⟩,⟨Z1278,(R Z4523 u103 103),Z7569,Z1278⟩,⟨Z1957,(R (R Z5231 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u113 Z2615 113),(R Z5830 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z551,(R Z3980 u72 72),(R Z6812 u4 4),Z551⟩,⟨Z1410,(R (R Z4659 u56 56) u120 120),(R Z7799 u108 108),Z1410⟩,⟨Z2144,Z5472,Z2144,Z2144⟩,⟨Z2942,Z6050,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4184,(R Z6975 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z4805 u72 72) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2313 109),Z5576,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z6250,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z6516,(R u1 Z103 1)⟩,⟨Z1154,Z4426,Z7345,Z1154⟩,⟨Z1818,Z5113,Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z5742,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3765,(R Z6720 u4 4),(R (R Z350 u72 72) u103 103)⟩,⟨Z1330,Z4547,Z7607,Z1330⟩,⟨Z1983,Z5278,Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4012 u72 72),(R Z6835 u4 4),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u124 Z1446 124),Z4687,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2186 u108 108),(R (R Z5499 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2983 124),Z6096,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z962,(R Z4222 u103 103),Z7066,Z962⟩,⟨(R u93 Z1583 93),(R Z4831 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2330 45),Z5606,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z6358,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z3635,Z6556,(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1183,Z4452,Z7495,Z1183⟩,⟨Z1851,Z5156,Z1851,Z1851⟩,⟨(R u49 Z2529 49),(R (R Z5770 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R Z6748 u4 4),(R u65 Z446 65)⟩,⟨Z1356,Z4599,(R Z7667 u108 108),Z1356⟩,⟨Z2039,(R (R Z5309 u56 56) u120 120),Z2039,Z2039⟩,⟨Z2778,(R Z5980 u4 4),Z2778,Z2778⟩⟩,⟨⟨(R Z694 u16 16),(R Z4042 u72 72),(R Z6861 u4 4),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z4715 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,(R (R Z5528 u56 56) u120 120),Z2229,Z2229⟩,⟨(R Z3020 u60 60),(R Z6142 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u20 Z1002 20),Z4251,Z7112,(R u20 Z1002 20)⟩,⟨(R u80 Z1640 80),(R Z4854 u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2362 109),Z5652,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3331,Z6408,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z260,Z3679,(R Z6604 u108 108),Z260⟩,⟨(R u20 Z1207 20),Z4487,Z7518,(R u20 Z1207 20)⟩,⟨(R u109 Z1905 109),Z5182,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),Z5801,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z504,Z3874,(R Z6774 u4 4),Z504⟩,⟨Z1388,(R Z4628 u103 103),Z7725,Z1388⟩,⟨(R (R Z2082 u72 72) u120 120),Z5448,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2828,(R (R Z6004 u4 4) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z759 80),Z4151,Z6920,(R u80 Z759 80)⟩,⟨(R u29 Z1503 29),(R Z4769 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2253,(R (R Z5555 u56 56) u120 120),Z2253,Z2253⟩,⟨(R u124 Z3080 124),Z6196,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1095,Z4348,Z7207,Z1095⟩,⟨Z1723,(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),Z1723,Z1723⟩,⟨(R u109 Z2411 109),Z5679,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3399,Z6444,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3512,Z6484,(R u65 Z32 65)⟩,⟨Z1135,Z4398,(R Z7313 u108 108),Z1135⟩,⟨Z1788,Z5091,Z1788,Z1788⟩,⟨(R u49 Z2490 49),Z5724,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z309,Z3735,Z6674,Z309⟩,⟨(R u93 Z1292 93),Z4528,Z7573,(R u93 Z1292 93)⟩,⟨Z1964,Z5252,Z1964,Z1964⟩,⟨Z2628,Z5838,Z2628,Z2628⟩⟩,⟨⟨Z557,(R Z3990 u72 72),(R Z6819 u4 4),Z557⟩,⟨Z1414,Z4668,(R Z7821 u108 108),Z1414⟩,⟨Z2153,(R Z5481 u103 103),Z2153,Z2153⟩,⟨Z2963,Z6062,Z2963,Z2963⟩⟩,⟨⟨Z883,Z4195,(R Z7009 u108 108),Z883⟩,⟨(R u29 Z1555 29),(R Z4814 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),(R (R Z5582 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3183,Z6260,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z6536,(R u65 Z117 65)⟩,⟨Z1161,Z4431,Z7362,Z1161⟩,⟨Z1823,Z5125,Z1823,Z1823⟩,⟨(R u113 Z2515 113),(R (R Z5748 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,Z3773,(R Z6729 u4 4),Z357⟩,⟨Z1341,Z4552,Z7633,Z1341⟩,⟨Z1993,(R Z5286 u103 103),Z1993,Z1993⟩,⟨Z2743,(R (R Z5871 u56 56) u120 120),Z2743,Z2743⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R Z4020 u72 72) u103 103),(R Z6840 u4 4),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u29 Z1469 29),Z4692,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2196,(R (R Z5505 u56 56) u120 120),Z2196,Z2196⟩,⟨(R u124 Z2987 124),Z6116,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4227,Z7086,(R Z983 u84 84)⟩,⟨(R u93 Z1593 93),(R Z4839 u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2334 45),(R (R Z5621 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6368,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨Z218,Z3644,(R Z6573 u108 108),Z218⟩,⟨Z1193,(R (R Z4456 u56 56) u120 120),Z7503,Z1193⟩,⟨Z1860,Z5164,Z1860,Z1860⟩,⟨(R u113 Z2549 113),Z5782,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3843,(R Z6753 u4 4),Z459⟩,⟨Z1360,Z4604,(R Z7690 u108 108),Z1360⟩,⟨Z2048,Z5420,Z2048,Z2048⟩,⟨(R Z2782 u120 120),(R Z5984 u4 4),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4047 u72 72),(R (R Z6866 u4 4) u108 108),(R u80 Z710 80)⟩,⟨(R u93 Z1490 93),(R (R Z4720 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2235,(R Z5534 u103 103),Z2235,Z2235⟩,⟨(R u124 Z3029 124),Z6150,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z4318,(R Z7138 u108 108),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u128 Z1650 128),(R (R Z4860 u72 72) u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2382,Z5656,Z2382,Z2382⟩,⟨Z3339,Z6416,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z267,Z3689,Z6612,Z267⟩,⟨Z1215,(R (R Z4498 u56 56) u120 120),Z7533,Z1215⟩,⟨Z1924,(R (R Z5188 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u49 Z2586 49),Z5809,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z3878,(R Z6795 u4 4),(R (R Z511 u66 66) u76 76)⟩,⟨Z1394,(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z7741 u108 108),Z1394⟩,⟨(R u45 Z2095 45),Z5453,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6012 u4 4),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4159 u103 103),Z6930,(R u80 Z813 80)⟩,⟨(R u29 Z1507 29),(R (R Z4776 u72 72) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2263 u60 60),(R Z5560 u103 103),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3087 124),(R Z6206 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1105,(R (R Z4354 u56 56) u120 120),Z7216,Z1105⟩,⟨Z1734,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1734,Z1734⟩,⟨(R u109 Z2424 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3432,Z6452,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39393 ok39393)
