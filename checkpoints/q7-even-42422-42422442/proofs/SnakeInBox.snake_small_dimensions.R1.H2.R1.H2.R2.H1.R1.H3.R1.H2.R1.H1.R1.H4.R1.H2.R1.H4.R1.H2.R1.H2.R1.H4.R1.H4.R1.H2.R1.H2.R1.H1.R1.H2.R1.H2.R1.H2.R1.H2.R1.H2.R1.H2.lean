import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s25795 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 1135019264605519900) (lf 1368227) (lf 1368227)) (node (lf 13758931077) (lf 7674638242969750470664) (lf 13758931077) (lf 13758931077)) (lf 7852597349)) (node (node (lf 83572078723204) (lf 98966985670684) (lf 83572078723204) (lf 83572078723204)) (node (lf 8707709974640019669132) (lf 123158993305676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1153049057351761932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135037413527748780)) (node (node (lf 14161207443) (lf 105564055650368) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 1107970729612066824) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587159) (lf 1153022669743390742) (lf 48934106587159) (lf 48934106587159)) (lf 1693418338862825560)) (node (node (lf 5972893717) (lf 9298023787849274884120) (lf 5972893717) (lf 5972893717)) (node (lf 1466539) (lf 1071953478740197424) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 8781623053369664536624) (lf 1810525) (lf 1810525)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 123155906297886) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077639) (lf 9076842994153359736840) (lf 15638077639) (lf 15638077639)) (lf 16443547813)) (node (node (lf 5167751181) (lf 138546787147804) (lf 5167751181) (lf 5167751181)) (node (lf 131403519221903) (lf 7822338316140471222316) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 8781388847497343172622) (lf 1712209) (lf 1712209)) (lf 7047094321)) (node (node (lf 99516071190661) (lf 138546787237955) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 1107962482066153484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 7674638258362913259556) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609204125884)) (node (node (lf 828746454143238280) (lf 819741997224149020) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 1062958374113345606) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 9002983986652628320312) (lf 16980353229) (lf 16980353229)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 89620398440472) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 9298023791147809767454) (lf 11745452171) (lf 11745452171)) (node (lf 972891882010476680) (lf 6493992581253686394892) (lf 972891882010476680) (lf 972891882010476680)) (lf 16577847527)) (node (node (lf 783713206178758790) (lf 1008913529518686238) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 9298122883533751631926) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 6493992585651732906004) (lf 14295916691) (lf 14295916691)) (lf 139104664576213)) (node (node (lf 84023517438318590189256710) (lf 963853888912588824) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 140747891392526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 9002947946860493013028) (lf 5973385241) (lf 5973385241)) (lf 3162371)) (node (node (lf 2080563215) (lf 14362001436) (lf 2080563215) (lf 2080563215)) (node (lf 1564847) (lf 140751984877656) (lf 1564847) (lf 1564847)) (node (lf 141302345490649) (lf 9076843033735778336848) (lf 141302345490649) (lf 141302345490649)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 954852741401444376) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 123156980039726) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625468997) (lf 8707745985290935238668) (lf 59929625468997) (lf 59929625468997)) (lf 1071986469458493610)) (node (node (lf 106505) (lf 15033983072) (lf 106505) (lf 106505)) (node (lf 93091568025198314593337380) (lf 698134917183275016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530389) (lf 9002947938064399990804) (lf 119311307530389) (lf 119311307530389)) (lf 16577880279)) (node (node (lf 6715326495144419672198) (lf 117657945423896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 1062939682415673380) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 8707691961886615994416) (lf 761931) (lf 761931)) (lf 3457297)) (node (node (lf 532511) (lf 963869282075574300) (lf 532511) (lf 532511)) (node (lf 1153027620231119024) (lf 6789032397843495747592) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925349) (lf 9076897090125446414440) (lf 1925349) (lf 1925349)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608674) (lf 1135023662652096540) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 9002803816279254106120) (lf 1630279) (lf 1630279)) (lf 7315693637)) (node (node (lf 9597722763) (lf 105557613084700) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 16912449614) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523139655) (lf 9076897039547911536652) (lf 44535523139655) (lf 44535523139655)) (lf 16040943791)) (node (node (lf 46731190542357) (lf 963875879145463872) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 698140415009931276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1153040261929697302) (lf 48934106488855) (lf 48934106488855)) (lf 1024123)) (node (node (lf 5973155865) (lf 9298077831044803428376) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 882806692436803640) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 8781695110963702595632) (lf 6510321693) (lf 6510321693)) (lf 3391789))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 9297933719155262193694) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995657) (lf 6493893502061884063756) (lf 15637995657) (lf 15637995657)) (lf 7449944167)) (node (node (lf 112159649513604) (lf 13087522846) (lf 112159649513604) (lf 112159649513604)) (node (lf 7010555477762724118670) (lf 963865983540903982) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223439) (lf 6789194530728616263694) (lf 6510223439) (lf 6510223439)) (lf 1990771)) (node (node (lf 810731505810817156) (lf 1135023667417153620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 698139315632504846) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 8781442902787499622436) (lf 135804116066455) (lf 135804116066455)) (lf 17249001695)) (node (node (lf 972878684850651272) (lf 954849988058529820) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1135012671898681516) (lf 140750777180230) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054863) (lf 9076861034940148318264) (lf 6376054863) (lf 6376054863)) (lf 3309881))) (node (node (node (lf 13221798021) (lf 878288798956634136) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 8265096195010743402526) (lf 1417261) (lf 1417261)) (node (lf 1044953874766004360) (lf 7969786150348663422988) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 16577781927)) (node (node (lf 95668115988614) (lf 11544059948) (lf 95668115988614) (lf 95668115988614)) (node (lf 12886352046) (lf 954868679756595264) (lf 12886352046) (lf 12886352046)) (node (lf 46734814781461) (lf 6789194534027151147028) (lf 46734814781461) (lf 46734814781461)) (lf 139104664330421)) (node (node (lf 118207768879251) (lf 7084261376612771282968) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 936833944576983060) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 9076861023945032040484) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 855771350710796430) (lf 864785690750451740) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 1108015258624950299) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474257) (lf 8707908156658962727000) (lf 141302345474257) (lf 141302345474257)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 123157382692916) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 1153030365653811212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389501005)) (node (node (lf 663565) (lf 810742501865848876) (lf 663565) (lf 663565)) (node (lf 134702591025331) (lf 738675560167014408) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771141) (lf 9002983966861419020308) (lf 134704738771141) (lf 134704738771141)) (lf 16577650871)) (node (node (lf 7896026205551489900678) (lf 7527046284777389129752) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516157) (lf 1044926383417786406) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 1153022671488221232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3277079)) (node (node (lf 4362313753) (lf 918834384642424860) (lf 4362313753) (lf 4362313753)) (node (lf 614467) (lf 7674485120582419595272) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 9076897092324469669996) (lf 1925351) (lf 1925351)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 94568603549726) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 7969822176946659196936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15906709733)) (node (node (lf 13624270987) (lf 5235040284) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 138552827412566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197556295) (lf 6125057700878335901710) (lf 61028197556295) (lf 61028197556295)) (lf 7449976913)) (node (node (lf 83417800140907063963435012) (lf 1135012667535679552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 828747552983023628) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1153052356557783062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14020088513050675216444)) (node (node (lf 119307280507029) (lf 8265096191712208519192) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 936856485035114564) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 9003074054247129382960) (lf 8389369933) (lf 8389369933)) (lf 3440943))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 8264952079822667284510) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143173) (lf 8559928838321111941132) (lf 15638143173) (lf 15638143173)) (lf 7449927719)) (node (node (lf 112161729912964) (lf 864780749256523806) (lf 112161729912964) (lf 112161729912964)) (node (lf 1450033) (lf 9298077846437966217268) (lf 1450033) (lf 1450033)) (node (lf 663629) (lf 8707800029585975410702) (lf 663629) (lf 663629)) (lf 16577880275)) (node (node (lf 954862087049461892) (lf 10200776728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 882790748645785614) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 7674674287159932289060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753998954686)) (node (node (lf 1302683) (lf 11543085084) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 1044949473161969744) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 9076861041537218084932) (lf 1843423) (lf 1843423)) (lf 3522875))) (node (node (node (lf 1543577607) (lf 819738699561877528) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 95669054717996) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 9076590794773249785868) (lf 13758980235) (lf 13758980235)) (lf 1925227)) (node (node (lf 3288457229) (lf 13087719478) (lf 3288457229) (lf 3288457229)) (node (lf 12148170899) (lf 8265105220901695832128) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 8560081965106489327636) (lf 64327403610133) (lf 64327403610133)) (lf 1135041812513849524)) (node (node (lf 100615582834823) (lf 8264852997332330070040) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655833) (lf 792718756635082774) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 9076590809066900946982) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 1008900880973791260) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171377) (lf 1099009161364930670) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942040) (lf 1153049062452035672) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 86865915133980) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 123157516910646) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 9076734909961325903884) (lf 114912724033677) (lf 114912724033677)) (lf 139104127639725)) (node (node (lf 5436219401) (lf 107213927071788) (lf 5436219401) (lf 5436219401)) (node (lf 103916265447573) (lf 882790748243132424) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 1153051256911921172) (lf 134704470204565) (lf 134704470204565)) (lf 7986913337)) (node (node (lf 13745439023113) (lf 7895990173451506008088) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 140748629696550) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 7674737344151785357360) (lf 1810587) (lf 1810587)) (lf 3408159)) (node (node (lf 6510092317) (lf 105558351282204) (lf 6510092317) (lf 6510092317)) (node (lf 1663171) (lf 6789068426640514777096) (lf 1663171) (lf 1663171)) (lf 1990891) (lf 3211609)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 105563719991326) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564253893) (lf 8707836055084459556872) (lf 14564253893) (lf 14564253893)) (lf 16443613413)) (node (node (lf 5167489035) (lf 117660831105052) (lf 5167489035) (lf 5167489035)) (node (lf 105015240155303) (lf 8264952087519248678956) (lf 105015240155303) (lf 105015240155303)) (node (lf 100948774286038799349235726) (lf 7305649321597894688782) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449747505)) (node (node (lf 83418980840616371656237060) (lf 963882476215304259) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638307581975) (lf 1044920335097200652) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038389123694614) (lf 7674593222366639472676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224719069)) (node (node (lf 101715094446217) (lf 9298167903037351002136) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 1098986071620747332) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 7969930289725995352120) (lf 15101305037) (lf 15101305037)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 3154468875) (lf 864777995108745246) (lf 3154468875) (lf 3154468875)) (node (lf 14564335753) (lf 8707529812508821061644) (lf 14564335753) (lf 14564335753)) (lf 16040927463)) (node (node (lf 5301985295) (lf 918841536971112478) (lf 5301985295) (lf 5301985295)) (node (lf 401455) (lf 9298167918430513791028) (lf 401455) (lf 401455)) (node (lf 1728595) (lf 1153051256509267982) (lf 1728595) (lf 1728595)) (lf 8389566549)) (node (node (lf 47832447000599) (lf 864774695634042904) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 1044920335231418382) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 7969930278730879074340) (lf 5973401685) (lf 5973401685)) (lf 17249050817)) (node (node (lf 4093878293) (lf 12885426204) (lf 4093878293) (lf 4093878293)) (node (lf 12819292335) (lf 1044953871208480856) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 8560262142076933308496) (lf 1826975) (lf 1826975)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 918817891968114712) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 123156845821996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 8560117989505461846028) (lf 59928551710789) (lf 59928551710789)) (lf 15906726059)) (node (node (lf 5435940873) (lf 1597518) (lf 5435940873) (lf 5435940873)) (node (lf 29140480991253) (lf 9298122900026426048596) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 9002839851673342902292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023543)) (node (node (lf 118208171532435) (lf 105563317338136) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 936838887815544859) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 7305739412282139934768) (lf 15101272217) (lf 15101272217)) (lf 3211529)) (node (node (lf 6509813789) (lf 864790088797028380) (lf 6509813789) (lf 6509813789)) (node (lf 869299194305118384) (lf 140753864188020) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 9076897081329353392216) (lf 843877) (lf 843877)) (lf 3408207))) (node (node (node (lf 1122313) (lf 1597468) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 116561118134336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 9076770938758344933388) (lf 130306960629957) (lf 130306960629957)) (lf 1135037413930598604)) (node (node (lf 1543675923) (lf 95668451000366) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 1044920334828765192) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 7674584207470803320854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852597337)) (node (node (lf 31337759301641) (lf 864774696573861912) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 936845489918836784) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 8560226095687728234544) (lf 1728715) (lf 1728715)) (lf 3260709)) (node (node (lf 794689) (lf 1135012667535654940) (lf 794689) (lf 794689)) (node (lf 11953868503918561476612) (lf 7969669054559328321544) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1990819) (lf 3440987))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 116553870327836) (lf 1400995) (lf 1400995)) (node (lf 14295801989) (lf 7969786148149640167432) (lf 14295801989) (lf 14295801989)) (lf 7047258181)) (node (node (lf 1138699) (lf 107214463729692) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 138552156323916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 9003074034455920082956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 105558351306816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 140747891343368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 1153029266813255702) (lf 52232775721031) (lf 52232775721031)) (lf 1693418338862825528)) (node (node (lf 48929945329673) (lf 918817892102406168) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466523) (lf 1098975076504469552) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 9076770958549554233392) (lf 6510321749) (lf 6510321749)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 138549069316126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027382921) (lf 9076861008551869251592) (lf 14027382921) (lf 14027382921)) (lf 15369543845)) (node (node (lf 112711552835723) (lf 138551552344092) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 1008900880974069804) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465229) (lf 9002749776382260445198) (lf 5436465229) (lf 5436465229)) (lf 1657385143260479568)) (node (node (lf 117108257235077) (lf 963886874261880899) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 1107970729880502284) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 7969786163542802956324) (lf 119311441649815) (lf 119311441649815)) (lf 1153060608667254972)) (node (node (lf 972861642219094152) (lf 864777994168942620) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 1071965573368102982) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 9076770962947600744504) (lf 6510338135) (lf 6510338135)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 83567380234264) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 7896125284738862252062) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476048404616) (lf 7674584201973245181964) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 16040911047)) (node (node (lf 86871016292486) (lf 1134996726899245086) (lf 86871016292486) (lf 86871016292486)) (node (lf 105564995961004) (lf 9298167919530025418806) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430134419) (lf 7674584206371291693076) (lf 14430134419) (lf 14430134419)) (lf 139104664576181)) (node (node (lf 84023517546404981246148614) (lf 1008889885857382424) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 698140415546802196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 9076734923155465437220) (lf 6510288921) (lf 6510288921)) (lf 3195139)) (node (node (lf 86441664369572064459407374) (lf 15033171996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564831) (lf 1062977065811017832) (lf 1564831) (lf 1564831)) (node (lf 141302345490641) (lf 9003074071839315427408) (lf 141302345490641) (lf 141302345490641)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 954846689523949592) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 100067638165556) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 9076680866765797359628) (lf 59928551661581) (lf 59928551661581)) (lf 1941613)) (node (node (lf 3288440841) (lf 16912769148) (lf 3288440841) (lf 3288440841)) (node (lf 93091568025198314593337364) (lf 698136016694919176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 9076734914359372414996) (lf 134704470319301) (lf 134704470319301)) (lf 16577880247)) (node (node (lf 7895918115861830975622) (lf 123155503644696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 1098968479434702884) (lf 101717040857240) (lf 101717040857240)) (node (lf 1007709) (lf 8781478938181588418608) (lf 1007709) (lf 1007709)) (lf 3195157)) (node (node (lf 794655) (lf 1008905279020367900) (lf 794655) (lf 794655)) (node (lf 1153027620096901296) (lf 7674476113383164837896) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990885) (lf 1153055660595642472) (lf 1990885) (lf 1990885)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1008923970718318620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504854511682) (lf 9076590792574226530312) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7315693605)) (node (node (lf 11476770955) (lf 107215269134364) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 123159530176596) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232238784583) (lf 6051198666989325418510) (lf 52232238784583) (lf 52232238784583)) (lf 16040911023)) (node (node (lf 46732801155093) (lf 1008911880586788928) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 738675560435449868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1153049058022850582) (lf 65426915254295) (lf 65426915254295)) (lf 2072701)) (node (node (lf 48932092846089) (lf 963853888912998424) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 936849887965347896) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 9003056039848619868208) (lf 6241820749) (lf 6241820749)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 7895990176750040891422) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564335813) (lf 6789041407241773760524) (lf 14564335813) (lf 14564335813)) (lf 7047274567)) (node (node (lf 918828891447050372) (lf 774708756708950046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 7896161322331974303790) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 663631) (lf 7674638246268285353998) (lf 663631) (lf 663631)) (lf 16577896691)) (node (node (lf 954846693886673028) (lf 1135024762163740739) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091735) (lf 738675560569667598) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 9002803831672416895012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17248936159)) (node (node (lf 1269787) (lf 963857187447488540) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 972891874627551259) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1153051259327840312) (lf 6376054815) (lf 6376054815)) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 10939990040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 9298113863140357341214) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 8560081960708442816524) (lf 5302231115) (lf 5302231115)) (lf 15503777959)) (node (node (lf 783713206178758790) (lf 13087637548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12886352044) (lf 963875879145553984) (lf 12886352044) (lf 12886352044)) (node (lf 64327135158293) (lf 7305703368091958116372) (lf 64327135158293) (lf 64327135158293)) (lf 134705544077493)) (node (node (lf 87421443301511) (lf 7526983234382605828120) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558581) (lf 1044920335634071572) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764505) (lf 1153051257985663012) (lf 119311441764505) (lf 119311441764505)) (lf 3416479)) (node (node (lf 999886538786652302) (lf 918828887084204060) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691389105) (lf 1108015261108060268) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 8781695132953935151192) (lf 141302345441489) (lf 141302345441489)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 1134990677303123992) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511117) (lf 138550545711156) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871749) (lf 7969930265536739541004) (lf 130305886871749) (lf 130305886871749)) (lf 8389500973)) (node (node (lf 5436219405) (lf 864785690951942188) (lf 5436219405) (lf 5436219405)) (node (lf 134702322573477) (lf 747682759421771784) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 1153040261795479572) (lf 119311307415701) (lf 119311307415701)) (lf 1112522164304265398)) (node (node (lf 7896026205551422750854) (lf 7895981166252251250712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 1062940781927301158) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 7674728336952530599984) (lf 1827037) (lf 1827037)) (lf 3391773)) (node (node (lf 6509797401) (lf 963870381587218460) (lf 6509797401) (lf 6509797401)) (node (lf 680003) (lf 8707502788712033533960) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1153055660864077932) (lf 1990887) (lf 1990887)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 95668115193886) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430036103) (lf 7305793433487435923464) (lf 14430036103) (lf 14430036103)) (lf 16443580645)) (node (node (lf 13624500363) (lf 116553870237724) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 138553498501216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61029271330887) (lf 6493992582353198022670) (lf 61029271330887) (lf 61029271330887)) (lf 7449976881)) (node (node (lf 83418980732527781374738436) (lf 1135014321366990912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508519) (lf 882790748511567884) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1153055655092715542) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 14020088513050138345532)) (node (node (lf 101715094462601) (lf 9298113859841822457880) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 1044942876092203076) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 9076861030542101807152) (lf 6241755165) (lf 6241755165)) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 9297969747952281223198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564237449) (lf 8707502790911056789516) (lf 14564237449) (lf 14564237449)) (lf 7986798663)) (node (node (lf 1171471) (lf 864777994370547742) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 7896161325630509187124) (lf 3288719405) (lf 3288719405)) (node (lf 794705) (lf 8781587005880947834894) (lf 794705) (lf 794705)) (lf 16577880243)) (node (node (lf 954862087250813060) (lf 774702701744455704) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669463) (lf 891797947900542990) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 7674728330355460833316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140753462083774)) (node (node (lf 1269907) (lf 11677319196) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 1062963871671484496) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 1153051260133146692) (lf 15101321375) (lf 15101321375)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 864780748853870616) (lf 2617319431) (lf 2617319431)) (node (lf 90671650296583557193433100) (lf 105564659515436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 1153018271025725452) (lf 15772246155) (lf 15772246155)) (lf 7449976939)) (node (node (lf 5435940877) (lf 12886237248) (lf 5435940877) (lf 5435940877)) (node (lf 16308936883) (lf 9298122889031309770816) (lf 16308936883) (lf 16308936883)) (node (lf 51132995510293) (lf 9002803822876323872788) (lf 51132995510293) (lf 51132995510293)) (lf 1103514964915290292)) (node (node (lf 118207768879239) (lf 9297870665461944008728) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543129) (lf 1062934734277804054) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 7674737338654227218470) (lf 15101272277) (lf 15101272277)) (lf 3547567)) (node (node (lf 2080612377) (lf 1135001672419213340) (lf 2080612377) (lf 2080612377)) (node (lf 141300197728441) (lf 1108016360619688046) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 8781713147352444665944) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457357))) (node (node (node (lf 13355901063) (lf 107212987154460) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 138550679928886) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 8560262104693537964044) (lf 130306960662733) (lf 130306960662733)) (lf 139104127590605)) (node (node (lf 663601) (lf 1135001675037114412) (lf 663601) (lf 663601)) (node (lf 134702859493557) (lf 891797947497889800) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406084) (lf 1153055654958497812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986815065)) (node (node (lf 48929945346069) (lf 7084360455804573614104) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 828759098861748272) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 8560181059691454447664) (lf 1827027) (lf 1827027)) (lf 3440927)) (node (node (lf 532505) (lf 954868679756480540) (lf 532505) (lf 532505)) (node (lf 1728707) (lf 7969660047360073564168) (lf 1728707) (lf 1728707)) (lf 1925315) (lf 3277145)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 10603839518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637995717) (lf 9076770936559321677832) (lf 15637995717) (lf 15637995717)) (lf 15906676933)) (node (node (lf 42333143932939) (lf 123156241842204) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 9297969755648862617644) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 7674584203072756809742) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7315726417)) (node (node (lf 99516071190675) (lf 1135019264605519939) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 1062934733606715404) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 6789194542823244169252) (lf 119311441748119) (lf 119311441748119)) (lf 141304224719037)) (node (node (lf 119307280490633) (lf 10603446300) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 1107993270875504708) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 8560226100085774745656) (lf 16980386013) (lf 16980386013)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 7822284265248361283614) (lf 11745468587) (lf 11745468587)) (node (lf 15638077577) (lf 1153002877862707212) (lf 15638077577) (lf 15638077577)) (lf 16577798375)) (node (node (lf 43433863667727) (lf 89620801503262) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362477613) (lf 7527136373262611120182) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1153055654555844622) (lf 5839167571) (lf 5839167571)) (lf 8389566517)) (node (node (lf 47832446984211) (lf 918817891967795224) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968320663) (lf 1062934733740933134) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 8560226089090658467876) (lf 6510288983) (lf 6510288983)) (lf 17248821441)) (node (node (lf 6241361941) (lf 13690830876) (lf 6241361941) (lf 6241361941)) (node (lf 12819292319) (lf 1044953869060997208) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 8707836094666878156880) (lf 1843297) (lf 1843297)) (lf 3178821))) (node (node (node (lf 4764852231) (lf 918841536568459288) (lf 4764852231) (lf 4764852231)) (node (lf 97318390292645) (lf 138550008840236) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 8707691942095406694412) (lf 59928820162629) (lf 59928820162629)) (lf 16040943819)) (node (node (lf 401423) (lf 14362894422) (lf 401423) (lf 401423)) (node (lf 31339638464533) (lf 9298167937122211463254) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 7969876226739257507860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986896983)) (node (node (lf 100615985488007) (lf 112160387203096) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 936838892849070116) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905638552) (lf 7674674293757002055728) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260681)) (node (node (lf 253977) (lf 918833285130780700) (lf 253977) (lf 253977)) (node (lf 9445602264933595545776) (lf 140753998405750) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 843843) (lf 1153055659521900632) (lf 843843) (lf 843843)) (lf 3457359))) (node (node (node (lf 1188963496369373188) (lf 94568939094044) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8707709976289488486564) (lf 117660629778496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1153040261258608652) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413930598572)) (node (node (lf 10134659219) (lf 954870335466537012) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 1062934733338279944) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 1153011674626949142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852597305)) (node (node (lf 48929945346057) (lf 7822284261949826400280) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 972874286937866288) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 9076734929752535203888) (lf 1728667) (lf 1728667)) (lf 3309861)) (node (node (lf 303139) (lf 112155421147164) (lf 303139) (lf 303139)) (node (lf 11953940561512599404548) (lf 1153003977105915912) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8929278100447367282850) (lf 3473755))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 117653516173340) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 8560081958509419560968) (lf 117111747289221) (lf 117111747289221)) (lf 7047258149)) (node (node (lf 2885804043) (lf 107214597963804) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 14362001486) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 9076861010750892507148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449960495)) (node (node (lf 46732801122323) (lf 954868679756505152) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 698136016963354636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 1153030366324899862) (lf 52232775720983) (lf 52232775720983)) (lf 1693418338862694456)) (node (node (lf 3825410057) (lf 7822338305145354944536) (lf 3825410057) (lf 3825410057)) (node (lf 1400987) (lf 1107982275759226928) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 1153040263674527792) (lf 6510321741) (lf 6510321741)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 7527046288075924013086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638143175) (lf 9076897037348888281096) (lf 15638143175) (lf 15638143175)) (lf 9003074085041038983332)) (node (node (lf 112711552835717) (lf 10940039198) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 9298122878036193493036) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465229) (lf 9076536752677232869390) (lf 5436465229) (lf 5436465229)) (lf 1657385143260282928)) (node (node (lf 117110136316053) (lf 1008922877850550356) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 1107962482402443276) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 8560081973902582349860) (lf 135804250415255) (lf 135804250415255)) (lf 1139544861982818492)) (node (node (lf 972878684850667668) (lf 918821190502694940) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091061) (lf 1098987171132375110) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 9003056044246666379320) (lf 6510338127) (lf 6510338127)) (lf 3473719))) (node (node (node (lf 11074183301) (lf 107212584484888) (lf 11074183301) (lf 11074183301)) (node (lf 15771984011) (lf 9298077834343338311710) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874094915720) (lf 6789194529629104635916) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 16040911015)) (node (node (lf 95667109314694) (lf 1134993975838007326) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879694508) (lf 7822338327135587500096) (lf 11879694508) (lf 11879694508)) (node (lf 8929188018558074372242) (lf 7969732111551181389844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104664461525)) (node (node (lf 84023517546408279848181766) (lf 1134990677302804504) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 738675560972320788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438565912) (lf 1153035864822644772) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3219847)) (node (node (lf 105014031999119) (lf 16912449564) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 1071986464089030764) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 9076861048134287851600) (lf 123709890961617) (lf 123709890961617)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 105565196386356) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 1153029266142167052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315742797)) (node (node (lf 5435924489) (lf 783720904101576748) (lf 5435924489) (lf 5435924489)) (node (lf 101716973740197) (lf 698139315229851656) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007239381) (lf 1153035863748902932) (lf 134705007239381) (lf 134705007239381)) (lf 16577781975)) (node (node (lf 7896026205551489900690) (lf 138548666662936) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105565532897432) (lf 792724804284579878) (lf 105565532897432) (lf 105565532897432)) (node (lf 761883) (lf 9002839867066505691184) (lf 761883) (lf 761883)) (lf 3277077)) (node (node (lf 6510092319) (lf 1135006070465789980) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 8559919828922833928200) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1153056760107286632) (lf 1876163) (lf 1876163)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 1135024762163740700) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027664488512300269574) (lf 1153018270757289992) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7852564549)) (node (node (lf 13624254603) (lf 112155286855708) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 138552693194836) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 6051207674188580175886) (lf 61028331806791) (lf 61028331806791)) (lf 131407344877742)) (node (node (lf 46732801187861) (lf 1008913531800387648) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 747682759690207244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 9076861016248450646038) (lf 52232641372183) (lf 52232641372183)) (lf 14020088513050675347548)) (node (node (lf 84122774184073) (lf 1008889885857792024) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 1062950677531951160) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 9076843016143592292400) (lf 8389369941) (lf 8389369941)) (lf 3359023))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652258) (lf 8264925058224903012382) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638077637) (lf 7674485122781442850828) (lf 15638077637) (lf 15638077637)) (lf 7047274535)) (node (node (lf 112161729912970) (lf 878296495940796446) (lf 112161729912970) (lf 112161729912970)) (node (lf 8781505959783715651726) (lf 9298122879135705120814) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223437) (lf 9002803819577788989454) (lf 6510223437) (lf 6510223437)) (lf 16443662547)) (node (node (lf 954862087250813074) (lf 1135030262339436640) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802505339063) (lf 747682759824424974) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 9076590807967389319204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248936127)) (node (node (lf 237595) (lf 1008893184392282140) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 972891879123910736) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 9076897063737167347768) (lf 6375989279) (lf 6375989279)) (lf 3473723))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 9298122870339612098590) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214667) (lf 8707655913298387664908) (lf 5302214667) (lf 5302214667)) (lf 1908841)) (node (node (lf 1006739465) (lf 11678277678) (lf 1006739465) (lf 1006739465)) (node (lf 3691421747) (lf 8265096213702441074752) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 7674638249566820237332) (lf 64327403610181) (lf 64327403610181)) (lf 1135041812513980628)) (node (node (lf 100615985504407) (lf 7822131139562495524888) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 1062934734143586324) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 6789194543922755797030) (lf 15101272279) (lf 15101272279)) (lf 3449251)) (node (node (lf 999903581552459926) (lf 954857684640038940) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744825) (lf 1108015258960576620) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191888) (lf 9003056061838852423768) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 1135014318682636312) (lf 11208351879) (lf 11208351879)) (node (lf 130304812916909) (lf 12214452278) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871693) (lf 8560226075896518934540) (lf 130305886871693) (lf 130305886871693)) (lf 7315497005)) (node (node (lf 401417) (lf 918828892922937388) (lf 401417) (lf 401417)) (node (lf 134702322573461) (lf 792718755695558664) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 1153049057888632852) (lf 134704738771093) (lf 134704738771093)) (lf 7986913385)) (node (node (lf 1253401) (lf 9297933715856727310360) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 1071947981182058534) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 8560172052492199690288) (lf 1810643) (lf 1810643)) (lf 3490077)) (node (node (lf 532509) (lf 1135007169977434140) (lf 532509) (lf 532509)) (node (lf 1614019) (lf 9002650693891923230728) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1153056760375722092) (lf 1892547) (lf 1892547)) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049378) (lf 98966650126366) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 7969876220142187741192) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15638241477)) (node (node (lf 7453250302387237781643) (lf 116561319460892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 8264925065921484406828) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197523471) (lf 6789140487533087719438) (lf 61028197523471) (lf 61028197523471)) (lf 7449944145)) (node (node (lf 83418980840616371656237074) (lf 112155421147203) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 65424767508503) (lf 936833944040112140) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1153056754604359702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852565098911132447113276)) (node (node (lf 119307280507017) (lf 8265105198911463276568) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 1062957274601717828) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1153051258790969392) (lf 8389369885) (lf 8389369885)) (lf 3506479))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 8264961087021922041886) (lf 1400875) (lf 1400875)) (node (lf 15637979273) (lf 6493920523659648335884) (lf 15637979273) (lf 15637979273)) (lf 7986798631)) (node (node (lf 3154370575) (lf 878307491057238046) (lf 3154370575) (lf 3154370575)) (node (lf 3288719405) (lf 9298113875234985246772) (lf 3288719405) (lf 3288719405)) (node (lf 15101206733) (lf 9003056021156922195982) (lf 15101206733) (lf 15101206733)) (lf 1108019665060905138)) (node (node (lf 1237015) (lf 783709901133414424) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 936833944174329870) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 7674737337554715590692) (lf 1777753) (lf 1777753)) (lf 135255903944894)) (node (node (lf 1269899) (lf 12080021532) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 1071971070926241872) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 1153040265150922822) (lf 1827031) (lf 1827031)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 864774695835664408) (lf 4764803079) (lf 4764803079)) (node (lf 90673421184014633310388236) (lf 112161729380396) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1053954476615417994) (lf 7674674273965792755724) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040960235)) (node (node (lf 122889) (lf 13087801408) (lf 122889) (lf 122889)) (node (lf 8929043885775664726162) (lf 9298167925027583557696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045589) (lf 9076590799171296296980) (lf 64327672045589) (lf 64327672045589)) (lf 9298262528114529304756)) (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511056563710617616408) (lf 792723704772952100) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709622493337) (lf 9076861025044543668262) (lf 123709622493337) (lf 123709622493337)) (lf 3383707)) (node (node (lf 253981) (lf 963865983540641820) (lf 253981) (lf 253981)) (node (lf 141300197728433) (lf 140753461534830) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564909264) (lf 9076861052532334362712) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490125))) (node (node (node (lf 13356032135) (lf 1335324) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 112163071557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 8707836057283482812428) (lf 121510062301325) (lf 121510062301325)) (lf 130307497500845)) (node (node (lf 10035389090457404407816) (lf 1135014320024813612) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 101716973625493) (lf 936833943771676680) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 1153056754470141972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986815033)) (node (node (lf 1677910025) (lf 7527082313574408159256) (lf 1677910025) (lf 1677910025)) (node (lf 1548467) (lf 882802294390292528) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1153030368069730352) (lf 1827019) (lf 1827019)) (lf 3178789)) (node (node (lf 794649) (lf 963875879145439260) (lf 794649) (lf 794649)) (node (lf 1613893) (lf 9002677715489687502856) (lf 1613893) (lf 1613893)) (lf 1925283) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 116558836432926) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 1153040260990173192) (lf 13356277897) (lf 13356277897)) (lf 15906676901)) (node (node (lf 3020136461) (lf 123158389325852) (lf 3020136461) (lf 3020136461)) (node (lf 131403519221927) (lf 8264961094718503436332) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 7969732108252646506510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7315726385)) (node (node (lf 117108257235091) (lf 1135019269370642508) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 1071941932861472780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 7231916400593078714404) (lf 135804653084887) (lf 135804653084887)) (lf 141304224653501)) (node (node (lf 119309428007061) (lf 774706000279355420) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 140750642962500) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 9076734934150581715000) (lf 14832804045) (lf 14832804045)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 7896071241543333707806) (lf 11611234443) (lf 11611234443)) (node (lf 15638143113) (lf 8707538819708075819020) (lf 15638143113) (lf 15638143113)) (lf 15638257863)) (node (node (lf 96217938911371) (lf 954870333990141982) (lf 96217938911371) (lf 96217938911371)) (node (lf 401453) (lf 864791189248278582) (lf 401453) (lf 401453)) (node (lf 14430150867) (lf 7969669061156398088212) (lf 14430150867) (lf 14430150867)) (lf 7852433461)) (node (node (lf 47832447049751) (lf 83568118431768) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1071941932995690510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 8707800041680603316260) (lf 5973401625) (lf 5973401625)) (lf 141304224555201)) (node (node (lf 85837127663780156267462668) (lf 639004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 1062968269717995608) (lf 1564855) (lf 1564855)) (node (lf 6510288977) (lf 8781623070961850581072) (lf 6510288977) (lf 6510288977)) (lf 3195205))) (node (node (node (lf 2617434119) (lf 83568118751256) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292621) (lf 105564793733166) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 9002839847275296391180) (lf 44535388872717) (lf 44535388872717)) (lf 16040943787)) (node (node (lf 663567) (lf 15033720928) (lf 663567) (lf 663567)) (node (lf 64325255864357) (lf 96767426125872) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 8560226080294565445652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986896951)) (node (node (lf 118208171532423) (lf 10201186328) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 936838890701586468) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 7969822198936891752496) (lf 778333) (lf 778333)) (lf 3293449)) (node (node (lf 4362330137) (lf 98961281417244) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620231151800) (lf 5239505895649074839560) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1153056759033544792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490127))) (node (node (node (lf 10268778631) (lf 94562496643100) (lf 10268778631) (lf 10268778631)) (node (lf 8707655931444491223180) (lf 123158187999296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 9003056020057410568204) (lf 130306960629901) (lf 130306960629901)) (lf 1067481769849749676)) (node (node (lf 12013707411) (lf 918839882200670272) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 1071941932593037320) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834291348) (lf 1153012774138593302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7852466233)) (node (node (lf 1677893641) (lf 7896071238244798824472) (lf 1677893641) (lf 1677893641)) (node (lf 1564843) (lf 1044931880975925296) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 8560262124484747264048) (lf 1663131) (lf 1663131)) (lf 3326245)) (node (node (lf 319523) (lf 954875276826345500) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 6493992579054663139336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1876069) (lf 3490139))))) (node (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 963886874261880860) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 8707655911099364409352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852630117)) (node (node (lf 5033287691) (lf 105564055535644) (lf 5033287691) (lf 5033287691)) (node (lf 26941189316623) (lf 15033172046) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1153051256375050252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449731119)) (node (node (lf 29139004497941) (lf 954870336271843392) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 698139315498287116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1153035863883120662) (lf 65426915254343) (lf 65426915254343)) (lf 1693417238545760312)) (node (node (lf 5972893705) (lf 7896125281440327368728) (lf 5972893705) (lf 5972893705)) (node (lf 855787295240175770) (lf 140749300785200) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389402717) (lf 8707908134668730171440) (lf 8389402717) (lf 8389402717)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8264916051025648255006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 6051171644292049518604) (lf 14564253833) (lf 14564253833)) (lf 1892455)) (node (node (lf 94567463469188) (lf 10603749406) (lf 94567463469188) (lf 94567463469188)) (node (lf 131403384938639) (lf 9298167914032467279916) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223439) (lf 1153011674090078222) (lf 6510223439) (lf 6510223439)) (lf 1657385142991847472)) (node (node (lf 117110136283269) (lf 1135023662652096579) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669491) (lf 140747891376140) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 8707655926492527198244) (lf 135804116164759) (lf 135804116164759)) (lf 17249001711)) (node (node (lf 972878684850667656) (lf 86866653331484) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091053) (lf 1107994370387132486) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 9076843020541638803512) (lf 6510338079) (lf 6510338079)) (lf 3522871))) (node (node (node (lf 13221666949) (lf 711652308504789016) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 963857187447881758) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874766020744) (lf 7674638245168773726220) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 16577781959)) (node (node (lf 95668115988618) (lf 1135014319085289502) (lf 95668115988618) (lf 95668115988618)) (node (lf 105564995961004) (lf 7896125303430559924288) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 7969741118750436147220) (lf 1744981) (lf 1744981)) (lf 139104664461493)) (node (node (lf 87421443301523) (lf 86871619387416) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 792718756500865044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 8781695104366632828964) (lf 123709622509781) (lf 123709622509781)) (lf 3293443)) (node (node (lf 122606218043535) (lf 810742494416699420) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543153) (lf 1099008061853302892) (lf 4362543153) (lf 4362543153)) (node (lf 141302345474265) (lf 1153055658985029712) (lf 141302345474265) (lf 141302345474265)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 963853888912908312) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 116560312827956) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 9076689873965052117004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68726792478797)) (node (node (lf 401421) (lf 878297596391964716) (lf 401421) (lf 401421)) (node (lf 101716973740181) (lf 698140414741495816) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237781) (lf 8560262109091584475156) (lf 121510599237781) (lf 121510599237781)) (lf 16577781943)) (node (node (lf 7896026202252887867526) (lf 7084324427007554584600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532881048) (lf 882796796832153638) (lf 105565532881048) (lf 105565532881048)) (node (lf 680011) (lf 9076626843361478115376) (lf 680011) (lf 680011)) (lf 3162391)) (node (node (lf 237593) (lf 864791188308672540) (lf 237593) (lf 237593)) (node (lf 581699) (lf 8707493781512778776584) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 9076870070726705397868) (lf 1876131) (lf 1876131)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 1135030259721961500) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 7674674271766769500168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 6778560549)) (node (node (lf 11476787339) (lf 112163272884252) (lf 11476787339) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 123159664394326) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535523106831) (lf 1153003977508569102) (lf 44535523106831) (lf 44535523106831)) (lf 7449976937)) (node (node (lf 46732801122309) (lf 1135012670153392192) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 792718755963994124) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1153051257046138902) (lf 65426780905495) (lf 65426780905495)) (lf 14020088513050675347516)) (node (node (lf 101715094462613) (lf 1134990677303214104) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 891820488761327684) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 1153049059767681072) (lf 6241820701) (lf 6241820701)) (lf 3408175))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 7822230222052832739358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027366537) (lf 7969633027961332547596) (lf 14027366537) (lf 14027366537)) (lf 7449927751)) (node (node (lf 918828891447050372) (lf 783715955963707422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 8265006135112823734324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 9076590795872761413646) (lf 6510223437) (lf 6510223437)) (lf 16443662515)) (node (node (lf 7822230218758660702340) (lf 711652306021744664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 792718756098211854) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1153018272636338212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140753999085758)) (node (node (lf 253979) (lf 1134993975837704220) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 972891876976427088) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 9076734940747651481668) (lf 15101321431) (lf 15101321431)) (lf 3506491))) (node (node (node (lf 1006706695) (lf 810731500307120152) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 9298167906335885885470) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 9002803818478277361676) (lf 15772262603) (lf 15772262603)) (lf 15638249700)) (node (node (lf 122893) (lf 13087703092) (lf 122893) (lf 122893)) (node (lf 12282405043) (lf 9298113881832055013440) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 7969786154746709934100) (lf 48933972254741) (lf 48933972254741)) (lf 1135041812513980596)) (node (node (lf 118208171548823) (lf 7895918115857467949080) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543159) (lf 140747891441684) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509721) (lf 8560081975002093977638) (lf 123709622509721) (lf 123709622509721)) (lf 3482023)) (node (node (lf 999903581552459918) (lf 963864884028997660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197744817) (lf 140753327317100) (lf 141300197744817) (lf 141300197744817)) (node (lf 1013431976714764496) (lf 9076843038133824847960) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375437))) (node (node (node (lf 13355835527) (lf 89620801110044) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 117659958689846) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 8707800028486463782924) (lf 130306155323589) (lf 130306155323589)) (lf 68726792233005)) (node (node (lf 663561) (lf 918841537910636588) (lf 663561) (lf 663561)) (node (lf 103916265447589) (lf 828747552714588168) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 9076861015148939018260) (lf 134705007206597) (lf 134705007206597)) (lf 7986913369)) (node (node (lf 1677910037) (lf 7822203197156533583896) (lf 1677910037) (lf 1677910037)) (node (lf 516139) (lf 1107976778201088038) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 9076680886557006659632) (lf 1810635) (lf 1810635)) (lf 3522845)) (node (node (lf 794653) (lf 918839882200645660) (lf 794653) (lf 794653)) (node (lf 1630403) (lf 5534689829625983565832) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1153056760912593012) (lf 1892515) (lf 1892515)) (lf 3178841)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 100066161770526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027382981) (lf 9076680864566774104072) (lf 14027382981) (lf 14027382981)) (lf 15638241445)) (node (node (lf 1155085) (lf 117653516083228) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 7527082324569524437036) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 7231862345302922264590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449944113)) (node (node (lf 83418980840614172431630340) (lf 954875276826345539) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 972862741059141644) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511405016791359471638) (lf 6494001601647080685604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 141304224719085)) (node (node (lf 119309428007063) (lf 9298122867041077215256) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 1071964473856475204) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1153055656837546032) (lf 15101305045) (lf 15101305045)) (lf 3522863))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 7527136360068471586846) (lf 3154485291) (lf 3154485291)) (node (lf 15638143185) (lf 7969660049559096819724) (lf 15638143185) (lf 15638143185)) (lf 6912794663)) (node (node (lf 5301854223) (lf 918821190502998046) (lf 5301854223) (lf 5301854223)) (node (lf 4362477615) (lf 9298122882434240004148) (lf 4362477615) (lf 4362477615)) (node (lf 15034097868) (lf 9076861011850404134926) (lf 15034097868) (lf 15034097868)) (lf 2007157)) (node (node (lf 47830836387863) (lf 810731499300290584) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418967) (lf 972862741193359374) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 8560181053094384680996) (lf 53332287348821) (lf 53332287348821)) (lf 17249050849)) (node (node (lf 1946329101) (lf 12214255644) (lf 1946329101) (lf 1946329101)) (node (lf 1581247) (lf 1107999867945271376) (lf 1581247) (lf 1581247)) (node (lf 14967038111) (lf 9076861042636729712710) (lf 14967038111) (lf 14967038111)) (lf 3408193))) (node (node (node (lf 1543626759) (lf 878307490654584856) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 117659287601196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 7969822179145682452492) (lf 1679437) (lf 1679437)) (lf 15906726091)) (node (node (lf 3288457225) (lf 13691805772) (lf 3288457225) (lf 3288457225)) (node (lf 1482805) (lf 1008923970718318670) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 7969822183543728963604) (lf 64327135043605) (lf 64327135043605)) (lf 1135041811574325428)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 882795697320525860) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368537) (lf 7231952435987167510576) (lf 14564368537) (lf 14564368537)) (lf 3178761)) (node (node (lf 4362330141) (lf 1135002771930857500) (lf 4362330141) (lf 4362330141)) (node (lf 141300197695665) (lf 1108019659154571380) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430691536) (lf 1153051261475323992) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 548892) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 12885540928) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 9002983962463372509196) (lf 130306155323533) (lf 130306155323533)) (lf 139104127393965)) (node (node (lf 1204243) (lf 864786796906020910) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 972862740790706184) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 6493992586751244533782) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986683961)) (node (node (lf 5972893719) (lf 7527136356769936703512) (lf 5972893719) (lf 5972893719)) (node (lf 1548459) (lf 891809493645049904) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 7969930285327948841008) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 6510092313) (lf 1008911876090232860) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565911115702338) (lf 1153002877594271752) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1990851) (lf 3391835)))) (node (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 117658348077086) (lf 30239724199943) (lf 30239724199943)) (node (lf 14564335815) (lf 9003056017858387312648) (lf 14564335815) (lf 14564335815)) (lf 16443547845)) (node (node (lf 5167620109) (lf 138549404860444) (lf 5167620109) (lf 5167620109)) (node (lf 105015240155279) (lf 8265006130714777223212) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644899552838074382) (lf 8560027918612425900046) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7315529777)) (node (node (lf 117110136283283) (lf 117653516173379) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 1098963530625744908) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 7305703376888051138596) (lf 122610110881943) (lf 122610110881943)) (lf 1153060609204256956)) (node (node (lf 119309428007049) (lf 810734797835190300) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559213) (lf 1044943975603830854) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 8560262128882793775160) (lf 16980353237) (lf 16980353237)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 8265006123018195828766) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874766020804) (lf 1153003977374351372) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 15638257831)) (node (node (lf 96217938911367) (lf 1008895937332641822) (lf 96217938911367) (lf 96217938911367)) (node (lf 532529) (lf 9298023804341949300790) (lf 532529) (lf 532529)) (node (lf 16309199059) (lf 1153003977911222292) (lf 16309199059) (lf 16309199059)) (lf 68727329169461)) (node (node (lf 84022336846697872777953286) (lf 954846689523630104) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 1107970730014720014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 8781587017975575740452) (lf 6510288981) (lf 6510288981)) (lf 141304157438144)) (node (node (lf 1302559) (lf 14227767324) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 140751985139800) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 9076770976141740277840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260741))) (node (node (node (lf 4764917767) (lf 107212584894488) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577771) (lf 116559910174766) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 1153022669072302092) (lf 59928820162573) (lf 59928820162573)) (lf 15772246187)) (node (node (lf 5436219407) (lf 15033172035) (lf 5436219407) (lf 5436219407)) (node (lf 64324987297813) (lf 129752774959212) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 8707800032884510294036) (lf 134704738771155) (lf 134704738771155)) (lf 7986667575)) (node (node (lf 118209782210711) (lf 116558433779736) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897460) (lf 972867689868099620) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 8560118009296671146032) (lf 761939) (lf 761939)) (lf 3326217)) (node (node (lf 6509813785) (lf 954862082686615580) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151792) (lf 6493884492663606050824) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 9076861061328427384936) (lf 1892581) (lf 1892581)) (lf 3375445))) (node (node (node (lf 10268778629) (lf 95668450738204) (lf 10268778629) (lf 10268778629)) (node (lf 8707709976289488486540) (lf 13690847308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 9076842996352382992396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413930401964)) (node (node (lf 12013723795) (lf 918841539252813888) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 1098963530357309448) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1153018271696814102) (lf 1761367) (lf 1761367)) (lf 7047159865)) (node (node (lf 3825410069) (lf 8265006119719660945432) (lf 3825410069) (lf 3825410069)) (node (lf 1564827) (lf 1062946279485440048) (lf 1564827) (lf 1564827)) (node (lf 999920077649821850) (lf 8707836077074692112432) (lf 999920077649821850) (lf 999920077649821850)) (lf 3162407)) (node (node (lf 1351843) (lf 963882476215304220) (lf 1351843) (lf 1351843)) (node (lf 14295867589) (lf 7674584199774221926408) (lf 14295867589) (lf 14295867589)) (lf 7315726437) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p25795 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x331c35084150e76258c4ae85a50b7d331e3848df7082a1cec662c963094e2572636c6ad12c931ae2ca870c986f20dc3828bbb8e9a20925dcc5870e1909de4e28bb910461d2c419870d04ee161c1c789c30e7626e25dcc3490a6a1c142a985490e7e27041ab86df136d2eb636685eb0d191c3e1f283fa88170f9c205447d905a1f12176c5710afa1202139c0a30e5a082430c87170cf609cc176420b83f6082a139c61904e60e1c35782eb0d9d0bb613c83a3073e105436b42778e121c3a132c0e101de03b462340a38e56082430c87170cf219ec13780a504ea11b4051847d04ca09dc176857f1d4e137c36642ed8e5a06cc17685eb0bee17e400f864f1772019c0318bac97732ee403a84429773110c0378bad85521a32386c7090e192d0e5a18ae702de2b925a1c17d02ea2d0a176c3830d9a1b3c276830305da1ab62aa835d0e7d0bb61768357082b154c39f42ed836606c439382ed082a17b42f7868b0c72190c00f80c70d5a019422146ad8d5a2eb435080db16692eb65c28b4716a22d940b7831b12ad1ab65be80f31761105632786ad0bf6004c04084430a921052356c01507de020422142ed840219142fd80150461082630c87170cf219ec39587270e5a08240d983790ae215ec2be85cf09021cfc13780a507b20bb436786d70bd613d409481990c9e1122176c37907b215ec2b88e2b05f213d436685eb0c9e15c42bd84f505da1ab45d886f3176d1ab62de86ad1726338c5a546ad8b7a1bcc6d78ce317350bb65d68b7b0d422ee2104c72d0e56186438b867b0cf20824137846d08fa099413b85cf0afe0e1c39f86ad07b20ba436742098e5a1c9c39586190e2e19e433d824908ae1adc33182ed0bd617e43578ead0b0216642ce873f0dae0e7c16b8e0d070e097c13183d91c560d2417c83570c9e08b46368c6b1776336c6738c37198e3314301802f04112eee66e8707177631cc41181b70e962714419870c841331c40fe8e3b0411337607486a1189131c61f2860307f531ae6bb80e718d531b66388eaf0b7a14fc2a18c6d19ba06dc49f4eaf92c615045454c718de631c42de8daf0302338c4a181b718c536be3508cd499c70604267899098e331c46718daf036e0604267893e9d5b1cb439585cf0e7e0e7c755c68d04760e1a176c7170c321b34367859d0746173c240873f0af213d417c82ed07b2138e12f838688d71c5c30c846b08f21cac2bf86ad09c61b32754c2f704f13a9e356857e9d4b0b6c302803104193a8e36487209d4303ec0954e9f8786073274ec14f0b6e0742058c5b907861cca056c0ad000e02c2701c3bb1c053a6e36286c10bf53a661cc866f0e2507360d881cc9d2f0edc2d8873b0e6219041d0859b0e4619540994e938b623a4a74ac5910cd237da749c73b1d230edc3994e8f83ea07bc0f1892e9d1b3a344a181ed12fd3a360f381f313ed04ce39087230d5618642fd412d825a002409943e383fe00ec31082f704310f861f1837307c11d1600187450e853a2e0398e8a9c5b0b047164e8b87de14a4744c647082939f62948e7c9d0f35f46af86f71b19359e6b38d5d0dea360a6b3c6ff0de6359a742c3c10e693a0e302820a9d030804197823089df138c277857e9cff080431f822e9cfb0cec3a44dc18c26193a6dfc6471b731aac19986ea9b3b0b3c19f4d9b808e04ba6cccdb91b32366c3798d9c9b7336fc6dc86f71b8136fe37f86f51b7d39ee00b81629cf303ec0b34e7787da07fc024801e9ceb12f42bf42fd85d60bf41c34e73905e1d8a738cb3d0afd1df640087c08eef20bc3bb47498d561baa14cc7490ef902560da8094852b0a6414a83869c9b39341fe47f390261fca737c091018539b6321864b055539a61008e689cd738d45974e69846218fc32584449ccf16542c48aa69ccb19241184e63840208ca730c0fb02c1397e25a85ce8faf1f5c41f8802823b0474091801e9cbb17c43674e5b8b3a13d272cc6471caf0fbc20a4e5587de192c20a4e538b3212d42404e518eca045a727c83f0fad393608b8e4b8f7e392640987649c8f1aac366479d8b3212023a9c7530f39391641787bc9c87192c11847e790061f6e41f87e68e9f1d3c3ed4789906a1e22720cdf5100938fe3f3883f106138f63a687ea9c771f04400877a9c730e7c7134e378f7a20bc3f84e35836206d40614e338d760e543884e318caa19ea717c23b055538461cb866b10721a9440dc74f10350e5e1cb8e109c5b0e7c1ec4e238726388a715c35d0ed938a61018205070d389e11d827e9c4b0e9c33b87249c0f1c2470347558eaa1e7c18e4e238e12165435d87109c430eac704476b906a1daa705ce0b0791387e05f81ce9c3b04040e64799906a1e6270dc3f107e615fa70cc6ab0da1137629c84bb09b9385e25d85149c2b101400f4e1385ca383212bc66b04ad38462ca866b0e25383e1678e0d84760e8c1c34e0b9bea1eda40ac709073219ac3528815102e1d543a587d710661c4c2ae85609c130b3418e4e078b2a1c42702c1250351380e0d8814d039938063ba80c9905a1dfa063c0c7001e03223cbc7530f2d1e4e40e87929bff1a1c11b86a50f1b0a4440a883f0f1937f607d801e9bf706c40e74df9897a13da6fbc6a50e26205c6fac835106515862b0849c8edb0e741ec47518ea21db26f9c5f10bd206c40e6814f029a1baa6f8c44f08fd) (q (ReplayFast.packedGroup 6 0x350417c8cc29e6b1d6441787bd0eba20043c280530dee35146a18f37061e0c4479a852919f13cde0fe82250c623c72121c243070d3cd631e86eb08361aac6998f311a813cce20d8d328e9b1d343de4f3180523b8a743c02907fa3b8c2638d410c263a1a792c2a71e493cbe74f829b1a7e125464d4f2d8c7e193a795c1fd0c6e0892740c63f1d013ca626384eb07fa34ca793c20104613c963498d3e9e4300a47904f23878616e43984f21886234ca329c63b0ca53c7e14382229e3b1c9c69f4f1b87ce1bac39384ff1a7e18bc2084f1987ce07f431b822508220c3c27f86ea9e2f0a1406546538c6e07f41f387590ebe1d7441787b31002203c3e687850822088c27f82850ca53c563e58efd0445194e37585f10d521a342ee86531a7d3c4e69f8f038e4e351277cc3e70c66141c2084e9f853a39fa655cf03009a3a7c5ff806900ca019c0318d3519f234646558c9b1df210cc69c4e9f9a7a03540768c9b1a4201ac3478d3f1a8a0a843958e9f018d3c460fe877f04460a140638f0f878616e40e64eb783fa3ada77cc1fd07ce142420887cb10021e14111828d1a7e3be46a24f039a7a01346998f0317fe035464d806d00de01ac68c8d351dee33e2786c17b00f635143ae88010f0a1a3c77c8d3e9e1709ac12ec25d070d3c2672287c69e0f00140088f0589da0be40974f039a6601a469a80671a32019467c8d3d009a3bda780c3d71a893bfe37586411d253bf640087849df705b40cf81991a72330c28480f91d9d3bde1f2868f1a7e351477c87870f661f347658ef69df33b5477bc7271a8502ae13780ab08ae11ec699802907f53bd6002800f0bfe34f4301826f1a6611ec055451b8a3e146c2bf4ef38666350a778c025198603ec0148d3307da3b440108b5b01da03546908c9b0112007c10282031dde0e1c0e2829f1d593bbe1358eb29ddb0a241114eeb83fa18b42ee4ee98e2e3b9e33d8ee58be21b32771c3e50c1a13341fe471d8e3a0e1a299cc6d193514c629885730a653b862a58edf897a14ba76ec4cf07f93b6e1f2805f0a1e3b667658ecd02853b5e0288143000201ea76ac31b1d893b4e37f86f91a620be46a04ed1804e008c6214ecf87ce10440a08ecd861a1f22765c6330a1e10421a2c8010eb90d0e1a1837b06893b2601b8ea880af015c0e081409d4b07ec7524ec583fa3b12763c1fd04461f8c03d4ec58c5a0174112430d90261da2184c30d06ea0c22761c5970b5e173a721c0751c853b062b58ebf877a1cc20b4c0370102003c055416582d200440b24ebd83fe010410946d781f604a2368c5970aa6173a340c6d70bc61b4233fc6810bc219fa75dc8390f1720743c54eb9896212ac4c14eb78efe1f1411180b912c93ad611b8290902b0af440a4eb38112029a758c6ab0d9d354e355861f0d9d31ce1968327070d31761dc833c98b303ec0b14c5798e6315c62e8c58996712ac6594c318dfe30c23e8c7d1106a1f62659c0b90d0e32ca63bc61b1c6131ce6a98c770df631ca6a9c6ff0dfa31f262ec6f918b932ae315862d1aa5311e07d812e985330a46238c2d01ce32aa757c08901893ab604480c09d5302240554e8d9c520e1c35982d49d0f1aac3694e1d836238742bf42338c9208ca6fbc73b0ba93766062823d01120a026d7c3ed0b2e16642034dad873e0edc1ef45d79d1e36b22eac5d70ad617523d8c3710f721ec23d1c8270f4536b66d1894303aa25426d1c1db03ce26b26cfce8d1acf07e40fa81ef1271339e2d985ce99bb33740f981e103da24ba66eccdd127207544a44cdd83b6079c4d14c4781b6033c6234cdb811202a2663c1b5015131b604480c29853037407480f3185131ae1738128976f359c7434bad840608f400f4b8b86260892548c3b307b12a26142868c94e7004c2fd49658c6e25761f3840e906720cc37d86f91b4520ce6d686ff1bb120961f380610821206616783868de31bc43778d9e902f080432285fa8fc703243ab474d905e1d623a5c7c5105a1d5a383c011002e030a357c23b055111e626c883708d7209c3f142778e1237da131c5fb0d6215fa104c3e703fa1dfc3e282250dbe1042051c6190e2e19e433d80a308f611e4395872708d606c40da82770412173c27486d704c62c543508b0f01ba03bc58286af15c1098e1bc838504c61bd4383827905ee2e2c3508b728e0f06d40d880e9019e038459a8af50d5f0a8403180c084c703a45db42098c321c5c33c867b014611ec396846b06f20e141c1873f0d5e082413183d904d20c0c2788bac84ef11ec13b46af87fe1b5a13bc61904ee09cc58c42778c3209cc0748bb084e718e43274263873e0bdc1eb827884130e7c1608ea91c59028e30c87170cf219ec35b86630d06082439680a305da098c158826d04be0e1c35786cd0d9e0b3c20a873b0aae152413982770d4a1ab43838cc506a22572383ca93094e2a22356c9bd094e270a13bc535102e20643a5874d1066209413b83510e0a1b7c3838bb9152109de4b18bb912c909ce5388a73136e29b42c487090736129c6fb42638c321c5c33c80a305da082433d86b70cc61a0c1398377070208ec131868d0bd61b3436784ed060609dc356841506921cec1ab895d03d62a4a4aec53518d620cc3a588230e0a07ac383ca710dbe152454746ad8d5a0d2429a8c6d0736165463588330e96201441187070a6a) (ReplayFast.packedGroup 6 0x1da43e3882f0ec603e4767814303aa0c3c08882d706c53e0e7b0800516b63d347a58eb29d0f2ffc7438d351ef2346431b81fd17fe3d841f3804d19f23e0c69c850908221f2c400878501da194e69086531a860c6c1138d45050a3e2e1eb82c88ca718ec3294f8382da3c847c1807a9e9b18ec7a64f83833a330c7908cf90c6e0f9c3ac875f0eba20bc3d988010f7a1f343c28ecb0822350c27f863b1e560c3c3a48d4108623e0c6994f799ef22ffa7c0c0d517fd3d867b08d311a6a01345ff8f811a723e2c68c8e4b19f23a1e0358e869c9714247254f8b9a6a2ffc7c0863f0ca53e06698804d1f0201c40358d1919363c840c2863707ce3b1c03d8285051a1d7c3ae8d3f0f66200431c87cd0f0a10445c58f2b09fe350c1878f898d1a17c43754f819e4234c40268cf91e8e3de468c4f4782f23e02799c6111e8d3ca67998f289f0f18bc24a895c9f0b01ac7438bfe9db317c43464e4b87ce392a18ac50f062a3b627c1c60d09ae0ff27c0c07b0fc60c4a7bcc06d1d0d392e31b8f7906270c44795409b9a760c4c5ff842901351d0e7258f7c81370c4c5ff8d3b1a6a0f9c7b08f83087a020469c84350012008401c80371a66330c62184cf01363a043a18d1900c218dc20887c7105e1ef47c083f907fa350422b84630bfa34f432785e90cf21c5c6a2409b86262ffc69d8f611f06020401c8cc3086a34cc21e8d3919f205cc04d4f839a760c4c5ff8f6102da064c0cf8435013634ca7c0c021007a3b8c69944fd8072020227cc4f90ada13f27bdc1c119353bce0b78cc28e8713fc2838ef302cd026e69c831317fe34d41f38cf900be14247bd81fd0c6e10443e3882f0f7a1d0c3b18f810102008401c80371986310c07c84cf0006044c04d83f89f0314241f3805f08221f1441687ef0f8e20bc3b181991df6330c07c8033099e044c0ec85449ef734d469c8cf90a12017c69d831317fe0f9c68c8f7b040218fc1188199061e0cc46618d4301f23b627bfc61304e53df601780f9099e06dc0894f7b9a6a34e467c85091a763464100863f04620cc429889609ef33bf42084f619ec234c27bbc5e10d193d367a686ea9eeb0a141624f699d5a326a7b0c43d1a721bdc37e8d431a823d7631d8dc09eb30ddc15445d9905a1d9a189cd3b06263d742ec4f55862208922ecc5d91eb205b418981851a6203840ba817d188633e466180fb1e6600fc218812f1a660be47b04f3389d613b47b08d329d3f149419981648bb70a5c1c345d99a6a015418985fd1ed217647688f2d1a3203547788c9b19f23ccc79d8d4285e30bc417383868bb3015418985d900f6176c3af8d190f6639fc3e68e9e8bb7015403d8757105a3adc64d8f550112176a5c5c1fd17153dce70782ca9ee30be40964f6f9c960ff27a5c327065a3c2a799c63707ce07f418d850f1d961f2c3e4880110261e143b48227028a3cbe14281bf1d5939ee35983868ca7193c30a84408c6b0b5c17882f31986350426b80f9022d0c4e1898053009e346464d8f6d1ed1176e0708c42862739ec69a8f330ca6350c7978d190c6a07f42128d39030e01ec3ae88010f0a08941898d310bb63d2c69e4f6d853639fa7a7c5ed0bde007a73dc0550ca6350c7978d191e6a33e477886531a8601547978d191e6a33e40fe863316b603b469080d501c2326c62180891eaa01ec0b6818502fa34c4661803f1dde03ec73d8f4f0f9539ee1f384111cf613fc0e280c502ce0a5c7b5c325070d3d560fe875d1e9f20043c282231e7b0a140624e7b87ce104427f8e7b01853cd61f3831b1d963cac77ecefd0f953cbe7b48e7f05363a1e06a8c9a8ca718ec7a48d3d1d0e346402986531a6a109469c8f331e5e34c40c385db00f53cbe2128d3900a6062c79a807a8ca73a1c68c80531a7a18ec7978d390ca6061c7aa807a9e6f01ec0128cc29e5f3a1c68c80531a7a3c84329807b02da06140be81751a62330c67c8f4f1e6d194e3ae865310020c3c79e4f258c6e0f9c18783331e5633e43c385090f661f342084e878c762d6c1008f251a6a109469c822f0462106c1988335067634cc6988cf907ca00a40c5805100f61d6441787bd1d0e3b8c1fe80ed1a82131c69086130d561b341d282949e4b080469e863b07ce01541178231061e0cc419d8d3119f205e4792807b00023c8469c850902861da440987c91d3e1044690862f01ae34fc1538c9a9e4b01543af87b30f9a3a7c69080d71e4a326a74fce9f1e5e34fc317895c9ed303b46904f659eca35127b3c29704be023c1234f6587ae10527b1c5fd1e593d863068d409ebf015477c4f5d8c7a3d721aac7170d9e105416b83c506a93d762fe864e882b1c5c20a86cc9eb7184479d4f59830e34e27abc4f105f21b4a7aac0291a6618543274f019e020d927a9c2f91ea305f46614f4f866605d467c4f4d8bc6193a7a5c63d1e9318443274b8b8c6a2e2a7a3c6550cf93d161e083869e870cc41184f4187ca00a41fe4f3f8caa1a3279ec7851e5539e60c78e789e7718ec3274ee59dca19e279cc6111e593cde2928e78988f1aac38b86cc8bb71d6441787bd0bb6106c69983e500520ff41fd8ee3099e3cdc26384631a82330c6a18c4305f20c6c01f8cf9031e311a79bc3e51e6d3cce0148f328bb7014c0fe87590eba20bc40087bd0f0a08942ed86351a86106c6998f3780520ff477184cf1d0e))) (q (ReplayFast.packedGroup 6 0x8941878e791986009475b8d4300ee1b743768d451a823e54328c07707ca180c1fd85dd08ae19443328d3d0c323c0275bc0731cf2330c03b86470e9210646a08d330c02366e26b868587ca0ff21aacbff06aa05d46554355815601dc3ac875d105e2004407878504da34640fe862d1daa088c7628d43061e191c3a486eb1a821aa43008f031a7e1a1477583e51f2909b63ac882f0f7a08cc05582c31a422ffc03b8b5b040201d43258e43045e10641988323053a0a546998d431a7e0f94301802907fa131c34786ed1a7a35146a0861904da3ba2119c0771a623de41618d2117fe0d540298051009e346467c8c9b053608ca1aac35517fe0614655c0ab17fe01ec0148f9486ab0b0c6908bff00ee0d540298051009e346467c8c9b05363ea21aac0ab00ee1d74400878506aa3de432387a980ee3e9c781830f067634fc68c862909d707f4112435581562ffc67c817906a90d860fe862d1ea90d563ae88010f5201dc37d86f51a82350c6a286470d563e9c781830f1a7e1a3c69e861906a902ae5ff8d3500aa13ac03b862b07ce02ac27f84110f8a20b43ab8eb70f9620043c287c7105e1ef41618d21195614947d88d430dda35046a283d71de234640fe8225061e3d4c1b04cab97fe34d402a84eb00ee18ac1f380ab09fe10443e2882d0eae3adc3e488130ed20b0c6908cf91956350c3768d411a8a0f5c1b3836505f20c3c66181711dad32ae67c8bff1a6a015427580770c560f9c05584ff08221f2c40087850f8e20bc3de8d9b1a3207f411181751955196632c8f6699570a1403b862b07ce2ffc02a84110f8a20b43ab87c7105e1ef403d802100023b447678cab037e02d47b44eb782da067479b4d9b97fe34d41f3820106621924118800500da326c6558fae815734d42758eb719f2065c0558d4317fe015403b862b0586348432686ed1a8a35041eb8ef11a32082441687570f763ec40be8cc305f203ec2768d9b08853bc619783649d6f02ac6a18d3509d62ffc02a83e71d96143c3e2882d0eae05d403d8961004a067466140ab9a6a02ac78184eb028a0ccc2dc83c3032e0b0c690873317170f5c1b24a1b9cf23d42299c1fd1f0e0a3478a40ab8586348469a84eb0a66346467c8bff02ea286c2758bff00aa01dc31583e70586348403d8021005200947688d3319863e0c6a086011a8a035464d8f11011220b43dd80ab14db34f43478f1c943707f45ff805500ee18ac1f3875f0eba1ecc40087cd0f0a103c1118f031e2514ce67c8d3516b608041988649046208b41e0806d053a326c69f8495150a29b409e81c9143513ae03b8d3109d634642998cf9171614947bc4b8b89d634646988bff00aa3adc3ae8f471002350c3c28b8a9d6f34c45ff81851a6213ac68c853319f22ffc02a80770c563bc47d8806b0f76326c4168eb69f632ffc02a83e71de201ec0028cab1da13d1e0fe80770c560f9c3af875d0f6620043e68785081e0894111830f1e8d3eb63208f3e9e8f3e9c3208f138d0e34fa299cbff00aa01dc31583e702f23d1c18883130042000476887810f0e1e0c41787b310261ef43e687691956103c09f81bf016e14ca275cd3100ee3de403b862b07ce2ffc02a84eb09fe10443e488130ed21f1441687570f8e20bc3de82011a6214943248cf902f23b5c03d830f00423b44655823089d734c403b84eb19f23eb47bc44eb9a622ffc03b81791ef234c45ff80550586348478987b30ebe01ec01480251da234cc66184eb0c9201dc5ad86fb1f4e35046a28339066a1aac30f86cd1e161ce41654f138c9208043e68ef5045e01b464d8f871e253ebe0668c429de301547784fad8c923eae19d8fa69f533de4119c07104020cec1194ef585360a7464d8f871a7d32ae1618d2117fe01dc0078ef5015632aa7d3c0770df61bac3558d409f4b18646234f9f9f3e01da7d1ce9f1f3d3e667cc80769f2308047c84fa180ee080472183311f3f1bcc6a14f9d804a060c03d4ef19de201ea7cdc50908213e6637f8d309ddb07f47764f9380a63e4c1008d189f2f15a43f5c7eb104e1fe27cac4191a653e4e02980511a3233e47c8c32f1c853e3e31682e69f0b01bc72b4f819e6a3e027c1c6ab1eaf187c7ab4f438c923d0a7c0ce9f1a853de637a8d429d3f3a7c03b4efb80ee1bd477d46578cae15fa7b0ccc3004a3ca60be807a9e43186478fc6551e031c5c33c4efb9a863a7e6a28e878e4e1a5c69f4d3b8e9a01ea0a1c0f902e6050a270c4e10afd05160cb8e9e813716c42e94077813601dc0378c9b00d23e0203bc09b009a34ec69a83e71ec201dc032806700c633e468c8c9b0c6e1474743843d1a72142420887c910261da40e08177028a0c3c7804e8780c6326c06d8d208ca710cc699451d83823bea03bcd3b01363e1403b42e783fa3c7a03bcbff19f205d47bc8cf91a6a346431b81fd1ec20f9c02680771a72142420887cb10021e1432982c381da2ffa03bcf7900ee33e469a8d190c6e07f41f3804d0586350c2878ecb06361f2c3e4880110261e143b48227028a0a140df80c685872ffc0768d2101c2310c7908f7900ee33e47438d351a3218dc7b083e7009a00140088b5b1f0613fc28e84110f8e1f2c41788010f7a1e147c68cc31dde3ca409782e705860d941e58387039a3d2e14b80c6858707f41878f4b06ae089c14282c29f1b0f9c20887c91026) (q (ReplayFast.packedGroup 6 0x3b4c69883391a890cb63288d2119f2073c0b68d350db6346417f8d311e6a350c1968d448dbb2d6c31a46db815600e40e7816d0ca7019c040465199f2194468c8f811a69194605581cf02da01dc3288d3109a6350c37686f31a82286c69c465180ee1bfc69c80770df61bd434e8d411a86351469e84ed1f4918d61648e0d0595147e1dc8e0e8a3b20343d742a38156134c6a18067039e05b403b8d350c560f9c2088ecb09fe33e41978414839f34d40558077039e0a8c69c86ff0de634c46a18d450332134c68c8f25064d134e033875c8547073c055819b1a6a0a8c68c82ff1a620cd467c8f351a86351474f8d21065b0f5c1b28367065a2d6c7b982c889931ecc3c3433987ae0d9a19ac0ab033600e403b806501f63c146a086ed1a860ccc2928e7885ff01dc37d86f51a82350c6a284ed1f4a29b2151c0ab039e066c01c8d3500ee019c2648cf9054634c43ae8d4308661bb46998d4109da0be41b1812f061e03dc76d42a3899233e405580670402073c112819b00ee34d41f386fb0dea35046a18d45086613b43248d3305461f1c41787bd1f4a34f434e8d210ed208c40008339066a19441fd42a380ee1bd46a186490df6350435584ed1a8a02ac0338201033618ac1f38b5b08223c6c27f8339066a156c39387371a7e38647c382ff19360e1c151822e899301dc2648d3105e71bd46a186490a4a3eaa14fc56d0a55089605580770c06194a0e7c0771a6a18ac0558b5b1986073c11286f30df2350c6a08d4509a61c9c1938d3f03261a5c67c8d210a3a0f5c64d835f05e60ba4164829f0bb5134e03b862b07ce0c3c1998cf90a12050c7668410864f01dc3938d3f0d2e2e2c6904111836e0442112c1cf1a72134c68c80771a6a0f9c1128cf90a3e35043768d431a8a0c9c7438d20864f3504055819f19860f5c1b28367064e0c2c32980770c0200cc26b8f6f0c6919460558b5b08ae118c3e28c428a3f3e046908f351a861aac0558077086634cc77b8d3d0c323d92112c0ab1a72067c66183e700ee01942198d330c0600cc1128d410dda135c6a183fd066614943df836302ce204c16b80f71ca1089666180ab1a7210cc699803300ee067c0fe862b07ce089420887c70f9620bc400880f0f7a1e1479580ab086634cc4b085251a861b7428f4225815634e42198d33006601dc3018065033e0f9c27f8225061e1b7c1b1836502ce350c16b80f70d563bfc2ad84c71c99089609a81fd00ee18ac11280ab1a7210cc699803300ee180c3158b5d16b21e04207882f0db6203c3de851f8ca23512269c1cf00ee02ac033875d1a861d8c05581cf033e019c3ae8d430402330c03b8d350c562d6c3768d41086634cc2648cf901f2143c7678edb061e08ac1b18365073a0ba41d9838705463dea264c0ab00ce1d740cf8201065e08ac1188645082a147c74244158156059c0048080839f073c16143158dfe34e20e7c5351a62330c03b8d350c562d745ac831519f21dfc6998603188e34640fe86f51a86149420787a9044a19041878d3f0d2e073c690440f80660f9c3c08787105e1ecc3de87cd081d073e03b86fb1a821aac6a28525015606540328b5b02ca3e9c0b387270bde177c07f83c30e5234fc0e7868f1a7a196420a83d5070d103e1fd83fd0822103c26984c90b52112c2b487eb0a29311e055831519f201dc0328d3106763de25ffc0810fc3001c06247c59e1605a219dc201067639923bfc43301550c566988cc31a6a02ac07c83151a861dfc68c80670f8a1da669a86490ed10c561f383148ed30804118822f061e0a6c77a8c9b0f9207044098769027d1f166988efb1a411dfe03b83e701563cd41b086fb1a861e046a0882f08661ef4699860300663bdc1fe8d3d098e3e946a2433184020cc4324822c8ec71bcc69c4323840208c4117832305291d761008f4286ab20d43f040ab97fe1f1468c80530f8a34643bf83550eba02ac69c8bff00ee1bcc37c8d431a82351429486ab19f21d8c6618ed31f0634cc0148f0d1a7a186438b86ce8f8b1dfc1aa80ab1f4234e23b1c17b00ee00947ce80f90eb220bc39387bd0ec634fc3c18d330f8a1a3c69e47c58c3e311c38b84c71aa60b5c08b478387ca180c76e477f86aa1d7427f80ab1a722ffc03b8d3507ce18ac02a84110f8e1f14417882d0f7a1d5c37c8d411f3a330c03b86f31a863e0c6998603005201ec2a083fc8ebb0d540558d3917fe01dc37986f91a8635046a286651a3207f431680530efe33e419987490e4e191c69f8d350a660f9c64d806b1cf2330c7ce875f0eba1ecc40087cd0f0a103c34382228eff01dc3798d430df235043328d1900a605ec3bf8f9d00f6330c0148f831a651dfe03b86651a3218b43af875d0f6620043e687851d8a0c3c3a486471a6a1c6e1f38f9a8ccb1924198874886ab02ac161cf991a7109b614d8eae846701d472a40ab80ee2ffc11984ff015614846a1852319f21bd469882c31a422d6c3768d451a8209b468c8ed506361dfc3c1882d10261d5c3b481751dad09b61eb820100ea192c721822f06460a54179871b06ce152c340423381562ffc1198f9304da0d5467c823317fe01dc3328d430dda35047b08197143713b47b8466584da02ac1aa8cf900e608cc5ff8333143632aa136c0ab06aa33e4039823317fe01dc3ac875d04da20bc4008d19101e1ef43c281fd0c5a) (ReplayFast.packedGroup 6 0x17a433c47b3876a0f7a0a1c05716b2050c3d9450f8c723cfa196c6f91a550c6e3088272838f3d6c693414396b2324402b8143193a10f42138433193e204c64c8c97038e1f545ad878700ca323441f87d3102232541968811192a1e1c0328c8d191605bc0198f8d0a1e0c6a41fc319107e1f3464a84c906c10cb61968ca30dda0c6a41fc3190f9a132441f4b5b984e1fe43dd80c908fa0c643e98811192a20fe2758ca7061e2e2a408c6f506351f560ca819b033e323464588111929050e5ac8c9100ae14d42de8b5b1932071c5ae8c9502861f54646850902ee26542ea880107ae253c4be81d712811f5603287d4863720fc65241438c6e05b40c98199191a322c28484110f920c343f981430a8a0c3c18d84cf09a2329464b8ca3086a1d2464f864118871a546504b5d8dfe1bf437b8c9f19463d746524b5b885201a464f86f31cb232923eac7870fa92d6606e805694db17f41394a1b877a0e1a4bfc3d705950c96192816692cb0be427949618c86395a4a8c59709e91fd602c87f4928734bc69380a31a5520fe3938ca6906b0f0c417c5b91bf520b62cc847e8ff300bc3fc48278c1a1a1240ec6a100ad142e691850b1a59204e31686371a6d204602f83610ff61e047228433192e00cc2518c70839307241dd83bf04551fee18887fa901f00bc31587f91e1210420e5c5b9039520362ba85ce9017019c3e248018b66072a3ffc62d04451ff635086991a8d1fee18c8efd064d1fe622e8c708f971f2c18c47f7850632923fac3390c6e0a1c3e547eb8b6637ea3eec73b07c11f5606e80e9184d1f4e247848d19411f2e3e684c904451f1614e87c18c8a08ba3dec97f12a2075c4a147b981ba1ece0798c928f5f018478c47ad856a37fa3d5c05f1d9d1ea60298ec68f4f1c2474a479f8e123842299c62f0a651e6e0308e4a8147195405142578732095a3c3c03701011dfe03180808edf013c7c7476980c23cd23b3c3e71d950c4e03083128ecb03f463546f18dda1bc20fdc1fb1d051d8e0fa8da28ec31c2474c475f9d2e3a4a38ac7090e2908360fd820c837b06b40de43f787ca0fda1fcc3e507f11d1e1a58e20838706bc0e1422783fa089a208c3e70821088e0fe82228e870efc70f43978e120e5a3a0c7091c651c463848710881b0f9c20647138e121c4a36ec7b90f4d1b6e3dc876e87f720341fd4659901a202a328c80d0fb9177640687d48ad31ecc3af40039002000a28ec8010f95146e40e87d28a0b20743b04501904e1e6a1b8c83506e10d4641a835087fb20fc1fe44c5907e1e7a22ac8110bb910563ff8568881f1fe42b444078ff615a21fec7f50ad10fee3fe856886e31fdc2b443658f5a0dc21a8c7ab06e1000e3a3800286771c5c30c8ee6867318dc030848f12b90cd602d8f86865b0674783432b8a8e3b0a193c0611e550c660308964862f06c474e4315876638b2081c1b30205091e1018246845f0804117422d840208b217fc3f108a9086e0ff821a843307fc10c421583fe085210bc1ff042d08ae100822a85e70fb420342d5840a0b52174c3f30989084e0ff8212839706c40e541d1836207420e4c1b103910b0e1cd8e06850701c419d427d80e23a02112c2030cb108260368f6c839f168471241c780b6018464841b986c60e741b24077803e17b4117405780ee34d40e780611a3202ac02b8065067606e402d8c9b0102001c06180c5038e0a9c74241bb897a14aa0dcc0771a6a073c0308d1900ae02ac0c982f31a61044e0a3801e80ef02ac03b84271a7101de02b80770dfe1bcc37c8d311a863504043c5291b7d015e03b80571a6202ac67c808700be34d42138314810f015c161408384fa0ddc1414057810602ac02b8d3919f2017c2138d34810702ac02b82091a71015e055805709a63e7a02bccf91a32089469c817719f234641128d3900ee015c7d18d2080af33e468c82e90106330c02b8225067234e2041c05d039e02ac1128d3900ae01a405582ff0101015e03b805d039e02ac20e8d3307ca089469c806907de18b40fe8b5d16b2066466180f9099e08c401987c10f761efc400882d10261e143a087670eca000c7be81130106310c0dd81b900ae326c043831706363a246a1431780ba07f41138f2f027d021e27f8141037e030a042c0691cad015e02e81c100ae021c042813f0a0a140418b83190ad20dc428e87fc85ff02ac01e803705fe34cc3a18c4285ff02ac03b8021007a1e0c69942e980ee34c418a8cf91a32089602e822485870894161423180661e0a112c0ab0413109c0e7c32d039e05b403b82ff1a62082469c86f31a863514199832684130bfc69881cf02da0cb41048d211a8a0f5c1b38365064a0cac36e4209865a0bfc69883351986089403b8d350c560f9c0558e9f1a861bb46a28d41086634cc01982311a321a5c1048d3f105a1eec1fd869d08ae3c8469e42a38caa19e2118c32d05fe34c419a8cc3015601dc3768d41086634cc0198d45044a01940e7816d1a6a0f9c5ad820105460cbc3e3836506c608ac118882f079a0f4c17485eb0bda177c2f487bd070e0ff41fd8241082a131c22b86cd08aa1c6428d42ff865a04d40e780771a6a18ac0558b5d16b21bfc37a83511a7208942198d3305e6346417f8f2b081e330a179c0770dfe0bcc69c432d839e33e477981cf02da19446908339065a34e219cc0770dfe)))) (q (q (ReplayFast.packedGroup 6 0xac6c98439087a147a651c02d0496082a275c03305b6083202ec05d062213aa650c621043132462b5852e98d70e8c7134c47824a37e25aec14902052b5e30b821694df2b5c6ea46538ae6173a1fcc0350c1e326416d830d8f860a6410640319baa00ac6c9830d1a9229bc6ea83f9061a194c6ef8d490062183c63540318ca6377c6a48065006210d46238db101f600d46778b5d193100c63298ddf1a920b5c648818d19de00c4106877b0efa31ac64cc4cf0d0932460328080988f019421a8db1006a311c5aec7c305320834040818d03262d72635c4351b61311e01a8685098e133c677818d025d2d766d482db19dd194e6a486530056364c537c021007a00e401b8db119de3214267824b16b10c361fc8dd500760c346ef86538dfe2d746d4430d80760fe43298db700ca00ac6c98bcb061a185c6aa843b1b8a1ee41398de68ca700ac5378d9284e309c410943f98ca60fe465b46538ca6321401b8d0d1baa018c040816d188e355402e8c6b1b6e142431b84110f9a13241898da9033233bc07c87ab037e3ab4142822298d7018c21484231bbe31ac6e24c4780c600ac6c984e11bce311c6db84290d2e377a623c06309c2379c3298c85006e34346ea8bcb00be142431784110f8e39146238ddf086a0c346d88d490c1e00d4387845719b5311e6f3802b184f1a5c6c94b598c1e082c71d868494df10a4211851f8a3e377a329c02b01ce364a28fc6a11b890fe601580db1b250c3631f86171e4e08bc10c851f042d05a63118218827f10846db402b94de32dc09f8c850056034c6e2402b805610e46ea402b82d235542178db10ca633bc09f8c85005629bc65b880b1bce309c6db83350f8e39143c18c90827f29bc65b81691aaa202c6f38c271b6e0cd43e38e450ca633bc09f843b087210bc6ef8dd5046236c209fc1691aaa202c6f38dc5027e10d419c413f984e29bc0b48d551016019c3c38cb71bce36dc19a87c71c8a194c6778db100660fe409f8d0d032a375421f84cf1ec61a1209fca6f196e05a46aa880b1bce309c6db83350f920c343298cef01f204fa1fccdc502d23554033880b1bce0c3c793863f06731a546ef413f82da016c0e0813e82d305a46ea865319de29bc65b8b591bbe10d46d88033099e10ec2148dc51b6e0ce43e38e450d0a0fe42fe860f08ba3524642803b04ce085a5aec065032602025acc1691baa2d745378cb70ca633bc0b48c471a922d646ea4c479baa01640188c471d4a07ec6d48249192f2e2c1654c478c5a1dd40648223050a1bfc1648da917170f5c6f6416994de32dc3298cef0866109c21c843d1b6236dc6e28ddf0066123c19c87c71c8a1ddc63887f908ae32145c58169033e06546d487fb1a192e2e124826703f63522329cb8b1baa194c2138db68ca72e2c6ea819b0072194c6aa8b8b1baa10f46ef84391b8a29bc65b805b0c56123c4ae87cd0992311c0328d0d06c236a402d862b12ba1f342648223050a3e2c6f64c47971637540cd84fc971700e45c58d0d00ca06340404b8b971637146238c918876377a623cc271b6e142429a81350a622e2c6e28a6f196e07040bb862b0e361eac3e380011c8a10bc6d886030e1e115c25b8801192e253a613cb8b084637125c5ca6f01ba32da537cc2714de10cc6d84a6f984e29bc21e84391bbe2e2c6e24c279baa309c6778c471bbe08246aa84351b6200cc2678a6f000e00ec6a4860f00c610a43428ca11b6d311e6ea8c47190a32446d48c991b6210bc0748dc49933309c6778c47190a00ac301823114de1f0c01d82991bda35241058c9587ae09241654c2780c600e4040819914de36a46d884350dfe377a537c0630efe309c6ef82091aaa10a421d843d1b6e375465180890b7a1eec64c8cef031a34342988509192a0d241a1831114dd326601984cf07f21a1422b860f1d92099c6a44c27993237546238c270872371264ccc471932328e6138dc4993332642118db699331dfc3158c9908fa1c6c686819316b932862de87ba9937172c6f64c479936311c6e24c9f8df637a264ec267014d326e0448063006e108c21784391b6e36c46ea8c990b7a09b46aa4c9980c61eec1188cef0102325e37f8c95833236a2648c6ff1ba9323615080c4988f018c6234c8b9886364a635cc27188f1a846c986951bce310e1508eae984f03a46424b8b807600e401b8d4919de32143fc87c30d2a1a8414c8de71bda364c75282a11f1636a25aec6ff1b512d661f18ad78df237a23fbc41f0fa71a546e242d98eb21d5c3bb80c9041a082c11184eb07220b6411b83ad06a21f163d0831c8f83014c7ce44878e7e0f3439a4483890615bc24347b98c6e0184144848d0f9516f631b806101923cf411144e7854e191473144e1854e1f020e4c4e709c1050e0a1806716b2072472a8c9883932d640a1806700ae1fdc3e28c9d17161f4c6138c8d0a1207243dc85bd148e2b5c5ae81e10baa32541eb8aca984f064c5ae8c949717202c3dc47c580ce10f464f87b90f8a310a3fbcb590286019c02b80810012008401e80370072325c6138c8b08ba03ac64987c519421f4c3178b8b193e10f464e84cf07f21eec23e840b0e36141c3fb8c8c971718bc3fc87bb08fa257402f8c8d0506059c5c58ca48e37017c38d4b8b865e1bd464a4b5b8d421a54694483f859e0c0a409c649045d204627882f28fab) (q (ReplayFast.packedGroup 6 0x37a43ac8e450dae1ea41428099179637b439680c5000e023c17e82188277050464f41178056308c08b81851b51045e0158c23022e0bd40be8cee822f05b41388d0d022e13ac6774117813207fc191804501f60bec10c82130bca007c5d6808904fe2e2c1b340998056308c191806b1a1a05d4191806b00de36dc0158c23192a377c189803109c2355431b8d0d00a602646e2826d05ea33bc012807b0eae032411180f9064e0eb40158c2300a60bd4677802500f61d5c23e831909161d6473982f71bd20b5c08b84cb027509b604c802b064601bc64a80050432188c221413b8056308c31b83e700a607f419180b300621a0c5e48bcd05ae0bd417b8cef1bd2009403d87590eae39cc3a280c908fa045c11183190d42135411c848905221e5c20a409980620c8c2708d5500de36dc31b802b1846014c0358d0d192a377c1a1878504460a1419380c7037e026400080290f5636c4284826c813312840158c230c6e0f9c02981fd17922f3403d87590eae391423e83190e3610446ea850d027610ac3a28db1089a180c15780990e1d0d0e0158c23068a147403d871b00521f4c6ea431380620c8c2708d551a1a00ac61180531b520d0c189817906221fec3cd878512ae37541a2855900f629c401484a90eca36c2270c06d09c12a26544822299f317ac76c4cb78dfe10646ea4c27984e377a652c70f1e120c6264dc045045932560188c278c2e09ca3fbc03f02611f4e2158db08daf17f43118621194a36c217dc04505f61b5a3b2c42b1b8917663028ca28b7b188c02482f2892319741234475805201ea19cc5f10bc21b4a14ac3d1070d09b62158dd4806300ac6118031027d050602283011941017617b8218806301746ef8de7184e00ac6118031009e32dc0298d55009a09b2018c14100ba377c0188d4909220ce46db8de70056308c03d87590eee07ec12486971b2637b44bf8da90dfe1fdc6ea41418056308c0a080ef1b89050619c8db70056308c0c3841f1ba900c619c8db70056308c14a8cef028232dc02780311f3a375406c841f1b8900c60a08cb71bce01746ef8031184d050614a8cef008207fc24883391b6e0fbc02e8ddf0056308c044806f003e03dc63681bf09d616f403d87570192176423a84ff02b2050468645bd8056308c02880531a1a35540ac8e5489d700ac0be8c22852b0ce46db8295092632da23ac06f018a395c142864b08e9124e02083ef03fe01bc044801f01fa00ac6118bcb18da03141df80ed1b263bbc2ed40318056308c027804100ba377c6f38757019200c46aa828d0ffd124619c8db700ba377c6f3802b184600a46d884170fa50ce619c80210086010401f8db11a9233bc0158c2300aa12441a28f28892301746ef8de71bda1a5c6c986030ef613ac0fd8c951b5111d63ff8d54867300ac611833901aa32da018c05d1bbe2f2c13382170062188464f8da8867300ac61183391b8a11d401485bc88eb379c0158c2300aa01746ef86290eca2574249849108220ce46e2809717922f3423a8cef02fa01ec3ac8e45194e16f66d884ed88e2336a23acde700ba377c314802b184601543b2841109fe2574249849106723714044809717922f3423a85bd1baa13b42158db1194e1f0c2b4807b02da326c2ad4ca78c060aba2dec02b184601546f3805d1bbe18a40c3871b00f634343ab806b018a16f46aa829b184d11d602e8ddf067237a423a8a6f8df2375223acdc500ba377c6f48de70d2e1bec6c98ded1b523bbc2e583d7096e1cfc23a87248ecb0ce46e280890056308c02a87cd0ad21d9403d80ed030a05d40be81f303ea061c6c98da91a1a33bc6ea806b01f637b42e583d71216243400f476580ba377c0158c23004e00a40128d491b6233bc311847105e610ac2788a6e8673379c19c805d8056308c02e80ed1b251d2e307870f0416115c1248ea8855f1a14387858b097611a428d840684d718c4776422d8c2e0bd410c42098c1e1c3a02ec02b1846017409fc0e11909022e30b864e80bb00ac611805d0042009c1168d4880bb330c67c82af0056308c09f8d5500ba1d5c03d405d9bce18c40458da9055e032402e82231a1a0a1414682c5196e099c135806b1bb104fe6618cf9055e379c0158c23041232dc03d875708fa0cd409f42af8056308c029804f1aaa082465b408b998633e40158c23086e375404580210086010401f8db11a9233bc3078c990f8615a403d8055027d022e66184371baa33e46f3802b1846022c6778025055e10b42108db11b6e133c02a862f12be01ec27c87570c26032423e864f12ba18fc3438ca6855f022c0158c2319de0094661843719f2379c0d1842104fa36dc6aa80550a6601ec65b8757011201ac2de425d899e2d62045ccc3086e375467c802b184609740c78d0d0116099c6a480270056308c0288cc319f2379c2108db70c5e01ec3a5871a811710dc16582c51d66029c05683cb06b6003c04584711cd20aba12ec02b18462f2c498876501aa07b465b89591dde3acc1e5825c99f300ac6118437030e37523e5c2850f95330e6e28cab805603bc6114ca784463552652cd9b1bd1147e0158c2302f205c46d482f519dd0ca612d8386864732dc14ac02b01aa308a138c02b02ea308a116c26715ad00c60188267042e3af42ef85e105ca0c8c14a800f045a091c194838680630bbc138402b8062) (ReplayFast.packedGroup 6 0xa34473c0cb165d0b9e1bc838504fe15f40d98571036a0b9c5bf8b0f11e22d541288d3511ce121269acb5504a206cc0da88ad08c6239c5ba48f186f20e1413f88ec849b2c345828b0b050e093447248ed836606d447842e785ce0de41c2827f036606d4476824d049e2c2c478c21703fe179400f48ed86f20e1413f88ca915b06cc0da88ed11de007a22fc8ad08be116c58948ad962a118c5c840bb836223c447788ad01762cc42318b04919706cc0da88c91196007a473c3ed1192007a173c379070a09fc0d981b516360b9c00f81ff16c2092c46442e786f20e1413f88e716d62c6c0da81b107da0fbc5ca8ba1005e18dc0308d3516c2092c307820b05ce1dd269ac5e5042d0b9e06482e704463c5c59d48e7836606d4100801f0bca239c58d8b93042e2d825c9c24b1195239e2b8857d07da121469a824d11de2e4c47385e504e52e4e2f283ed08c61a741398b929a6b17941f68d35049e23bc231821716ad34de34e8b929a6b085c58548e78d3a2c62472c1b3036a239c472801e9a6709345854d318b3e0e947514cc383f2330a10ac2f7042934861f983ef0a59346630d861909e534361018201055105760ac815d003d33be25e854909e91b1e1f683f108fd1b0e36186c70bf5057e1dd85b702be0732369c5eb0bbe1b4a662c449088218f472b47ed8e9e1fb212cc5b7029e073212ac25906d60952661c1ef03c6268a65bc1ef110d32ae2da8730994b1a046cb4ca382a6069a64fc59b0b621cdc2e9474d859a02dc3a64c978b5e153c2e74c95876e1cec61b4c8b859a1d325c5c59b171532161d083b70e720f7a3b9c3b305891b5e39d83a10b361c843b986d707421cf41574c5d87421c8a61bc39d06ba0f72613c5b10ba1308e1db873907b92f3634187a69793187410b4b8b8e7a1c8a537c5910e2529b617c86ce92af1ac417448278d6603f23fdcc3705851f963418e9281371cec04d43458b2e0d123f0c55d0e251f4e166834d05c11eb62c1853f0b7d1d862c8876088d3112c23447ab8a721ae43824455897614e428a422984523172001c00308a91ea6334871287f70fec41d4747898a1b7c3a347538ea61f9232ec6bf0cb91e6e2cd87728f2f1c4c3c1c34308c91dce2d887370ba11db633484648ecb0b3432ec3950cb91d361d785ab027a1b7c0e1831d0f461dca3a5c06d05591d1639b85d48207130408146db8db61f92396c2790c3a086236bc54f1d260edc2d887310c821d2232ec2e30a0220dc3884367873e0b041b34601897a14b22eec5af0a9e17422b4c44b0939148e09283068633178c18c451f89621e9a286c39f092513ae41d86590b7d139e2c6874089bf0be434044d58b66380a265c65f05fd124e1db873b07bd122e2c686b90e21122677f86411db111361db83dc882b11ac26c436787660f7a1b2c4df0afd0d162d7834486c304340de43458a8e17421a1c5dd10750c8e13c823f0cf10c662f8867886270ec41ab876c85fb316c63a86fd19050bee30b8214855f0ec41ad83dc84e3183c651422d831a31620c5c03b042d05c60358dfc827f18dc11140fd81fa0b5204cc06d09cd022e27382a702be032a018c2910f260d92015c031064602640158c230116352401384e11aaa014c0b88dc50842105c20f8ddf1b6237541368cef027e0a1415087ff1b261e040718e450eee321401f874a827f0c8c04c806f0056308c0628089027d05c6191806f006200ac61180e501e2322c642409982e200ac611808b1a92009c0c587750416092401880990645062e0c58db702e200c419184e11aaa18dc0158c230116352401380530166032423e832704460c6414283ad018e32ac6e2842b1b620f0c2dc87310b9612dc22b870f0f860a643d6820a831737546db8cc304e2377c018832309c235540158c23011635240138053045a1d5c3ba807b03f6062c12482bd1b52325c6c94271806200ac611808b1a92009c31c842d1b6208b43dd8ee31b8237a2116c031064613846aa86370056308c02980c908fa088c38d82851a1a03840358eaf190905c60458d490c0a377c5368030828312ac2588ca481ef16c43984099857a364c15082c4811702640158c2300620c8c2708d5500a603dc6db86431cae022c67781411bd205c46ef822d0832107c29185511b623714686802904e21eec3e180c90ad23b141b0807b061e36a428f836284e30c8c3fc8493190908b60458cef028237a40158c2300620c8c2708d5500a603dc6db817114de377a0b8c0450056308c20d8425045a36c46ea8da90052062c09dcd3b1dc5022e04c80f71b6e00c43218e57027636c40b8808b1bbd05c60158c2300620c8c2708d5500a609b46ea841f0a4615442a68dc51a1a05c4662426d804a3e743a68782827703dc6db80490c46106c20c82191bbe375437c8de905ee32dc6d440f7806203dc613411789ae209a07bc02b184600c419184e11aaa014c08b813b01ee33bc022814105ea37a410c86010c4636c4014807b0eb21be47228dd50d0a067435e895481ef04ec08b8031064613846aa8637013200ac61180531796009403d87590eae39cc0648223050a09b416b82e505de37b439683870cba023c123868d041e09842f68bad190a03dc088426d8056308c0128e450dae026419187e1043104ee018832309c2355431b8da90056308c08b8053027633bc012807b0df6))) (q (q (ReplayFast.packedGroup 6 0xab4117421595e22bf4308838506fe15c42bd82711e5a2bac15582890c4e085464d8aff15ca13ec26b8a5e8c4f2c0c38b837907060bec4768045060d09c657e86110c9e2ba4313863f0c7a2bac579828900c209c4316ce010445176603b831b005e02ec071cb1901c62be222ec2ed16010f1e47880ba805f02ec478802e854f03c40718b14849b035c0718b04805f02ec01781918d2e2bf2045c6ed15fd00be03b8b0308ba2bc40458af715c202ec1278655036a06c420f8af30c561c9c580802f0322032c79f8ae30c8a016c3b3841115ce13fc12641918322018402d8aeb054e2b8a0c8c1b306f20dfc0d8876708222b9c27f8163032e06445778ae507b20f1c0db89b8805f00bc30187c71c8a1ddc38785d90dda115c5748aff0c3a3c0222ec0bb00ee0e140d98379036a39dc13c869715fa195430d867d08de093e3508af4811702ec03b838503660de40da808b049e2bc430d8e7704f21a5c57e86550df22bfc58187170cf5093e05d853500ee0e140d98379036a1bfc37c86f3049e39dc13c862d08ba038c58f462d81c62c8a22ec45d1f4a038c593445d902e1c5c30d83ed036606d433d867f0bea3852127c5710af62e245cc8b9d049e2e6a045c53500ee0fd437f86f90de6022c128c5710af62bbc57f8b031602093e30c8fa50d561c5c53684f4811701dc05d86f30dfe00a4127845d0f76032423e86970c5a1dbc045825100aa256c29e807a8117022c321864717a51dbe02982b9044518b605d86970de6189c315862d011609465d18ba70e4e2ea2127c0290de61be430187591c8a1a1434b85390ede18ac31680290c061a14263824f07de09423b7c6970052180c3ac8e450d0a131c4b2875708fa256c3b7824e92cb2f4c5ea8fa517a11dbe1f786970eae03243ac8e450c0609443b7805304460a1469a8b410e4e2cfa4adc0550821022e29a85770af606d472b895b16de14bc5e98b230116033459f495b902e1c9c0708b1c902f0384593445d8052180c11886851dc6131c22e80e1162111760718b07163e0be4096816d031e01ec0288b0886030c0409842ed8e4e2c0a128c0291e621c3c3428457098e09445e88bd70e4e2f62128c61904a22f4c78f8bda84a318643558fa517aa2dc432a8816849f2e9c5d48fa5174902ee05d8b7d05da093c37f8b72849f0bb458781b3036a11744ad824f16a209445c98199168e06dc43a801f07de22642848b7690c30fb41f7844484a32c3c22e82ed12b6093c29a81b30aee15ec0da8d210a5a007c0ff8379070a09e42fa85e700ee2e4c20e842304a1093e0c9824e88bb0bb405d8b7d036606c4430816106661172430c2ed16a2256c5c38535036615c42bd81b516ea25945a384f5099e05cc4328861003d25960d985710af604ac4b28128970f2d4405d8b7d05da256c0d981b507da007c3798b85109605cc5a38f830df22e0a4adc2ed01762df403b8535070a0de42b8857b0de62e1437c8b83170e186435587171f4a1b3c09382f709ea09e4202867e88bb1bcc5c242ed81762df417688e700422dec587857d0ae22e4c01e803b007210e45ba8b55168e2de424087f908ba1f0c14c820d1d4a2dcc0cf895b020e26ea5c9c24f161d239e301860516ea01245aa42ed96f60bb45878b7b0872093a46bc8c9013a21d2176c077036a06cc176801f0bce17d41bc838503fe09e41288b79161e10cc0728aec84a315f42b8825085db2de4587857d0ae20fb45ba848108ba235a05dc0bb01a23d2403b4251890219f2068c1b3036a3d3a05dc077161e02ec57686110c9e0e141bf86390c7e0aac12840bb8176034421e8b7a81a32dd401d8039168e0de41c28279161e15c42bd8535099e13d421d8b7905da1174068809d13f9117e21b845e817702ec5874251836a06c406688e6849b06cc1bf83830362058c0b58197067d02ee01e8aed085a117a03bc07701762c3c126825116e9117e0728b7884a300f4127424d81762c3c5bf8077049a09445aa803b049f0384576424d8ae215f41fa848501762c3c5bf8379070a09fc12640d1939600e40db8b46817701dc01080bb163603445ca824f15f600ec01c8d3316c22d340758bb3087209745de424f9c6a02ec58d80cd1675034658d803d01c62bea05dc07706f20e1413f857d0ae223c422f8b93007a00e424280bb01a203ac5c840d1887634da05dc24f08c602ec0688e3516512e4e03b88f106f20e1413f845f1c6a2a860688ae288bf15f42b88ae1007a00ec01c84851a661a7458c843b08be10f45838b130ae215ec58b84f5099e2a82478c0e31c6a035c58248e59c6a2ce2456c4630e1d0b9e0da81b1054e032a126c46314a902ee0db89ca80ef0de41c2827f11da0b9c1bc838504fe06cc1bf81b511e2093469988ad00ee0aac100801f017623943498b1c91cb118c5cb40bb96362e4c5b040779a6606cc0da88e501762f141448b6b040201da05dc8e5036a06c406581b3036a2db4100801f07da02ea5cbc3ed0d262e5a699cd391a662c6a126c8f105ce0de41c2827f0afa06cc1bf8571036a12141f6801f04020aac69a8b6d11ca34e41268b1a9a73092c1278b6096db34e4145828716d934e62be85770ae215ec59682891ce134d60da81b1019523c61738379070a09fc2be81b306fe15c40da81b116fe2c3c5c08b551a6a094424283ed003e08041558b6511ca) (ReplayFast.packedGroup 6 0x6c444d81d5117d0c061bf85770e69017601d805c85b306c42eb420d836606d42f985f5003d0666320868c80bb09a45e4405b80b62ecc1068afb08462e8421d8bc30c5610e45de81b3036201743dd847d0e361bcc5a98bcb0dfe01945c683330326058202ec05b1766083457d843b178610e45de805d172a0b645b0860f006a06cc3428c99098e2d3401c812b03321812106c3011742015402e8b9505b22d8401a81b107c62ef4106807b0ec6016c5d985cb179d083616c8b6100b62ecc1f18bbd00ba2e54307803506f215c43ac8e450eee1a14387820d098e115c16b86bd178e12dc34085cb0e450f8e1808ba100aa01745ca82d916c200d41f18b5302f601ec03c830100ba14d42228ba1172a0b645b0860f006a0de42b887590eae391423e8f310d0a3d7c38d8bc7098e2f2c31786130d562f1436687270e450f8e06a8b3b00d638d2180c05d172a0b645b0803500b62ecc20f8bbd06020f8c0c3807a87c70f8c5a682d916c2016c5d98421178601745ca860f006a06cc3ac8e450eee1a14387820d03f6131c16b87f701422c6a1f1c05b176610845e1841f177a01745ca826d06030134027847085b30b6401d8afb0082038458d42d985b22f0c02d8bb3086e2ef41f1861704320bdc5c686f706010f8e02d8bb305b22f0c21d8afb08422e8402e8b95086e2ef430b8bc71e621eec23e8f5f06033cec5e542d980b62ecc16c8afb08722ef440b805b17660b6457d8439177a0f8c30242d980ba2e5430181ff00b62ecc0d981b500520b645d083ef083e007c5de804d00e609b45a98b4d02f601ec3ac8e450d0a3cc42638301178d0b66315805d172a180c070805500ba2e5401481b503622c6c16c8b3b015238d422b806d0e1e031c5b587bb050a18b216ccb1b036a035c466405d80b62ecc02e841d1635017602d8bb3085e2bec2158bbd0f9a2d340c182d916c2188c02481b5036639dc0118417174201542168bc30c5606c403d8757019211f44ad871b0df213fc5a98bc700e22dac193830f00ba06a40b247cd85b22d84024805b176610ac5de842d178606cc37c8bc709e20c0216cc05b176610bc57d802305b22d34023805b176610bc57d8023085a2f0c2158bbd0f9a205e37c8bc68f9b0b645a6805b176610b45e1842b177a06cc278813105f2181637f8b8c85b3016c5d9842f15f610b45e18605082e2e8402a862b08562ef456f81ab1f3a1d5c37c86ff0de611f45e38b8d1796256c38d84ff05b219945b547cb8382284a316c0c9044511c671a8b3a883b010c2388cc6878f0e141bc81b5015202b4020827a80b718b459d841d1742123c2bb87cb102e15ec2198bbd00b60f1c0328b53099314b42848a8480b718b459d841d1742123c02d87cb102e10d45e1862b12ba1f3426481b1040222ec5b580b50445107640b841d0f9718b43e58b3a909706cc0da820100ea007a40bc4a10ae215f423f862d1676212c58d8cc7006e1f2e06c8afa8c5b21345b0884b163612842be8571036a06c446a8b7f119609243e5806f102e03045ca847f050a0a8414d80350c1e331c5e28b6b006e18c457d80530c5a082a3e5ce3500da2dac46a8b7f03621f2c15080c68f972e8431b806103622f1424687cb018d205e46a8b7f036a06c403780c105422f1420d881691ab21344258b1b09420e141bc82b104f6232e2be8571036a02b4053804308fd21364258b1b094215f40d98571036a01044658e771099232e4258b1b11962cec46a80df16fd235602081b51939232e4258b1b008206d446588cd993a2dfa465c06301e22bea426c47f198d212e42580e515f5212e0698b3b036a06c403180c2902f1a545e1476794fa270c0eb8a208c8716541cd871284970dfc2bb873281771c9c09940778c863cfa022c02f008a2c3c07080cf15da018c597404581da039c06d8ae100c62c12017c02f00ee10bc05d838506f201140ff827911921d9c1258e3504022c341bf8d0d160a0a1c466476790ea07fc04e8b0a808b00bc05d8767007601140738b0a808b00bc3b38379070a00ec13c8817007202ec022824b160d01161bc8385005e1d9c01d8279007201dc05d804500fe2c4c2b8857b087213d458b8181099e257a40bc1b1142207544d84045849601123b3c1b3036a1d9c00f476f83b223823b3c1b11152075443c46998c1e189e1058e3b0e1d17660ec890c80ef38d403b42a783620a9a1e3c1b3036a0fb401e801e80ef01dc05d80eb00ee02ec06f8b04854f212c43a81d3114908561c2837f078d032e434889d03a6230203bc02f00ee06cc1bf81b50362032c0ff861d0076007c10c88791152074c0eb884d1c562352065cb15005e02ec1c2837904f2015c12588cb00722d24022c1b7136100be05d8045005e0a9c57a402f80ee02ec0178045042a032c18d80e285132c0c38b8afe842b0a9c57c40e38d322bf2065c0bb054e011601780bb01c6176405d8077070a0de4308821504f2032c3278afd036a06cc73b838506fe18fc31e863b01a22bac1558045051210dc5728b0115e62bc42bb85710af62bdc29584f5099e141c555424d8c761cd2065c0bb019609321e3c2ab1a69032e03b86110bb206d41c2837f0362032c79682aa842b10b41e3821484e3397433d42158bb22b8405d838506fe08541558d351541085605d85d900ee184457082150cf617a41c2837f1c6a)) (q (ReplayFast.packedGroup 6 0x2b9a0e0c0270176037c57180af15ee0e142bb837f0af606c42048223055201c4573852d0a12070450f422380b6009c05d8aed01be2b8c0d5804d015e2bdc111807115d6093e299813f15fa1e1432a851d03323be4580422388122bdc2bb857b03622b9c2968509038228aa0d5c28505160a1c57e876315d5037e022805b01be001420e80270176037c0378af300d62b9c0368aeb15da2bd43dc876908ba2bf206fc045036231b2066c8790ede22a205dc0cd005e06c463680cd005e09b402d825d198e11ec05d81b5014e092422b841d01be07940d540cd84da02bc02d85770af601a4033806300ca14b402280cd198e097423d8143036a029c1248cc708ae016c12e80bb049e079630781e4815f088c21380ae844702bc0138aed083e109457a817b8d422be2057c0af036606d40bd8433087209b41118b7d173e2ec413a828d16d2080400f8e3504d62ce2146c2750fea239213ac06700c62da43fa8b3884db001401b802e844709b4111425d836a0972136c05b036a011412ec275014d088e02282230175093e5c78b9116ce1fd45984223836a02a422b80a70492088c30181e51039088e3508b9083cb00d431340bb96aa2dd401a80ba82f702bc0138aed15f2093c0138045085605ec5784117822e0b7c186417b80b611dc20e80ad004200fc020824915ca2ba40bd8b590ef6135c3be8aff0c322c0c38b820a815f009c21e8aed086e079410a80ae843b18dc03080c91511085631c80aa841700d430782090d0a115c2638ee481bf2e4406f8b308357015c06f8b2a82f700d4307820a815f2bcc57a8afd0f722baa027c63d1e7d009e057805b008a10740bd804f004e07941c2837f03620aac06380f104b905ee02d831b004d034600a8a728177016c0da80a9014e115c12482750d322d52027c17b16f202bc05d8b77004e013c31d821501a1013e0d58027009e10c45ba8029070a0dfc0d8821d044609b4597806d051a0aac063428d8026005402d861106f215c432a87270bf604cc35586790cf62e0c22b824904ea18343138b5484db05ec06c8b78844706ac0bd822284d7123c46c422396f206c4225421d82f62de405d8b77083208565c280d9165e01b40358b650ed22d420d5c027009e117c587404f82f602ec03c8441008a016c057804e82f7016c05780cd883a011205dc027017610945bd40bb842a01bc59780bb019a2c3a05dc21500e62d440bd837f07de02bc425838500de0aa45b28053004e18f402d81ab00f61d5c064828d1e7e2e02057c0af01762ddc0028215804e108420c8b788177001401780af0016003402d80270c22015479c80bb16ca2e0410a8533165d02be01380af03cb18fc055418383e2079449740d783b224e2057c0af000a00bc005800d00b6009c30880bb000a085406b8b2c815f02bc002802700b60874029826d053208545b681830eae032413582230c6e2e8a0c1c005005e00fc010807b01ae1f0c0c18b3685330014017800b001a184405d426d815e0014017800b001a016c0138611086e0a6405dc6550c7217ec1368655001600341bc857101750a6610e8005042a035c5998b350f722cf2136c679014a19ea057c0270c7a02ae7a4805a812f15ec002805b0aee09f418d83310a5e395203ac1ff0082007a013c02701da2df2027c47b198d009e022807900b606d404b8299009e008401480270d6a18c4057841704ea02aa027c299012e0114027807509e209b403a83ef10960b9c021875c89e3011404b8299009e01d42788417176a1a5c5bc44f196ea13c43aecb7501ae2cc203ac05b0d6a0014663404f8532025c022805b009e0014037841d1099013e027809700ea09b602d8077870a0dfc03b8e35055101d60278299012e011403a8b6516f2014c3ae803f168e09b420f8b7a8ebb107402d407581ae01d2278c0b300eb1a5c278404f8532025c022804f00ea38d406a8b2e809f013c03a80d70eb9013e1f7884b008200fc03a82e70f86013c426cb7904bb035c59a404f80b611dc20f80ad0492097402780d704da2dea12ecb2b04ba2cda3e1cb4701ae2ca23aece3509e21a5c59744f18afa15dc2b8857b1c6a39c214cc299008a00140d880f1089703646368b2e883303647354299808a1064278805b036a03c405382991c76112a278ccc70089106604b804500b606d40108029004e0094318861b08f60bcc057841904ea2d7c2788b448c63188c5ab4097808a03b404b8b768897115c23d8c7116e90a6602d824904ea07ec5aa41ab836a18c204bc05500b606d4318805b036a025c05480a708ae11ec124827516ea31c45aa87c3053207ea04bc62b15ba025c0d580430082239c5ba8b550eba02b412481fb0eea1dec23e877d12ba1044387844b0b521294653475d80862dd4473862b00b6115c23b870f16f21eec23e84ab12b91d2e0028e348d6b11dc23d8b908c630084014802716ea2d5423d8275015d02ee05d857706fe0e0c2bd86b50e2e1cc2146c63104d6088c1468b2e8c4701043114331870a0dfc198874b0eb9205e0678ae089e313c437c8b628f9b184418d87779e761cd214ec645053a3cfa3b1c6451e7d18b606a80e116090b662ab82d88c47187413a82168bb317640eb81e5113917662ec888a88e306c42384605916a21cc0f888c088e311c445a81ed10e511c60ea81e11115107623b8cc687c7) (ReplayFast.packedGroup 6 0x5c00480a89067005c054482b81620a8441a481d821a1af4171430385420b1a152c2a5060520466b282711ac11ffe6f9819884e3186413847558eaa20c21b6c36d10711fd611d8e2704f60dbe02082938c2e0862147c29306de0a3a3e5c6130c9e17ac367465d8b2a043432e47c3807204a23dcc5df0d9d05a607f82d4809301240b447858c261b3a3bec3b305820f6a3bdc009002202023bcc27f04f61dde0208ca08eeb006400580a884471a2411142ad800a04aa155c4bf0afd01b615682ab00da31b23b7c01b001a029a3b4c3a50d92167c3924763906a0efc1ef82a10161157e2af851485db0bb453e47618be217a4375475d8a9212f43a1c3ff1cb51cbe30c867a8dbb1b74415415b897a15242ce83ff09e5055e0ad8157003d1c6e15e8a588c8b0ab415486451e4d1bd62dc841c8c43167473a4567800a0312248c5b905190c0e047849084430c0c310830683cb0b3c0f2421f807204aa001c221043e000a0b0c06b02c112762d48e4f0fb612742b385148dcf1bac11646e3876a37ea25dc6df097614e409e85148d6b0ed471544c98b72386a126c639049908a63c38037099105460a8822888f73c8c05885b90c8211ea19dc33b14f90a1e1438a7c8a3b0e8c107851c8d33003400e812a8cdf0ed41ee46498b7218c60e6806b1bf518a603281608c4f09cc3bb461b8c9e09cc31d872e8a6f0b441c3453380c62ffa297c06502cd147601b827889e3019c79344e99b0235f43478d7e8993003c05440358c1e00d40a0422f878208ba252c3bf1c190b4e0a781a4845f1a2c34482d280ef0ef41ac82cf029a01dc1a08649045d11ee70d813288ef1b24134446f8d061b64116446980c601ac0d14119832e073208ac241070d000608c80010229117e2b685790909040e09282d1020511761028300889708fc1c341138296044a081c14702050d0e0d982d11c190c8605f832086631cfc791420b8ec20d0c105422f80ee0534198822e8863083c66d441d9bf6022414644198b72380a1fccdfb011e0a321ddc6cd060d0db604f851b04110d4e1a78a7084db1674136433b86a6258a105c5910cde082a19ac45105190cc603681ca8653177c7bb4325870e08fc3464321817a007a18fc44708de1112186c1cd1c3a059a180c2d1003d0b4e1d18e0d1c520b4c2fd420d8dce0832176c2bb14b10b9e0208ad685cb0e1c172827885b30b4c1c342998bc6177c375425d87460972146c1cd1bf601ac062428b87460b941944289802e059a143c2b714c102162248085087d09d611d83a30042384c13c426d87fe11fa123c08f048d09ae7918199016109a61ff855709f1097613d825185ca0e1a127c683045b16e41e1873484471a2c2fd421585ca0a02106c6e30bf5082e0508209894a11a2100c4ab0d4907ee0598dfa83cb0eec1c341c18cd229ba05dc0af0175022e2d1808a835701544ae419181fe0c920bdc035041104fe030813e828b0e84611411780ca08b2088c3b50fd503e641986ed0dea1bcc6d040e383621d0a027c61f009d037e1d08b8a817716e40588f231c06190437540af876a0962055c5b30aaa174204bc5b11d7d022e29b8e1680ef05341dd833c80eb0e3c245407186420db418f405980a61ffa027c047102100b60d981b500e9009e0138af900b22bf4016869515e900b60138af900b22bf4314802100b6025c055826f04d2013c5708ae90eea1de43bd847d1c921df4581802d15fe01dc38b85f104161b3457884e915ee100c057402d804e2be4581802d004206c437c86ed0df62bdc5808aef028a022c0388ae715ca05b416f80f9022102be106841715e61c6c19a8ae700d62b8a055c02715f202ac57b86ff004e2be402d8b0315ee1be43798aff04a21c5c237867e815702ac5778b0312fe0082055c02715f2016c37d8aff1606172c16c833a8117022c0104097804e2be4010805b0bfa186c30e861915e22ba457f8035022e2b9437d86f915de2bdc045c19d160601c60d883d719b901660138af900b619541768b0100b201c404580778042016c30c87170cf619e4124826908ae11bc57481e515e101c602c802715f20bb4580805b0dda028c57f405985da15dc1bf8730809f009c57c802100b60924137826915c22ba401681fa804f0854180863b0155008601380bb00e22bcc02c805b06fe037c1c2807705522bb40108af5009e038a03bc0af004e02ec57b8059008a016c0388af308362bc41f7884b0c4600fc5748ae507f2025c57740718176009c0108af501be2b8c0578af715da01140d985770af606d4204848f0fea2bac100807715e20fb4021801f00e21324573407788120fd422040598176009c0108af502f62bb2010c0df015e009c05d8af7008a016c1c2837f08ee0164154807715e60fbc4258417004200fc0208af115ca2ba405684cf04922d6203bc0bb00ee037c1bf80591a1a06ac0578045081206440218444832306cc0da8861003d01de02d80df070a0dfc02c82ad0caa009c05d804508ee02bc57b86110c4610b4799867915d22bc4124803516b2133414440598356016473f802701762bb457c819100b21d8c02d40598356009c05d80df15c602bc57b8aed00b62bac143805900ee093c579407795da01dc57e869708422be20d5c0bb004e016c002801501be2b8c576838506fe06c40d581c115e6212c03982a90f96))))) (q (q (q (ReplayFast.packedGroup 6 0x33c06a8be688e72fac0708c3287df38d4316881715c50bf61608e388437086c2f985e507de00341f6801b087e12d43cd867905fa23fc489866900b62b5c05488a911150bf625a85f30bca19e425a82fd03da228a17ec2bf09420e3c23881ed15ae236c4478bcd01610b760d8880884371d342f2801d001a17dc39d85d511b22b7408885b3076a336c2e883dd0b36165c239839f073a29cc36a821b123a228c47a809f0cda0bf210dc5e5001a086c46783ed14da352c6d582dd11f52b7639d88d911de166c2ea847311b7005400d80c311b6231c0ea88a291b7003400d80a911b619a445c81d5111d23be39d8c2691b7321c0678cb891b31cec468c4b50ba9233e334866b11dd22a604f8c868e9b0fbc00a800d07da1114040834906ba0d6c0c9877715ba22a446888d911b61d344674add87de0fcc44cc5af0a591a8e2da852c88e717cc2f284730d4522161ae89648d5f0ecc357488383da078443948098b6615fa402c3bf04b1032e4ce80ca8e0316d42bf46a38b3619e22adc5b90362386c09a889d0e0222140a688a3113214ec2d185811d8208b439f86830ab616744478add0cd212b42df8805101237d440d8bb90dda1a8a2adc8451132227429d85e5001a17dc75088950d9a19842ad8ce90216220c167839d06ae0882380c8a3113214ec2d185810bda17dc18786df0dd62b742ce88950cc2022c3f48e3d0fb637d44038821177216fc34d870095bb228c2f985e5111e19e4334802a8d8f16643634ad787e20fcc2e1885f8b9215fa3c1c5950f06190a161c86510be14fc35c85a5058517062e385c11c352aae1ce83de95430fb41f7843f153f17b42f2864e952316c470d4a89836e05fc0004a858216041c4df4a5f94ce26d408489548a5f064c2974a3f8b661742291c6c90a451c4e1cc866b0b0e1c4a4fbc6190e2e3ac2302c5970b9d17662ec8604915b166c52f419b8102067c2ab819b04411ef63bd812e8ecf180c7a045ff9a763d02011c0230bfe22b2303ccc30ecd035e06b87bd0c0e07740e989f68c0f28fc0f489ac88b7181c266845b07ed297e1d08a5e8ae7165c2b94a73825630dc09847778b660ed40e642f785ee1dda192c3a31c1a0c9216ec2db05ba33ca133c26705cd29be7cb851894db29b46f542ad80220ab2536cdd7099a36ca52dc66d14b515ce27985730ba11c7e1d0871e94bf1cf43904a1b8b2e151c6fc421587460e0410a42c38b2a16fc72082c28caf346432b867894270e8439e83de8a470b3c1ac852294230efc2dc8835039a051c190434b86960f2225dc5ab097511de09284768157165c05549e3870a0084331837904fd26764ce887303d621224cec1d903be21124bfc01702550b4608d82d08cc3225435c88a286f7003c00280a6848b0914330430586f60dcc182490b83fe242a218c3a304f610c413f4965873a2a424adc08f070d07960d881e49217080c13d48f18cc60082168c4c305a123b63098617060923360fa81ef12611e262c485850b0627f2392c1ef03c6266a361c3a50d861c92132c78904ca03a40798bde9137027c4ce42d185a22d72272c5870b1216145004127824a049c040436589ca0d920fbc1f903de26e20c1c5870b12160c50440d78306035c0c1894903d6268a0c1c1f70305035e0ef80d68fc700e418542ef814202744d2425185de09423e0c2cf14351e3e14c8e46877707bc4f342b7856e0eea180ce2906020e1a1ddca5d0566294a15dc5eb0bbe1b32110c22107750ade15d82b714a10a2600782888abf00440028130866f157c3a0405980b21f8c3e040d1919a03442fd416185da0e1a060c0c102c10bb619b82ec806300c43c7478984ca2f8c0738c0089c7138c07480ef17c1138e62a80e1181d06e644d81ed121500c647881b91e460e7c1db83dd0b7207341998835016602c4341836707be0ac44768a71138629842718c370f1206b41d68a9314d208d4384839b059a00c22b3c0070acd2436003800501851e8e3bd852e8f2300ec0404789876e06c473d80ba89c70edc3988e910c820e7c0d881cd015e02ec6dc86b309c61c7a060c01700220302131ce1b04c50346068801b018106e60dc878e8ed70b7416d8cd2837323c41db81b90742158e4b283de85db03fc38d41b98ac61d9c2b187890372158c79180b10b72380c1e182590ed6190416582ed0cd637cc3758d950bc619ea3c7ca7d03da270a3c4ca0f03da2b523b5ca9f03da274238dc6b305a9158e0dc83b7186e158c54c8ab912fe24322b1c71b1525094e1668393035a08dc1d6829100621e3c3c885630ed61e243d181bd04a60b6c18e471b876e06e438d89e312b63c8c05880af0b72259432081cd07c236e435d8d9693c723c44bfc71b076e06e405885b912ca1a0c0e683e103263034077879f1385259641582c48373367c2eb83b70b72073479189650ec620ac0dc83e092cb0edc2dc81cd1e460b141f083df03730ccc0dc43618726163c1b0495b93a20754513490d946207544f148f19386075451048ed92c6079c4e148e78b6e3b7a3b9c77307b90cd62ba8334872308dc1c883508acb159438948e5874e0e1a46ac59d07fe121230ec2790caa187433c48cd8032004c06048c18dbe14e4382447b878606c4714847b0e4522fe00b8011018919c603c81a288f719c423d48618bc21b3a426c4bf0dd51ba63748ee09097) (q (ReplayFast.packedGroup 6 0x20040e683bf01891b0e36386c310a51b1e0f981e7110d1b0e0f688408bef17dc45881ed10dd1a662cc84b519cd18b631681d5118619f633588aa8c5b227c335887a88e718b42394661896a17322fdc10d186917de0f081d5110d15a62b488af016e23e22f9c8e90d7623ca2b4c0b5017222ea251c4a30ad102a63648c46801f003c00280a88bdb0ed42d986310eee04440d883a101be1cf450983dd044a09fa2f2c13d069a1b7c1d78e088bb3049450d45c18e1216341b84563877e1faa2adc6131c8d14ae22e873089931b94370821a890316c439d83b70e61038e2d980e288ff1cdc1d2872088e316c42cd873108ba1cca03ec07f00fa007a006c089007e003222ec6410e46195409943f39d4e13bc36a41bb8b5e06ea10ec6410f76032423e821d0be21eba0b8c7c10dd5023604682fe801b00340b843f1801a28421f7c00d0d850fb6006845c860300341804157801a055a089c00d0225088e006822286430034190422f801a08ba106c00d04190576006815c823b003408e437f801a2eb21a0c00d1d3508ae006875e82670034099421b801a17ea00fc00d003d07a640983410455075e0eb866b0cd22a5a0ebcab10cda2a6a0cdca63069e2992017c4bd0a8e13ca016ca8514bd006e006802d005d0036006801b03ae066c2ec41d7801a156410d400d83ae0dfc00d800d03d10dfe10d85c1003606c40f443658b6a14aa0dec39b03790b0e2dc82dc83930d5c6ce401b803623840e482c285bb1ce474842c383ea07bc422400d801a02c213fc191070d09d63b983e08393006c470886d0337003411685b9122506563a080cf8a7613aa066c587019713ac389401d9b7635dc3498dbc80370034749401586b60c52006c00d09420b0c00a85b1193e006c363801d0362170449280cb03ce12c442d40cb8962223a00ec4a1193e006c36385e50bee00742e08a910b2e1564065888f114619a436686611bd5032e34c84a10d8e327c0ea88c7117a22e442481090cd233c200ec571013609d200dc5f30bca198c33c8599090200845484015801a12cc470400d8586005400682750bb1003626485b9019a007400a80cb0586003400d80cf0b2e0b7449285990b8a02a434c81c918de337c0db8194819f16e449281d6819b007400a80cb05861cac06685c711c207e40f7888a819b132470d805b019a072439b85d8819b13241f883ed08fe172c2ec401d819617cc2f2867b003a132400a837f0bb100762f985e514da19f200ac19b019a032c16185f30bca0fc41f6876f002a007406f8e530cf9007647082c3019603340cd801507420edc2b1886c802b17cc2f2867b0ede0fc41f6827f11c216c400e80151c3612140e4805a802b17cc2f2867b0ede005400d85990b8a072463780c3019e32c200ec3b7001a007453985f30bca19ec2fb84c90b3217140e48c6f0d9a337c6e181b70cc109fe43685b906c9066e39c872b0e76066c47041c9919e23d4336891c819b09fc16183ef039206c4066855305850fbe13f82c306ca154c47043658b76066e0f7819a84ff0b0c2ab85b111c216e44ce42758ab207a642b81e910e5066e1db88e103ea21b442281cd015e380c44a855a8197032c43c41958b62222c238888303e617044928844819709fc0cd83650be617941f986790bda1a3400d800d015209d41e082c3002a17dc2d885c1152217142cb83ef18d6099461486d5018607340ca80cb1b8d0fbe41581d503da22d20cdc3650be617941f986790bda1a3400d800d015208ec16180150bee0e0c1bc82810432066c1f743f38be617b4346836500360034054827504fe0dfe238881684ff07bc470427584760f042f985e5001a0e7c160827f04f2198c33c8a9f04ea08621b2c5f30bda1a340f788e10b322a441bc84710582124a0e4c3f107da0fcc0e4836506fd2a7e1d0873907b51abe16086ae94db168433d42c38586086c066486d83de078c43942c3843623842dc8a6d03ea13242d0859d0786073425982c3124a096439381ef0ab50b0e43682c3108929b610d84b7154124a624e88030b7d249679189139c062252264c1b10991241e2ce84fa91ff0d5c1ee48fb876e0e1a26ec58f0d7a137246dc7391a610c1e1ce8306913b1a3411648958bda17dc375886987860962432c5b90afd0dfe2cf84fa833b167c27a40cb819606742cb81d6860f0b3c1ab8306867b0b3c1ab83b10679075e432837f10890676065801d001a04ac0ce81d710ca17142cc886919c907a642b88b503d22122434c00d003602a40748c3a90cb07bc0f38868833b00341f6801b033a135c0eb81b70212319405481ef0b3221a20ebc84503ae0dfe0fa889c83af166c330419d912a079c43240cb9c36075c0ce81b10196154c1f68b9d03620074006812b169e135c45e889503a621920ebc3ed173a06c41f9821b09e62efc26688bd112a0764492419d9c360de41bf81b111b6075c0ce83dd0ab217620ebc3ed173a0de41c181b107e60c1c5a784fb06ba135c44a890703ae22f246dce1b06f21c841f68b9d07e6236c5a784fb09ae24a435d88fa91b700740068557026112062f985e507e20fb423f848104de19ea46cc0c51069215e46c885703a6222a46cc1dd03ae2112454c5770ba10b762cd83f107e60b7240bc59b1521086e54f821a90130edc539474d8e9a03840768c4c8e9b301c0738be68c5b) (ReplayFast.packedGroup 6 0xfac1f381890e76120436c835501361b442ea8581112614d42a68871112e1ddc09a85170fb6228435c87df09b10d561aa84810db21cec2d880970da2175429a854d0ab2119409a8f0f03ce211a232c46708ca079c431446787d60f9c3ef87db0a2e079c43344658b2a0f941f586b909b10d5624086d90e7606242d8809707ca0fac1f388c50eee026c36885d5026a160449385350a9a1564495886b0a2e04243f4835509b507761f283e90962077220ac73d0742166c1da87770b660f742e881970a9a17b21fdc5530ba107ee25a84a1012e0f941f481fb07f6105449089150cd21e0c44844159d261a0c25a84a1012e0f9c1f48415116e246c0888709111a02cc0d6859509361f641a085a9123202bc0f38858882b3a4c34184a1012e0f941f383e9082a164c04f84670f9e146c7278839093602cc08888c507361ea220ace930d06128404b887107ca0f9c1f48111114202cc2c8866909361f4423243fb83f616c448888fd120622cc1e188890e1206b420a81e70b52073442a814f121107ee2d883e507ce0fa42cd8737031223f448188b3078602c423d88890d0623ac2c9866d08ca1f3c72781fb0935025e1fd80970f3510561f283eb07d2164c04f83fd0f9e12c4233440f8b3219821fdc41503c2025c1fd85b108b90fee20783fb095612c448a43fb88e20fec47e440f8b5a103a238c709035e0f941f583e90b220ff43e7876c88bb166472f441583aa22821fdc3fb0b2a164444643fb8e1206bc1f583e9080e1d3c1fd840f83aa22421fdc3e707d21f9424b41dd8cd21e0a0e9c3e507d61ae42c6847900e9025e29a854d0aa6156404b853507ca0fac1fd835503ba074c20781891112163c08484da881f074c2a981dd031224120e9c54d0aa60fec1aa840f0b5607740e9858108ba249c4828591082a245a22ec581035e0fac1f485c10b16244448d8415896a026a0e9c5ab035e0d0438481d31141103e491845d08290fee2a9854d0a6a1fa4207855d07f6248c22ec58f112d103e2a9854d081e16b42d5891e881f1fa429a81af07f6248c207892b0312077448444158a6a0f941f584db0212225a207c3e507d60fa438486b9082a103a1fdc3eb07ce04dc2894097835e0fac1f383e910ce218c2d5845d0fd2144425d86d910a2025c240873710aa21ac38480750b1a0fea22ec1af08ba163c421445d87d20fac2e0886b0b360d541f284d90d6e1af423f884e87e316dc30043ef873a20621f1c60f0bfd0986130825086830fa41f58370825700fc419812a80170edc1d085a100150b760cb833306c5002e00582dc8643002c29542a780161b52006c00b001901f6005807c84c7002c264422b80161172111c00b08e1086e00583f0841b002c1f742058016098a0abc00b02ad044e00581128407002c11141ff80160c820dfc00b04190576005815c823b002c08e41b980160d020c4c00b045504ce005813281bf002c10d401f8016007a068c1b71889002e15380d10016143406f40d18e8206e4005820480b719ac253858704ed00662c384eb09cd004e1d187c0801706240058013121e07b444f40138016062400987211259004e0058189113e075446181b10222004c1508e9280270b141cf820280171d7c005856911ee06fc02d8189002600640dc85f70d8603440ff86990b9624040628cb283ff13540ff837307c515a600581b90bee15a415085628ad306e42fb86c3077e13541f1c2590bde17e437341bf801617dc41580b101a317d42f7868c80b70b2c005c0130032002c46c800b00b60f54415400b8312179c2fa805b073e19ec0058019014e0f5431688d7190d016e10185f90bce17d402d85ef036203441db81bf07ae15a45a041bf83620f7439d874080b706fc0c485f50bce0b0433d8203036219f402d41bf87c606242f385f5058219ec0df82030c5a016a1f1c1bf0bea17bc2f385f901a21ba405a81e307c61cec5a0820287c70f8c10146e983aa21fa1f6c20f07d9071631e80731cad030603580c1018a07144ad45ff805217fa09dc029027516d6004800502cd05562da81548153152c05444dd821a1372252c1b1094905560aa86e88377151c0dd46d7873e1df20e4c3b1039100be2cb802e8a470e9429141fd8c263ac2001c1fd00050c36318830c88f70e9c23d46d58b6a1324398452b87420edc16ec7390a560b72363c5870b122712260c4c109e911c639b8470854f1d7c4694205876a0a9a101c203040a23ea153c6d501bd06260c482a7037306e40fc8cb683130a9c0c48739006106260c4872485a7153c16942a78406081436383b707421b5c15383868d8f17dc64f81890d8e1e6c2e58f230a4a1dcc3614189836206223b9c5ef0bf213543758f228edf15c4454475f83da21d22f9c54d0ba9037e1db85f3040608141d083870042198c06f81b10e8321d445281d911b91c8e217843909f11c860f7889e8be717cc471866b119117ce0108e29073a179c2fc86cf0016006405385f50cf61c846268d910be6027444086bb113d1c862fa85e70cf617e436780e7057a17cc64146d5840608141cf890b11e20e1a0c4c3b5074238a20bfc17f0302061c0c48bf082ff1b54608817f17e51b560c2817d19ad0a0614086d502ea05f465e46d585022fcc0b78bf8850306040c3817717dd07fe2fa85e7040607fc3ba867905011b1e2d980130032))) (q (q (ReplayFast.packedGroup 6 0xb8e00f807d194502d625785a5016a1f5c3d642e185c221a46b342e1815e233216ec2530e72000a148c0390f79094e12983eb069d094e192800303f6094c0f681f31281094e4fa81e712f907ee39b859b0ab228fa08cc6871d69043e358810105d102d62d280b90d0e128a001c003016a08e400182b10a1a000c15f8a7a816b0af452b400380062834170800303f60b745528119141a0a4456980b5155a325455b873b013a043c055882b0b321a0456c80ad0d7a313a05ac09d016a094c170c1d51499094e64a8ab709021b6474986830eee135409a825315810a460018290816b02cc05a883514990b760fd811905ba0e7c749873b09020d9c15781d885bb000c569829183da283208cc00315b607bc506407580ca05aa001c0750006075450f4105801e31b203ac1fb00ea08e41488104821f16cc1d9873b105628fc08c83e0820b0b8403a8239020a07ec2cc85b10e7632542e880c705ba15541cc810e85c3000c03a8239020a3a4c341839b0a3e0754521410580ea08e408281fa800708e40fd807500060a4417089ab0b323a4c39d809b0d060d9c50284a1139e02dc40a42e1847201d400189ff0e760daa148c73b192a20ac05583991949000e11c81fb00ea000c08281fb0b3216c439d8c950ba2278406382dd0aaa1aec087c681197504161da85b31d261ffc2404003847207ec03a8e930e76120464a868313aa27fc4f08003135602d41b44003872a164436c868302221ddc26a80ab016604d44f58a07075a0b3435f8eff0d520d3418e87a10f4a1e646fa879305c60b8438a828f0522043c082860b0cce000a03ac23903f601d41e483eb83da0faa1e4c075069f28f40ea89f480eb10040f6838f09aa16c423289eb07560d3c1e487b71bea01d4503855508b9119e353846f0e0511964ff84d508ca0eac4f54465871e13544f581c1069e382a200c5b1159627d42ac836d08ba2b1a1b6c39b0b2a19a41b681c087d707844d543e98aaa18121d3c55908b90e6635d86b915650c961cc832503da282a1ccc1f9064908e611c8a8e84af0e5c75d8256847307bc4e040038472000a13fc27f05a90c9656881ef13e907c62d381f086430b0444242dd864228ac05c8a4684ff17ac2f8889c83f707ec4cb81e7141907ee13f81fb03da250204bc2150649000e04b800284ff07cc0fdc1fb073225f41d383e90b32250413f896b057a075416e894e84ff25041f5823b073e0ecc0d881110eee02fc13f831487d30e644c385910cd2250404f86431072146c104898a874f0e640fd897d12e225041d383e907d707544a743e98b320ae44a082dd8eee044403583b50b6606c4749873b0902026c34185d10c8212843cf82dd12d50e9e4b88987128207544a7811101661f941b44399874e0e621aac4b506a90f9e1d9839f04763dac18a43a783ce0e9a16ec39f1b5a0f74199874903220b7473c828b06150e9e0fd83a707ce07ec088877700d602cc1da85991d261cec240809b0d0612845028815139e0e7c6d683dd191a0ccc14443a793fe0e9c1f3c1db13550e9e08880b31d261cec341836913aa0dae1b38a050416273a1b4c66909620ae43d386a506d60da43c6439983ce27d21b8c42d09e50c8605a80b715510b662d28a0483f707ec4ca81e71415093e2d2898a80b70e6402d41fb83ea07bc4a0417185b205c20f8c5a5148d02ee1e181b107420b0c39c80bb054a39ec79141eb877e158c0e6814703fd07761d3822283b319047c441d1880233120d6c647092d025e43b809703b2229c43b809703d607c42c481ad07d60f9c1f485b91e1e20d405981fb10aa21742d281d110ce11c43ec83710e1221ac39c832108f6119a0e8c09710ee07ac0fd885d0b4a07c442a883501663c3c09a81dd03a21ce443541fb812e21dc0f8858910d207ec48189090b4a14ec127880308c907ee434883501663c3c2dc8877012e16240d683eb07d207ec48f85a508e21f641b8870912560c8423f849888e3025c253847083f73c3c09a8877012e16240d683eb07ce14ec2d181fb0a26074471e88070b7e1264253892089331ce40a281971781125e72b8e8b07fb01bc0e541dd8b520fac1f383e91e4602c436c868303ba1462127c5a907d60f9c1f48e4f0fb6144c09a81cb0a2202cc36c824f093d025e04b88de83a321dc2ca83e907d61c240d683fd10620e6c0e881fb0dde1c420e8c8770b2a1c240d683eb07ce0fa4537415d8b6e05740e8422b8e4e08aa1f8c1cb07e201bc04881ff018911ee2a1847a88ff14ec29f892288f714fc43144798a92239a238c3e707d2169424c44679e4614942948db488cb129c2df43e586b60512190c59f0641002e2dc800a86ab166404d43418b361cf42e841fb87d60f9c0fd41dd8fda127a0e9c11d003e101427a409783a612d40ee8341111a166c04b81d3096a0f941f3873708f621f405680a118d2105c63241dd83ba074c25a835503da22321aac1dd03da22841c7859106a9025e04b81dd03da21c20e9c1d308ca0d043a288a088cb074c2ac81dd193e07cc435435587ca0fa425886690f2d074e0e9834103ba0d541e1825903e6210a1aac09710e1074e1a085b10da2074a1a0c1ed03b9074e0ee8897112614e40e941fb86821fa428941dd83f60d542328745122222242d8845d03ba23f2232c1fb06aa22242ac81e710a90d562d8809707ca) (ReplayFast.packedGroup 6 0xf0c2dc8631106a06c40e58567070e0c9413f4171851e004c0fc8311017605c2066c5a3138e279429d84b3019905c60f78171138d0c460f789d88567027c04e8a96851f004c05c417193ca16ac4ee41198d72277a05cc1f50b4102d60d689610459004e0098869016a0f0c61b841906ba051416e8f0f026a20d405981ef0d8e14ec15940b5823207e400980b510d2094c2d185bb0a7605c43b4866303de12cc4f882b901721a1c28f881f0d4905c61d1873f02e102d64348253074601dc0b885bb0e7e07bc29d85a313e627c425989e7057202e405a86870f5a1b7c28f89ef100612743ca8829039e0a3c35b831111810466009811907860b147154119802607e4434825300ee07bc4f8853b01720462159c9bd0b4a16ec4e089b70d5a135a0ecc93d126616ac4a2411993e227244f382b50d0e129c2d283ad0232147c3ca405b8b720f0c0d880b11e4613dc0ec40139ace16e41e181b100b60b84009405b8b4e07d42c6858f03de0acc02d449d895202e424e4171878606c40588f230332190411f81708a3f196432885610b7d12b625685ee8a3714ec29f8a0689ef1884227851880b724cc02d893c849f168c12744dd83de275a26bc6870dbe24a2245c0371d65004e0098f0e80b71a1c02d416183620f0c0588f23106a05847874391859a0eb41c887c4866f1aec382882110461f6c6fa833688e3179436e88c083a716740e940d181a23322235cf3f0bbe38c2152c009000a05aa125c3a9070d05861528160845715c42bb822b04951196002812887f31bb4696438994d20b34538436986ae0b3c476864f1e5a18ec0e440bb817620d20e0c4dd0ea607021b0c1b902b50c8e3478d60841b19cc106422b84561cc20e0c393103905661b086db09b9046e3698dc08223046c090801e812f258c0e083a506d20c8c3bb8159022202cc2d781891d26120439d89890d061b944c18eb9102a25a41b3809686470da41d2873b02be0e2423285af076a10743bb81591d26120428c86e50caa025c1918669190d025e1da85190caa057c0d8809687130fe439d834502be1ddc08885af128a264c7498481013e1b94370838908cb1d8c415839d08830d8c1f0438982b2057c1da81b1083a159c28c8f3f1d42178436682f30712025e1cf809708e10e262b583891906135c63043f98b5e15341a043dd88aa38fc245436986d20f7449d81d507f2252a1eec369130a06244c48003076e120439d86d912760e6c24585390d7220dc3fd846b069213741ee839d12e90da6220836887f316cc2cb83f88883165c2d883f98e760fea1c4c67f015a30e21b4c1890e76000c1c483b502221ddc059813500063a4c24086830db20fe42c8866906d20d9c33f80ad0646321a1fcc993131e16a425187ed08a90e261fc858b08810da674984810d061b641c4836912dd0e2633486b9071111061fc84411d260edc24086b90cd21a0c36c83898e1a20dc5dd87ab06920f841ee82b10712147a220c95303aa25121fcc94d03aa24fa1d2c93103aa251a0eec20f003d0706220896303820e9466e83c303ba24e44c0836d12f10e960f689308447119411641c192c6337411181c112ce0e944bb41c187f2088c1c781c11072146c33485910646082427b4223844611064bb83f983da24ea111c223130207b44a2422387f2259c05082bd0b6620d41e1879b0e6e088c3998553015a24e44b9812d060617ec4bd43f987f2110227bc1ed12790fe639b882b07f1110616383f9857e1cdc056832318a50e9638585ec84470e9411143bd8b2e13da1c0c2bf12b10d1e224863d08810c8e050809f126508f619183810a4908462df87e708a9072e2dc83c307f1004e146823d00260a220dfc357107d055e1d181e5047a0ef416781b10896084410781bf02ae08b41a381ca8b8309042e045ef894e27ea2f6c979041626022f3c2c3054232122e0c3b9103116b61ab84528b571a1c15a805a8b4f0b1464245a183de24da2c7c1ef126516360f789448b0307bc4d745498142226a17fc54905fd15ae334866d12d915a6334866d14511576498895f021a25522a4c65f070d0fbe1d883ee8a87018c3c3445385822592172c31504760ecc16089e3073e0b921f9c61f07e500b60b6802c848b114c12243c780420f1c4f1452b81f237320aec3b111fd00f60ae803d01010c9638d832488e31cc42388732812f0ed40d8839f07ba107404b45258c320c2a153c3b7054d012e0c9818f0096054a28cc19919550106160823b073e010228bc021008a0f1e33183c68a271af4525419d897a0672288c56d0ad614b2275c4470882185413944e78c2a3cea01ec03d007213d20aec06500d21802020c2fd008209ea00bc017001222fc0ae44db8352013c22242eb85d60e1a26cc2c104760e7c39682fc8993177c3ea43238646020a054c59f015112ee21f803d088d12be323863b088d08362d0820c893f161c2c489f8893716242c189f28083010466d44998806111224bc03d008e068a23fc44708821854179447b84763d12238c6e108de0b54225826288df177c2f185e105aa3aaa232c65b0803024417f43eb83321cca1a3c4e1068d0f262b68c90868f0b3c1a3434f85260124222415382a60d3a1ccc1530a5a01a40d1437f8b6e0efc6fd81cd02b207fa170c2e10e490dae3e687f4869f052400f42e38aa20b8a192c37f070d)) (q (ReplayFast.packedGroup 6 0x44608881608343002c4e18a8115260db4543419d80de25820cbc00b13850656393824504c5056e0ad8a2f0d7228ca0adc6bb0a2503e60ad80f882c3302406a8cac81f314ac07c8da50dee37820adc6b70de203e46e786fd1b4d05160058a208247048c54686bb14cd048e35c86bd14d5044607680db17d9035e06b8d5f0dfa35f206bc6fb0df23572067c55911a1022e2d981ea8033022c00c4031801600c205dc23b074612941f682788173258421f400b801607da02dc3a306b214fc08882cf107e05440ee40138aae1262005c013076e002c170805b0b7202e42d6832106861b8c26b81fe817302ec0f789b480b7002c009805b06423a3a02dc0bb00b5002e00580cf017202ee00983b705ae02ec0d885b902463c3c41a863101ae0e7c170831508f60f9c24e82ed01fe064411681ff08de14bc0cb86890c4e051433c8040828b029418f82fc81af07d400980bb001612cc091858d064a0b84001824f032902ee00980bb0e720d9c06b40bb85c2000c0f880bb0b0e12cc0ca40d780163a3a009c0d70026056c2a4805a81af0b5c0ad8739076e035c1d0872505863c8c3208145190a3c3c41a816106660bb4170874911ca089438f415b83ea2334392801305ae09fc00581ef02b5060e15c82bd14a1058e032816282b7076449a4155854a125a088c359022105361ce836880330e2c00c41238bce20d206bc379045503361e0836a819712fc367400b80161c9205fc66b148902ee0f1858080b7078c0f7899e803b1af41a6847080330eac1a5401788920d1c327400b8016005c0098f0f026a016c05d84e5015e006420c85bb096e12cc0e985a303de032c29d81950dbe0d345d58baf09ba0e442b0401780163c3c0a3805b015a106406785bb043612dc00b807f04c9005e41a83c3036220ac1ea82a1052e3a34116400b803a074c1e185b9001606c406780bf106a053c0aa84bd0a5a005c2b3847900de0fc438d80c50e02023c2cf824a817f006400e81d300b612cc2dd84b7058e0adc0ef401d82b6002c00e84030435007600581d300b616ec25b84b3019e20d405e80bf023a067427c80190d8a1b0410180b1045a27dc165801c80b7016c78781470b720f0c3188835083202ec057800b0362033c24e81d3030615e4066821b1d662354235822d1be6147a066c4bf0246101427c878504e2068422f405b8016033c02d80cd1069016e25981d30382035c00c800b0b760cc416382b7035a1cfc02d8d751b0a05342848cfe83a7155c00541c1819e035c00585bb03a60cc40d683a9078616e40e041d3819e035c00c85a3001616ec29a8835017a02fc198811d03f2074c40141f98b7e07e424f41df8a7635da0e9c7db1e1e1b642ce8135029a044c28a8299080a12e475884fa83833c3c0d8814b028e0bb40c18243070e15e4120811d0226101427c81fd0e5e23540d0c0370889056e06783a90b761cfc0b040d79e1e056c0d6800b019e05341768761053206842ce83c30b7206c419a828d040a190406b80b08343051c0a581a0837301fc24c41a1878616e40d8821b024610142ab818309f215e425f81b904060934058871711aa00dc24c415b8016033c0ad41838b3a15fc22881d282b73c8c11683c30b723c3c20c814702b60a3467c82d501ad056e116821b0d161a2409181b904d1033606681830a9612f42db814f0a5a01bc062815b08a2022413888d4819b152c25e85b7029e14b41df831700de02f406641838a9612f42db814f0a5a3b8432381b10c42113c1b040d788a206c46fd841d011e1c7446a40cd823a1d0a065c5a3032a27b2045c7470f69006612980bb0005002e0f7801904b2002c4fe8a030b1e082c05d8a08803307bc787813510d2106400587890a36022c05d8003095a0062045c86901ae10641dd82531e1e04d436f84ad0421002e0058583030602ec2c7400b83de21a40058a070b1e168c05d8a090a76273425980ca801721a428d8f0f026a21a420c800b000612cc00cc5a3019e16fc40187db0116033400c86df13d9002e78781350016094c2d183bb0dbe022c71e8807096616fa0c5c2cd069a070206bc5a305b1033e06785890b0a062c10681a1051e035c19281df0621035e2dd88db01ad0a3e2c18589051e077c49f420d83ea24ea0d0c18b019e16242c381a103ea002c4a241a19ace062e06781e30b0a160c2c4858708ee330c4d289af13520d7410686c90a4604940d0818b061111de06781f90b0a162423b878909ca236c4f74477819e161c24d84770a49126e06781f90306002c24d458f83de07e44f941218242162e03f81a88ad73e4413e8444877707e41dd40cf83ee23342b58725076a033a12cc1ef1399033e12c84b30e16000c2c585a3019e1c4a2c5c1ef136115ae1ae81450a4915860f789d28a9305141ae8e8e85df15241778a2482230b3c0a8853f0221068605481250ed21b240d08309054a2f2229fc1b50b81007629d801c8a4b07bc4e24095815a02520f8c5a303e108362ef85e10419147e14c867a89ef056c17c875c89d339b47c2403b80761f8a26bc5b51e1d12a627484a90d261a5c6e444a99ba61a746e544a78b721b8a24ec07301690c962c38589128905761ce815c8623161c2c489ae851f16242c189a883d307a419e4013802607bc4d941718bd61ee2009c171051e004c0fc831104ff0e7c20c8f0f028e) (ReplayFast.packedGroup 6 0x150c2708c411a2e1fe410e80a3069d032606e80c91a3e0b8c6928057047234b4290819d16b508e61718d2500ae1bb411f869b128503760648d1f084e0e0a064c05706f234741718409088603740a18d2504720e1462087f90f7608fc06484e11a2e0c9c10e86df1a590e1606e837905c610242218143006e150c759800b066903761bc82e30812110c68e8057070a037464943858aa213fc1718d250c56150c62087f9101e1eec030847d1a2e102c270848d1a510e0e5fe805701b2324a1becb5b00ad0de6219836b97fa0da6077805686c31a6c6934353998231040db8196869f0fe469542e385c610f45fe42e381de10dc02b42719c8a1c3a006ccc1001a33da02dc3b900b5091e2f88246827f018431780c908fa04fc343895c833f0e7c157401d869e09c417181930eee0d6c0cf8353133626dc0c4873b0b620d1c09e8003003a26fa1a9c34f032609c4171877706b60d240ea8a17059a062439d85b1144604f432e8a1c869f0b8c1ae827103261ddc50a81d513690d2e2cb88ee868f37dc47784230ada22621a1c3c90bb90cee4d18a3714720db452041b3836a06cc03e42e385c60cec190c32113350cee0ea82e303da286217fc1d505fd0c964f981e113510c860f089b8863f07840ea89b8862328e40f689a685ff07b451d42f78572297217ac67f04c63132127c00b049e388c4d842e383263c3a138c1931e1e009a124ce6d049108fe3fe827083d30d5c0f4416f847e05ba050c5af014101de03b8606821f149c08741d1800a0742163c55303fe1d0a008c01108c90ace16e825318ba000a154c2ff0afd0a362228447096a013a11ec5af047909de33f826308e5027e159809e819b068c066424b8b360122124c2331f0a0aa20fec2bd03f9082e39c824a83f31a04016812319b10126024833480b70d0c02d41ef9eea004a0f2c4bd0cad06e60f28de3037237ba0f2c1e50dda1be46ee41e59bca1bbc6e841b98de6376a0c5ccf319ea1bb4676409f813e276a066c281012d01be037829703ca16d205fc2490cd60af44084077817e175c005c07700620e7c0cb8027041a0ed405782dd08321ce42dc88351e1e07e40fa81350dbe0d340c586bb001607bc3fd83ad0a6a004c105823b043613a406681b8834309941eb84e280ef0c840d08077004d068601381f90d6a004c7878135106a16e40188739056202bc16e83b506421b7c0cb81f50736165420e828d034207ac0488687095616a413b866311aa0f740f741e9859e0ec40f441bf873a06fa155c54f03450a96787806b10690a7e16381d503bd024e049838684f32854086899a84eb1af4504427196b63492134c6171e75098e1318a5b1505098e335866914a908fe0be8175197d05be5fb816f17f508f614f85d08143151c0dd82ed0c01027e04f80a11361084e267831e840f0e8c041823d04f1002e0fc820d00161d547114203865209ca0ffc56d0ca507c62b7880c81ef16c41be823b047e0fac07b412f897a130c09741cf8b5e153c1a04151955611020a2ce930912120209ec59707f5004e00981298422030e0f381968027082c16081fd009207d433583b30562065c0138643013a086c40285b91e1e20d420c8831107207ac11c8135093a02cc15081f90fb6141425585a90dbe03d439a845500f20a6479d801303dd02fe11581d503e101be0d882970a6e07fa024c739006101164e5866b1401006e2b480bf14490056037837907660f6403780210cc600541c28379008a0f1c4f1827b0a860bdc00d806b00920bd45a181b1074901264f180a50042198c1c2837904f606cc2bd87f5009204a448380c3005a1572061c021168e1a745a54045836a06c4061806f06f60112037c2a11d2606c4013c19703aa051200ac3790766009c1ec80270042198c0d981b5070a0de4059874b003e01bc00a827b1d66011200ac35b06ba0d240d981b500fa0de40d883b304260d3c1e385510ab200541ef832505b9009e0d981b505821d2c00f8eb300d6009c1eb80310aee15c42ac85d0804f06d40d9801f05820e0c0a881b3036a01f41bc81b104ea069c171855905ba073c01380e1027a2c22013c57d0ae2009c57a8663096e10ac24241cf894203a40778ae1004e198c465401586ce0b0418885d7039e077c138826307660e7c101801504d1080e71188370a021aec1c9823b059a0d343e9865d040e0a9413c827b0b3a01b4331846d0cea1cac101802105550c4619085d6839f073c33b839f04761de2184c311061210643034309861207da19ac1f7066307b40cb4325841a322c0fc431f84620c5e71b82c2827b07e409e81448017002c1c440978016025a143c00b050d0c46005833a8613002c1a942fd8016338a170c00b15290b660058a2c858f002c50742c38016151215bc00b15850a960058a48851f002c4c8427f80162b32138c00b135909a60058a3484c7002c518425980162b52127c00b153109360058aae8497002c55c424580162662121c00b153909060058aa68457002c513422580162a8a108c00b12c508360058a688417002c53041fd801629620fcc00b14e107de0058a7c83eb002c54941f1801627420f7c00b151507ae0058a8683c7002c4c641df8016293a0eec4430b9611120ecc23b0c3a389a0e9c54d0b5e11720e0c611054506b60d689b1014226ea0d6c09d013e29520b0c3c101ed)))) (q (q (ReplayFast.packedGroup 6 0x34b43778d2b004634940448bfd0842087468f4057804634940428d1f0842015c04480ef17f902160068d23004a34b43778d2b00463494042808917fa023404b84b500ae3dfc694848d03a6262a012c025004634942738d1f01122ff411f8d1c804b008c692808501122ff40068d23083634740128d2b1e62133418b402580463d746924023801a348c37c8d2b0de634b437f8d1b0192021c67b8d2f010a02245fe8025082e3474051847519821d6417c8e4513ee1d9c69384c700461a046208719007e0acc06a841300be324a012c00d1a461be469586f31a5a1bfc68d86ab0c9a02140448bfd08923d5c30f8cc1004a01ec3ad87f30586131c1a787450d9903260068d230de634b437c8d2b0c9a02140448bfd1a3e1114223808d01920daa06ece8b1a59022604484351a4a013402b800d1a462d6c69786f30e4e34b2044c085009a015c0068d231a3a02242148d251a5e1bfc37c86f31a3634ac696808719ee028c66082f913ee0d82051c1730425022668e8085009a015c0068d231a3e10fc04480dd1a52123420587c71c8a028c69586ef08b6071c69640a3801a013421f808500ae037469486130146346c3488dc11a5e349c2f585e90e2e19e43c286cd09ee000a051c00d1a461bdc05140dd9a3e0034026843f0112347404280571a460c6c69380dd1a561bf4377845b1a3634b43dd84d308fa209468b40dd809a00347bf843e8113003469186330c5e18dc6968d291a2e134c68d86fd1efe34aa02fc08918da0dfc062404d801a348c21d8d2506a60134660843b1a4a003469186f90de634bc6958d2d0e4e0be41b48d28809b007402684b5012e00340c08d22809b007425b8457087634942118d1f0c5603743dd847d009a037c208805f00c233dc1978d1681bf003469185070a1208e4696404d8846347c0068d23009a13fc28487a319ed0136018843b1a4a108c68f862b085e34740068d2305ba104402684fd19821d7417e40dd887634942178d1d0c06003469183f70462131c2668cc11a560be41484085801a348c29e80df1a4a34bc06e86f30dfe34b468d8085003a1c9c04b84b506f9021627f800d01be348c69286f31a5a1bfc68d80dd0a7a14e40f8828f012e0ffc2ce80e919ee142468f864708460212074c0650666059c73c84c081bf0034691853d09fe037c19384290876050c68f80570a0e14246968cf70c7603a4697872703c503a60c98d1b01d20c24620800b0915037e0068d2309fe037c1bc813f19ee142468f8429051a2ff209fc63b001a348c09f8bfd0326346c37e8dc11a55037e0068d2309fe07140068d230a7a025c25a805709fe037c67b85091a3e10a41388bfc81bf0034691853d012e12d42cc84ff01be34ac37e8d1b0666339c0b240df8c7612d400686ab0c26037c3a2844f0ab63d6c136432781ba0034691853d0a7213fc196828f012e0ffc2ce83790c760c9c67b83831a361bf47ae8d2a864f03740068d2317fa142419343839b720ccc42684f286f3003469184ff038b34b4285850719ee071468f432d81ba0cb45fe40dd97fa0034691853d0a7213fc69286f30df21bfc6968d2b1a36199468b805303e2025c4af80dd07fe34720f8c00d1a4607c467b85091a3e191c69284ff0df234bc37f8d2b0e4e346c3a48d2906b20da64fb868f1a4d07c6692800d1a4607c43238d1f011a2ff400e835283e313fc0f841e3801a348c2848cf709fe078c0f8cd25001a348c37c86ff1a5636e468d41e3812e34a400684350876015c24681e303e23d6c416432d811a0c9e68f842106d10a360468d1f0842015c138c63d01b2324c7a4819d1a4e1a44694413f811a3a2c68f408d84e234740068d23011a34ac1b4842d0df23492046c2711a3a04fc006808d064e01e47c181a6827f0034338808d864e09c468e8055081201e40b6800d06d210b4692808d0c560cb41468cc1004a01ec3ab847d08220de427f8d1b1b7219943208d17027e34a2196c36904e234742168d25001a0cb46914379869209c468e840900f20034691842d1a4a023437c84b509b634aa046c00d1a46349404683538dfe346a046c00d1a460de42848cf709fe0c9c1388d1d031e0ccc692800d1a462d5437c8d2b0c3e0d3c3b083ff06a634bc394808d09dd0de60b6805504e23474193836b1a560034691837909a2330402380ef01c2035402b8c4109da324a1bcc00d1a460b0c37c87ef1a4a11f4216840d0956015a1b5c00d1a46187c1a784c705861fbc23e84110c5618bc6928f7f1a510d3e0248e46864f09c468e800d1a4634b43798d2505c710b41b44271881205b40068d2304e234b42838f5f0f921bdc69787f31a360b741618531099e063c660427182da08fe006840900f20fd4222863b1a463d743278d2b099a3cc43df87f305861bf427f85091a360a6411cc33319ed0876309800d1a46193c7ae85eb1a5a141c7af87c90fe60b0c26380490d99028e7ae8d2c801b0b8c69280a30872107c2158bfd1a3e347402a8603005200340b6855908ea1d64722870f08ae12da006c2e31a4a028c21c8bfd0856347420f8d1f00aa003406ec0290c0611d404b875908ae09c2006c0a308722ff407080d502fa05d4620800d1925032625a80968147028c1b5406b818e03140358776814703242a68143084e347c2198d1d0ab2015c1718d25047e1a6c6978d2700ae) (q (ReplayFast.packedGroup 6 0x267a074c0e905ae042c079408d83e602344ac41f383da07cc498411f838a047c260423b8f9637041ae82ba84070d9c063c20303e101b67a484c90da6084a00ac0c705c20e7c1d98015058208ec036825d06361fd212ec23b05820ecc229831b04b90b86063890d05ca1362111c2231069092e0cb82e0806f00dc66d4133849604ca170c1df02f90b7e6098c150a0e305a16dc32103da0b6a15dce0505750b6e0ea8a1885b307bc1224153815e031c04ac1ef039a090400e807f04fe0a1c0ac856f02a60ddc1cf809485a7073421d824c858f01dc0e6827e857b065c1f042b9896212ac53f42b798f6317c37f8c80856b098c0d68c4c8567133c09f41e583de0792158c6191c8d0aae25e828c83cb07140f2425784ae095421085108553082c0cb835e830701c439a40898c8e0222005c183001505ce0b9800a82b30564005429f90be002a148c2ab0015008e011800a851f0d0c005428d92a2002a143c347001509fe477800a80d701ac005427b858e002a0e9c1d3001509d63ce800a84e30ef4005426d8ede002a132c40f001508f611e800a814302840054259882a002a0e7c1cf0015095e2f9800a81ef03dc00541ff83fe002a09ec13d001509562ee800a828b051400540cf819e002a127c3e9001507760ee800a849b37dc005416182c2002a122c3a70015090e1a0800a84831174005423f85a6002a11cc5d9001508de240800a837706ec005422b91a2002a017c02f00150896286800a843b1ddc0054213915a002a108c573001502ae055800a841f325c005420d992a002a04dc09b0015082e1a2800a84131e6c00542018926002a0fec32b001507ee77f800a83f336bc00541f799ce002a0fac6d1001506260c4800a83e33a4c00541ef8b5e002a0f5c5470015078e2aa800a83bf154c00541cd8a9e002a0e3c54d001507162cb800a8387156400541bd8e6e002a0dbc73d0015065e39d800a830312d4005417d8baa002a0b2c5d3001504a62e8800a81eb173c00540dd8b9a002a065c5cb0015030e2e4800a817f171c00540b38b8a002a04ec5c3001501de2cc800a80e316c400540698016166431c850f1be21a32024c18102fa3062022c78506e100c60f38044804f333c66a850719950096034896080430e74185401389923d22005c129066a00c439c8335001607bc0cb81d5066a008420c830f00160594009822a80430cd400581ef066a00c439c804903ea004e0cb809d066a0edc018802500260b5c2ca83970cd6095c41c883b004208d43c5881b0ea209540de82db05be02fc1e981eb004e0e1c06e85b91e1e0bb4341848680930cd401881970016009400982d70482399c121822500ee1aec127834d059a12ac05788351e1e1d94418883710720b740598135036e13145dd850510361b7c2d4833700e203d4233831d075a0162009c3350186084410680490016065c0ea801301960714115401386ba004c35a896505b1012619880c30386012412c8245053e002c0e2c1ef0d69070e1988031041609320b2c1df02ca0ada0c9c27f0b660e9c56289f3159207ec1b68ace83073eb424082c882e710f446841658832367c0cb81e70832036a0acc73b0899024e04982a8828701140ea801a809b1dac026413f85fe0c92083c27513c9024e049857e808b26c4336804481e7282408380e9956a04244f240e38e12038c3d88771107a1f840e140e38e1237d42b2835081bf17c407e844a816b12741fe80b481b7036c10840dd857a0802065c09d0195036e1aa8096819708dc15a825681930dcc7ac40bb825a07e2052c0090702028e0f9808d83ce26e2045c2bf1431021604680f301ce036c076808501162f746178c2d003a10ec6188c2a8117009407680db01e6023415880a301150236012808d010a11a407980e7056200240638e350e0e39bc4868c6d076638ac50984d9014a00741f081a502d6074c33f80bb04c631ba05dc5af087610bc2e4857f19de149c34080f8811b00240428025011a0ac40638707121a0ecc715834b0261029601280090562099425a80c7121a0ecc5098e2b0562136433f82630e99023607980e701b603b401282b1011a028e01282b1003a1f72046cbdd01172fa425a850d0159022615d80f8810f1c1c09840858ab2009202bc04309d9014618881e103aa27c2004c00900a20afc17b40518012060c02882b10a190146004805100160a1a028c00905720af417040098012009615f81f7001607f2011c5590b2e047420184f5019613e200bc2bd057e294a004c017056214342d983a70ab2022c05680090ac602f42d980e701da01f400b83410cfe098c5f34017857e0bdc01181f7002e201412985b3077e07340458563017a038c07380db05620af453b89b914a616a411d80bb0746083c28e8043014a09ec53a86630b2608243e78e4f09461a0c71785590ad6048200bc02303ee13544dc8a6506be0bdc402825303ee022c2b180bd01c6039c0ac80170aaa04742c54023857e0c7c50c4017857e29e2006c02301122ff40068d23030e005a011c08917fa0034691805100a6015467b8d171a3e008c68d827d1a4a1bcc06e402381122ff40298d1700aa347c325805119ee003469186fd0dee34ac73e8d2c802f02245fe80231a4a005c1718d1c802f008c692800d1a46009469686ef1a56184c04483f5002e015c0068d23004a) (ReplayFast.packedGroup 6 0x219201bc1c30652082441a81cb054635fc2188262800301fc00381c300da007416d821b00be06040008329041220d410c82a3006e020c15a40018002001c03f80510386016c036801d05b6017c11682090532066c75882190099014600e805b047e001c16d40438386016c039806d0002007402f842300fe05b402880430dfe35b466884cf058602143f840518dfe35ca021c4ff0386016c039806d000200bc00e805f030201fc283807d1ada33446c684cf00660a0c6a780610c6e014404287810086363c1878727044e1a1c6c440858066391473986850bfa183c3048d251b0e086431182d71512312a021c01d00da070c06b82991b16363c0de80430f1d01462838d8d09fe001c028895d08321f1c72286850bfa18343048d8b1b0e1d847808d8e80fb1bfc000c02f003a070c036805b00e6017c0c0842302da35746ab8d5f1992356426782310c561be45db87bb0f7e35941418d6908fa39243938d4d1ac601844ae8495195200dc068800105ae27dc1914073885e00746ad806d1af2070c37f8d7680db016c0e18007003a01b4129823f086a0aac039843b0386001c6bb8d6b05663332039c2d9057101b627f842900b6070c0038435087601ac6bb8d6b199a35c4267850703fe35ec1468f3b0532106409f406b808e0ae202fcd771af21bfc6ad405b831a00ba023c0710489010e00b8eb0805f001c78782da803f01dc0388164802701dc04d400783860934003801d032e09fc0ac843b00ee0e7c05681ad056d001e00f8007002601c412181f104fe089463b8077015a021415a401386b6007c15e4007832e001c0098445003e0f841ad83b7040205141bb8248803f065c009801f088e0604222802f002e0d7461b85bd09b60c12017c26d005e106410e84a7076a02ac0a38045008620ac2b340438026007c2238181088a0bcc09885e3035205a414a402f8026007c2238181005e0d6c0cf84db015a06b462b402f8026007c2228007046e0a6413f815503f1007e017817d019e105c0218047003e08dc1ae80071cb201c409e855e809717c4430404787960f441ad835d04da001c009818f00e63a2c72b85eb02d20e1c02284a702d6040414686d303710116047829700d5010e01780070466004c0d481a701f601cc7458e57008605ac12c80ab0111010e1d8833f06ea0aba017c0070466004c1eb81a9034e03ec0398e8b005e01dc0c081f7089207440b583ff039204c2017c00707ae069c0398e570bd217ac74581a901f60f541e781b70466004c0178449013a030c021816b0362129c200857f05d2005c08e80fd12b5010e00981c902e203e2017c3d7034e0ae47458013082e3662009c013046d005660580e101aa3144657803f19b5004e0178015049a0604063835b07ca106418a814d0476004c0a180ad032e06b41088123190500be0038f4c802b10b412640078086073c0e68007038a005c0fe84bd084210b402283650d5600ba003c043039a017c1ae8007052600541eb83d1079609b412b805b0406012c17681150589005602182d300be0d741ad807d000e074c036811b039e02bc0f78123002a07c41db82010c4e03241944015802a336c131804680fb18fc13e8f270abe0a42003c04300be0d74003807d05f6065c025c1d3039a05f412b80ad085a012a03ec043032e080a02fc05f0086073416981a703520524106813080bf010c0e682d3039e074c009823b035202bc090803f04ba050c0918047835a320a021c043003a0af402181f1012a0a840a9404380fa0b1c023835d0692073c0e681ef010e040c050817d049e0684340800f0086017c08840a1839e011c1ae807d06b602140438103014230243408d53082e06ea050c1cf008e0d7403e835b010a021c08182c70a2e038420b80a10d02044402b8c4e814307bc0e284bd041602841e983cd0125021e023835d039e02bc1eb820b01ea073c023835d07ae082c34081cd02fa01f40438c1f01c2035463e80571969021e057804706ba01f40e6835b07ae09542b681cf04161a04136817d07960f4416384170d4608f409a818f05da0e1c11a81f3010e09e450e4087835e07544dd89bd136a26dc4e280b7072a0b341d7866901c501f603e8291008e073c0e6835b058e0d7415484df015e021c1eb83d1079609b41478827070e3d2c083825f04b6037c31282a6820f02b413b408780fa011c1ad81030522073c1ae82a909be02bc04381108207011c1ad835d0552073c05780f582b60754054c1070d76046203ec1cd00f9011e0e681a7008e01f62228529046d011e0e681a7035203ec0238075838a09fa023c047032e202202dc17d084208f200bc20d03c6049413d8017003f033400e81a4802f078c092801f09f21b2c146857b023e07140388129041201d413d82db078620bc05a862703ba01fc03e805b006e023c00b83a305d6081a00fc1c503c601c407a820900ea049413d842f080606a40d180a9003e040c16d40a982960b6a00fc35902d6007c0d883c3105e086c66d808f059209441038017802e06b417a4075824a09ec0f181c503de095411c820f097a0aac16880a907321b2c2018417003e0d940da81e50329016e16482cb0436016c03a42e193ce2af455f836d15750aee038812884f7060413d424180e2090212ec39f02b107ce67986f919d50426178812c810f243404340f38212))) (q (q (ReplayFast.packedGroup 6 0x12f4044401f838a028c1da86490362000c0b6806b0b6a022414484cb0601000e00181c500ea028a001c0a30036096400f80290042028c00d8259003e1a040af80030a7a0874008800f02da0ccc011802d0246010c67484370315008e3408011001e05b401681230086032c6744021803e028c00d83b10c92057c10e84a704b206c40b68021073e00a40c88045070d0086051801b04b2007c3408011001e008401140298d0200440078023805a008c091818517e9008605183b10c92057c10e84a7036205b41e881910bb60b1200fc0a30036057c10e84a704b206c4008816d073a0d5c0df82cf06260fbc0278157048e088200dc0070027079c4cd40118146065c008816d012e04b2008c0970042006c17c806d01460d5c0b682ad1cf2087400880130145006e00f816d01460e743378021012e0ab462c801b08a607a40a2401b8042025c0b6812b01460e7433782ad18b20624003800f05de006c33f8c3d17ce05e462d4021812e028c1ce816d055a0084014866f02ba3982014c16d055a028c1ce83571cc206c425383b50f660114084402180fa071c01c800f8146003c01f816d0ef600840ef802f006600d43e18021001e1c8c0144035807600d419e8067024d00ee0ef81c5032e08dc03f81fb085e1ac402a40358e46092a010c0a3046e001c051803f001e287403182130042056c0cb800704f233ca010c063006a05b400780a3073a0c1c0fd8761053207c42f586b309e200ec010877f042e1abc0cc4035800e028c031803f143a1504007821302da071c032815b006a33a2032c1c7007e028c007806302da1dec1838629050d018e0b6877b043d003e003803f02da018c0e3802f143a150404580a300ca391c15885e1032e0edc0f8807d0a3208a4007801b05de31d2032c063038e01ca031c0a300c60192039c09501450196051808b00e60ec4042839d00ca0cf41ab819703e2202c1ed40658146022c0428073007e05b403281170f2206fa042c6d30109022e11b80a2810b1a0419c83a1036e04ca028c0a304b21a0433f81d7013e0144641403f814608dc0cb83b5043a129c0b6853310560f84199803e8097012c2004071800e0294045400783aa076c0f0807103c2001c4dc4071803a24e2007c0f7010a08dc1db839f0dae0b040ec8517020a003c6398644805f01c4017409380e2024a04bc071027902560388242812301c41f9408f80e20812044c071061902160388e90810701c4399407f80e20372004c00900fe0004040c21b059101a603881c300fe01a425d810f053d01ee03888350786088c6f9840080f3300c0708c48806f00dc602407583be09fa031c071032e04f2005c071054a087425381b1032e3a441db8007073a2aac031815901820b14757800b042901be1e282da80d707ac03a402382da02ea002c005004501360268f0e80d3077c24c4063832e1d8a030c007032501760e181a880b7070c0fb4055838a13ca027c3bf00dd00fe0038150807b0b5c003812d0d0200fc074804f03ce2804054803c809f00fc0f38a08807f079c4df86bf02160b5c3408007025a065c679403d8a8212c46748cf301963382008c011027204dc0f389a0806319fc0188c38807300440bb81751839006678782bf0832053c4f4801904a500d603580f280671dec0b1402f838a12f401e402980e207d2012c36f04c20b9a00ec00701b500460148d0b0066342401a8011197e00fc5fd80291a1600cc68480251a0e10bc68186ff1a02007404b82310f7611f42118d050c5614f437984111a2a01842698cfc80230094683803f17f6108c0198d090052342c01c805b012e020429e86ff0022340417c802e807f00cc03c80cd0052342c0128d0700f2020c01984451a12013c01ac6f91a2500ce0e18097004a341c21c8bfb02de077c095808880530094683843b17f6009468384371a12061c0128d07085a340c01484211a0a015421b8d09027601ec68987571eba11f47af8d14804b009468184a1010a05f2012c03317f6009401a84251a0a00fc68882b907ea128402e848f191e018c67f869f0636343a031c2a100d1017601f8d1100aa0ae422b802507ea1284034816100ba33ec0bd87bb08fa257406c863701e2323c67e829b19fd01761348024807f0ae422b8025091a18bc0d580f101ca1f1c67f8c3f1c8a099c0bd8cfa806b08ac15c4033857205cc012c2b909420fd40128c3f090609d407280eb01a615d42288bfb19fe323c132805d084e018c0628cfb1a0a0a6c01a8cfc804b01f4685860307ea1a6c35086951a1e33fc688826f007e32fc019829d19fa0504682819d004a323c06c8bfa807f12841bd808f007e077c05c408f8386016c224403f807e25fc0534085886610ac042408397f6060420f80cd010602260708c3e810f01c42bf4083810602165fd80ef1a0d020e0c0841f0106342468a86f91a261bfc007884b1a02396417c820b0fed020e2108d0b083e1bcc684407d83de071c132401185ba000c0088d31055901ce35581fa80db094c109800280d7042c086892e803f060400f405f871e0e344f640138302004a028c1e70151010e0968123005a2fd466980f119c100de0708c4a805f04bc351400180d6001c000841905b5000602181c300da00bc00e805f030201fc0d9800705b6086c0898001002e00dc026c22d106a02c408780910186) (ReplayFast.packedGroup 5 0x6007801d003e001c0108011054a20d410483c304a60094000818300261a0c4b084a1002a006400484b9004e19340e0842d0d4e00ac40d802d0052310c37a80031b0500b6010846301c20b7a014c021164231e46338b2518c6140c2308459080d009e00f801d000e003c00d80210012030c11188350412077402b8091004e00a40708c790df23222014c02118361be4612402798fe0384610400180460a6479d8000802b006c003801d003e0052000c007001e006c00e801f1e1e000401280b500f601a40404019803e003c00e80071e1e04d453a81ed0032276a000c023003a007c003801b002200843b08209053219e475880250e4e0f0c00080270052071403d86f5011e18ec00584a8805300740088025004e00043938021003e006c00382a5106a02d42b380c5009a11fa013c023000e007400d801f05323c3c10d80b500f63cec03440258042008c00e8007001e082412980ab1e461e3c3b0826b1056009c29c8024804f00440108d84804b001c00e8011015601846cb81ed01510056061807b010d003601180070022008400f800f003600741e1800d0186004c00484af0dd61acc15c86351aed0036003801d003e0084008801b001e005c7878147106a0f0c03d808712ae0ba40c18d830bc633e411783028017004400586f9189e038460440058042001c011801d1e1e051c41a8209043602f4001829912ae005c0024003800e003c011801f0042007400d801100060a1412980090a7220d41e1818301320a846a880151816009c02c805300ba03846c68c51085a00946b783e30019008e00e8419000d00860e1801c803f0604003807700b60076007808c803706c4003c003001e001c037801b1292070c104833a8037000c007800700de011c4a44013801e002441a822d033a13aa008c071001f000c00e400b806e03b40738be48007004c007800b038e028c00d83b50006004405f82370532186a009c0a300360874001816d076a192400581c702ce03fc080828903be09640d880cb0166060401e884b0922024c1b3839d00a1003e051801b0016071c253800f0026110c0ce81f08027028c00d821d000605b400581c70b6a00440fc8299046d004604d80a28017001c00982410146025400f803d00160e741cf80ad00a1002e05183b5094e06c404a800f00220a040018021008a0e1c07f80230632002c16a40238042028c1da8649094e06c4007801102fe000c0b6802300820d8c1458dd88047003c00880a3012a02b40d68263009200c2010c2010145007e05184a7036202540078011050205fc0e282bb07a6007c01082710096021a010c1c501460ed4001816d0af2)) (q (ReplayFast.packedGroup 2 0x8c0078021003a001c00182990002002405a8f3b088d00060118007003a00841048001002e000c3c78f0f028e255c3b08299001e006c00e8007003e004401083c300120054041826b045e20ac056807904e6002a001c021003a001c00080171e1e051c15283c31e46060c0098961002a0034174800519f1) (ReplayFast.packedGroup 1 0x2001c434801c8003001c00e8021001e008c00f801100021b6400984a10786060c34182530dbe082417081ed00be27b43d389e88003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25795 : (runProg 6 (evenMask 217) (s25795,get4 s25795 0) p25795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h56 h60 h64 h78 h80 h84 h100 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s25795 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1751 100),Z6821,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u49 Z2524 49)⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4138 u78 78),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1146,(R (R Z5385 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1972,(R Z7026 u64 64),Z1972,Z1972⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z447 65),(R Z4522 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z6022,Z1353,Z1353⟩,⟨Z2193,(R Z7352 u64 64),Z2193,Z2193⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u16 Z578 16),Z5010,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1493 93),Z6478,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z7669,Z2329,Z2329⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z954,(R (R Z5203 u20 20) u84 84),Z954,Z954⟩,⟨(R u100 Z1850 100),Z6872,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u8 Z263 8),(R Z4183 u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1184,Z5474,Z1184,Z1184⟩,⟨Z2030,Z7091,Z2030,Z2030⟩,(R u56 Z2859 56)⟩,⟨⟨Z499,(R Z4643 u103 103),Z499,Z499⟩,⟨Z1385,Z6093,Z1385,Z1385⟩,⟨Z2223,Z7504,Z2223,Z2223⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z612 u80 80),(R Z5061 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1530 93),Z6582,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z7715,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4050 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z5266,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1866 100),Z6947,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z347 u72 72),Z4236,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1229,Z5696,Z1229,Z1229⟩,⟨(R u109 Z2116 109),Z7203,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2978⟩,⟨⟨Z534,(R Z4915 u78 78),Z534,Z534⟩,⟨Z1409,(R Z6166 u64 64),Z1409,Z1409⟩,⟨(R u60 Z2258 60),Z7543,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3317⟩,⟨⟨(R u16 Z729 16),(R (R (R Z5082 u20 20) u78 78) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6651 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2467,Z7806,Z2467,Z2467⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1127,(R (R Z5335 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1941,Z6996,Z1941,Z1941⟩,(R Z2731 u125 125)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z4296 u20 20) u84 84),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1329,Z5954,Z1329,Z1329⟩,⟨Z2166,Z7269,Z2166,Z2166⟩,(R u127 Z3037 127)⟩,⟨⟨Z559,(R (R Z4946 u20 20) u84 84),Z559,Z559⟩,⟨(R Z1462 u124 124),Z6382,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2299 45),Z7638,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3395⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5121 u78 78),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1657 u80 80),Z6720,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2507 113),Z7840,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),(R Z5176 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1765,Z6826,Z1765,Z1765⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z221 65),(R Z4147 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1155,Z1155⟩,⟨Z1978,Z7034,Z1978,Z1978⟩,(R u127 Z2828 127)⟩,⟨⟨Z472,Z4531,Z472,Z472⟩,⟨Z1357,Z6038,Z1357,Z1357⟩,⟨Z2198,(R Z7382 u64 64),Z2198,Z2198⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u16 Z584 16),Z5027,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1500,Z6494,Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z7674,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,Z5220,Z979,Z979⟩,⟨(R u100 Z1854 100),Z6889,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u49 Z2576 49)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4192 u20 20) u84 84),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1195,(R Z5560 u103 103),Z1195,Z1195⟩,⟨(R u8 Z2039 8),Z7107,(R u8 Z2039 8),(R u8 Z2039 8)⟩,Z2893⟩,⟨⟨(R Z506 u78 78),Z4668,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1391,Z6102,Z1391,Z1391⟩,⟨Z2235,Z7508,Z2235,Z2235⟩,(R u127 Z3243 127)⟩,⟨⟨(R Z617 u80 80),(R Z5066 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1552 u78 78),(R Z6598 u64 64),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2393 45),Z7725,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z5293,Z1095,Z1095⟩,⟨(R u100 Z1870 100),Z6975,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u113 Z2616 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4254 u20 20) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5725 u103 103),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2145,Z7227,Z2145,Z2145⟩,Z2991⟩,⟨⟨Z542,Z4926,Z542,Z542⟩,⟨Z1413,Z6202,Z1413,Z1413⟩,⟨(R u100 Z2270 100),Z7559,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3328⟩,⟨⟨(R Z771 u80 80),(R Z5091 u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1628 u64 64),Z6681,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2475,Z7818,Z2475,Z2475⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,(R (R Z5347 u20 20) u84 84),Z1134,Z1134⟩,⟨Z1948,(R Z7008 u64 64),Z1948,Z1948⟩,(R u56 Z2748 56)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4318,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1337,Z5974,Z1337,Z1337⟩,⟨Z2176,Z7275,Z2176,Z2176⟩,(R u127 Z3044 127)⟩,⟨⟨Z563,Z4957,Z563,Z563⟩,⟨(R u29 Z1468 29),Z6426,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R Z7642 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3427⟩,⟨⟨(R u16 Z789 16),(R Z5129 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6740,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z7846,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R (R Z5193 u20 20) u84 84),Z927,Z927⟩,⟨(R Z1789 u36 36),Z6832,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4159 u78 78) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,(R (R Z5406 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1989,Z7082,Z1989,Z1989⟩,(R u56 Z2843 56)⟩,⟨⟨Z480,Z4547,Z480,Z480⟩,⟨Z1368,Z6058,Z1368,Z1368⟩,⟨Z2210,(R Z7394 u64 64),Z2210,Z2210⟩,(R Z3181 u64 64)⟩,⟨⟨Z595,Z5037,Z595,Z595⟩,⟨(R u29 Z1505 29),Z6538,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z7679,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z986 u84 84),Z5242,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1858 100),Z6895,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u49 Z2588 49)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4210,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1201,Z5623,Z1201,Z1201⟩,⟨(R u56 (R u8 Z2046 8) 56),Z7147,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4905 u20 20) u78 78) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1395,Z6130,Z1395,Z1395⟩,⟨Z2239,Z7514,Z2239,Z2239⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5073 u20 20) u78 78) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z6606,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7761,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,(R (R Z5313 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6980,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2681⟩,⟨⟨(R u8 Z356 8),(R (R Z4268 u20 20) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1286 93),Z5738,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,Z7232,Z2152,Z2152⟩,(R Z2995 u124 124)⟩,⟨⟨Z546,Z4932,Z546,Z546⟩,⟨(R u60 Z1423 60),Z6246,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u100 Z2277 100),Z7576,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3337⟩,⟨⟨Z776,(R Z5097 u78 78),Z776,Z776⟩,⟨Z1643,Z6690,Z1643,Z1643⟩,⟨(R Z2484 u80 80),(R Z7822 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4123 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,(R (R Z5358 u20 20) u84 84),Z1138,Z1138⟩,⟨Z1963,Z7014,Z1963,Z1963⟩,Z2769⟩,⟨⟨(R u8 Z372 8),(R Z4340 u103 103),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1345,Z5990,Z1345,Z1345⟩,⟨Z2182,(R Z7286 u64 64),Z2182,Z2182⟩,(R u60 Z3056 60)⟩,⟨⟨Z567,Z4973,Z567,Z567⟩,⟨(R u29 Z1483 29),(R Z6446 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z7652,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3462⟩,⟨⟨(R u16 Z793 16),(R (R Z5140 u78 78) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6753,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2515 113),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z933 u84 84),(R (R Z5197 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1846 100),Z6864,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u8 Z251 8),(R Z4168 u78 78),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1179,Z5438,Z1179,Z1179⟩,⟨Z1999,Z7086,Z1999,Z1999⟩,(R u56 Z2850 56)⟩,⟨⟨Z485,Z4599,Z485,Z485⟩,⟨Z1377,Z6078,Z1377,Z1377⟩,⟨Z2215,Z7493,Z2215,Z2215⟩,Z3196⟩,⟨⟨Z605,Z5049,Z605,Z605⟩,⟨(R u29 Z1509 29),Z6558,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z7705,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),(R Z5260 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u100 Z1862 100),Z6912,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u8 Z310 8),Z4220,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5645,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2083,(R Z7166 u64 64),Z2083,Z2083⟩,(R u60 Z2958 60)⟩,⟨⟨Z522,(R Z4910 u78 78),Z522,Z522⟩,⟨Z1404,Z6146,Z1404,Z1404⟩,⟨(R u60 Z2245 60),Z7539,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u16 Z683 16),(R (R (R Z5077 u20 20) u78 78) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1590 93),Z6630,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7797,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4087,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1121,(R (R Z5322 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1930,Z6986,Z1930,Z1930⟩,(R u113 Z2714 113)⟩,⟨⟨(R u8 Z360 8),(R (R (R Z4284 u20 20) u84 84) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1315,Z5841,Z1315,Z1315⟩,⟨Z2157,Z7245,Z2157,Z2157⟩,Z2999⟩,⟨⟨Z551,(R (R Z4941 u20 20) u84 84),Z551,Z551⟩,⟨Z1442,Z6369,Z1442,Z1442⟩,⟨(R u100 Z2286 100),Z7634,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3352⟩,⟨⟨(R u16 Z781 16),(R Z5116 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1653 u80 80),(R Z6706 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2490 49),Z7830,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3682⟩⟩,⟨⟨⟨Z141,(R (R (R Z4128 u20 20) u78 78) u84 84),Z141,Z141⟩,⟨Z1142,(R (R Z5366 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1967,Z7020,Z1967,Z1967⟩,(R Z2781 u120 120)⟩,⟨⟨(R u1 Z408 1),(R Z4390 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z6006,Z1349,Z1349⟩,⟨Z2186,Z7312,Z2186,Z2186⟩,(R u60 Z3066 60)⟩,⟨⟨Z573,(R Z5004 u103 103),Z573,Z573⟩,⟨(R u93 Z1487 93),Z6462,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z7661,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3493⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z5146 u78 78),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1734 u36 36),Z6772,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u113 Z2519 113),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5165 u78 78) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1753 100),Z6822,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u49 Z2525 49)⟩,⟨⟨Z194,(R Z4140 u78 78),Z194,Z194⟩,⟨Z1147,(R (R Z5388 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1973,Z7028,Z1973,Z1973⟩,Z2787⟩,⟨⟨Z455,(R Z4523 u103 103),Z455,Z455⟩,⟨Z1354,(R Z6026 u64 64),Z1354,Z1354⟩,⟨Z2194,(R Z7361 u64 64),Z2194,Z2194⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z580,(R Z5021 u103 103),Z580,Z580⟩,⟨(R u93 Z1494 93),Z6482,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z7671,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u20 20),(R (R Z5206 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1851 100),Z6876,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u113 Z2558 113)⟩,⟨⟨Z283,(R Z4184 u78 78),Z283,Z283⟩,⟨Z1186,(R Z5483 u103 103),Z1186,Z1186⟩,⟨(R u56 Z2033 56),Z7092,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z500,Z4651,Z500,Z500⟩,⟨Z1388,Z6094,Z1388,Z1388⟩,⟨Z2224,Z7505,Z2224,Z2224⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z613 u80 80),(R Z5062 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),Z6586,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z7716,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4051 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z5279,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1867 100),Z6951,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u113 Z2613 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4246,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5700,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2122 109),Z7207,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2979⟩,⟨⟨Z536,(R Z4916 u78 78),Z536,Z536⟩,⟨Z1410,Z6170,Z1410,Z1410⟩,⟨(R u60 Z2261 60),Z7544,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3319⟩,⟨⟨Z750,(R (R (R Z5083 u20 20) u78 78) u84 84),Z750,Z750⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6654,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2469,Z7809,Z2469,Z2469⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4095,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,(R (R Z5340 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1943,Z6999,Z1943,Z1943⟩,Z2734⟩,⟨⟨(R u8 Z365 8),(R (R Z4306 u20 20) u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1330,Z5958,Z1330,Z1330⟩,⟨Z2170,Z7270,Z2170,Z2170⟩,(R u127 Z3038 127)⟩,⟨⟨Z560,(R (R Z4947 u20 20) u84 84),Z560,Z560⟩,⟨(R (R Z1463 u84 84) u124 124),Z6390,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2300 45),Z7639,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3413⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5122 u78 78),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1658 u80 80),Z6723,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2508 113),(R Z7841 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R Z5178 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1786 u36 36),Z6827,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z226 65),(R Z4148 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,(R (R Z5398 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1982,Z7039,Z1982,Z1982⟩,(R u127 Z2831 127)⟩,⟨⟨Z475,Z4534,Z475,Z475⟩,⟨Z1358,Z6046,Z1358,Z1358⟩,⟨Z2199,(R Z7387 u64 64),Z2199,Z2199⟩,Z3158⟩,⟨⟨Z585,(R Z5030 u103 103),Z585,Z585⟩,⟨(R u29 Z1501 29),Z6502,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z7675,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z983 u84 84),Z5229,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1855 100),Z6890,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u49 Z2578 49)⟩,⟨⟨(R Z296 u72 72),Z4194,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1196,Z5566,Z1196,Z1196⟩,⟨(R u56 (R u8 Z2040 8) 56),Z7110,(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z507 u78 78),Z4687,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1392,Z6114,Z1392,Z1392⟩,⟨Z2236,Z7509,Z2236,Z2236⟩,(R u127 Z3245 127)⟩,⟨⟨Z618,(R Z5067 u78 78),Z618,Z618⟩,⟨(R u29 Z1554 29),Z6601,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R Z7726 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3591⟩⟩,⟨⟨⟨Z87,(R (R Z4058 u20 20) u84 84),Z87,Z87⟩,⟨Z1107,Z5296,Z1107,Z1107⟩,⟨(R u45 Z1873 45),Z6976,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z4256 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5726 u103 103),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2146,Z7229,Z2146,Z2146⟩,Z2992⟩,⟨⟨Z543,Z4928,Z543,Z543⟩,⟨Z1414,Z6210,Z1414,Z1414⟩,⟨Z2272,(R Z7560 u64 64),Z2272,Z2272⟩,Z3331⟩,⟨⟨(R Z772 u80 80),(R Z5093 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1637,Z6682,Z1637,Z1637⟩,⟨Z2478,Z7819,Z2478,Z2478⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1135,(R (R Z5350 u20 20) u84 84),Z1135,Z1135⟩,⟨Z1956,Z7009,Z1956,Z1956⟩,(R u56 Z2749 56)⟩,⟨⟨(R u8 Z369 8),Z4327,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1342,Z5978,Z1342,Z1342⟩,⟨Z2177,(R Z7277 u64 64),Z2177,Z2177⟩,(R Z3049 u124 124)⟩,⟨⟨Z564,Z4960,Z564,Z564⟩,⟨(R u29 Z1470 29),Z6430,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z7644,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3452⟩,⟨⟨(R u16 Z790 16),(R Z5132 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6743,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7847 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z930 u84 84),(R (R Z5194 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1800 100),Z6839,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z239 65),(R Z4163 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1173,(R (R Z5410 u20 20) u84 84),Z1173,Z1173⟩,⟨Z1994,Z7083,Z1994,Z1994⟩,(R u56 Z2844 56)⟩,⟨⟨Z481,Z4548,Z481,Z481⟩,⟨Z1369,Z6062,Z1369,Z1369⟩,⟨Z2211,(R Z7396 u64 64),Z2211,Z2211⟩,(R Z3182 u64 64)⟩,⟨⟨Z599,Z5040,Z599,Z599⟩,⟨(R u29 Z1506 29),Z6546,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z7680,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z988,Z5245,Z988,Z988⟩,⟨(R u100 Z1859 100),Z6896,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u49 Z2589 49)⟩,⟨⟨Z300,Z4211,Z300,Z300⟩,⟨(R u8 Z1204 8),Z5632,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u56 (R u8 Z2050 8) 56),Z7148,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z511 u78 78),(R Z4906 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1396,Z6134,Z1396,Z1396⟩,⟨Z2240,Z7523,Z2240,Z2240⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5074 u20 20) u78 78) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z6610,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),(R Z7762 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1116,(R (R Z5316 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u109 Z1917 109),(R Z6981 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u8 Z357 8),(R (R Z4270 u20 20) u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1287 93),Z5741,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2154,Z7235,Z2154,Z2154⟩,(R Z2996 u124 124)⟩,⟨⟨Z547,Z4935,Z547,Z547⟩,⟨(R u60 Z1432 60),Z6274,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u100 Z2279 100),Z7597,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3339⟩,⟨⟨(R u16 Z778 16),(R Z5100 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1645,Z6694,Z1645,Z1645⟩,⟨(R Z2485 u80 80),Z7823,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4124 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,(R (R Z5361 u20 20) u84 84),Z1139,Z1139⟩,⟨Z1964,Z7016,Z1964,Z1964⟩,Z2777⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4362,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1346,Z5994,Z1346,Z1346⟩,⟨Z2183,(R Z7291 u64 64),Z2183,Z2183⟩,(R u60 Z3060 60)⟩,⟨⟨Z569,Z4980,Z569,Z569⟩,⟨(R u93 Z1484 93),Z6450,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z7654,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3463⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5141 u78 78),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6757,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2516 113),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R (R (R Z5200 u20 20) u84 84) u103 103),Z934,Z934⟩,⟨(R u100 Z1847 100),Z6867,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u113 Z2554 113)⟩,⟨⟨Z256,(R Z4170 u78 78),Z256,Z256⟩,⟨Z1180,Z5441,Z1180,Z1180⟩,⟨Z2000,Z7087,Z2000,Z2000⟩,(R u56 Z2852 56)⟩,⟨⟨Z488,Z4615,Z488,Z488⟩,⟨Z1380,Z6082,Z1380,Z1380⟩,⟨Z2219,Z7501,Z2219,Z2219⟩,Z3197⟩,⟨⟨Z606,(R (R (R Z5057 u20 20) u78 78) u84 84),Z606,Z606⟩,⟨(R u29 Z1510 29),Z6562,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z7706,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z5261,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1863 100),(R Z6916 u64 64),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u113 Z2603 113)⟩,⟨⟨Z320,(R Z4222 u103 103),Z320,Z320⟩,⟨(R u8 Z1215 8),Z5654,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z2084 45),(R Z7171 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z2959 60)⟩,⟨⟨Z528,(R Z4912 u78 78),Z528,Z528⟩,⟨Z1406,Z6150,Z1406,Z1406⟩,⟨(R u60 Z2248 60),Z7540,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u16 Z684 16),(R (R (R Z5079 u20 20) u78 78) u84 84),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1591 93),Z6631,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z7798,Z2435,Z2435⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1122,(R (R Z5325 u20 20) u84 84),Z1122,Z1122⟩,⟨Z1936,Z6987,Z1936,Z1936⟩,(R u113 Z2719 113)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4292 u20 20) u84 84),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1321,Z5855,Z1321,Z1321⟩,⟨Z2158,Z7250,Z2158,Z2158⟩,(R u60 Z3002 60)⟩,⟨⟨Z555,(R (R Z4943 u20 20) u84 84),Z555,Z555⟩,⟨Z1445,Z6370,Z1445,Z1445⟩,⟨(R Z2291 u124 124),Z7635,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3355⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5118 u78 78),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1654,(R Z6710 u64 64),Z1654,Z1654⟩,⟨(R u49 Z2497 49),(R Z7831 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4130 u78 78),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1143,(R (R Z5367 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1969,(R Z7021 u64 64),Z1969,Z1969⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4444,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,Z6010,Z1350,Z1350⟩,⟨Z2187,(R Z7319 u64 64),Z2187,Z2187⟩,(R u60 Z3067 60)⟩,⟨⟨Z574,Z5005,Z574,Z574⟩,⟨(R u93 Z1489 93),Z6466,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z7665,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5157 u78 78) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1735 u36 36),(R Z6778 u64 64),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u113 Z2521 113),Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5166 u78 78) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z6823,Z1756,Z1756⟩,(R u49 Z2526 49)⟩,⟨⟨(R u1 Z206 1),(R Z4144 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1148,Z1148⟩,⟨Z1975,Z7029,Z1975,Z1975⟩,(R u56 Z2791 56)⟩,⟨⟨Z469,Z4527,Z469,Z469⟩,⟨Z1355,Z6030,Z1355,Z1355⟩,⟨Z2196,(R Z7369 u64 64),Z2196,Z2196⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u16 Z582 16),Z5022,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1496 93),Z6486,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R Z7672 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),Z5213,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1852 100),Z6881,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2574⟩,⟨⟨Z292,(R (R Z4190 u20 20) u84 84),Z292,Z292⟩,⟨Z1190,Z5497,Z1190,Z1190⟩,⟨(R u8 Z2034 8),Z7093,(R u8 Z2034 8),(R u8 Z2034 8)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z501,Z4656,Z501,Z501⟩,⟨Z1389,Z6095,Z1389,Z1389⟩,⟨Z2225,Z7506,Z2225,Z2225⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z614 u80 80),(R Z5064 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1533 93),Z6590,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),Z7720,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),Z5283,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1868 100),Z6971,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u113 Z2614 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4247,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5718,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2133,Z7208,Z2133,Z2133⟩,Z2989⟩,⟨⟨Z537,(R Z4919 u78 78),Z537,Z537⟩,⟨Z1411,Z6178,Z1411,Z1411⟩,⟨(R Z2264 u36 36),(R Z7545 u64 64),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3320⟩,⟨⟨Z767,(R (R (R Z5086 u20 20) u78 78) u84 84),Z767,Z767⟩,⟨Z1606,Z6674,Z1606,Z1606⟩,⟨Z2472,Z7810,Z2472,Z2472⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R (R Z5341 u20 20) u84 84),Z1131,Z1131⟩,⟨Z1945,(R Z7000 u64 64),Z1945,Z1945⟩,(R u56 Z2737 56)⟩,⟨⟨(R u8 Z366 8),Z4314,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1335,Z5962,Z1335,Z1335⟩,⟨Z2174,(R Z7271 u64 64),Z2174,Z2174⟩,(R u127 Z3042 127)⟩,⟨⟨Z561,(R (R Z4950 u20 20) u84 84),Z561,Z561⟩,⟨(R (R Z1464 u84 84) u124 124),Z6402,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2301 45),Z7640,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3417⟩,⟨⟨(R u16 Z787 16),(R Z5125 u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6725,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7842 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R Z5181 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1787 u36 36),(R Z6828 u64 64),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z227 65),(R Z4155 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5401 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1983,Z7054,Z1983,Z1983⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z478,Z4536,Z478,Z478⟩,⟨Z1359,Z6050,Z1359,Z1359⟩,⟨Z2207,Z7390,Z2207,Z2207⟩,(R Z3179 u64 64)⟩,⟨⟨Z593,(R Z5031 u103 103),Z593,Z593⟩,⟨(R u29 Z1503 29),Z6514,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),Z7676,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z984 u84 84),Z5230,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1856 100),Z6893,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u49 Z2579 49)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4196,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1198,Z5575,Z1198,Z1198⟩,⟨(R u56 Z2044 56),Z7115,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z508 u78 78),Z4702,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1393,Z6118,Z1393,Z1393⟩,⟨Z2237,Z7510,Z2237,Z2237⟩,(R u127 Z3246 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5068 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z6602,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2397 45),Z7730,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3594⟩⟩,⟨⟨⟨Z88,(R (R Z4060 u20 20) u84 84),Z88,Z88⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨(R u45 Z1886 45),Z6977,(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2628⟩,⟨⟨(R u8 Z354 8),(R (R Z4258 u20 20) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1255 29),Z5733,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,Z7230,Z2150,Z2150⟩,(R Z2993 u124 124)⟩,⟨⟨Z544,Z4930,Z544,Z544⟩,⟨(R u60 Z1417 60),Z6214,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u100 Z2273 100),Z7567,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3333⟩,⟨⟨(R Z773 u80 80),(R Z5095 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1639,Z6683,Z1639,Z1639⟩,⟨Z2482,Z7820,Z2482,Z2482⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1136,(R (R (R Z5355 u20 20) u84 84) u103 103),Z1136,Z1136⟩,⟨Z1960,Z7010,Z1960,Z1960⟩,(R u56 Z2750 56)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4334,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1343,Z5982,Z1343,Z1343⟩,⟨Z2178,(R Z7282 u64 64),Z2178,Z2178⟩,(R u60 Z3054 60)⟩,⟨⟨Z565,Z4964,Z565,Z565⟩,⟨(R u29 Z1473 29),Z6434,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z7646,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3456⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z5136 u78 78),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7848 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z931 u84 84),(R (R Z5195 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1817 u103 103),Z6841,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2551 113)⟩,⟨⟨Z244,(R Z4164 u78 78),Z244,Z244⟩,⟨Z1175,Z5426,Z1175,Z1175⟩,⟨Z1996,Z7084,Z1996,Z1996⟩,(R u56 Z2846 56)⟩,⟨⟨Z482,(R Z4591 u103 103),Z482,Z482⟩,⟨Z1370,Z6070,Z1370,Z1370⟩,⟨Z2212,(R Z7397 u64 64),Z2212,Z2212⟩,Z3183⟩,⟨⟨Z600,Z5042,Z600,Z600⟩,⟨(R u29 Z1507 29),Z6550,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),(R Z7681 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,Z5253,Z1042,Z1042⟩,⟨(R u100 Z1860 100),Z6905,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u8 Z308 8),Z4212,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u56 Z1205 56),Z5636,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u100 Z2067 100),Z7160,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2942 u125 125)⟩,⟨⟨Z512,(R Z4907 u78 78),Z512,Z512⟩,⟨Z1401,Z6138,Z1401,Z1401⟩,⟨Z2242,Z7531,Z2242,Z2242⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5075 u20 20) u78 78) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z6614,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7781 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4079,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1118,(R (R Z5318 u20 20) u84 84),Z1118,Z1118⟩,⟨(R Z1920 u103 103),Z6984,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4272 u20 20) u84 84),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1304,Z5745,Z1304,Z1304⟩,⟨Z2155,Z7236,Z2155,Z2155⟩,Z2997⟩,⟨⟨Z548,(R (R Z4939 u20 20) u84 84),Z548,Z548⟩,⟨(R Z1434 u20 20),Z6354,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2281,Z7625,Z2281,Z2281⟩,Z3341⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z5109 u78 78),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1647,(R Z6698 u64 64),Z1647,Z1647⟩,⟨(R Z2486 u80 80),Z7825,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4126 u20 20) u78 78) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z5364 u20 20) u84 84),Z1140,Z1140⟩,⟨Z1965,Z7017,Z1965,Z1965⟩,Z2779⟩,⟨⟨(R u8 Z376 8),Z4364,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1347,Z5998,Z1347,Z1347⟩,⟨Z2184,(R Z7292 u64 64),Z2184,Z2184⟩,(R u60 Z3061 60)⟩,⟨⟨(R u16 Z570 16),Z4982,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),Z6454,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R Z7659 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3488⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5142 u78 78),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1712,Z6761,Z1712,Z1712⟩,(R u113 Z2517 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R (R Z5201 u20 20) u84 84),Z936,Z936⟩,⟨(R u100 Z1848 100),(R Z6868 u64 64),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u8 Z261 8),(R Z4172 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1181,Z5449,Z1181,Z1181⟩,⟨Z2001,Z7088,Z2001,Z2001⟩,(R u56 Z2853 56)⟩,⟨⟨Z489,Z4616,Z489,Z489⟩,⟨Z1383,Z6086,Z1383,Z1383⟩,⟨Z2221,Z7502,Z2221,Z2221⟩,Z3199⟩,⟨⟨Z607,(R Z5058 u78 78),Z607,Z607⟩,⟨(R u93 Z1527 93),(R Z6566 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z7710,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z5262,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1864 100),Z6927,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u113 Z2604 113)⟩,⟨⟨Z340,Z4228,Z340,Z340⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5655 u103 103),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u109 Z2110 109),Z7181,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z2962 60)⟩,⟨⟨Z531,(R (R Z4913 u78 78) u103 103),Z531,Z531⟩,⟨Z1407,Z6154,Z1407,Z1407⟩,⟨(R u60 Z2252 60),Z7541,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3306⟩,⟨⟨Z696,(R (R (R (R Z5080 u20 20) u78 78) u84 84) u103 103),Z696,Z696⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6634,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u16 Z2453 16),Z7799,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4091 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1124,(R (R Z5329 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1937,Z6989,Z1937,Z1937⟩,(R u113 Z2720 113)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4294 u20 20) u84 84),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1322,Z5907,Z1322,Z1322⟩,⟨Z2159,Z7266,Z2159,Z2159⟩,(R u60 Z3003 60)⟩,⟨⟨Z556,(R (R (R Z4944 u20 20) u84 84) u103 103),Z556,Z556⟩,⟨Z1451,Z6371,Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z7636,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3357⟩,⟨⟨(R u16 Z783 16),(R (R Z5119 u78 78) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1655 u80 80),Z6713,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),(R Z7832 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4131 u78 78),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1144,(R (R Z5368 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1970,Z7024,Z1970,Z1970⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z440 65),Z4519,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,Z6014,Z1351,Z1351⟩,⟨Z2188,(R Z7331 u64 64),Z2188,Z2188⟩,(R u60 Z3068 60)⟩,⟨⟨(R u16 Z576 16),Z5006,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),Z6470,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z7667,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1736 u36 36),Z6794,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2522,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,(R Z5172 u78 78),Z883,Z883⟩,⟨Z1763,Z6824,Z1763,Z1763⟩,(R u49 Z2527 49)⟩,⟨⟨(R u1 Z207 1),(R Z4146 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1154,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1154,Z1154⟩,⟨Z1976,(R Z7030 u64 64),Z1976,Z1976⟩,(R u56 Z2797 56)⟩,⟨⟨Z471,Z4528,Z471,Z471⟩,⟨Z1356,Z6034,Z1356,Z1356⟩,⟨Z2197,(R Z7376 u64 64),Z2197,Z2197⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u16 Z583 16),Z5023,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6490 u64 64),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2332 45),Z7673,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,Z5217,Z962,Z962⟩,⟨(R u100 Z1853 100),Z6887,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2575⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4191 u20 20) u84 84),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨(R u56 Z2038 56),(R Z7094 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z505,Z4667,Z505,Z505⟩,⟨Z1390,(R Z6098 u64 64),Z1390,Z1390⟩,⟨Z2231,Z7507,Z2231,Z2231⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z616 u80 80),(R (R Z5065 u78 78) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1535 93),Z6594,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z7721,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,(R Z5286 u103 103),Z1091,Z1091⟩,⟨(R u100 Z1869 100),Z6974,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4248,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5719,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2136,Z7220,Z2136,Z2136⟩,Z2990⟩,⟨⟨Z539,(R (R Z4921 u20 20) u84 84),Z539,Z539⟩,⟨Z1412,Z6186,Z1412,Z1412⟩,⟨Z2269,Z7553,Z2269,Z2269⟩,Z3325⟩,⟨⟨Z768,(R Z5089 u78 78),Z768,Z768⟩,⟨(R u16 Z1623 16),Z6678,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2473,(R Z7816 u64 64),Z2473,Z2473⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,(R (R Z5345 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1946,Z7007,Z1946,Z1946⟩,Z2742⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4316,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1336,Z5966,Z1336,Z1336⟩,⟨Z2175,Z7272,Z2175,Z2175⟩,(R u127 Z3043 127)⟩,⟨⟨Z562,Z4955,Z562,Z562⟩,⟨(R (R Z1465 u84 84) u124 124),Z6410,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2306 45),Z7641,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3422⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5127 u78 78),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6726,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z7844,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z5185 u78 78),Z926,Z926⟩,⟨(R Z1788 u36 36),Z6831,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z232 65),(R Z4156 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R (R Z5403 u20 20) u84 84),Z1171,Z1171⟩,⟨Z1984,(R Z7067 u64 64),Z1984,Z1984⟩,(R u56 Z2841 56)⟩,⟨⟨Z479,Z4546,Z479,Z479⟩,⟨Z1360,Z6054,Z1360,Z1360⟩,⟨Z2209,(R Z7391 u64 64),Z2209,Z2209⟩,(R Z3180 u64 64)⟩,⟨⟨Z594,(R Z5034 u103 103),Z594,Z594⟩,⟨(R u29 Z1504 29),Z6534,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),(R Z7677 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z985 u84 84),Z5240,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1857 100),Z6894,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z298 u78 78),Z4198,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1200,Z5603,Z1200,Z1200⟩,⟨(R u8 Z2045 8),Z7116,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u113 Z2928 113)⟩,⟨⟨Z509,(R Z4904 u78 78),Z509,Z509⟩,⟨Z1394,Z6122,Z1394,Z1394⟩,⟨Z2238,(R Z7511 u64 64),Z2238,Z2238⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5071 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z6603,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z7746,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4071,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,Z5305,Z1111,Z1111⟩,⟨(R u109 Z1905 109),Z6979,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z4264 u20 20) u84 84),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u93 Z1281 93),Z5736,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,Z7231,Z2151,Z2151⟩,(R Z2994 u124 124)⟩,⟨⟨Z545,Z4931,Z545,Z545⟩,⟨(R u60 Z1420 60),(R Z6230 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2275,Z7572,Z2275,Z2275⟩,Z3335⟩,⟨⟨(R Z774 u80 80),(R Z5096 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1641,(R Z6686 u64 64),Z1641,Z1641⟩,⟨(R Z2483 u80 80),Z7821,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4122 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R (R Z5357 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1962,Z7011,Z1962,Z1962⟩,Z2754⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4336,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1344,Z5986,Z1344,Z1344⟩,⟨Z2179,Z7285,Z2179,Z2179⟩,(R u60 Z3055 60)⟩,⟨⟨(R u16 Z566 16),Z4972,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1474 29),Z6442,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z7650,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3458⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z5139 u78 78),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6748,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R Z7852 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z932 u84 84),(R (R Z5196 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1845 100),Z6846,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u113 Z2552 113)⟩,⟨⟨Z247,(R Z4167 u78 78),Z247,Z247⟩,⟨Z1177,Z5434,Z1177,Z1177⟩,⟨Z1998,Z7085,Z1998,Z1998⟩,(R u56 Z2847 56)⟩,⟨⟨Z483,Z4595,Z483,Z483⟩,⟨Z1374,Z6074,Z1374,Z1374⟩,⟨Z2213,Z7489,Z2213,Z2213⟩,Z3195⟩,⟨⟨Z601,Z5045,Z601,Z601⟩,⟨(R u29 Z1508 29),Z6554,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),(R Z7686 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z5259,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1861 100),Z6910,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u8 Z309 8),Z4219,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1209 8),Z5641,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7165,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z2946⟩,⟨⟨Z519,(R Z4908 u78 78),Z519,Z519⟩,⟨Z1402,Z6142,Z1402,Z1402⟩,⟨Z2243,Z7533,Z2243,Z2243⟩,(R u127 Z3293 127)⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5076 u20 20) u78 78) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6622,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2421 109),Z7789,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4080,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1119,(R (R Z5321 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1924,Z6985,Z1924,Z1924⟩,(R u113 Z2713 113)⟩,⟨⟨(R u8 Z359 8),(R (R Z4280 u20 20) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1307,(R Z5823 u103 103),Z1307,Z1307⟩,⟨Z2156,Z7241,Z2156,Z2156⟩,(R Z2998 u124 124)⟩,⟨⟨Z550,(R (R Z4940 u20 20) u84 84),Z550,Z550⟩,⟨Z1440,Z6362,Z1440,Z1440⟩,⟨(R u100 Z2283 100),Z7633,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3351⟩,⟨⟨(R u16 Z780 16),(R Z5113 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1650,Z6702,Z1650,Z1650⟩,⟨(R Z2487 u80 80),(R Z7826 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3680⟩⟩,⟨⟨⟨Z139,(R (R (R Z4127 u20 20) u78 78) u84 84),Z139,Z139⟩,⟨Z1141,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1141,Z1141⟩,⟨Z1966,Z7019,Z1966,Z1966⟩,Z2780⟩,⟨⟨Z406,Z4378,Z406,Z406⟩,⟨Z1348,Z6002,Z1348,Z1348⟩,⟨Z2185,Z7308,Z2185,Z2185⟩,(R u60 Z3062 60)⟩,⟨⟨(R u16 Z572 16),Z5003,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1486 93),Z6458,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z7660,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨(R u16 Z796 16),(R Z5143 u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1733 u36 36),(R Z6763 u64 64),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u113 Z2518 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z953,(R (R Z5202 u20 20) u84 84),Z953,Z953⟩,⟨(R u100 Z1849 100),Z6871,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u8 Z262 8),(R Z4182 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1182,Z5459,Z1182,Z1182⟩,⟨Z2003,Z7089,Z2003,Z2003⟩,(R u56 Z2856 56)⟩,⟨⟨Z495,(R Z4627 u103 103),Z495,Z495⟩,⟨Z1384,Z6090,Z1384,Z1384⟩,⟨Z2222,Z7503,Z2222,Z2222⟩,(R Z3206 u125 125)⟩,⟨⟨Z611,(R Z5060 u78 78),Z611,Z611⟩,⟨(R u93 Z1528 93),Z6578,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z7712,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z5263,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1865 100),(R Z6931 u64 64),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u113 Z2605 113)⟩,⟨⟨Z343,Z4234,Z343,Z343⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5661,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u109 Z2115 109),(R Z7187 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2965⟩,⟨⟨Z533,(R Z4914 u78 78),Z533,Z533⟩,⟨Z1408,Z6162,Z1408,Z1408⟩,⟨(R u60 Z2254 60),Z7542,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z724,(R (R (R Z5081 u20 20) u78 78) u84 84),Z724,Z724⟩,⟨(R u93 Z1593 93),(R Z6650 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u64 64),Z7801,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4092 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1125,(R (R Z5333 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1940,(R Z6991 u64 64),Z1940,Z1940⟩,(R u113 Z2726 113)⟩,⟨⟨(R u8 Z363 8),(R (R Z4295 u20 20) u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1327,Z5935,Z1327,Z1327⟩,⟨Z2165,Z7267,Z2165,Z2165⟩,(R u60 Z3009 60)⟩,⟨⟨Z557,(R (R Z4945 u20 20) u84 84),Z557,Z557⟩,⟨(R (R Z1461 u84 84) u124 124),Z6374,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2298 45),Z7637,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3359⟩,⟨⟨(R u16 Z784 16),(R Z5120 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1656 u80 80),Z6719,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2506 113),Z7835,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4134 u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1145,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1145,Z1145⟩,⟨Z1971,Z7025,Z1971,Z1971⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z446 65),Z4520,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,Z6018,Z1352,Z1352⟩,⟨Z2189,(R Z7342 u64 64),Z2189,Z2189⟩,(R u60 Z3072 60)⟩,⟨⟨(R u16 Z577 16),Z5007,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),Z6474,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7668,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5159 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1749 100),Z6798,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u49 Z2523 49),Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25795 ok25795)
