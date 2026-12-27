import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s39452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 7231862342004387381256) (lf 57349)) (node (lf 1843393) (lf 918828887084204067) (lf 7231952430489609371686) (lf 1843393)) (node (lf 57729259987013) (lf 7896161312436369653788) (lf 57729259987013) (lf 57729259987013)) (node (lf 827459) (lf 698139315229851656) (lf 827459) (lf 827459))) (node (node (lf 1122313) (lf 3260741) (lf 6789140486433576091660) (lf 1122313)) (node (lf 846771849111306380) (lf 1008913531800387648) (lf 9003056050843736145988) (lf 846771849111306380)) (node (lf 52232238784527) (lf 7527082324569524437036) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584161865) (lf 891797947900542990) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013707411) (lf 3162479) (lf 7969669061156398088212) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1080987066810892384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 963865983540903982) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913489) (lf 1107975678689460260) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573028832560988168) (lf 1135014318682636312) (lf 9002893895968383074326) (lf 10330573028832560988168)) (node (lf 12953559197) (lf 1080947480969461784) (lf 12953559197) (lf 12953559197)) (node (lf 12765570287955020955674) (lf 8265096213702441074752) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 16577880279) (lf 1062963871671484496) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1204363) (lf 3424537) (lf 7305739390291907379208) (lf 1204363)) (node (lf 810742502000967812) (lf 95668450951214) (lf 8707836071577133973542) (lf 810742502000967812)) (node (lf 57729796874249) (lf 8855211861385427648542) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 972862740790706184) (lf 1990891) (lf 1990891))) (node (node (lf 9887797112474035109892) (lf 3457357) (lf 8560172032700990390284) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 116561319460936) (lf 8707908146763358076998) (lf 131403384938639)) (node (lf 53331750395977) (lf 963864884029227052) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 882786895388696596) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283283) (lf 3187075) (lf 7231952420594004721684) (lf 117110136283283)) (node (lf 1107989974287270038) (lf 7084261376612771282968) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 65426781003847) (lf 7822284277342989189172) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192074449) (lf 1098969578946330662) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393353) (lf 85767142006812) (lf 9076861016248450646038) (lf 12416393353)) (node (lf 12953575599) (lf 8264852999531353325596) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 117653516173384) (lf 1810525) (lf 1810525)) (node (lf 134155989614776) (lf 1062977065811017832) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 7969885227341442498568) (lf 10000343173)) (node (lf 860199) (lf 107214463893556) (lf 8781541992974418231352) (lf 860199)) (node (lf 59928551710733) (lf 7822284265248361283614) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906709733) (lf 698140415009931276) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3539287) (lf 6789140487533087719438) (lf 1171471)) (node (lf 925761) (lf 963882476215304259) (lf 9076861048134287851600) (lf 925761)) (node (lf 5704933395) (lf 9298113870836938735660) (lf 5704933395) (lf 5704933395)) (node (lf 139104396091597) (lf 738675561106538518) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830433718291) (lf 734173610880778264) (lf 7969930269934786052116) (lf 47830433718291)) (node (lf 12416622745) (lf 783709902878392344) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1008905279020580916) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 1130512371275055172) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 783713199668355102) (lf 8781478931584518651940) (lf 10478164980977407000588)) (node (lf 1613893) (lf 8264925057125391384604) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 7896161338824648720460) (lf 16980353237) (lf 16980353237)) (node (lf 7986864191) (lf 6051162634893771505672) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 9076770936559321677832) (lf 2617368583)) (node (lf 3154485291) (lf 107215269199936) (lf 8707755023276515573828) (lf 3154485291)) (node (lf 112713566560397) (lf 8265096195010743402526) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927719) (lf 1130533258238197772) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171597) (lf 3539297) (lf 7969876223440722624526) (lf 1171597)) (node (lf 64325255864341) (lf 963886874261880899) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 7822284274044454305838) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856700463) (lf 1130534358420930582) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429642887) (lf 918841536568459288) (lf 8707601875600417259542) (lf 14429642887)) (node (lf 1400987) (lf 7822284261949826400280) (lf 1400987) (lf 1400987)) (node (lf 48933972287513) (lf 963875879145504832) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980549813) (lf 1130517868967493702) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140077751713934) (lf 1008893184392585246) (lf 9076689887159191650340) (lf 8191210140077751713934)) (node (lf 1026937276495052932) (lf 8855301932278463594524) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101321431) (lf 1135039055815114830) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 7305577260705321746440) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155655) (lf 3211535) (lf 8560027915313891016712) (lf 155655)) (node (lf 352291) (lf 107213927071788) (lf 7305793449980110340134) (lf 352291)) (node (lf 44535120453641) (lf 8265105201110486532124) (lf 44535120453641) (lf 44535120453641)) (node (lf 843811) (lf 738675560167014408) (lf 843811) (lf 843811))) (node (node (lf 10268778629) (lf 3211591) (lf 7969732107153134878732) (lf 10268778629)) (node (lf 8707709974640019669132) (lf 1135012670153392192) (lf 9076861041537218084932) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 9297969755648862617644) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957033582820) (lf 1044920335231418382) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1220629) (lf 3482023) (lf 7231862348601457147924) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1135030259721961539) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 7896161322331974303790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211025) (lf 891803996086911014) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268893321) (lf 783712100156727324) (lf 8560181045397803286550) (lf 10268893321)) (node (lf 16980091061) (lf 8855392002071987912728) (lf 16980091061) (lf 16980091061)) (node (lf 2056413) (lf 8855401031261475225664) (lf 2056413) (lf 2056413)) (node (lf 16577798361) (lf 1098992668690514000) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1597587) (lf 3440925) (lf 8707691939896383438856) (lf 1597587)) (node (lf 8412526040113556504708) (lf 954858784151855150) (lf 9076861025044543668262) (lf 8412526040113556504708)) (node (lf 99135754527527676485861384) (lf 783713201815928862) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 1062934733338279944) (lf 1990819) (lf 1990819))) (node (node (lf 11610988683) (lf 3539279) (lf 7969930265536739541004) (lf 11610988683)) (node (lf 1071961176664260750) (lf 117660831105096) (lf 8781713137456840015942) (lf 1071961176664260750)) (node (lf 12396644407632502292552) (lf 918828887218683948) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 110016382146554406048989228) (lf 936833944576983060) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 3416479) (lf 8560117993903508357140) (lf 99516339626117)) (node (lf 1515577) (lf 6641602569237720039448) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 9298023803242437673012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587536) (lf 1130511270958104632) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7969822186296669536392) (lf 963859940924637212) (lf 7674593222366639472676) (lf 7969822186296669536392)) (node (lf 1581121) (lf 7084324429206577840156) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 1008922871206674504) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 1099005862830047336) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 9002902895471056437256) (lf 11074117765)) (node (lf 466981) (lf 107214463942708) (lf 8707800052675719594040) (lf 466981)) (node (lf 59929625468997) (lf 9298023791147809767454) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443613413) (lf 828747552983023628) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879698046982) (lf 3359067) (lf 7969732108252646506510) (lf 9961448981879698046982)) (node (lf 11289920812058490978322) (lf 1080976068271767619) (lf 8781695132953935151192) (lf 11289920812058490978322)) (node (lf 14295916691) (lf 8855446056262632734764) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 1130504671606538262) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517438318590189256710) (lf 810731499300347928) (lf 8560262109091584475156) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 8855220865286147522584) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 8265096207105371308084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781798452) (lf 1130522266879852612) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312397) (lf 864777994370547742) (lf 7674728330355460833316) (lf 10537312397)) (node (lf 46734412128261) (lf 810733699665920028) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353181) (lf 8855401037858544992332) (lf 16980353181) (lf 16980353181)) (node (lf 1024065) (lf 6051171642093026263048) (lf 1024065) (lf 1024065)))) (node (node (node (lf 4765048839) (lf 3506485) (lf 9076842994153359736840) (lf 4765048839)) (node (lf 11745452171) (lf 105558351282211) (lf 7969930296323065118788) (lf 11745452171)) (node (lf 130306960629957) (lf 9298122870339612098590) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 1130537656284774412) (lf 16040927463) (lf 16040927463))) (node (node (lf 1712271) (lf 3342691) (lf 8560181040999756775438) (lf 1712271)) (node (lf 93091568025196665124454420) (lf 1080980469741125716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762089264516544363790356) (lf 9298023799943902789678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192090799) (lf 1130494776941264932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301653) (lf 954852741401444376) (lf 7969741119849947774998) (lf 31337759301653)) (node (lf 1548349) (lf 9298023787849274884120) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 918839882334961728) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461525) (lf 1130531063107223622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302681) (lf 1134993975838007326) (lf 8781587017975575740452) (lf 1302681)) (node (lf 47833655336967) (lf 954848888547246108) (lf 47833655336967) (lf 47833655336967)) (node (lf 1843297) (lf 8855446078252865290324) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8707529810309797806088) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 7231871349203642138632) (lf 1138821)) (node (lf 1400995) (lf 1008900885470511148) (lf 8707745999584586399782) (lf 1400995)) (node (lf 48933703852101) (lf 9298167905236374257692) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 828747552714588168) (lf 1925349) (lf 1925349))) (node (node (lf 5033271307) (lf 3342663) (lf 7231952416195958210572) (lf 5033271307)) (node (lf 7449468967) (lf 112155286896707) (lf 8781587036667273412678) (lf 7449468967)) (node (lf 100949364644899552838074382) (lf 7822284272944942678060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 1071941932995690510) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 3309941) (lf 8560027921910960783380) (lf 29139004497941)) (node (lf 16577405079) (lf 6346382606463792283672) (lf 16577405079) (lf 16577405079)) (node (lf 9003002017000365523092) (lf 8855401021365870575662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194641) (lf 972868789379727398) (lf 7584194641) (lf 7584194641))) (node (node (lf 119307280507017) (lf 864780749122306076) (lf 9076689879462610255894) (lf 119307280507017)) (node (lf 9298023808193998979228) (lf 9298122867041077215256) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056415) (lf 9298239982621621616704) (lf 2056415) (lf 2056415)) (node (lf 16443580601) (lf 1044953871208480856) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 7674728314962298044424) (lf 1409359877)) (node (lf 15503581351) (lf 1008901980485607470) (lf 8560172056890246201400) (lf 15503581351)) (node (lf 15772262603) (lf 7527082316872943042590) (lf 15772262603) (lf 15772262603)) (node (lf 7852597349) (lf 1098963530357309448) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758472325) (lf 3342673) (lf 8707836057283482812428) (lf 13758472325)) (node (lf 4362461229) (lf 131954482479176) (lf 8781623070961850581072) (lf 4362461229)) (node (lf 12396716473473078755400) (lf 8855355984270085161004) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057873101) (lf 1044920335634071572) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 7969876226739257507860) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 774702704026288152) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748167) (lf 1008905279020531764) (lf 119311441748167) (lf 119311441748167)) (node (lf 1990771) (lf 1130517868027969592) (lf 1990771) (lf 1990771))) (node (node (lf 1286299) (lf 1080949679992627228) (lf 9002758795676143108132) (lf 1286299)) (node (lf 565315) (lf 7822194192156302082076) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 1080981565829988424) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527037) (lf 1071986464089030764) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 8707800026287440527368) (lf 13221798021)) (node (lf 7046897701) (lf 1008905279020490804) (lf 8781623057767711047736) (lf 7046897701)) (node (lf 100344237589254090412032012) (lf 1080950779504295966) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 891797947766325260) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105864873598982) (lf 3490139) (lf 9002749776382260445198) (lf 9961593105864873598982)) (node (lf 1466515) (lf 117658683621454) (lf 9076861052532334362712) (lf 1466515)) (node (lf 8929188018558074372242) (lf 7527082325669036064814) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167084) (lf 936833944711200790) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893319) (lf 864774695835664408) (lf 9076861015148939018260) (lf 10268893319)) (node (lf 2056381) (lf 810731501045317656) (lf 2056381) (lf 2056381)) (node (lf 53332287348821) (lf 8855401024664405458996) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101521842143284) (lf 1130533261996294212) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 8117414155484147122316) (lf 107212987498526) (lf 9002893903664964468772) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 8855247889082935050268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 9298239989218691383372) (lf 794719) (lf 794719)) (node (lf 8389533793) (lf 7305550239107557474312) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 6051171644292049518604) (lf 13355786375)) (node (lf 59926403964941) (lf 954868679756505152) (lf 9002947964452679057476) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 7084333445201925619756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577847527) (lf 1130485979371716622) (lf 16577847527) (lf 16577847527))) (node (node (lf 1712265) (lf 3260777) (lf 8560262105793049591822) (lf 1712265)) (node (lf 103916265447589) (lf 1135023662652096579) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 963865983540854830) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131957436268718) (lf 891802890870751259) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 48932092846103) (lf 963853888912908312) (lf 7969822184643240591382) (lf 48932092846103)) (node (lf 4094074925) (lf 1008889885857742872) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 8855355995265201438784) (lf 14564384921) (lf 14564384921)) (node (lf 9298262528114529304756) (lf 1130534361642156102) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286297) (lf 878297596391964716) (lf 8707836070477622345764) (lf 1286297)) (node (lf 98531217821735768159698950) (lf 7822338307344378200092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321425) (lf 9298167937122211463254) (lf 15101321425) (lf 15101321425)) (node (lf 3514795) (lf 7231799291609604079624) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 8707610875103090622472) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1080971124496269356) (lf 7969930279830390702118) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 774706002158518302) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 891797947497889800) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3162443) (lf 8707691942095406694412) (lf 1155085)) (node (lf 61026049777679) (lf 5235081283) (lf 8707836089169320017990) (lf 61026049777679)) (node (lf 62127843434573) (lf 9298023798844391161900) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 738675560972320788) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 3277175) (lf 7674593213570546450452) (lf 83418980840614172431630340)) (node (lf 16577454231) (lf 8264843990133075312664) (lf 16577454231) (lf 16577454231)) (node (lf 48934106587159) (lf 9298239972726016966702) (lf 48934106587159) (lf 48934106587159)) (node (lf 7584161873) (lf 1062940781927301158) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563877013) (lf 85766739353628) (lf 8560262110191096102934) (lf 14563877013)) (node (lf 4228243487) (lf 6346391615862070296604) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 1008918473160097864) (lf 1728667) (lf 1728667)) (node (lf 135256306679992) (lf 1071975468972752984) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 8781532959386884407304) (lf 4630618117)) (node (lf 2617548809) (lf 864790095440904244) (lf 7674737348549831868472) (lf 2617548809)) (node (lf 44535388921925) (lf 8855247890182446678046) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693605) (lf 698136016963354636) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3424597) (lf 6051198666989325418510) (lf 95118293049477)) (node (lf 7583834159) (lf 112163272900684) (lf 8781695128555888640080) (lf 7583834159)) (node (lf 16175079633) (lf 1080958476085739564) (lf 16175079633) (lf 16175079633)) (node (lf 130307900154029) (lf 1071941933398343700) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957683957892) (lf 3473791) (lf 7969885233938512265236) (lf 7822230220957683957892)) (node (lf 1515701) (lf 8855211858086892765208) (lf 1515701) (lf 1515701)) (node (lf 135804250415303) (lf 8265060178308352278580) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 1062950677531951160) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 7674674287159932289060) (lf 1286173)) (node (lf 1614019) (lf 9297933718055750565916) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 1135039055815114824) (lf 15101305037) (lf 15101305037)) (node (lf 1139548160517701820) (lf 1130538762238869612) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1543577607) (lf 3178801) (lf 8560262102494514708488) (lf 1543577607)) (node (lf 860169) (lf 1135006070465912884) (lf 9076861034940148318264) (lf 860169)) (node (lf 100344827939109294114897932) (lf 9298077834343338311710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986815079) (lf 972862741059141644) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911371) (lf 3408225) (lf 8560036925811680657422) (lf 96217938911371)) (node (lf 31339638579221) (lf 138546787237955) (lf 9076897092324469669996) (lf 31339638579221)) (node (lf 46734814781461) (lf 9297969756748374245422) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007367613317292) (lf 1044920335768289302) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429642899) (lf 83567716098072) (lf 7305649325995941199894) (lf 14429642899)) (node (lf 2056383) (lf 9297969744653746339864) (lf 2056383) (lf 2056383)) (node (lf 53332287348761) (lf 9298239976024551850036) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664576213) (lf 1130537660042870852) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777399830) (lf 954852741804097566) (lf 8560181053094384680996) (lf 10551960982613777399830)) (node (lf 125908377182341) (lf 864776895597117468) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376054815) (lf 1008923970718318670) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 5534689829625983565832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 7674512144379207122956) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 963875879145463872) (lf 8781623064364780814404) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 8264925065921484406828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781927) (lf 828747553117241358) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3195245) (lf 6789077440436839301140) (lf 3422724115)) (node (lf 134702591025301) (lf 1080981571400237142) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 8265060175009817395246) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 972867689868099620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48932092846089) (lf 1080971123154092056) (lf 7969876227838769135638) (lf 48932092846089)) (node (lf 8389107757) (lf 8265060162915189489688) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638552) (lf 1008911876090347584) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2023667) (lf 972891879123910736) (lf 2023667) (lf 2023667))) (node (node (lf 15101075613) (lf 864785690951942188) (lf 8707908128071660404772) (lf 15101075613)) (node (lf 1035945575395639430) (lf 963856087936253980) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 698134917183275016) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260681) (lf 8559964864919107715080) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 7305649318299359805448) (lf 155653)) (node (lf 1008911880251736216) (lf 918828892922937388) (lf 7674674288259443916838) (lf 1008911880251736216)) (node (lf 40136939708425) (lf 8265096193911231774748) (lf 40136939708425) (lf 40136939708425)) (node (lf 827427) (lf 1130484879457419272) (lf 827427) (lf 827427))) (node (node (lf 4899151881) (lf 3293509) (lf 7231862344203410636812) (lf 4899151881)) (node (lf 1062952877763674276) (lf 1080969474624847936) (lf 9076843027138708570180) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 7822230229749414133804) (lf 61028331806735) (lf 61028331806735)) (node (lf 13282160193960349040712) (lf 1130512367651176462) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161191059) (lf 3244399) (lf 8559964871516177481748) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1080987063388209219) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1008901980485697582) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211049) (lf 828753601303609382) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573028832560971784) (lf 734173611149213724) (lf 9076680872263355498518) (lf 10330573028832560971784)) (node (lf 16980123837) (lf 1134990677303214104) (lf 16980123837) (lf 16980123837)) (node (lf 1827037) (lf 8855392024062220468288) (lf 1827037) (lf 1827037)) (node (lf 16577781975) (lf 1130533262801600592) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3490073) (lf 7674674271766769500168) (lf 1335435)) (node (lf 1026919682631049378) (lf 918841538044854318) (lf 8781623047872106397734) (lf 1026919682631049378)) (node (lf 57730333745161) (lf 9297933719155262193694) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 1130522262853320712) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 7969885229540465754124) (lf 9887797121270128132100)) (node (lf 855780147877691534) (lf 117653516124195) (lf 8781695123058330501190) (lf 855780147877691534)) (node (lf 62127843418185) (lf 1008900880974020652) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792233005) (lf 882790749048438804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190661) (lf 3219847) (lf 7305739396888977145876) (lf 99516071190661)) (node (lf 1107986675349635222) (lf 8264852997332330070040) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 47834326425623) (lf 7896071253637961613364) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057856721) (lf 1130537658029604902) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563877001) (lf 107212853329948) (lf 6789149506826970382372) (lf 14563877001)) (node (lf 1564847) (lf 8855148809891132719132) (lf 1564847) (lf 1564847)) (node (lf 6510321749) (lf 123151745400904) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 1130533264412213352) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 8560181037701221892104) (lf 11074084997)) (node (lf 3825524745) (lf 918833290969448500) (lf 9002902921859335503928) (lf 3825524745)) (node (lf 59928820162629) (lf 7896071241543333707806) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443580645) (lf 738675560435449868) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 3178841) (lf 7231862345302922264590) (lf 25840603750411)) (node (lf 1369155863667130412) (lf 1008918477656555596) (lf 9003083079038570184784) (lf 1369155863667130412)) (node (lf 102158438002440724053245970) (lf 8265105209906579554348) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091565) (lf 747682760361295894) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 17044108140551) (lf 711652308504789016) (lf 8560226080294565445652) (lf 17044108140551)) (node (lf 516147) (lf 783709903281045528) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 1080962874132250676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415253) (lf 936856485035114564) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10478164998020038606868) (lf 810737553727979550) (lf 9002839860469435924516) (lf 10478164998020038606868)) (node (lf 46734412161093) (lf 8855220867485170778140) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 8265096220299510841420) (lf 14832803997) (lf 14832803997)) (node (lf 1720439936224313406) (lf 7305541231908302716936) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4764852231) (lf 3162419) (lf 8707908112678497615880) (lf 4764852231)) (node (lf 11745468587) (lf 918839888039215168) (lf 8781541999571487998020) (lf 11745468587)) (node (lf 130305886871693) (lf 8855392005370522796062) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798663) (lf 1071941932861472780) (lf 7986798663) (lf 7986798663))) (node (node (lf 14026924173) (lf 3162467) (lf 8560172033800502018062) (lf 14026924173)) (node (lf 64324987297813) (lf 963886881576763476) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 7896071250339426730030) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449960495) (lf 1098963531296833558) (lf 7449960495) (lf 7449960495))) (node (node (lf 7895918115861830975622) (lf 89620398850072) (lf 9076536757075279380502) (lf 7895918115861830975622)) (node (lf 2056363) (lf 7896071238244798824472) (lf 2056363) (lf 2056363)) (node (lf 53332287234073) (lf 1008911876090298432) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443547861) (lf 972886381565771846) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302685) (lf 1008913529518686238) (lf 7969930278730879074340) (lf 1302685)) (node (lf 8412670172895966150788) (lf 9298023790048298139676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321375) (lf 8265105231896812109908) (lf 15101321375) (lf 15101321375)) (node (lf 3285391) (lf 7674512142180183867400) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 8707601867903835865096) (lf 155659)) (node (lf 417827) (lf 954857684640227372) (lf 7674728331454972461094) (lf 417827)) (node (lf 57730333745223) (lf 8855401011470265925660) (lf 57730333745223) (lf 57730333745223)) (node (lf 942187) (lf 1130493675550572552) (lf 942187) (lf 942187))) (node (node (lf 83572078723204) (lf 3227975) (lf 8560027917512914272268) (lf 83572078723204)) (node (lf 1062952877763625100) (lf 1135012667535679552) (lf 7969930297422576746566) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 864785691287486508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 1130531059349127182) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944596496403) (lf 3178869) (lf 7305649324896429572116) (lf 15944596496403)) (node (lf 12416606375) (lf 1135030264486920288) (lf 12416606375) (lf 12416606375)) (node (lf 8117540287063797563540) (lf 8265096203806836424750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194665) (lf 1130512369261789222) (lf 7584194665) (lf 7584194665))) (node (node (lf 12416393367) (lf 810737553593761820) (lf 8707754997987748134934) (lf 12416393367)) (node (lf 12684992669) (lf 9298113859841822457880) (lf 12684992669) (lf 12684992669)) (node (lf 1810587) (lf 9298122889031309770816) (lf 1810587) (lf 1810587)) (node (lf 16577798329) (lf 1130537660848177232) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 8781478916191355863048) (lf 7158066364012550996100)) (node (lf 1368103) (lf 954870335063883822) (lf 7305793459875714990136) (lf 1368103)) (node (lf 1663051) (lf 8264925058224903012382) (lf 1663051) (lf 1663051)) (node (lf 8929278100447367282850) (lf 1130533257969762312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758472331) (lf 3178833) (lf 8560226075896518934540) (lf 13758472331)) (node (lf 1071961176664227982) (lf 123151745351747) (lf 9076861042636729712710) (lf 1071961176664227982)) (node (lf 12396716465226540220488) (lf 7822338316140471222316) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 110016824881924623630434348) (lf 1130517865612050452) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 117108525670533) (lf 3441021) (lf 8781478922788425629716) (lf 117108525670533)) (node (lf 4362543157) (lf 7084324427007554584600) (lf 4362543157) (lf 4362543157)) (node (lf 103366625961301253300994070) (lf 918833285130944564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990160) (lf 891813891691561016) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1269787) (lf 963856087936163868) (lf 7969741127546529169444) (lf 1269787)) (node (lf 532537) (lf 774704902646890524) (lf 532537) (lf 532537)) (node (lf 6241820749) (lf 1080980466318344264) (lf 6241820749) (lf 6241820749)) (node (lf 8389566573) (lf 1130537662458789992) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 9076689871766028861448) (lf 13221601413)) (node (lf 303113) (lf 954862087988478004) (lf 8781587028970692018232) (lf 303113)) (node (lf 51132458639373) (lf 918821190503039006) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676933) (lf 1130504670935449612) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593097067773902854) (lf 3391835) (lf 8560027918612425900046) (lf 9961593097067773902854)) (node (lf 1482931) (lf 1080976073842098252) (lf 9076843038133824847960) (lf 1482931)) (node (lf 16309215443) (lf 9298167914032467279916) (lf 16309215443) (lf 16309215443)) (node (lf 130307497500845) (lf 882790749182656534) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777027746147745798) (lf 810737553325326360) (lf 8707836061681529323540) (lf 10256777027746147745798)) (node (lf 1548467) (lf 9297942723055982067736) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 8855392017465150701620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101522781667380) (lf 1044942876092203076) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12684861589) (lf 878307491057238046) (lf 7969876235535350530084) (lf 12684861589)) (node (lf 97926681115943860034904130) (lf 7527082315773431414812) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826911) (lf 9298122895628379537484) (lf 1826911) (lf 1826911)) (node (lf 925793) (lf 6124958618387998687240) (lf 925793) (lf 925793)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 8781713103371979554824) (lf 9597689991)) (node (lf 15772016811) (lf 105558351306816) (lf 8560226106682844512324) (lf 15772016811)) (node (lf 121509793800333) (lf 8855446048566051340318) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 1130538755796418572) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155209) (lf 3178857) (lf 7969930266636251168782) (lf 1155209)) (node (lf 93091568025198314593222676) (lf 1080980466318344259) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 918829986596061230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 828752501791981604) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945346069) (lf 954846689523949592) (lf 7231952421693516349462) (lf 48929945346069)) (node (lf 4362575925) (lf 83568118792216) (lf 4362575925) (lf 4362575925)) (node (lf 14564384981) (lf 7822338327135587500096) (lf 14564384981) (lf 14564384981)) (node (lf 139104664461493) (lf 1062958374113345606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1581215) (lf 1135014319085289502) (lf 9002947946860493013028) (lf 1581215)) (node (lf 98530627489893313900199942) (lf 1008892084880998428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288977) (lf 9298167936022699835476) (lf 6510288977) (lf 6510288977)) (node (lf 3350935) (lf 8781316786604770230280) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 7674593206973476683784) (lf 1204357)) (node (lf 1466531) (lf 1008900880973979692) (lf 7674737338654227218470) (lf 1466531)) (node (lf 57729796874309) (lf 9298239962830412316700) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 1130504670667014152) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3408201) (lf 7674674273965792755724) (lf 9597722763)) (node (lf 7449468943) (lf 112163272884296) (lf 9002947965552190685254) (lf 7449468943)) (node (lf 1712209) (lf 7896071249239915102252) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 1130534357884059662) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 3162487) (lf 8707601874500905631764) (lf 46731190542357)) (node (lf 12013854871) (lf 7084252369413516525592) (lf 12013854871) (lf 12013854871)) (node (lf 9003002018649834291348) (lf 9298122879135705120814) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 925805) (lf 1130522264866586662) (lf 925805) (lf 925805))) (node (node (lf 119309428007063) (lf 864776894858919964) (lf 7969930271034297679894) (lf 119309428007063)) (node (lf 1564735) (lf 8855446045267516456984) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 112155421147208) (lf 1826971) (lf 1826971)) (node (lf 16443449529) (lf 1130531064315183192) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 7969876220142187741192) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1008913530592428078) (lf 8707746009480191049784) (lf 1035923583015338118)) (node (lf 13758980235) (lf 810734799580200990) (lf 13758980235) (lf 13758980235)) (node (lf 7047258181) (lf 1130537656016338952) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611119757) (lf 3342675) (lf 8781713105571002810380) (lf 11611119757)) (node (lf 7583686701) (lf 138549404860488) (lf 9002983999846767853648) (lf 7583686701)) (node (lf 132506252353741) (lf 9298077842039919706156) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873069) (lf 1130531059751780372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 8560172037099036901396) (lf 7822122132367603810436)) (node (lf 1405158271937314840) (lf 7822194189957278826520) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 119311441748119) (lf 1080962874132201524) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913395) (lf 972878684984377400) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302683) (lf 1080971123422527516) (lf 9076545771971115532324) (lf 1302683)) (node (lf 581699) (lf 7895981168451274506268) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 1135024762163740744) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703836) (lf 1130534364192292972) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7231862348606289805445) (lf 3506473) (lf 8781587002582412951560) (lf 7231862348606289805445)) (node (lf 7046733833) (lf 1008913530995081268) (lf 9002983986652628320312) (lf 7046733833)) (node (lf 100344827885064449117683724) (lf 1134993975838048286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15369543845) (lf 1130512367516958732) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222795) (lf 3539291) (lf 9076536752677232869390) (lf 11745222795)) (node (lf 1990835) (lf 123151745400899) (lf 8781713156148537688168) (lf 1990835)) (node (lf 1744981) (lf 7896017207143898185774) (lf 1744981) (lf 1744981)) (node (lf 8855504637150434525356) (lf 1130517865746268182) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429659287) (lf 878307490654584856) (lf 6125057705276382412822) (lf 14429659287)) (node (lf 1564851) (lf 7896017195049270280216) (lf 1564851) (lf 1564851)) (node (lf 48934106603593) (lf 9298122882434240004148) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549875) (lf 1071964473856475204) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302559) (lf 918823944785068062) (lf 9076680879959936892964) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 9297969746852769595420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338079) (lf 963886874261880910) (lf 6510338079) (lf 6510338079)) (node (lf 8389533761) (lf 7969633025762309292040) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 8707502790911056789516) (lf 10134610055)) (node (lf 3020201997) (lf 954870336271843392) (lf 9076734940747651481668) (lf 3020201997)) (node (lf 8707800064226900869260) (lf 7527055302971760164908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911047) (lf 738675560569667598) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358739894408) (lf 3309929) (lf 8781623034677966864398) (lf 114358739894408)) (node (lf 103916265447573) (lf 1135023667417153620) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530437) (lf 1080959575597318190) (lf 119311307530437) (lf 119311307530437)) (node (lf 131957436235950) (lf 891802896575283236) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 31337759285257) (lf 1008889885857701912) (lf 8707691947592964833302) (lf 31337759285257)) (node (lf 4094074909) (lf 1080947480969412632) (lf 4094074909) (lf 4094074909)) (node (lf 15101272277) (lf 9298077853035035983936) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 1098987171132375110) (lf 2023543) (lf 2023543))) (node (node (lf 15100780697) (lf 810742501865848876) (lf 8781623046772594769956) (lf 15100780697)) (node (lf 126458200121538) (lf 8265060165114212745244) (lf 126458200121538) (lf 126458200121538)) (node (lf 15101305049) (lf 9298239994716249522262) (lf 15101305049) (lf 15101305049)) (node (lf 3178761) (lf 7305586267904576503816) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 8781397851398063046664) (lf 1204359)) (node (lf 99517413499013) (lf 1135001672419401772) (lf 8560226090190170095654) (lf 99517413499013)) (node (lf 57729259970569) (lf 7527046288075924013086) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 1130512367248523272) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3375437) (lf 9002839847275296391180) (lf 24740957888523)) (node (lf 91277957943849737030778894) (lf 13086867528) (lf 8781623065464292442182) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 918828887084433452) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792478797) (lf 747682760227078164) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516071190675) (lf 3309943) (lf 7969741118750436147220) (lf 99516071190675)) (node (lf 16577257623) (lf 8855139800492854706200) (lf 16577257623) (lf 16577257623)) (node (lf 65426915254343) (lf 864790089333997620) (lf 65426915254343) (lf 65426915254343)) (node (lf 925777) (lf 1130533259983028262) (lf 925777) (lf 925777))) (node (node (lf 101715094446217) (lf 107212853280796) (lf 8781623039076013375510) (lf 101715094446217)) (node (lf 516143) (lf 7084261378811794538524) (lf 516143) (lf 516143)) (node (lf 2056395) (lf 1080976068271767624) (lf 2056395) (lf 2056395)) (node (lf 135256306548920) (lf 1130534362850115672) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 9002893888271801679880) (lf 4630683653)) (node (lf 7046750245) (lf 864790088998453300) (lf 7969885253729721565240) (lf 7046750245)) (node (lf 44535388921869) (lf 9297969747952281223198) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852564549) (lf 1130481581190922252) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3539285) (lf 6789068429939049660430) (lf 112711552835717)) (node (lf 532525) (lf 954875282128011340) (lf 9003056057440805912656) (lf 532525)) (node (lf 131956429430988) (lf 1135001672419491884) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091621) (lf 1130534358286712852) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957885309060) (lf 3506559) (lf 8560181044298291658772) (lf 7822230220957885309060)) (node (lf 1581241) (lf 9297933715856727310360) (lf 1581241) (lf 1581241)) (node (lf 119311441649815) (lf 8855355988668131672116) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 1071957876786708536) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537050976269) (lf 774708756708950046) (lf 7969822192339821985828) (lf 33537050976269)) (node (lf 1630403) (lf 7084333436405832597532) (lf 1630403) (lf 1630403)) (node (lf 16980386013) (lf 1008918473160114252) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 1099009161364930670) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 8707836055084459556872) (lf 2617319431)) (node (lf 7046897673) (lf 1135014320561684532) (lf 7674737355146901635140) (lf 7046897673)) (node (lf 114912724082885) (lf 1008893184392675358) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047274567) (lf 1044920335097200652) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 3440993) (lf 8560117990604973473806) (lf 96217938911367)) (node (lf 64324987412517) (lf 138551552344142) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 864786790799114286) (lf 64327135158293) (lf 64327135158293)) (node (lf 1957999) (lf 1130531059885998102) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 107212584845336) (lf 7674584207470803320854) (lf 10671546503)) (node (lf 1466539) (lf 864774696171208728) (lf 1466539) (lf 1466539)) (node (lf 48934106505241) (lf 918839882200711232) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104664576181) (lf 1107993270875504708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399822) (lf 954849988058832926) (lf 8707755005684329529380) (lf 10551960982613777399822)) (node (lf 1026937276964839618) (lf 7822284264148849655836) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 778319) (lf 1080981565829988430) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 6051198663690790535176) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 7969660049559096819724) (lf 13355901063)) (node (lf 130303739125925) (lf 963877535526600768) (lf 9002983993249698086980) (lf 130303739125925)) (node (lf 44535523139599) (lf 8855220876281263800364) (lf 44535523139599) (lf 44535523139599)) (node (lf 15503777959) (lf 1130504671069667342) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 3244397) (lf 7231799298206673846292) (lf 5570207763)) (node (lf 103915996881045) (lf 1135024764781297750) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237781) (lf 8855355985369596788782) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946257) (lf 1044925283906158628) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330428896601853558792) (lf 1134990677302861848) (lf 8560172038198548529174) (lf 10330428896601853558792)) (node (lf 8389107741) (lf 8855355973274968883224) (lf 8389107741) (lf 8389107741)) (node (lf 761939) (lf 1080969471202017344) (lf 761939) (lf 761939)) (node (lf 16577781975) (lf 1130522267685158992) (lf 16577781975) (lf 16577781975))) (node (node (lf 1581209) (lf 878307491996762156) (lf 9076843009546522525732) (lf 1581209)) (node (lf 1035945575395639430) (lf 1008892084881047580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843877) (lf 1130480481410842632) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 8707538817509052563464) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 7674584199774221926408) (lf 286725)) (node (lf 303139) (lf 918841537910636588) (lf 8560118003799113007142) (lf 303139)) (node (lf 48933703852103) (lf 8855392004271011168284) (lf 48933703852103) (lf 48933703852103)) (node (lf 876647) (lf 698140414741495816) (lf 876647) (lf 876647))) (node (node (lf 9740205143286557491204) (lf 3342661) (lf 7305649320498383061004) (lf 9740205143286557491204)) (node (lf 1062944631225090188) (lf 1080969471201927232) (lf 8781713136357328388164) (lf 1062944631225090188)) (node (lf 43435743043599) (lf 8264952087519248678956) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175145191) (lf 936833944174329870) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 3285391) (lf 6125057704176870785044) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1080987068958376032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1080959575597367342) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211025) (lf 882796796832153638) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268893333) (lf 711654507528044572) (lf 7674737329858134196246) (lf 10268893333)) (node (lf 12685058221) (lf 7896161310237346398232) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 9298113881832055013440) (lf 1810643) (lf 1810643)) (node (lf 16577896681) (lf 1071971070926241872) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1597579) (lf 3375389) (lf 7969822176946659196936) (lf 1597579)) (node (lf 1026915284114751620) (lf 95668451000366) (lf 9076770953051996094502) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 7084333437505344225310) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 1044920334828765192) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121271134789636) (lf 3408207) (lf 8560181039900245147660) (lf 9887797121271134789636)) (node (lf 1071961176664260774) (lf 117658683621448) (lf 9003056051943247773766) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 1080958476085690412) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630630988) (lf 891797948303196180) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117108257235077) (lf 3375485) (lf 7674674278363839266836) (lf 117108257235077)) (node (lf 1107989974287171734) (lf 9297870665461944008728) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 65426781003799) (lf 8265006135112823734324) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085498367919587536) (lf 1107976778201088038) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14564139161) (lf 954852741669879836) (lf 7231871364596804927524) (lf 14564139161)) (node (lf 1564831) (lf 9297870667660967264284) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 131948912164936) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 1071984265065775208) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 8707754990291166740488) (lf 13221568645)) (node (lf 7046897703) (lf 918833285130903604) (lf 7969930289725995352120) (lf 7046897703)) (node (lf 44535388872717) (lf 8265006123018195828766) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241477) (lf 747682759690207244) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794827) (lf 3211609) (lf 7305649321597894688782) (lf 43432789794827)) (node (lf 1466419) (lf 1008918473160097859) (lf 9076870055333542608976) (lf 1466419)) (node (lf 14430150867) (lf 8855401020266358947884) (lf 14430150867) (lf 14430150867)) (node (lf 132507057627309) (lf 1130494776001740822) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836387863) (lf 774702703288090648) (lf 8707800032884510294036) (lf 47830836387863)) (node (lf 417835) (lf 7822203197156533583896) (lf 417835) (lf 417835)) (node (lf 8191327264458147414166) (lf 1135006070466002996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 1130517868833275972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606860) (lf 810734798842003486) (lf 9076626836764408348708) (lf 10478164998020038606860)) (node (lf 42336097181701) (lf 9297942725255005323292) (lf 42336097181701) (lf 42336097181701)) (node (lf 16980353229) (lf 8855392030659290234956) (lf 16980353229) (lf 16980353229)) (node (lf 1024113) (lf 7969624018563054534664) (lf 1024113) (lf 1024113)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 8781695088973470040072) (lf 2617434119)) (node (lf 11611234443) (lf 918839882200670272) (lf 9002902928456405270596) (lf 11611234443)) (node (lf 130306155323589) (lf 9298113863140357341214) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798631) (lf 1130534357749841932) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171593) (lf 3195235) (lf 7674737325460087685134) (lf 1171593)) (node (lf 93089501971846011145191444) (lf 1008922871206674499) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 8265006131814288850990) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449731119) (lf 1130538756467507222) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 107212584894488) (lf 7231871356900223533078) (lf 1253401)) (node (lf 2056347) (lf 8265006119719660945432) (lf 2056347) (lf 2056347)) (node (lf 12691760790363645214744) (lf 1080969471201968192) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443547829) (lf 1130522267014070342) (lf 16443547829) (lf 16443547829))) (node (node (lf 12953313437) (lf 1080950779504255006) (lf 8560226089090658467876) (lf 12953313437)) (node (lf 1630279) (lf 918820090991411228) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 8855401042256591503444) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 7969660047360073564168) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 9002749773083725561864) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 954870334929666092) (lf 7969876236634862157862) (lf 1351843)) (node (lf 48933166964745) (lf 9298122869240100470812) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 747682759421771784) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3260743) (lf 8707601870102859120652) (lf 1006739467)) (node (lf 1433647) (lf 1135014321366990912) (lf 8560226107782356140102) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 7527136367765052981292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742795) (lf 1062934733740933134) (lf 7315742795) (lf 7315742795))) (node (node (lf 29139004465171) (lf 3195253) (lf 7674584206371291693076) (lf 29139004465171)) (node (lf 12416508055) (lf 1135039058432458864) (lf 12416508055) (lf 12416508055)) (node (lf 9003002018649834406036) (lf 8855392014166615818286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695761) (lf 936839992360697894) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877015) (lf 810733699330375708) (lf 8781541974282720559126) (lf 14563877015)) (node (lf 16980091053) (lf 8265105198911463276568) (lf 16980091053) (lf 16980091053)) (node (lf 1827027) (lf 8855446067257749012544) (lf 1827027) (lf 1827027)) (node (lf 16577667257) (lf 1107999867945271376) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1089541) (lf 3490077) (lf 9002839845076273135624) (lf 1089541)) (node (lf 10847144907794593103878) (lf 963865988708352046) (lf 7674728341350577111096) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 8855220868584682405918) (lf 5302231115) (lf 5302231115)) (node (lf 1876069) (lf 1071941932593037320) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 3211601) (lf 8707800028486463782924) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 123158389325896) (lf 8560262142076933308496) (lf 8781505959233624260750)) (node (lf 12396716473473078771788) (lf 7896125292435443646508) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 110016824881924623227781164) (lf 972862741596012564) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117110136348821) (lf 3473789) (lf 7305793440084505690132) (lf 117110136348821)) (node (lf 35737953542169) (lf 774702703623634968) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151126) (lf 98961281581108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124957392) (lf 1130512370469748792) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 237595) (lf 1008892084880957468) (lf 8560036937906308562980) (lf 237595)) (node (lf 12953559225) (lf 7527046286976412385308) (lf 12953559225) (lf 12953559225)) (node (lf 8389369941) (lf 1135023662652096584) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 1108013062084804712) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 7969930263337716285448) (lf 11074183301)) (node (lf 860197) (lf 954862082686738484) (lf 9002947957855609290808) (lf 860197)) (node (lf 59928551661581) (lf 954849988058873886) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 882790748511567884) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593105863866925062) (lf 3440987) (lf 8707601871202370748430) (lf 9961593105863866925062)) (node (lf 12148170899) (lf 1135019269370642508) (lf 8781713147352444665944) (lf 12148170899)) (node (lf 14430134419) (lf 9298239971626505338924) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 1130511268676403222) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893331) (lf 810731500307120152) (lf 8781623037976501747732) (lf 10268893331)) (node (lf 1548459) (lf 7084360455804573614104) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 9298113875234985246772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 1130531062973005892) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14832345229) (lf 89620801454110) (lf 8560172045895129923620) (lf 14832345229)) (node (lf 97926090784102505085681668) (lf 7896017197248293535772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338135) (lf 8855446073854818779212) (lf 6510338135) (lf 6510338135)) (node (lf 925761) (lf 6789041405042750504968) (lf 925761) (lf 925761)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 9003074032256896827400) (lf 10134560903)) (node (lf 1417261) (lf 107215269249088) (lf 8707800059272789360708) (lf 1417261)) (node (lf 130305886822541) (lf 9298167906335885885470) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 698139315632504846) (lf 15638257863) (lf 15638257863))) (node (node (lf 14026907785) (lf 3211625) (lf 8560226076996030562318) (lf 14026907785)) (node (lf 101716973740197) (lf 1080980471888609364) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 95662746697774) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 131957436268774) (lf 1130504672546062372) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 31337759301641) (lf 954870333587488792) (lf 7305739397988488773654) (lf 31337759301641)) (node (lf 4362575901) (lf 954846689523990552) (lf 4362575901) (lf 4362575901)) (node (lf 15101272279) (lf 7896125303430559924288) (lf 15101272279) (lf 15101272279)) (node (lf 139104664330421) (lf 1130533262130511942) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1843359) (lf 783720896249823267) (lf 9076734923155465437220) (lf 1843359)) (node (lf 98531217785703672605851654) (lf 1080949679992668188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517712) (lf 9298239993616737894484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 9002677715489687502856) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 7969741112153366380552) (lf 1335429)) (node (lf 1351717) (lf 1008913530458210348) (lf 7969885243834116915238) (lf 1351717)) (node (lf 44535120437257) (lf 6420241643651337650206) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 882790748243132424) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3424585) (lf 7969822179145682452492) (lf 13624270987)) (node (lf 25841409253391) (lf 5235081251) (lf 9076734941847163109446) (lf 25841409253391)) (node (lf 44535523156041) (lf 8265006130714777223212) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943819) (lf 1130538755930636302) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801155093) (lf 3211639) (lf 9002749779680795328532) (lf 46732801155093)) (node (lf 16577355943) (lf 702645109585575960) (lf 16577355943) (lf 16577355943)) (node (lf 1761367) (lf 8855446057362144362542) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 1044926383417786406) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268876937) (lf 878307490923020316) (lf 8560226081394077073430) (lf 10268876937)) (node (lf 4362592287) (lf 9298167903037351002136) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 954875276826345544) (lf 1728715) (lf 1728715)) (node (lf 15638143161) (lf 1062968269717995608) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 8560172030501967134728) (lf 4630585349)) (node (lf 319525) (lf 1135002771931029550) (lf 9002893914660080746552) (lf 319525)) (node (lf 1053954476615417994) (lf 7896017198347805163550) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852630117) (lf 1107970729612066824) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758603405) (lf 3375445) (lf 9076861010750892507148) (lf 13758603405)) (node (lf 532527) (lf 138546787188803) (lf 9076770976141740277840) (lf 532527)) (node (lf 15101206733) (lf 963864884029276204) (lf 15101206733) (lf 15101206733)) (node (lf 139104127639757) (lf 1062934734143586324) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 9076680871163843870740) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 7895981166252251250712) (lf 12953526453) (lf 12953526453)) (node (lf 122610110881991) (lf 1135006070465953844) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896979) (lf 1044936279022436408) (lf 7986896979) (lf 7986896979))) (node (node (lf 1269907) (lf 1134996726765027356) (lf 7231952429390097743908) (lf 1269907)) (node (lf 614467) (lf 8264916049926136627228) (lf 614467) (lf 614467)) (node (lf 8389369885) (lf 1080987063388209224) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703804) (lf 1099008061853302892) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1105927) (lf 3457325) (lf 9002947931467330224136) (lf 1105927)) (node (lf 466953) (lf 1080962874132160564) (lf 8707908139066776682552) (lf 466953)) (node (lf 100344827939109294114947084) (lf 8265060166213724373022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 936833944040112140) (lf 1892455) (lf 1892455))) (node (node (lf 11745222791) (lf 3318163) (lf 7674593210272011567118) (lf 11745222791)) (node (lf 16308920467) (lf 123158389325902) (lf 9076861061328427384936) (lf 16308920467)) (node (lf 48933972369477) (lf 8264952088618760306734) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298240007368015970476) (lf 972862741730230294) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671546515) (lf 83567715835928) (lf 6789140491931134230550) (lf 10671546515)) (node (lf 1564843) (lf 8264952076524132401176) (lf 1564843) (lf 1564843)) (node (lf 48934106603545) (lf 8855446060660679245876) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443662549) (lf 1130534361507938372) (lf 16443662549) (lf 16443662549))) (node (node (lf 34636696838159) (lf 918821190502998046) (lf 7674737337554715590692) (lf 34636696838159)) (node (lf 125908377247941) (lf 864776895194464284) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054863) (lf 1008922871206674510) (lf 6376054863) (lf 6376054863)) (node (lf 7584096321) (lf 8559928836122088685576) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 6789068428839538032652) (lf 11208351879)) (node (lf 7315234853) (lf 963875879145439267) (lf 8560262135479863541828) (lf 7315234853)) (node (lf 8707854109071898132620) (lf 783720898397323308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911015) (lf 747682759824424974) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3391851) (lf 9076861011850404134926) (lf 1204243)) (node (lf 101716973625493) (lf 1008923977362178134) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 1135002771931070510) (lf 119311307530389) (lf 119311307530389)) (node (lf 131407344877742) (lf 1130512369127571492) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48929945329673) (lf 1008913529116033048) (lf 7305793441184017317910) (lf 48929945329673)) (node (lf 8389107765) (lf 1134990677303164952) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 954868679756595264) (lf 14564368537) (lf 14564368537)) (node (lf 1684411689229664342) (lf 1130537660177088582) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 1581213) (lf 878300894926897196) (lf 9002983975657512042532) (lf 1581213)) (node (lf 117661100425350) (lf 8855355975473992138780) (lf 117661100425350) (lf 117661100425350)) (node (lf 15101305041) (lf 9298240000213807661152) (lf 15101305041) (lf 15101305041)) (node (lf 3211529) (lf 7674521149379438624776) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 9002758780282980319240) (lf 1335431)) (node (lf 125906229502117) (lf 1135014320024813612) (lf 8781587019075087368230) (lf 125906229502117)) (node (lf 57730333810761) (lf 7895981169550786134046) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 936833943771676680) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3391821) (lf 7305793435686459179020) (lf 42334217805837)) (node (lf 131403384971431) (lf 116553870278691) (lf 9002983994349209714758) (lf 131403384971431)) (node (lf 62127843434569) (lf 94563235069996) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930637) (lf 1130494775867523092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108257235091) (lf 3342711) (lf 8560036929110215540756) (lf 117108257235091)) (node (lf 855785096216887446) (lf 9297861658262689251352) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106488855) (lf 7527136372163099492404) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 1071947981182058534) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119307280490633) (lf 918820090991370268) (lf 8781695096670051434518) (lf 119307280490633)) (node (lf 516127) (lf 711654507863588892) (lf 516127) (lf 516127)) (node (lf 1663131) (lf 1135019264605519944) (lf 1663131) (lf 1663131)) (node (lf 1108019664322756792) (lf 1130537661385048152) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 9076680864566774104072) (lf 4630814725)) (node (lf 466983) (lf 878307492533633076) (lf 8560181064089500958776) (lf 466983)) (node (lf 59928551710789) (lf 864777994706092062) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852564517) (lf 698139315498287116) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 3359063) (lf 6051207674188580175886) (lf 112711552966797)) (node (lf 925741) (lf 954875276826345539) (lf 9076843033735778336848) (lf 925741)) (node (lf 1728595) (lf 8265096202707324796972) (lf 1728595) (lf 1728595)) (node (lf 132507057823949) (lf 1098963531162615828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 734172511369134104) (lf 8781541973183208931348) (lf 1237015)) (node (lf 1515673) (lf 6641611576436974796824) (lf 1515673) (lf 1515673)) (node (lf 135804116164807) (lf 9298077846437966217268) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 1130534360702631992) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129237020685) (lf 774706001822973982) (lf 8560118002699601379364) (lf 51129237020685)) (node (lf 1663171) (lf 783712102304301084) (lf 1663171) (lf 1663171)) (node (lf 15101304989) (lf 1080976068271784012) (lf 15101304989) (lf 15101304989)) (node (lf 974959) (lf 1130537662861443182) (lf 974959) (lf 974959)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 8781623031379431981064) (lf 4764803079)) (node (lf 10920940896786177097736) (lf 105564055601216) (lf 7969885260326791331908) (lf 10920940896786177097736)) (node (lf 130306155323595) (lf 1080950779504345118) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047274535) (lf 1130531059214909452) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3473761) (lf 7305793436785970806798) (lf 783713206178758790)) (node (lf 31339638464533) (lf 963886874261880867) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 7527136368864564609070) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211023) (lf 1062934734277804054) (lf 7584211023) (lf 7584211023))) (node (node (lf 118208171532423) (lf 918823944382414872) (lf 7969732112650693017622) (lf 118208171532423)) (node (lf 1466523) (lf 7527136356769936703512) (lf 1466523) (lf 1466523)) (node (lf 53332287332425) (lf 105558351347776) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549861) (lf 1130538759554515012) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572064459407374) (lf 963859941058854942) (lf 8781541981979301953572) (lf 86441664369572064459407374)) (node (lf 954875284410613892) (lf 7896071240443822080028) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6375989279) (lf 1080987063388209230) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 6789068426640514777096) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 6051207673089068548108) (lf 13356032135)) (node (lf 130304812884133) (lf 1008911880586788928) (lf 8707908145663846449220) (lf 130304812884133)) (node (lf 61028331806791) (lf 9297942734051098345516) (lf 61028331806791) (lf 61028331806791)) (node (lf 9076870068535266164902) (lf 882790748645785614) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5570224147) (lf 3309933) (lf 7305586274501646270484) (lf 5570224147)) (node (lf 134702322458773) (lf 1135024762163740739) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 9298077843139431333934) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211053) (lf 1062939682415673380) (lf 7584211053) (lf 7584211053))) (node (node (lf 10330573011789929414664) (lf 1134996726496591896) (lf 8707745990788493377558) (lf 10330573011789929414664)) (node (lf 12953559221) (lf 9298077831044803428376) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 1135012667535769664) (lf 761931) (lf 761931)) (node (lf 2023655) (lf 1044949473161969744) (lf 2023655) (lf 2023655))) (node (node (lf 1843353) (lf 94568939323436) (lf 9003074047650059616292) (lf 1843353)) (node (lf 44535120453701) (lf 1080949679992717340) (lf 44535120453701) (lf 44535120453701)) (node (lf 876645) (lf 698136016694919176) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 6125057697579801018376) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 7969732104954111623176) (lf 90119)) (node (lf 319523) (lf 94568939372588) (lf 8707691956389057855526) (lf 319523)) (node (lf 57729796874311) (lf 9298113862040845713436) (lf 57729796874311) (lf 57729796874311)) (node (lf 942183) (lf 1130485978969063432) (lf 942183) (lf 942183))) (node (node (lf 10268778631) (lf 3162439) (lf 7674584201973245181964) (lf 10268778631)) (node (lf 1062952877763674252) (lf 1080971125838446656) (lf 9003074065242245660740) (lf 1062952877763674252)) (node (lf 52232104501263) (lf 8855247897879028072492) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175145189) (lf 1130517865209397262) (lf 16175145189) (lf 16175145189))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 6789140490831622602772) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1135030262339436640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1135002771931119662) (lf 134704470204565) (lf 134704470204565)) (node (lf 925807) (lf 1130511269750145062) (lf 925807) (lf 925807))) (node (node (lf 84122774184073) (lf 774704902311346204) (lf 7969885235038023893014) (lf 84122774184073)) (node (lf 12685058205) (lf 8265096191712208519192) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 8265105220901695832128) (lf 1810635) (lf 1810635)) (node (lf 16577896633) (lf 1130534362313244752) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1335443) (lf 3391773) (lf 8560117987306438590472) (lf 1335443)) (node (lf 1026919682161262724) (lf 107214061289518) (lf 8707908129171172032550) (lf 1026919682161262724)) (node (lf 99135754491495030974873608) (lf 783713201413275678) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990851) (lf 1130531058946473992) (lf 1990851) (lf 1990851))) (node (node (lf 10537246859) (lf 3457359) (lf 8707754992490189996044) (lf 10537246859)) (node (lf 1071952929991475342) (lf 117653516124227) (lf 9076843028238220197958) (lf 1071952929991475342)) (node (lf 62128917192777) (lf 1135001672419442732) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824881924623630630956) (lf 1130512368053829652) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117110136316053) (lf 3391869) (lf 7969822183543728963604) (lf 117110136316053)) (node (lf 1107989973884518550) (lf 6420241640352802766872) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 65426780905495) (lf 8855301945472603127860) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 882806692436803640) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 119309428007049) (lf 954848888547205148) (lf 7305658340891777351716) (lf 119309428007049)) (node (lf 12819226783) (lf 6641602571436743295004) (lf 12819226783) (lf 12819226783)) (node (lf 8389402717) (lf 963886874261880904) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 1130534363923857512) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 8781541966586139164680) (lf 10000375941)) (node (lf 7046750217) (lf 918841538447507508) (lf 8560226100085774745656) (lf 7046750217)) (node (lf 59928820162573) (lf 8855301933377975222302) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241445) (lf 1130494775330652172) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3277145) (lf 7674584203072756809742) (lf 43433863667727)) (node (lf 7717953587) (lf 1008918479804039244) (lf 8707908156658962727000) (lf 7717953587)) (node (lf 16309199059) (lf 9298122878036193493036) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590605) (lf 828747553654112278) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256524826167014998022) (lf 878296495538143256) (lf 8781587009179482718228) (lf 10256524826167014998022)) (node (lf 11584834534455200006170) (lf 8264925054926368129048) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798002144061571222) (lf 7896161325630509187124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781798484) (lf 972885282054144068) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85837127663780156267462668) (lf 864780749256523806) (lf 7305793448880598712356) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 7084360458003596869660) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 9298113888429124780108) (lf 14832738461) (lf 14832738461)) (node (lf 1024097) (lf 8559919828922833928200) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 9003056017858387312648) (lf 4764917767)) (node (lf 15772000427) (lf 918841539252813888) (lf 9076689904751377694788) (lf 15772000427)) (node (lf 114912724033677) (lf 8265105202209998159902) (lf 114912724033677) (lf 114912724033677)) (node (lf 6912794663) (lf 1098963530625744908) (lf 6912794663) (lf 6912794663))) (node (node (lf 14026924169) (lf 3309923) (lf 7969885230639977381902) (lf 14026924169)) (node (lf 93091568025198314593337364) (lf 1008922877850550356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 8855301942174068244526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110620845065368920025317422) (lf 747687708499165220) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13745439023113) (lf 954846689523687448) (lf 7674593214670058078230) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 8855301930079440338968) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12691792317210304249880) (lf 1135012667535720512) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443416757) (lf 1044943975603830854) (lf 16443416757) (lf 16443416757))) (node (node (lf 15100797085) (lf 1134996726899245086) (lf 8707800041680603316260) (lf 15100797085)) (node (lf 47834058006599) (lf 85767142047772) (lf 47834058006599) (lf 47834058006599)) (node (lf 123160269340830) (lf 9298122900026426048596) (lf 123160269340830) (lf 123160269340830)) (node (lf 3318163) (lf 8559955857719852957704) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 6789149491433807593480) (lf 1106053)) (node (lf 1368227) (lf 963877534184423468) (lf 8560172046994641551398) (lf 1368227)) (node (lf 57729259986953) (lf 8855446047466539712540) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 1130494775062216712) (lf 1892581) (lf 1892581))) (node (node (lf 2885787659) (lf 3293511) (lf 9076536751577721241612) (lf 2885787659)) (node (lf 3154436111) (lf 112155286896675) (lf 8707800060372300988486) (lf 3154436111)) (node (lf 100949364644900102929465358) (lf 864785691690139692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13355938164705535279146) (lf 1130533258372415502) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 46731190509587) (lf 3277173) (lf 7969732111551181389844) (lf 46731190509587)) (node (lf 16577405095) (lf 1135039060579942512) (lf 16577405095) (lf 16577405095)) (node (lf 9002984002601856041108) (lf 8265105211006091182126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194665) (lf 1130517866820010022) (lf 7584194665) (lf 7584194665))) (node (node (lf 101715094462601) (lf 878300893853155356) (lf 9002902903167637831702) (lf 101715094462601)) (node (lf 16980091037) (lf 8855401009271242670104) (lf 16980091037) (lf 16980091037)) (node (lf 1827019) (lf 9298167925027583557696) (lf 1827019) (lf 1827019)) (node (lf 16443580633) (lf 1130538760359821392) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 872488965) (lf 3522845) (lf 7305793433487435923464) (lf 872488965)) (node (lf 11745419399) (lf 1008901980485435427) (lf 7969876246530466807864) (lf 11745419399)) (node (lf 99740291179273090748661770) (lf 7084360459103108497438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315726437) (lf 1130534357481406472) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988677) (lf 3244369) (lf 8560262104693537964044) (lf 11610988677)) (node (lf 385069) (lf 131948912115779) (lf 8707836094666878156880) (lf 385069)) (node (lf 12396716473473078771784) (lf 8265060173910305767468) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091627) (lf 1130522263658627092) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136283269) (lf 3506557) (lf 7674728321559367811092) (lf 117110136283269)) (node (lf 3825639449) (lf 7527046284777389129752) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 954862082686779444) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132506990739664) (lf 936849887965347896) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 253979) (lf 1008913529384468508) (lf 8707610890496253411364) (lf 253979)) (node (lf 106115624304824) (lf 774704903049543708) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820701) (lf 1008923970718318664) (lf 6241820701) (lf 6241820701)) (node (lf 14020088509751603462204) (lf 1130538761970434152) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 8560226073697495678984) (lf 13221666949)) (node (lf 3825508361) (lf 963869287243235380) (lf 8707836081472738623544) (lf 3825508361)) (node (lf 100344827939109294114947140) (lf 1008893184392626206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547845) (lf 1130511268005314572) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105864873598986) (lf 3473755) (lf 8781388847497343172622) (lf 9961593105864873598986)) (node (lf 16308936883) (lf 116561319460942) (lf 9003074076237361938520) (lf 16308936883)) (node (lf 16309182611) (lf 7084360467899201519662) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167116) (lf 891797948437413910) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118207768879251) (lf 864780748853870616) (lf 8781695095570539806740) (lf 118207768879251)) (node (lf 1548443) (lf 810731500642664472) (lf 1548443) (lf 1548443)) (node (lf 1777753) (lf 8265105214304626065460) (lf 1777753) (lf 1777753)) (node (lf 112434676543674628493180980) (lf 1062957274601717828) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 103914386137229) (lf 86866250981406) (lf 8707745998485074772004) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 8264952078723155656732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338127) (lf 9298167931624653324364) (lf 6510338127) (lf 6510338127)) (node (lf 794689) (lf 7231763262812585050120) (lf 794689) (lf 794689)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 9076861008551869251592) (lf 11208302727)) (node (lf 24741897609229) (lf 954868685058244672) (lf 8781587035567761784900) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 9298239963929923944478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257831) (lf 698140415144149006) (lf 15638257831) (lf 15638257831))) (node (node (lf 1712269) (lf 3228009) (lf 8781587005880947834894) (lf 1712269)) (node (lf 99517816152213) (lf 1135023665269669972) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 954858784151896110) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913796782) (lf 882795697320525860) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48929945346057) (lf 963859940656201752) (lf 7674674279463350894614) (lf 48929945346057)) (node (lf 8389140541) (lf 963853888912949272) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509721) (lf 8265060184905422045248) (lf 123709622509721) (lf 123709622509721)) (node (lf 134705544077493) (lf 1071965573368102982) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15101075615) (lf 783720904101576748) (lf 8560262117887677497380) (lf 15101075615)) (node (lf 98531217821732469624815622) (lf 1134992876326420508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321433) (lf 8855446079352376918102) (lf 15101321433) (lf 15101321433)) (node (lf 3482023) (lf 6789077433839769534472) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 8560036922513145774088) (lf 1597573)) (node (lf 3557138469) (lf 1080958476085649452) (lf 8560181054193896308774) (lf 3557138469)) (node (lf 57730333745221) (lf 7084324430306089467934) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 1130511267736879112) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 8560117989505461846028) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 10939383880) (lf 8560262136579375169606) (lf 34637770711055)) (node (lf 53331750412365) (lf 8855301941074556616748) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 698140415546802196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 3252619) (lf 7231871355800711905300) (lf 46732801187861)) (node (lf 16577454247) (lf 7895909108658213191704) (lf 16577454247) (lf 16577454247)) (node (lf 65426915254355) (lf 9298167915131978907694) (lf 65426915254355) (lf 65426915254355)) (node (lf 925801) (lf 1130531060959739942) (lf 925801) (lf 925801))) (node (node (lf 12416393365) (lf 89620667236380) (lf 8707800033984021921814) (lf 12416393365)) (node (lf 532543) (lf 9298239960631389061144) (lf 532543) (lf 532543)) (node (lf 2056403) (lf 963882476215304264) (lf 2056403) (lf 2056403)) (node (lf 135256306680024) (lf 1130533263338471512) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 8707745983091911983112) (lf 1409392645)) (node (lf 3825524773) (lf 864790088797028387) (lf 9076680890955053170744) (lf 3825524773)) (node (lf 1679437) (lf 8264952079822667284510) (lf 1679437) (lf 1679437)) (node (lf 7315693637) (lf 1130538755527983112) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734477) (lf 3391829) (lf 5534689832924518449166) (lf 13758734477)) (node (lf 925743) (lf 138551552344136) (lf 8707908152260916215888) (lf 925743)) (node (lf 16174948557) (lf 1008900880974069804) (lf 16174948557) (lf 16174948557)) (node (lf 139104127639725) (lf 1130533258775068692) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230218758660702340) (lf 3408255) (lf 7674737328758622568468) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 8264916047727113371672) (lf 12416622745) (lf 12416622745)) (node (lf 122610110881943) (lf 7822338320538517733428) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896691) (lf 1130531062167699512) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 1134992876326379548) (lf 7305739405685070168100) (lf 1269899)) (node (lf 680003) (lf 8855211860285916020764) (lf 680003) (lf 680003)) (node (lf 15101305045) (lf 1135030259721961544) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054572732) (lf 1108015261108060268) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 9076734907762302648328) (lf 1006706695)) (node (lf 860217) (lf 1135006073083625524) (lf 9003074058645175894072) (lf 860217)) (node (lf 100344827939107644646129676) (lf 8855355976573503766558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449944167) (lf 1130517865075179532) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745353871) (lf 3375457) (lf 7969741115451901263886) (lf 11745353871)) (node (lf 1482805) (lf 131954482479182) (lf 9076870070726705397868) (lf 1482805)) (node (lf 64327135158341) (lf 8855247898978539700270) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298226494919463764140) (lf 1130522263792844822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532435) (lf 89620398800920) (lf 7231862349700968775702) (lf 118208171532435)) (node (lf 1564827) (lf 8855247886883911794712) (lf 1564827) (lf 1564827)) (node (lf 53332287348809) (lf 9298167918430513791028) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662517) (lf 1098986071620747332) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960965571011592206) (lf 86866653634590) (lf 7969885242734605287460) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 7527136358968959959068) (lf 117111747289221) (lf 117111747289221)) (node (lf 778327) (lf 1080980466318344270) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 8781289765007005958152) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 7231790286609372577804) (lf 13355835527)) (node (lf 7315234829) (lf 963875884313002048) (lf 8707836088069808390212) (lf 7315234829)) (node (lf 8707854107422429315212) (lf 7895990184446622285868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781959) (lf 1130494775464869902) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 3178861) (lf 6051207677487115059220) (lf 1543675923)) (node (lf 134702591025317) (lf 1080981565829988419) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 918829986730311726) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 936838892849070116) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846101) (lf 1080947480969371672) (lf 7674728322658879438870) (lf 48932092846101)) (node (lf 4094009373) (lf 7896125281440327368728) (lf 4094009373) (lf 4094009373)) (node (lf 15101272217) (lf 963875879145553984) (lf 15101272217) (lf 15101272217)) (node (lf 16577880279) (lf 1130538759688732742) (lf 16577880279) (lf 16577880279))) (node (node (lf 1843357) (lf 864785697394393132) (lf 9076770951952484466724) (lf 1843357)) (node (lf 126457193447558) (lf 9298077833243826683932) (lf 126457193447558) (lf 126457193447558)) (node (lf 15101272273) (lf 138002668584987) (lf 15101272273) (lf 15101272273)) (node (lf 3227913) (lf 7969669054559328321544) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 7231952413996934955016) (lf 1597575)) (node (lf 125906229436549) (lf 864786796906020910) (lf 8560262118987189125158) (lf 125906229436549)) (node (lf 48933703852041) (lf 8264916051025648255006) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 1130517864806744072) (lf 1892515) (lf 1892515))) (node (node (lf 9887652997285959254020) (lf 3440973) (lf 7969876222341210996748) (lf 9887652997285959254020)) (node (lf 105015105872015) (lf 116553870278723) (lf 9076770970644182138950) (lf 105015105872015)) (node (lf 62128917192783) (lf 954857684640268332) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930605) (lf 828747553519894548) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670547) (lf 3449251) (lf 9002758786880050085908) (lf 117108525670547)) (node (lf 1107989974287270054) (lf 6346391613663047041048) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 65426915254295) (lf 864790089736650804) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 1130534359494672422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119309428007061) (lf 918841536836894748) (lf 9076843001849941131286) (lf 119309428007061)) (node (lf 1581247) (lf 7895918118056491204636) (lf 1581247) (lf 1581247)) (node (lf 9224371956932425629850) (lf 116553870327880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135255501242552) (lf 1130538760896692312) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 7674737322161552801800) (lf 9463472261)) (node (lf 319497) (lf 98966985834548) (lf 8707755016679445807160) (lf 319497)) (node (lf 42336231399437) (lf 7527136360068471586846) (lf 42336231399437) (lf 42336231399437)) (node (lf 6778560549) (lf 1130484879725854732) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 6125057700878335901710) (lf 7527046286980775231620)) (node (lf 7583834157) (lf 954875284275494988) (lf 8781713142954398154832) (lf 7583834157)) (node (lf 5839167571) (lf 8855392013067104190508) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823917) (lf 1130538756333289492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17044108140563) (lf 702645109250031640) (lf 9002902902068126203924) (lf 17044108140563)) (node (lf 12953526453) (lf 7084333434206809341976) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068487) (lf 963869282075787316) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056519836713138) (lf 891820488761327684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478020865789331144716) (lf 878296495940796446) (lf 8707691955289546227748) (lf 10478020865789331144716)) (node (lf 1728707) (lf 7895990175650529263644) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 1135019264605536332) (lf 14832804045) (lf 14832804045)) (node (lf 7986864223) (lf 1130538762775740532) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 1543626759) (lf 3309873) (lf 9002983960264349253640) (lf 1543626759)) (node (lf 1400875) (lf 105557948653632) (lf 8560181070686570725444) (lf 1400875)) (node (lf 130305886871749) (lf 1134993975838097438) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927751) (lf 1062934733606715404) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722761) (lf 3514795) (lf 7674728318260832927758) (lf 9597722761)) (node (lf 64325255864357) (lf 963886879429279828) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 864786791201767470) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210991) (lf 1071941933532561430) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429708439) (lf 918817891968114712) (lf 8560027923010472411158) (lf 14429708439)) (node (lf 2056371) (lf 864774696573861912) (lf 2056371) (lf 2056371)) (node (lf 53332287332377) (lf 954868679756546112) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980549845) (lf 936857584546742342) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546511) (lf 963857187447791646) (lf 9002902910864219226148) (lf 10671546511)) (node (lf 1026932878448541828) (lf 8265006121918684200988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 778271) (lf 1135030259721961550) (lf 778271) (lf 778271)) (node (lf 3227907) (lf 7231790284410349322248) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 6125057699778824273932) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1008911876090257472) (lf 8781695121958818873412) (lf 130303739076749)) (node (lf 44535523106831) (lf 7084360466799689891884) (lf 44535523106831) (lf 44535523106831)) (node (lf 1908841) (lf 1130511268139532302) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3342701) (lf 7674521155976508391444) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1135024766928781398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 954858784151945262) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211049) (lf 1071946881670430756) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573028832560988180) (lf 1134990677303123992) (lf 8781532967083465801750) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 1008889885857792024) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 7896161332227578953792) (lf 680011) (lf 680011)) (node (lf 2023639) (lf 1130531063778312272) (lf 2023639) (lf 2023639))) (node (node (lf 15101075609) (lf 107213927022636) (lf 9076861023945032040484) (lf 15101075609)) (node (lf 48933166964805) (lf 1134992876326469660) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 1130481580922486792) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 6789140484234552836104) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p39452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4722289c6630766019c9f7450f8a1e16142894819a3aa20640c491b9272a5004a01c23d235150068f191d501160c6c022804123da4724886851b09be05dc5b68b6f098a142c2c18542a72b0ecc3c4878f23da47ac399808b005a011402091c9221a18ec17084e507a21f9c3a64819a2b646e440c816502d244349c7c041011520668ad91d51032022c020938f0f1e478c98b9394a71f44348dc91eb060a0b845a74819a3aa20648ad53178efe1522843c3b90c8a0f7c1f0811d005609a405580d3262d206603383b30346065407580e523c6443484390c70a3a03dc01b814b1032206c49189050fb622349c7860907dd4ffe3338069040e0ecc147938f0fca2354427822ca7fb0ee41f053fb87da4fe606693f79016222a9fac35b05454fce1a682a2a7e3248440b446b877211aa300c6010bfe17ec29393efa726220e44788830ee94f9e27f850127ce47229f6c7890f7a47b29f5c68b0d514fa630e861f00554ea69d4888e88d7012c23683de88c311ac230859e8a7b14f42cf53e78c7647aa18bc05d276d0c5618a831706cd4f968f293e504aa46e49ec879523c647b4337830d22b64f5c99491d4a7bf05bc02c93dea7af05bc33193d6a7cb1e2c9ed53e390ee2472472c92311ca1832441c8d512351f9e3f38882a7c3248448953df806a4d6c9eed36501094f6e12a91b8a7b308fc8d453d780ba0ecc28e83ef110e223449089050fe6206c0014749921a1d22001c0850006052a9eac021017d4f1e26993c6a7a71a4436953d185221b9a9e7c3b1006a0f429e6c6910ddd4f2e38e931ca6b30ee49ac53c98e3a1bba9e3c4dd09c247249ac910ca78b209c41953c384d60d9a9b2d36510f94f060e78138a77f00d49ad53bd91b217b29ddc3b90c8a0f829dcc1850392011c9a753b78766198c28d83eea76b191407983b900960f829d9c7330ee94ec6007801f0c9e13f41f053af801e006c0cc93ad89fe04ca9d5d30511114ea646a884ea747223c9d18682a74f163c23753a58c421bd29d1c8d511e54d6e1d8863b09ba0f422a5c3bb26b515262a4858d0a954e8603e931aa73f13142a3539d8e6e193c315539b89be0f429ccc64f09fa4d72423c3b9108d4e5e0b793958a3a2dba9c9c6630a4e0fba9c8c19107f301b404543258cee01c41fc432386460d4c192538f80be0234006538d81924e2e425880b922e202a9c4c00f02c50fce1dd83f2a70f241440d430980ee0fda182c30906960c129c2c53907e54e0e106804904411b6607f81308dab1b6430886d490ab242442a53818ca608a29bfc4f90b3d4df61d1831ca6f703fc0b1537981fe04da43ac34710f221d29bbc4c70e7d4dd6098850ca6e723b49b8c92312192106108826500551d3e33383ed87660fb231ec63d04321d3c420936f920a243a9b6c2cb06cd4dae0278132a6d3083c33a862aa6cf19d40378232a6cb248c3fa485d922e21729b1d35711554d8621084071c354d7e13182a29173247c45c535d87724d6e02283e08e7718ac3d2873b0b3d4d6602783e0908708144218218879f0ec41e753579242221a9aac58b0b3a11c239cc7a50e714d4e1d8863308260f3a39cc7390b3d4d463b687b6a69f03fc0994769885a16942284759835e0e6406381da88b31da43ac862a88a7114c2be8458a69b1e8c2e0875f0f7514b6296934b8fda20d29a4d3491b1a1f146c753498f9a1f246fa47b98b8a1ee209dc7a30f6e1ee439b86490c5504d609a80130275002e0058003088a02829a3c20d0086194417b8226a68b013c1ee47dd801a1f743ed48218d2a10d21fdc07b07f5150648f882087f70eec2a0867707f54d0e32283daa683191c344532d87764cb2281c4f70a06167a99fc2d306cd4cf62df8474a6770eec33683f8a6730b2c18f5337809e04da99ac02102c51f8e3f188c70ac921b6482886c87eb0eec1fa491187720834028802a8a7713142cf400984c60a02000c009000214ea480c92112011f9e3f38910a6673a4c748859ea663194c02883de90272354441453b8232204c2b243f58a760fd2997c66d26514cb629d83f8908b137c5b647eb8fd6211204bc1b7012d22fe48288c6906322fc418532b87760fd2994c3bb07ed4c9e33993258cf60a9298dc3bb26354c8e2e985dd196d4c861d083aea6334c64418448d891a4c7e3f78836a63b1a44376531b8cf60fda98cc93511ad4c5e2198096a62b04ac08f802aa6270474092802aa623098c154530f8b7e142a986c3bb07f54c2e1dd867b07f54c2643f8801922e2002451c93511452056482881491f7245c47d48c58b7211c2409c8c510254c1e3d187b8a60b248c43e48bd926a22f2453c82711b11fbe3f788a6917f24d449247ed8fda22fa421c88311aa210a981c37f25dd4c062b292ff90fa231649188c4a5fb219c48f8828a5f721f449188eca5f3098c15252f78c36188437652f58c1e184437652f38fe224ba156c32706b60ab2978c21104260d9a977c263050d4bb61a682a4904f24a4413486592522192975c3bd077e167a974c4bf0a594b9e16592e2a5cb0dbc1b68beea5c7098c1c28366a5c306b42da81c291c712f42cf48478c9e0f82379c921108d1bc637886190de51f663ec88e30c19215e49a8856a5bf131428649279252249a499c935106120e646f8838905b24d449947f18fe220b296ec43108dd4b6e34b83610b3d) (ReplayFast.packedGroup 6 0x1cfa119c20f046510d61de843483a306c40e84229841a08a2113c20d044d088e1068222844b083411243dd87720f721f1c3b907c51a5e3d386968f6f1e8c3db47b58f461ed23d9c7a30f6513461df84d08443083411041e1836607823ddc7a30f750f7e1dc83de87b70ee41ed51d587724cc2863c06300d242fa233c46707bd24761ad8355063d000e48e91d50006018c86351c9898a150a48ec91d27c946e637b86eca353201c43d50c7a6b2431a145c5fd0dcd0a16142834d051544363bf879c8acf4d6c97f856691a31be4341481b8b020d1c40d88d0a00b19dc994491d8cf6247448dc0712651245601d9004921f01c4479c673265121ce1dd85390649214634886ce8c5b4eac1f6446b8c9611aa001d3e3000506761d192e6800706740b2800323aa24748d4806f27b218b240ec0450115206e46f88728c5b46a440d910d26fe245444788d511e6246c316800323aa0c3c8f691e30a36196c0018717103a1a0a316c915111e2354479800323aa196c316890e903746a400191d50cb64dfc18791ed122a223c44688d5120a23cc40d885123c6146c9ed515b8e061a0a428c00310a2243a48ac30f23da47541d99393061a456a428c91d000618c431991eb273247223a4c87710a1067648e93c7032a4f8c8d4800323aa06748f1840b0cb64dfc18791ed0a364edc44788d511e6246c1868549122a1d243414915861e47b440ec5ff0ee91d26160833b16c506769e391d5123a06749ca8003080247241dc84ff268a4d7430b864b27de456c8f3939923d618b432d939b23721e348f687ab0a4e1ccc40e877501ea245499b892305ae1d229cdc00327ce4e6a9f7c04100da4fba9ffc04127094fbe07f934f005602d42e393ed886611d2487c90f0d054e5648e804127ce46a411e91b9272a4e448ad53e7923a4f5e037886e8c5b2474001862d0c664f5a40ec7330a4e20729cac0030cb60ecc3c6879323da4e548f553c7a78e4f968d493e38482000a9efc04527214f1e9bf910d0006475418791ed278e478c205851b276e2234482881b27b70c341f4915aa78f24749bf806f23aa000c0d393c727b31004045804523914f1e9bf910d23aa0c3c8f683b3061a456c07b852727262234482881b029520760a5877527c620729cdc24523514e3e022938580de022a5a8cb5307ce2d429bfc00304ae46e29acc0e5123947a63fa8084910f221c49087f302ce02128f2c88712421fcc04250878cee4e1245bc929116d40161d886332735244e1d989129def1ce42cf810509a11416282937e87a30ec41e8491da00a096400149138a3a0fba487c71700052436349859e87ef01f498543e981ee05ac0a5400387d24794001866d077608fc1fb90048a7f066c9c7453d8a7e14f227ac4f50b3d0fa68f280030cda0eec1f491a8921716fc28643f780e20fda1f4c07d07ed0f860ca808a800747948ea83e900aa000c802806d00de01ac8ad91a9218e081c33383e123721e543c5879123c647b48f5851d0e661dd448c8905109a0a3c11643e187d2000c9e3900480070fa4007801f23aa000c8f2840d0806478c8e487950f121e3c322851307c246e48f691eb221a0c142ba856b02e60b841218b532352149c03c915a91f3248c47c43e9a3aa000c8f283e90f2a478c20683ff200a472402289038342022a1f4d1d507d247948dc89030cde500a481c00323c60ffc8e491e5081a40148dc8ef7280621ae1dc8645008a0f841ef820f0466022c344908710d61e6c3aa862b0dd21ac4395486b841e16fc3c287790a1a18ac2ca80eb0d6211d21f4d1b923aa4f6c80291e5075608f48d4866f23ca1e248f6878f23d61ccc107823310de443417083e9101a4724022864526ba15d4045480d8c7613943a643e9a3ca1e3c8f5800310de4434170828d0f1247b43998663121e242c48689051242248c406891310d64fb43ba833323d214541f3852707d20594150915b0116431c00980d103a6058a403c921100d231e48b8902918709dc31b844d27d521be0ce938e8a27191428947f983be058a289c4ff26b1052649a886f068d000e8f2851300aa052403e807b00e246a48ad900511861e543c5879123c647b48f5816f0cca147c39987751232247448288770ff2207400148c380e201f480291a9048646e20a4c51300aa47948ea88c3029201b4037915b2352199c3ca878b0f22478c8f691eb0a3a231c9db53d7a7ce4d748e4539781ee00dc9ff4149a3ca144c80293d9200a230c8ea805500f201d48ad814927ae478c3c58549272d4f5e3ca88c2829347548ad9005218e06948f1851d02ca05240cb910c829300c407b81490109230e8dc88c3278f01bca0148c3a37240149eb91b9200a47549e38055003e01e48ad91d523c640140bc88c2a78f46e49e3807927af090c8d453c7876601548ad87890f1e47b48f58663272b149c9c988c78e66220a40bc6410d221c7436947db8cbe12241f641498fe6248440b87fb10ee22443fa89230fb60ecc1f7814907d61824062800c91874e5446191eb0f0a4f5c8f648c38a3a4f1c2b288c71186241449087f9102e000a9cac6450c8647249ef91ea8a2747949978512a7174e2c066487d8efe0c8a40cc1870115144e9f2900523ca475440c87950f161e448f191ed23d6146c399851322b6063c18691a900d24edc444892310fa022c016804526b6)) (q (ReplayFast.packedGroup 6 0xc8648a992196423c862851d034243046d089090cd221ac11e90be953342f419290c500ce147432d83ef111a4e1c0ca83e921710c96038832526160cf4191429583460a54067800b000606540d08a9908fe36849cd81fd1b463bd428e85271df2443c8fb93970cd621ac8d54ef58bd6457254cc2950c8a423c02293fd07be06540d08437019e002c00191591de64214885805f011a03dc01b8a9923ba19a44358ef5064521ae037886a95332a6454a87dd03f622b46ae82c109550a560d181a1219a033c0058003052a245e0d08da112324e4c28e891723754e6e83e851d211124660d08918a727457c12b9154a3bb120c23f91dca3a7141c42350cd80e24caa847c0712675033e04380ce9def42142029088819f0114067864527fa0ee477b820f0cde15d419e886b036e06d40154ef78346033c99d8003034228de51b8be7080a08f48d54ef58b7e19a43c2850d0b2a4f2c23a4a37a36e10148dd40d1a2ba10148ac40cf8006034403880ce886710cc04b49299de63bd42cf4921a2be101c8ac42ad87460ab2068c0032656033e0d188de8017000c0368929002600b4022803f0082002c51b818902c6074c06781eb01a241c486184451242431c85f908f0cce242411e90c10f22434431d83cf10f61bcc11682b5056e4332490d0b9061a0c6c86090d3124243243c78ef6a11f431c85f874f0cce222c44888af0e9212ac15b822c81a311fc03193db25b60c6c3378233051a0344404880b260a222c1f685fb0cc6474c8478445079d4b6e031847f20fe46949ce808d01963bc6404880b260a222c425c3cf0bf60fb2067c1891252004c036816303a628dc005933b008200fc022802d0006431484291c72216023422281ed109619bc119828d1de20f3443d887f100e200406780a3090609dc8ee93cb23b53bc626984df0af2475a425d0c5210a02348d38be700c20a3c18880c923c2202c332884a946f01b4005933b1252010401f8045005a004c00188e90322058c0e9847b03da07ac0f187950f1e0c1451b849b08fe442c8db91df07560b846924a37860a000c23d8ef10cde08cc14692db07660ff403191b5210644248e880d1011a0eac1708809146e2f1c5a6810b0fb94b6e182910b236e477c1d592da9de32f9c1fe91b5047a46925f3d1a7047a46da240c78f0a2111ee86283fd2185002e494801300da000c9cd818902c62f9c005830d052a432c14bc25721810a5623f89188017074c020803f008a00b4001800b01f3432c12090be801711fc23d848123b23bc484291c72216469c04683b1219e081c030887b10fe1f5c403880101f603e400580c9037a06ec14a829710352f9e0018929008a00fc9c9802d17ce432c83890c3088a433c43f88af0e3212aa5f3c18900da24a4009816303a64e6c0018045007e4e4c020802d152a2dac54c81eb03c635745f393e506620c348db9081236a441c8de806327c54f969ec806327b641fc8d29105235a4f8e04690cf02161f5c43d4919923246da9edc063266e222c405828f01a14f668ec93c78482469a9c9c06d2725212e425822ca73b41fc22291a4a73701b49955395a36a11148405393a65624d649a91d90826471a9c5c41d082247329c0c43709554dfe32d83eca6ef19cc9865367a37a101c8db5359a196101c8625351a196104c86153458cb61c641f69363095d4d0e864841d219543368388d650e3a0a14866827719154b6e1708d1e923f247c38e871b16e524a603689289def0c1477b90d0a19f11149a94ef785c20eac68d491f923e421249ac40707fa4732494c1890115248e32583de9243146c0bb8b6e923f0a148ed82771659246612b91d8922f095c8f749158cd24c72484c47f08fa433a46fc8df23ae101c8f7490584ae08f48d648f58cea08ca474c8e923ae0ff48e548e9882210148e348e7a71608b240ac8150019237e20e840523b123569758ef691a701ac994463d840a18f2300c0670c01233e3d392da88cf0ee423348c38dfa230a466c3b92739232e1d9939290f31e8c9a84769892e1da20e1c1ad0385076e0d781da8433081410c41c5835a07120e3c1ad038d06fe0d681be838306b40e043cb87620f2a1e6c3b107990f4e1d883d283bb06bc0ee41d9835e07620ebc1af03ad08b6103822c87df0ecc1f743eb87660faa1f8c3b307e121de20b8914907721e441d482f90f220ba411c8df10451fa643b87e890c321dc430481190ee2042402c87710091fee43b87fa8fcb23543f2488f91aa223a407c8d5101d200e46a88029143242445048979212225a44ac91f1129219e48f88668d1f24a434747e192521f821a3c929068d2276494889c90c724d443148c9920a2462457c917115d1ffe49187fe885f248421742c992420b223ebc9210fad1a3e47a868e8c1b23a430648b391ce18322c0c8d30b012266466858090e3233c2c04863919216023f0c8cb0b01130e45984c2885f2264217434790e20d1a164c863059100363f0800c8fbf1f7c00647d78fae00323f2c7e500191fa63f4800ca66f199c034847f07d94cc633983f28fb7018c3ed432587760c9218bc40d062d0c261dd8308a65b08349c052ff841e4d9a973c7a526ed1d3e034874e90430ef441047b98f461ee23acc5dd0eb147b61dc934487eb01ec1fa51eb87724d0a8f3c07b2659478e3379340820f06d4083473f8f4a) (q (ReplayFast.packedGroup 6 0x344065806f2616032485e90c500ce022c0168045007e010486190712172111407c90cb04ba0a540b4878f21824344187863b09ca434c1e993ab119509765b785270a3a097486940f980ce245c29390d3061e0a5a064c0cb00de4c2c06880cf0016000c064866f011608cc0168045007e010414680f907d611fc8ee910b123e0ccc0b5879523ad0fae001800b01a2032c037930b019e0324045802d008a00fc3378233051a03e40208b6b07d60a543c7879500be0a34001830508f618248409395220e470c04684e5019a46a41e64609865e34b223dd1b502d2442214ac609052a0c3c3c8850f08f6443c8fb91f50a4e13946d3447b8a3a05ac6d384dd22290a5614a910702d646ea1f5c05f238e42148858333011a28dc3c880cd23be2024272863b260a0f4a07cd15922ae41f423f8063011a111477880cc8193032c037930b01a2033c005800301f2017c045802d008a00fc02080c908fe2dac1f5847b061e18b43ef908b239a47ec22288cb0e364d8c25547df8cb61c641f6935711d61e4c34186310c664742316c6090c5a47bc0b591108c5b196c38c83ed1112222c98288af095e18cc1f483d10abe4222304d10902d6472a23dd1bd210218b48da43eb84ae05a488840c980be47648e3908522160ec41f48445011a03dc43d887f100e1f5c40089551546028c0a282af01910486090810687d300e486740f980de4c2c0458045007e4e4a065c0d1001603e484780cb217a42fc86283e90f2243441f5879521910fae33380650a3a0fbc44688c90f164ecc86943e9a17e08f4860425d8f1243220a0c3af06960c72065c0f90cfe0344067800b0102000c1f483b308fe018c3ef915301d641fc046847b04ba214c4118b6b10da032c404880b11160fb41f586090a3a05043ee8037030521b6046806308fe0ecc09f814515460fac444888b0fba202c4578039019a469415b9381120911ee83f808d00c6000c23f83b316d605c40b491ab08f644123efc00301a20fa499b88910e92199c03187de895318ec1e843e9819e000c00580d101f2423c8ac91a700be081c14784a923ba2f9c07591d7210a247c046817102d646dc88587910082477c1f491c7076200e49ad887b100e1f5c40ec13f019112a607c908f234e0a3c005915900be000c0688be701d6475c842808d146e033440388ab0bd612a223dc513234a4e7401c871b25b612ac09f8145115a2a8c3ee40f981f20344067800b00064334075847b08fe4f6223dd15f00be4f6454a847b103a46b483f865b011a1c641f6888b101622bc06580cd095605141578437273a111c6d88ca1008a46bc35f83de88f72dbc293851d103a11ec8d5481d80be237c99b88910e921f7e147822c88f71e348d94333a36e05a4885429582d205c488740d1852a0344067800306661e5414a8003019e034400590bd0666423c23d851321724e6486890c521820c140b482e116a10cce9ac93e526a10a5606880cf0016000c14a806f26162074045886f0f1e00b4022803f0fbe1e5402f8305273624841d983fd2212474484180f702d20b8404683ab12920ccc436800c9243017c842910b23be471c04680f702d20b8427283b123c1207614a806f2616033c001881d12690a5606882950f2a2482473c667051e239a77bc349064d248600180cf01a2433414a800b01d624845f383fd0766017c77b91a3234a41fc9cc86450a2602348d8935d220a0c1426980f7006e05a417091e18232252440a4ef7800603448668295001603ac4908be71dee08f49cd4ef7800611fc1d98513040e017c147823d2102441c04680f7006e0c9619280cc97cf1e545f348119022033251bc437088a24148e34921a2a608f43ca9154920b0114458c64507bd0a5686680d10016000c490805f1162237c482936701d60a549ec808d051e090423f80cd1016222c1f885270f1a47ea46fc65d0cce4762458d1a7080e46b214ad08b080e4212068c0cf00060a5406893432192423c20290c4852b4e3c14a40d180060a54022800b146e433446f80d100be03ac77b808d0f160fa4202847f235647dc333828f0a4e213606693f707e10fa63c5805f23ae469c14788b123c24e2c116884d270e23241f4910b23a64ecc8ef48b18cca1e2c8f04811895a20444584a378006033c51b829527cb01149f1c07101154f6e29391f6a2c7457428d9162a2bf454c120915ea73746dc1fe91b4819f03ac06753978b1a17e26d0c20f00562a761688106952b24148de82412345033e0d180ce923313946ca486b8bf60f3a3efd15907fa455a192c80b0fbd033e067800b00060a544359071218642f48648445064a431428e8d97032a42e426f93971b4d245e01c865b219e4eac1f7486b8006033c14a800b10d6423c0ca891900be2a748eb91cb2112443c1d9847f0072023422280f7152a1f743ef81fb115a200448b8d5c953b017c0018da1238e421488583b10072023422280f709be0f3443d87d7151e2a749cbc5bf0a163bd62ca84709233456423f8ef503fa368a48bc4ab057e028a435c003019e0a54005886b272624648eb847f122d24666d089188c5b00e4867865b0c594e4e83e915f22b2455c32d847f00c600e431690ce9b4311fc28e8da0a717147428f91e0953322bc43f486b80160c9214ac8e900e24cec9c591cb082647ba067c1a300160a5485e8e73019e) (ReplayFast.packedGroup 6 0x49ac827840325194f4e38f93d2a8a30ff420a9020a89f170c3af944c8d271a4c21a544d871e1edaa25c4bf0aaa13aaa1bc5c9286d0aae2bf843909d10a9e1558355054d5126360846ea88f12fc43154458b56470aa21c91d054951062668106a87f16142a35431a86224aaa1ec64d044950ee3268222838f50e497981c6a8731a8c2d887aea86f0e3c9835435885a1152a19c7610f6d50c645c84eaa85f1dcc191537d845e4df2a16c6bf0d6618aaa09c38d282550ae05780a9005550a63bf8546a84f0b2c18154258ebe506aa11c58f08e9508613180dca83f192c9fe541d8b2a11d2a0dc38d283316ec3db5417885a113aa0ac1270a19504e2dd9402a823193c1ef540f845e035415148bb905e22ea0eec5dd018e0772a06c64d044d502e2628544a81310b42475407824e0c0aa02c0750055500e3619306a8031b1405b8286a7f34c7c2474c2787360e7461353f78cee0fca9f7c0c70bba1b9424788a511521fbc3f0883b1272077429287c2a7cf10b46a153e58222070a9edc35b05054f662628508a7830d5414153b38d32113a9d5c6a31825136e26d87aea73b22e427342e987420aa2137c26f05d10b6e16d8278a7370dc42d5809d272b045c0e3539381ae0aa29c7d2f5271719a43445381914220aa9b3c04301154d8e3288222a6b3209c40f53538a1a14249a8c04f12454d160268220a687191c111533780f64caa984c18726f54c060bb84df00764c041e852db8c8e4b660218224a5af22d427752d5897e206a968c07711e54b063908688895313942544d2d80ea34b229ac6530a6946c602691b0a557011c9e05289809a194417e8226a4b3012c1ee52298ca601441f151ff832e04d28fdc04901e547de07f82f5026d14d602893fc8a6314d4298859ea3cb10dc8ea44678ca6119a8f0c5f70af1477e3228466a3bb014485c51d3809e474a233c04b08cd470e22a88a110e146ce0a58515261946c632391a185ea089a8a8c07b265d43d62188696a17b19b4344506f85960c827dbc077265d0cce7db90bd25aa43d4199906f04aa092c92c91ff00a24a243ca841925a143d685e92d5005a003c199906f047e0954125922924b247fc186804d2342454402c816701ee02143f993f10296145499d92ab0a3a1e549684fb7866641bc7db90f523fe0ccc8378647044e0ce412a9258a1eb0ccc125906ea18701e485c50bd8666096483750b58cf608ca7dbc25925a9015e017805687d7197c02e802f08fa47941f6405780ae47943ed433381d6430c1f58fb724b2069c1998045011601bc91482410f2a4b52199d0b5217a468494483b10072111407290f5011a017c8d8807100de4aac91483fd08fe0cca8d8d0bd234242d41f58fb724b2069c29f808b22a2010c07b91ff040a09cc3eb87fd014542f61f59391008642f48ff4fb79f6e08f49144fb79f6e095c96a51a989d6469645c88989f7319441134fb79f723edc8ab824923fd458e0d1808aa1a30b2c1d18320a19f160c2a343eba19e01c41f591ff0086434411391538c1e4ca2868d0cf00e2434496a83eb23fe010c8a9808aa2bf0e14977515384ae0cdc92c50d188f2433a0a7c14f020d433e07590d107d647fc02190b5219e089c1c29152a19f4b4495590cf25aa102c32d83eb23fe010c329865125124b643ce803926b621ec9ab891322b246828a9d0d125de0a1c86792d507d647fc0219153048248a28a9c35506b601bc0458233066e0c8430e814d1081433e86892ab07d647fc02192d11f723edc3238227070a455c914866700d2433c1ff840525124b048ea80e701da12dc25a90f5216a4bbc344828f011a19a496b8489019a340c405855711160fc2867d0cf22a6430a8acc06d031e022a8a9c3eb23fe010c323822721a24aac10680eb22a5455e021806f2171454e23f8063070a42d4143808d06b6099c4aa92d70cd21a2437b8a3725120ee49fe862b22171d9c97350d1a5560fac8ff804325a2039407880eb21ea4b0485a8063080a11fc86892d521a7191c11250d18cb61c641f68a3711164a24457938123a9433e07290f487d70fac85e91a0a18b03ac23a43eb81d60faa778c47f26890fae07883eb042a4b4485a828504e643148a8816b1de206841249258a18b4b048628071008a0f82862c13d25a24aac2a4851d080a3282778d2c11de22cb21f5d289007a18fc96880e501e203ac87a92c1216a10441398445011a0faa861c0f1258142f611a824924520c3492c50b98cde191c845c233044e067411250838ca6089a83ec355050d223632982248fc71f8c446507180860882778c41d080a4b54955847980e24cba239c4730b0e11e2696c2a111e92f9e8b1851d27b513ee1d2832089eb13ec27a491380ce244a5b5c7530c552d4638d84aa95470e7c1d74a3780721114425c4ab115a22ac98293571095255603187db05264fe24a4c2cb05fd23c633c823291931a0c3ba88c911e1248616992e6923f09ac315491791da1a0a46fd3a307d9141e28383e290db18643674853a71645623efc43910c518b697d86828c132a641f4447b8c6e023401c827707d7028c98483ce86670a3c030808d007211140668809100e1ffc45580a3057a12aa14bc5e904050a56221935284bb16ec3d940f98c5e1c349d140d18c5e1c3434140cf90c62092065c5b70a1503260e484d30269002e001800b019e)))) (q (q (ReplayFast.packedGroup 6 0x88a75ec1b703660374150823f1c89233e40189bb119e3af498582591d12522c150934d847e3c52985c2591e423d2c0288f5784963bea790c40308f53af647982591ecd233e12588ce996732cc7af841f1ec532ce204840d1ef123f621b91eb069e0d5c3908791269a0ebc3898ccd0f92325a47bc58b0b3a11dc1a781b10b321eec28888f719022eb46598cab0e8a045c75e48f7889a281c7938f571d461c841708c870d3a3222467c8cf0102521413b89bb069e0d84143859d036a162c2cc81b712220134323847704aa23dca3b8511047e3c1474d8f21089a139465548f7847e3c0a467c255100619a413b89bb069e0d84143823311ee233c37491e288f7113423d48f7869e0d8414385930b323bac186830f1d823c043ca8ef90a8e147c0b7833d1669233e00b834f06ba0134323934326d221843ab830290c30d742cc830f294d200e4dd8015002e0d3c1b082870b3a164c1ab858b06ba16644679487054a2184125825904aa23f44018eff1f4a23dc79d48fd86ba16647218e5b1c9223de323866f061e52a2401c58b0b3a26ec2c98599119e0d841ab9487054a2184125825904aa527c23b86fd055200b400a8017069e0a1c13b88f7294a200c2268fb71e7d200e2c9859910063c9c79f830d061e4c2c3ca8546900709dc0d98c1b03622eb437e81ab0c6e230c47e880311fd52967a5844d196203a439448f791ee3d2c31b88c3089a100c409c8fd10260f3a47bc65f076609dc345866f294a3bac79386470c6e230c226862b11ee280439887d8a94b19bc1ae8599061a0c3ca528647295318aca53d4770e7d52962c983e50b3215347778ec11e0211342938caca93f005400b835d0b32014477d949f1dd521861b08357290e0a942c585930b3a166446789bb002a005c1ae94a510c20f04a4b824d04923894708949f8cde1914187862b0f221cfa430d4a51bf209dc1a78361050e26ec1ab94870552527c37e802d0b3a06ac0d8858b036611dc70a86371186113447e88ff175a306c401c803102621841e985af01820a3405182c3195202441ca836d0bba076c41988270fc213640e154a586c20d5ca4394a381ca0aa2a50c4e505c6320aa4fc0e51c59525ea4b8051008a3822a4bce1500863bbaa44c17302ce3bac1868ec0a90f521ca449497293552760278e98a9373824a428259046619bc77d5497a912521ca42824b049a08cc3378e24a92303a46fe5489a90e5224721824d046a396ca4a8e44a913162c2ce89bb008a11dc1a78361050e521ca4b9479008a5224a488eeea91301141268235291211347a594951e09525e77f824d046a525aa4cc0dd2665521e4dd8043290e38b411f8259292f3c747d294958cde08caa43c58b0b3a06dc0da891108ee26ec021834f06c20a1ca438df9047e3914119866f2927096472d548784ee521ca48c44d291331cc3728ca8a90f385411f8f05046619bc7d8c2591e95280e29c832093770d3c1b0828728f626ea4dfc0e9055126ee4dd834f06c20a1c0da8357036e5224a3c8a03137e0aa4152820f00560ee4a4383b91cbe3bf47a784451f02039c4f8c24b1c5126fea3c81b5036e27c44df8fb105223c64107802b0c3a08ca4dfc9f1036e06cc06e81b5036e5234107802b077226faa3cd48f28f2397aa44c9bb069e0d84143859d036a0d5c2c581b708ee0ee4015820f054a522ca4689f1291e522472f548f84e609dc77e548da91a0a4c1478f1ca91b16742c9858b0b3239d41489332a91706dc0d980dca913391471c8e43051e09d44f8547b836a06dca3d547f9c8a08d41208e4321a6396aa3ec235000526eea3e834f06c20a1c0da81b7137609d413b8e4328f708941068615005526ee1a78361050e51eca3e947f0b16167423b89bb1406521e0748a06940706d40db8a03140a00aa503ca07088e110c7264a079caa11347a149bb86c206d41ab81b703660a8c4f889bf0056281c4dd9487140526fe0d98a09140a26fca43c0c71cfa113471c5485a90a08d41258e0ca90b3b9c11f8e08a907520c12682411dcd520e77d82351e2951fe1a78361050e06dc0da83b90056185ca3d859d0b160f7c23a947f0c3e185c126823525823c52a3fc1b7036a244477380e9036e06d41dc802b12220d5ca338e73051e27c2a3ec34f06c20a1ca3d81b5036e3c64a3e802b041a51faa3ec34f06c20a1ca3d8f1928fa51fe11a8efca8fb1854112547b8b3a06d42c581b7041e00ac1dc861508ee51ec72f947d044a3bf2a3ec3b91e9e185433a8273140a11147c0947d25823e82a3ec3bb1ed60ee47a7840113fd51ee2c5859d077211dca3d8275140a51fca3e9481849a396aa3ec58b0b3a0ee423b8275140a51fc726844328fa3952a3fc275077211342238f43049a3d2ca3ec7210e262862a3dc615077251ec13b8a05089a0894777547b844a390a4f8c1b5036e27c44f7802aa8f309d472141d7828a075a43cc5c1071221e23f1c51b0fc64edaa3bc2f7044551d604e81c4a8e71bac99446bd8d621af43155471892e169404e81c527025162a37c64b0c921422a36c5e50efe057c2a3546b871e1724a2693070ea6515aa34c7a70d2a167aa33c211041e0a8aa32c5a927c9518e09787670a1d51860ab815d0055517e2e881ad0b521f82a2ec2690551516e1dc83bd08dd51662d29434a8af1aec357862aa8ab1d6c3b5862aa8a7) (q (ReplayFast.packedGroup 6 0x22439181b7036a244432087950d1219b412a8f2b08063c9a655c641069e162c3448619195510be01780351c990ae6430836106ae26fc15c94ad292a08fc12a948526860cfc78142b9a966522c4308089085e52b439181b1036612d4997820305723a4463882bd19cd3a4615d8c7b0faa31e215cc1b5036e523410791e31d220ac415c8a1929723292748d48d041e06cca5d82b3191e305c37080c71d2152ee0da81b7150e3594a5cc02b2942066402954b78496095477554b381121c8c32094b30da5200e3838cf2885f1c8c320858b0b3211949a883db0daa200c21754ad8112190439194ad0da252ce30c8688a95b52cca5654b59c220d3c1ab83af0e0e0eac67354b3869e0d749a1947b0ec20134a58c339060552b61a7858b1c12092470887910f6d218604486910e3e529443054a1a94210342018f46a9433cfc20c8f62a71700cc0178e4290c302249c588771c4a1a4411f824b04aa3c5477d8f35041e19d4326947b10c2005c315538b811221dc9c594a1295a19d49a654afa6ae14541f754ad8e3e4c72a54c71f2799529633486eca94319a4044871f069e0d84140864d0d114e2e43b80890e3e0d3c1b082810c9a4e2c712535ba6b6100c9c58f66a6b74e2c7a5487781120d840da834f036e21dca5494a1294a2444140935aa94b23cca55841b081e5292a55ce1908023852a50d4a910ee52ac70e840729423862a55c8772952108420794a11ebd52a612c949f10ee0d840da8357036e244412c8e150802386499282a9048242d4706532586c20d5c0db81b301ba4c94184487784b221daa52c8f31e7d4d6e325935aa9434b4407946218c421b5a43bc8771c42529471694a107761ef48438e34a943529471694a11bf238644aa8dfd01d238647168e151bf216742c58e1d08e2111423e8d9292ab02342448954a94b02243488df92942385443b8e21294a387438f82411c1a529e33a86eca94b1c5c31983e9260a23b434186550cb2196c71a8e190a724c32a50c1b5036e528243bc1b5036e21dc12c8e1529432444a4fc24d1c11525e02786d8a6b711949e943ef80ba0fba43bc25910ed244e0da81b1009a04ca43bc2570c6637e47088039049a09047048e0d122621dc9ad8e01251238c2489c30f1c6a19642a785930b3221ec982935711da1a0c3818e2d0cea0c34702854712264c3470c54918d224da272cc4711cb1221e44388caa7d3086c140530b836a06c40cc81329d5b192c23283de9cb311145494cab93e21b3a47bc8f701112806391868893e31e3c3db49bb8ebe1eda47ec1b5036e4fa247bc72311a7190434448cf854a037241fc58b0b3212046ca4803869e162c39184650f1e1edc36a442f8ebe1432086c65128ed02264dd834f06c20a1c2ce858b0112397c08684771e9e10bc714804328f2200c7b5883f1d1a039c7c0844507fa326a41fc0f11ed63e041fe847f1939200e4798089137610bc71480431dfa0d841ab8235049a3c647d0866f0466234c154468d81e23e02217c089069e0d84143842f098309647d0442f84963bf4323825504460ce479c410d80a201144f88efc811326ec1a78361050e200c467810d085e16642c580450082142c2ce84770086396413b8089089a32ac3468ead098223cc752468d83622eb41a7835d0226045c5978c8103420bfa044c5990b160114020850b04ee3d1c0788a07193632ac2b08089165d10be086834f06c20a1c4dd8803119e396413b842f0d1a1134a4b8e15009e20fc1268e24907f10dc2c5859923d623f4286468d919e200c4dd834f06c20a1c72c810d085e23cc70c8e2104ee00b426094971c2a013c700930b107e2004a488639811a028a260c59d0b160f041ff8477193510be7108277069e0d84143859d0b26162c23a8e1d088e17e42f58cae821b0d3c1b082871376200c4678e5904ee00b42ce858b11ee043423a8e1d0e2a111c079842f292e385431c804f1c02326c968930b1c3220fc20388fb1c4a1ab48f584fd0f5638c2217c277088e326c96883fd1c310436467834f06c20a1c4dd880311ee153c72c8277005a16740d581b10b1606cc249810d07820ec431b844d08ee28045d68c1b0bee03a46578dfd0ba616a42f6808d11ae028c3fe880111e621fc70c83d3293e1f5c26088630d1a1214217410d869e0d8414389bb1006233c47b8e5904ee00b4a4b8e15042a08140278e01261623cc70c83b3293e03a46fe808d0219527e0319490a90f09241268e110f2a3892985c63904ee0864124824d05c6384471287911c610436700834f06ba20f441f87d7100203dc04f8e05021e042c086818d16662ca427e830691ef39642ce858b008a11dc47b949701e201140208ea304ee281c126930b1e9523de2c5859d008a11dc020804304ee1134733844d0b16167423b834f06ba23cc64d8ea508023ac43c783070f2a23da733c0450086010473381b1175a068c5978111022632043b38caaa617011402180410f1e399e0d88bad069e162c1ae8599060e14446408117195539662ce858b1bf20114021804108ee51e4721824d1cb6399c9858a070f1e38f4726858b0b32396428584df19554c2e71e8e4d0b161664390932f1ca21e3c72c850b0e260ffc26f8daa9ccf38f47218e4d069e162c1ae85991cce0c1c28894a0919f233c12c8e5b069e0d84143824b04aa390c72486470672) (ReplayFast.packedGroup 6 0x92c12a88911c8a390c72487fb23620c340428e3d02ce39020a3c10f005e10dc43b82b90122026c0448445028e3cfc20483eb102e08fc12582551e0a0a2c77743eb90ee0ae4048809b005e11140a3871b021e3cfc204808906c20d3c1408da50e3a08fc12a8f0505173c9c8d8830d07d5051e08782b9005e21dc048809b01120d840da834f036e244414081b7036a24442ce85930b1616640478437102e06dc0da8911081232741398eff0f7a5214a5b830f1e01043e017843710ee0ae4048809b01120d840da834f06ae06dc0d98df9088a385448882811c12205c71680f301ba0a943de8e3504920c3c708402f811221dc15c8091013616740da858b036e00bc6fc810f1c1224442388e150516051a003c3fd007212ac51b88ad000e1ffc051428b8cd21c74348820d1c321bbc145847f1bfa0a84706871b159652d41e6c23d1c210a2e38e871b1b79051e70c83fd007206dc0d98e2d0e1211f432f895509b237f445688ab01ba4c14480828d05160f3a087c02f1bf2024470c88770572026c0448361069e164c2cc821504e60a0412494851c22083c337830d061e38142a68e350a4e283ca5a8cb508fa38b2052c8cf01e500be048859d036a164c2c58599036e00bc20484151e7e2444047c24b125100be15c808910ee024404d81b5036e00bc728805d047e092c7228e431222478c2178e4d0dee1c74425805b88fa398a02cc47f1d7a38e2017c24b00b200bc15c80910b3a0d840da834f0b26162c2cc81b7011e0a04494805d04aa5214a5b805b041e0c3418788911d82153478087fb0a4e02145078cad291200aca4e9354811f016415c88770122026c05281b7036a244479f802f035608fc12a8f091e5619bc119830d2362478c1468ecf1d4a1bdc04740a5857206dc0da891100b200bc43b80910136017408788891116224498287ff115e1fec31c80a5010a08fc12a816516a211f416483cd09a6044c489814685933d4c1648e7c828f051c74d8d2d1cd9043e15c805910ee024404d808904aa043a164cd2d1e09043e02e81b7036a2444017810f0592138c301874f07da21ac782460388fa11fc30187f58d2219a43f9c71d0dd9180e2ce83610b260d5c2c58599036e06cc152949889c746c402e81b7036a244401781ab0cde08cc18691e3051a1bdc38e83eb146e11f40a3808f1dbd0fae7a98ea31d96059c1f542c9a36201740db81b5122222143fd8085047e138c186830f05923b2c4658f5a89c705940da81b31d36059c761831102c63c9428a866307dd0b2602e88850ff6021418682c908fa478c38e9325028d0b2638d884a821f01740db81b5122200bc793823f1e06043c3fa88ad010a0b2443f88010c7239e46968f3b09b31c2423e84aa859305940db81b512223c9c0d983cf079a17ec26983ef1226145474f816302ce3b1a087d3050ffe0f3c31c85fb1cf20fb4696847d1e75016601782b9011221dc048809b0c8216740da858b036e09b413980590fea1fcc3fb930526ae22bc12a805b122211c440b81b7036a2444a3d804d021e1c24255847d1e563cfc752947709523dca087cf53028e3cec25494771f75016e2ce85930b1616644948eeb00ba5214186830f1d82232c78040598122043c02e805b00b23c24767830d04aa3caa087c273005e0ae443b80910136021411f8255021e3c247798f2b061a46c476781671d49043e15e8255047e09cc15c88770122026c04481b5036e0b2425588ab26ae0fb432a865f021e0ee44888ee71dfe52e477542c9857a095411f8273036a06dc23e847f021e24447738eff29360a84739410f84e609b443b82b90122026c044859d0b1611c440b810f028f3bfc79d91b11d71043e0ba810903622f946cd81130e3a20fc7cc409b8b3a06d40d8858b036e396c7128f7d1ece00bc20483b300ba051c16482731df6083448884711e962f945478a93013600ac0268eb1021e1fd4042823f04aa059c78a934d1e69043e98287dd021e0f32164ce5b1c4a3df47b3814700ba1024017859d036a06c42c581b704963bec106891108e23d2c5f28c9b152600ac026821b1d6234ac0888117010a4d941e64147836a06dc2228d091e95024643b81b5036e4cbc7128d0910ee0ae49978f7d1c4a06dc0da83bb10c2083c015802d0cf63d2c20a824b1df6013475880911db2016407b8167010a1fcc9f891b281230c34a56408f80b203dc0b380850fea1fcc3fb93050ffe4fc442e83cf079a028c052814b028e0b0c2ff860309c6136408b8091011e06ec2ec83950592206aa5dc7530e7d52e610794b58c820d742cc86910c561e443c5873ea64b059c76f4e918ea61eda47bc27319352186997887711ed0ae6748887705723894430836106ae4c94154823f216a3c52748c87705723a447b354b3836a06c402682f5033e04c2a56c2551e694d361868ed89d2321dc15c8e2510c23e9472d8e911e96100c4aa80e91d113a460da81b71a1324447ab48f7a69a389215cc86101120d841a786410e460ae414088f70d1238b40db81b512220d841ab866f0cda19ac47e8e0d054a01341488d090f2a52d2684ce011c6a386470a85930b16166471085430a16137c28d8d0891ef3a44074886111ee19bc336948b847e391478e8f0912aa39d2748c1b7036a0d3c1b082b90502244404487230c823a4485e94a09d230d3c1b082b90502))) (q (ReplayFast.packedGroup 6 0x1ff49c38809019a121c24281bd029616a42d280a0829717b40a588d6837b07ec1d58ce48297218c291814a837706ac0d881b30412082c4c48a2f138206ec0de85d30bda07540a488d681f7029471085f7005e042c03c8e051bf2023402a81b10366080c1d480fb019a202c44582c91c5a197c5a18c29028a0fc2164c02f00aa37e404680cd101e217c085867509c64f346fc8361069e0a1c714827718e903ee0528e210bee06cc0d88203075200bc08580791c0a0f941d98df9011a01541b0834f090e12142448e2d0cea0b2470085010e3e138c1438e2910b609dc4f680fa8a0337e41b0834f279a0a1c7148277164e05a419d8e10859317dc00781b126164ebc28084d31c2a38c401c863b059221fc400885d09c64f347148277089a18e2271c6f70e3e0b0c13b8e28859338541e883d3295610dc71287210975042e6fc808d018200bc02a836106ae383415180f311ce122471682c90de103ee3ff8493035600dc3ee80fb013e0284136827704e610dc7148e090c9a4f4a07dc0fb037a042c4318b470957235c2f642c98e42051e1208e24814b0304079802f028e383403c8e050a3a153c2c9859907ca15146fc8361069e06cc052828d052638b416482871c5209dc60e80c719690b2633a94a885171a4433a835706ba1904a5c93690ef20c82052c02f028e3834117802f00f2381428e854f0b2616641f28545014a38b42448d00814b00bc03c8e050a3a153c2c9859907ca15140528cf0828f153c060802f001e0d841a783570b161664115828f05465214120823d1c4a3844869864723620a1c1138e0105ee38c428684e101e61c8c68682c1067e3382052c40b1c4a1c84378408f8e062ac202dc3ab14c100be02c80f1005d0166044805900b6023c05284e31ef90296017808f011202943268043044e095c19c8f2e814b0294047c02f00b2083c0a386030c12023c20384131e7d023e304860300b2016c33a8233051a023c36d802f041e051c115828b1e7e0b2432d8063011a11fc9fd428b836e06d402c820f051600ac047859d0b1600bc0a38e5885171824301871901120164017820f028e016c2718d2d011e010c145844507d221fc45784ab049a39cc23f8ef28c13016402d867526510a2e021828a8c07022402c859d0b1600bc107814708e2016c2718d2d011e0d840da834f036e3d2c2228603077600ac021804105023bec75882731cce326c2088f908c073a240a38f4b1ece0ff423f8d9289c719d49e5408f80b2016c33a80890d22023c3f98e5a811f016402d8d2d1c7200bc10781471c9a06d40db8413011e010c01583bb1ca210be23f8a9a811f0934721405b8c0600bc02c820f036a06dc02d8f7d011e0eec0158043014b0934001408f8c06016c7be8f85005e016410781471e8639547af840112aa023a02dc02f00b20d841ab805b008623f4271405b805e016430180a5041e051c1b0834f05024c6c2ce858b08e2016c654828b088a1bba145cf4b049a3bba02dc05b0516111464d83fd08263d9a145cf3f08fa3d4a052c26d05160294217428b808651ea052c20f028e0a2c05284131cb609cc77d40a5841e182498d80a48c13051c14586090ddf5204721460984e6111477d8eff0c121362301c02f00b20d841ab866f09c7528c119442f9caa0fae139800285170a2c72642b98efe0c82003c445000d02962ce85930b16166472882731251026e744828f1e29016602c809b290616742c9858b0b324cbc0524147836a06dc1dc80450055029678482351251016604d80591c8a08d4721405986ae0d8405282a30b3a051c1a7809b0502016401780890b160ae4217847107d6111447b8ee7218e39cc333847f011a0a3c9fd442f86ae0d8415182b9036a06dc022802b13fa2a5c139847f1ce50ae60da81b707fa0fac02288fd0056189415c93c9291a27bc512827312110fae7778e7d1e0a09cc23f828f18e90ae61a7835d080e1014a0f8efb1f2213f427f82731f523ac418382e313e5051e0528146851709cc7774147869e0d8404d8281011216742c583b908e201641ab82a3028e0a2ca4688172905026e02c802f011216741b081b506ae162c0db820d1222010c23888fd0056026c05282a3028e0a2ca4693cd0dee1c7415c8f151cea3c14203847f00c628da15cc28f04823a22145ca23144e111423f8e7c828f391471c810f88fe0a3c51340a581ca00ba04dc3bb005e394479f844501ca0eec784836106ae0a8c740828f14450246106804300550166786802f036a162c2cc81b700b2090411a823d1efa000c797820d1222010c8d8934700563d0c7548f890a221394515828f011f0394742405986c20d5c07282a2805f0d841ab81b703660ae402c80a5057200bc70e80911ebe0a2c43b809b00ba06d40db824b04aa000c797891123620c341878f431d523b447c68403110d016615c802f1c3a022443b809101361c7411f824b1e1a478c001402f821e0a2c01788770572024404d8089028e023c1f584451ca2016402d43eb9e7e11f423f8f531cfa1a4438e86690dde0a8411f8f04811f00bc087828b028e0ae421b88770122026c044859d06c206d41a785930b1616640db89110502205c047847d04963bfa02dc05b1ca10a2e0da81b7271624442174147821e02440a38e5108120ae443b809b0516197c7318ebd01e50a2e02e83ed047e) (q (ReplayFast.packedGroup 6 0x8d41478ed91d8204648d893471dbe028474b8ee30a221224765828b89ca33fa04dc09b001e00fc017405981e203ac02c409b813603c4045813d06c2164c1ab859900d601bc03882a3290604643c5854d001608d4a468f0d1cea3c2479286ef037b149c680409b81e20d841ab864d268e089c11282f504fe00bc035806f0546026c05081bd23aa1b1437841bd805e01ac0378487051601c41ab83610546162c2cc81b30dde52345a18c29028a248ca0f8d010d8a14342b48487291a06f4145cf0d04823df20dec6ef1a0a340c2538cec8143162c2cc941f0f2a143204dc27f05ea4d1c326820d0b16166428880a1005e01c4037806b06ae0d84151802f00aa121c0de85e9013506f619f81bc814316742c584710b321444017807100de01ac02a801f04da04f42c9835d02321e2c2a6873f05161bdc05086b30752080431585790caa1304a4682c310b21bcc116428b8b26162c655833f051513062cc858b0a16164c09e85451e223c247828e9b0a3a137c0b58b84821f12dc344408981123e0426082591f4213847a7810f001e02247c091df06c20d3c143824b21a63bf2270c10f00aa003c270856f00de01e47148edd04b2092c12a8fa11dfa3ce4323881b044d1a3607784768adf3c642b7881689c315bc71484031ed6043c00f800f021613822b7c0890d1913060788e28821f02247c0809181de00ba044c091011203ac72f40919c5202441258efc821706d40db820f00fa00aa048c0891cbe024478c810b01be205a085c0891cbe06dc02481b50216083401583bb1ed6024478c836106ae3a34151810e821715bc7b584c101223c640858e8d06c20d5c060847f051e0a8c676456f80e238a404884e1847e3c62260c0891cbe012426084e11c52108420a841f1f423d3c7ca85132762191c1a7835d0f2a0c0c11344e18982022472f804900e23dac20383fd1f423d3c86980b7120913060448e5f009208340da81b7122215bc0154091836a06dc26084e11c5201bc04889110adf0eec7a783fd1ed5138626081b5036e102420a8f6b1e9e01f448844c18112397c024856f00ea01bc03e80791d1a38a47b5847f0982191c113883f1dba3dac2c9858b0b3246c417b87951d6a3ed42868f950a8a14742708dd2907f095479c481b806a46c417b8eb51f6a059c9ee84a889831304714456f8112397c024820d036a06dc01583bb1ed6042c2178e8c821702240708e5e811302640448e8d0ade042c40bc23f1c5115be78c8075005d042e0448e8d0132042a048c1b5036e0242044c0990ade38a440b847f1ed601c40444817902e3c6406084930b3a162c04c847506c20d3c0d88357050e0a8c1478bbd19ee027463a48178ade38a404c806f011115be060849301320204079418b83162d0a0ddc56f07e5028605081bb0dee0d841a78357005e0a1c007805501e606f403780710bd20a8c2ce858b08ea205c7c08e551d0a3c3413b828f18e608d4503888d0005205ea3f81b1102e3a3478c8f6b011a0a3c23f881118ea02745de4817888e09dc64682b518e520562ef81da814306ec1b0834f02160a1c050410b80d60222050c1bb005e0034007810b014251e4869949282170034017800f0142523c869810a81430034050810a901f2a641e7480980ea0372164c68325f60fa20ddc2c901d20b240dd802f00ea01cc1ab835d0e5a1e2c19347f7847e3c72164c2c9005e003c1b081bb06ae0aa439181b10b1616640d980f1096e12e40068203034a065c491850b04b23a247d28f4b1d623e4414984df083233ba3f9c4e30ddf120c23f8f6e8c1301f485a4603861e151a280ccdf0f92341a271c59d0b26162c2cc8e85266611f474042c98b26162c14581bb0f2a1cb20ddc36106ae1c7c38e802f001e01540dd82c901e606f40d2806f00e217a4151858b0b32520c9a3864d044a52cc36291d50a22121c04dc09b1e1209047b344879d12090473a409b890e3df423f809a890f09041e68f0c813706c404d8eb116862ef40898cfe879b101c77842c98e3e164c2c5828b8bf206f601781b1036603cc0438202837700bc38e806b00ea052c00641ab836a06c49d6414b847e096478a41478f261eda085c02f001e08fc12582591df63c5472d8fa1111a01d403e8fb11d123c847b340a1801a00bc007859d06c2164c1ab858b0b32092c05090d300ea01f40798e7312521c8477f82a90526122463a40a584aa3c0a006c10b005e00346fe807500e6383411e8e110f16029208cc01d003e19a4a5a410b805e00346fe8075028e3832052c35706ba0c9a006c02f001a386403e8e0d028e00bc0068e1900fa01ec1ab80c106c20a8c706828f0232081c7028df9011a0154007834f014a190405082810216089a08cc3cd1c19042e16b858b0b321e548d882f71c4238042868e3109c203dc0b58037145203ee40a8118814b00bc0068e1900fa0d84007834f050e02868699484801b029471080fb018203cc085800d052638b414681ab1c4a19d40528e2107ca37e40a58e152956028423d93cd1c5106ae0178079001e007c1b0834f21a60a2c143414b805e003c1b0834f1d5a0a1c44680fba90e3822050ce150e3e1c847148e25295611ea006c02f021608bc06080f3092600bc08580791c0a029471083b31bf2023402a81ab0bee03ec0b281a50332384470080f7006e06ec3eb800d0fba) (ReplayFast.packedGroup 6 0x3c0609e82b89dff38cc3d58e2a9dfb1a8c6e64efb8ab6361a77cc15b26f904a6094821f843e0c12779c7c914f93bc63e48a809ddf084410782a49dd70bfc75a82249dcf4bd41124ee38c9a1b4276fc2cb0eca1d5c4844edd8f4e4f0a76cc15b02aa00aa768c37d26413b3e2df8e80860f1e941834ecb808e01241824ec7871250ca29dc5bf0a753b0e41a8ec18a8205fa67fc3a519fd2b0e5618ac700553af60d892eb0b8e2b1a096c7670b8604b275ac2ff0ca20c0a758c7c9199514b62ec85550a5904b60968e8084e309c41a34e9f860219345144e9b8db63a5e49d87c29d1b15841e184e70afe113a744c04102653a160af8e1c9d0315ac96f4e7d8bca078273cc5bf08dd39d6414854102f939ce2f2815f03c124c641789309cdf403c7fe8251202d399e2c1850a9cc7165c2c4850a9cbf4d640c14e558b5e395272dc541030523be47d88ee9cb316bc1b68e558226070a728c15126f939369e083ae9c93044ca254e4587c648a402582809c87187431186ec9bfb0e1410d8dfc8ed70e143b586c90f69390612a8259047e481271cc23d202138d670888349c630dec9704e2d89961ddc3ab8a2a8a5b12fc2964e298ae21522712c401207d3876165831c9c2315040c0493192621eba706ce1304ae389a704c35b0501244e2e189129c0b19e403a82329c031eac81642ef85de0d9a6fec03f050137e603788f091ef1afc47b4d09866225d2683c55525d133fe3bf815f064127062e189c099ef0b2c10e819d0f4a33da356c38919551aae36186b28bfb1ab42fe86aa99ef0b2c0ce83a30f4e2422678c767024e0c1265ac76110b532ce3628284995b1b0ca1b4cab8d821ee2654d3a10a91327609e831c993708c497c4c75889a48b2639c13d064130762c1942297cb1e9c1338366843b0e1410e876506012ef60ca8304906320c43d740db836a0b3497140d981b603625a8c73301412c9e03c8232960312fc3774a9986b60d341b0891e951f0d6c1a6830081b303640154a37823600aa517c5ad0f5d28ae167873e814302842544a2986020c0c0268224944f2c04582862a944b1a7c6574a238b6216d45f9491fa5e2247c1b34a078092434a183c2cf06cd0a26144830693fb0d9c97882670c5527be10e828493db012c1f142ed85da0d9a4e0c12d03a1262641d86ee925316542374913870a04b405e81d09223049c28749098c5623f4118831e85130d6c14447438e86239247ec7790efa18aa27dc2cb09f523de1c2821d04c60a0a473c6e90dd618aa468c3fd146d1bce03488e68afb0e84379405988320162155c57d0555233e1bb9470907f1d9c41f44878cae121a3f9c4930fe5232e24b945883af17640eb48ad86e64f923fcc0730ff1130e1db84c290970ddc42546b387121aca2b7c37b0add224620c93be895300ec254488d80da4c22443c379287121de323822690d70eec843486180ce232a42fc4890dfa197c149868b0dcd130632784c082170eec085485d80a2223242dc5c928992166028932c909716cca3a48458256074241fc2cb025a52c240dc5ad02260dec0e148178ef21df435e480d8b7212cc2fc47f78ece1432296c52d03b103ee046803701f51f9e2ec814503b11bce97683ae8ddf10b42d585808d9b1d9ca0a46b38ec21ed2049c2a50552024ca024599870a4f6c180456f8b6a0712283c6c5050d138636687b888d3117c234859e839f011c0e793d5255513060278506890f18bc468410f8cde043a1abc35704b208fc86c43579f9609047ea4057836a06dc02b42c3801e4ca213fc07301b906f60de8f631ebe104479f41bd837a3d1c2028f42837b0ffc1fe8f7883170eac543414b89123d7a08cc4890e0e3412052c0e1005d01660ba884480af0834024802a806318cc1e7400d8112015c006814b00b2026c017807d00ae003402c864d013600bc007822504da029411382f705ea052c03a807900aa0d842c983570b3209647b38eb11cb63b64744803102ce062c08c830f05523e942a68fad052606f20c5c08d1ece19341a7858b091211fc7d28f7d0d221c7c3db86cf086e1194051935b0ffe47a202cc2591ead003602b8059001a389404d949e82331a4402b835d0b32052c052825904963bec326809b005e007c0079369044e0bdc187873e814b0964a564057831619ac9e5827f0136016400682c300ae095479d405780b209fc04d800d058600bc052807d0316015c8f187230f1232ca02bc27f013600bc02c800d0586029403a807d031604643c4825500ad0b0e3c5818b8586046602c827f01360034017807900f601cc05281190fee522c0418487031608fc7844487847e39d20c5c02f00e60d5c03c836105461224a46818a85870d5c1ae82c30cde0c9a161c27f013600bc00790d30c82089c00f820d06ba166424382f70585121e1ab835d0641029611f80a485871cfc31586b311a5026e024809a84ff0164a42866f04fe382402c82491c221e2c71a88d30e3a1ef4716427f80b2521433785930b32092ca5b830d1d821e543c585471df23c0428f88d31df2164c2c58723000617e420f85eb1b5d015e7638e791e563ccc724816f00ad06ae02781aa81431f9c406409b8c9a09fc1124059813601b402c409b81360d5c1ae80eb005e01bc18e409b83420d841ab858b0b32026c02c800f00d601bc038806d05463b0c7378ecf0482))))) (q (q (q (ReplayFast.packedGroup 6 0x2cb42ac855f1942538464f51fda3fa2cdc2ab855d166a538459952078b7e14228fec5630ac2156c65e94e11985159e32086870c8e1e2c2b382010fa23934512484390860f4a2b3d4f30c8a1904323878b0f0a159a8b9c06f0465159e0198ffb01e21c6c0018249249100ce01991cf237e47f43e88419006a05e42b34033849e08e4019923324ae481c20c87d10636159c0b791729ff741b481b900b20521f4401e823720320c6c7fd81710ace0ffc822877f07ed159e26e8566a9e71c4ca7954f7a9ea47d412794eca3eb1eac8fa54f58f56494aa79c6410c8e1e2c3c491f10492493a78ec01b1e3939361bf8e4ca9e302dc14254efa4f61eac93b54eda0b61eac82f53d98b6e4f62a75c1c129d3229c2f654e786fa528c1d754e5896a538e2dc93a70bf153862df93d8a8df0e0c3da52df8b6e15a496f490da8de1b3c3d3890ca9bf38c49e281d8a9bb22b49e287e6a80f0b2c19b9406a9b71b047c854d9870632aaa6bc2170005535633683f2a9a7031c9fc54d186e6070aa32c07529290f3603183cca2170db48855325871a4c927dcc5d11f71288e2d38a22907f0e1c41f44cf86e6519216ac2d5099d533e1b0800d0d320d3c14340939dde024a9f7c39d27dd5336a668d5f0abe2d6aa66c5630aba2d82a65c24d046a486aa64c77f0a85531e819841320b1488e18091d305fd435e91190d7052243caa62c3770389530e0a99316a9830d24190510b86ee442aa5fc0e108e552f605893fc99e30d046784ae38aae1574571414f8236053a71cce39240208fc80f4e3984aa38e2a5cc64f07c513f627e8302a96f0e543f354b580f64c324f6c67b0c5511b623689eca967407c2009020a96348c4201923c85130a241ee54ada912522e819948b20b151c6a38905904824052a55c60f261952a61bb81c2a9470d4c1a483008207040c099549f846a092c8095493841a524aa4ec5c90f7551fe03a947ea2170dec64c49c1870e2702090c4c902410b3e167910aa937106c9344e0d9c1a095412c8f36a9330db40e25489a91249d42019296a9270844141548fa91240cca45c40120815226207841b24b9521e2d285a31ad5520e32686d6a90314d423944cd809611d20a7c4cd029d51fe478906ea8f709d413990aca8f3092c8115477a3aa0f6c8f6864f060951d63218647060151c611f8259243d51662d385a31b095136a268b610ab235faa26c55f0aa22d8aa1cc5a90b4a168c5f8428980a20a22a0ac5a50b462afa720ce41282a090412b900ea82b390480b823d204d18862e2846e8c27184c3105405a80a405411a9006a80b092c11f91aaa7f7171c23753f187be00543154c17982e212c5cd42cd816200aa090c2cd02414b6632692d8829f0b340a753dda3aa4f729f2c5a70b5216945fb53dd8a160bf428449fd870a27f263acc7524914f6e94592ad081e41329eac64b07b527b632589ec946f010451b808aa78330549e042f1a6320762176c2f105d939be9ea93dd27b608ec1298e6ea7bb4f5412d82451cdd4f6e7ff824723454f569ea93db046e093c73753dba40a08e481353d5a37a46b4121900885130e14025804f05114f36986861b09a14f2e03980751c394f262d385a51ae5488e149828f24454f0e1578c92a78330941578c16a7634ec465353bf99ea158c5a553b18ac62cea60ac2b5057630528e2c5cd0a511d8e3aa87629f2317047c851c1a3821ef48e253af90ba50ec9c18472a75b0cbc5c953a5805e0d9a9cac135220d4e2e0a28ec30fcd4e1e10b8d24a6cb0544117832286170d9c18582a2a6b719043248798a6b30f7c28753558b86142a9a6c7d315014cb638590509fdb1d1408b8feca64b1b243ae87b4a6370dcc2d79394a61706b40d78ba0a613170428448458ece501a05cc5c3071602e44224ef382223bca97ec5e5273d4bee10b8cc8a5db4d8ca1d87b4a5d3006c09b52e38efe058a970c38325570e7c7d651e9870626ea8efc04d050146ce3bb84cb0a851cee33b873aa18f0454a2550b586ea1eba7b9c61b27490b9e7b982e69dfb28946e78ccb0d4237d2512cefd0d3a289277ecefd19913a461c68e90a10f0e341b350838c9a1b3a793c3731e4e3cd27e1c09508690b961b9811105ca22b27ddc2d3063d133e267873e9f73175c2ed8dd89f6b0f0c2784fb1904e3cd2779c115180513861c684e0960f3bcc5834fad86760eba4ddc5c113753c9e08b8f269f531b043d94fa5828a05fa5b5c5c516d53cbe3af8f2e9f430e0c3db4b6b8d8e1d743d947b98b8a1ee43db86b50d8e2daa7ccc66d0c553e561a583209f231d7c3d94f8d818239ce1d28e729f1315d42844f819d8220a27bec1831ee7208c4344f6f87ce3f0a7b5c2811e8719347a14f67845e0a8a189c31305453d6e16883669eaf098c97782831ea7012443b4f4f85a63d2e3aa92e69e87010c1134f3f8efe054c43e86091c513cee32382849e731dcc3cf4f3586e616bc08b81c29e6701040984f2f8aea1e6a795c05121050b96414886705c93c9e97e82e68ec71d8c31549318b6a0dec498856e9e4b0a1c1418f2180923ee23a8c5df03b11d2e1df83b90a11011e024804705fd17fe3a885ff0e953c7600781329dd74d3c7754f19860601341804f159d3e1ed2788c5df073a076240ac39d10293c362df84770b2a1442784cb050dba2b52782c04508e53c0e775804305fd) (ReplayFast.packedGroup 6 0x128c3bf800320f603b45129006a03b4744916841920453fee7fd901d245e100c812501da03a39327fdd23b245610648104219807a0862700c19527fd36d60e7824f0066191432086470f161e143c486b31f224c945b587b30b760b0415e8c7f19223254646855d078649ec91782df2395073e12780330c82191c3c2868d177a359ca1b86b31f224c943da8b6b17aa346c6af8c8b1ab6045c10b809d0d42444c0e7908c977b1f34127468d8f8a093e01986450c821a1c323878b0f0a1e247fd868d20da426c70087890f0a1e2c32386870c8219140198ffb0d1a48d4a77824f0efe36d419891fd247e155c5de8b89172603c49d64bbd8f121e1432086450f16191c34380331ff61a3491a8e0121362ef4127523f9bca33c45c751fd860a154c0ca8b8e9b6b47f42a98d88849f36d48e7824f206d48d601987890f0a1e2c32386870c8219147fd868d246a1f241e192571ae148d63c487850f16191c34386410c8a00cc7fd868d1c021f248fed4a31b0633c4a318b6701061dfc6c4855b29da022c036806f1c39426e84d87850f16190432287890c8e1a1c0198ffb20da1a3284dc7850f16191491f92429c031e243c2878b0c8e1a1c320864500663fec3468e010f92349a700c7890f0a1e2c32386870c8219140198ffb0d1a3804836c7c91ac938063c487850f16191c34386410c8a00cc7fd868d23fa4934700909b246a493c16f91f10efe10646c4906d2015493e92791bf0822106410b92492052325c929c0ed050948d63c586470c8219143c487850d0e00cc7fd87ab0d19426e92982df0f56473a836c50f0ab606545b34e018a1e426c1978b670efe41b47009287032a36d2836c50f259e0654a7b4e018a1e10640ca8e0120d9426ea7e924f213648d46b884190b7e39e481680ed08ed49363c2878b0c8a0cac921832b247f1e243c2878b0c82191c343864500663fec346924f0cd61eac91983ff083248fc48d9028a48748d43c487850f16190432386870c8a00cc7fd868d249e0ffc20c9242a3fb47f43c487850f16191c34386410c8a00cc7fd868d249a495e3e394e51b19490e3c2878b0cd6490c48d902ca3fb1e243c2878b0c8e1a1c320864500663fec34691fd249a360a929c7ab2465493ea7a924ea49b1e243c2878b0c821914323868700663fec3e4868ca137495c929923508221064226924d205a03b484d51fda3fa0f0c3e48d70a3fb1d14a7792350aa60cac3bf8d889ff750dc3598f91264a1ed45b587b30b763fec6c68d711a4e325c6b28d830786085c2ae91ca9ff73fec5f68d331b5632946cd832b022e085c04e9107039e42027fdcffb06561f3c6aa4ffb9ff646ec3e791f5a5f635527fdc77f20f63fec8fa8d510aae35528fac21725f6157465f507b86920d2c1fd83f706391a3601986450c821a1c3c587850f1236446dc868d20f61dfc6f9855703fa37d283dc7890f161a1c320864500663644323907b06563564165821d1b22425615d8ccca0f746ec83d824b204941ee6c8924f245e41ec6e894e50f9e37d2346cdb9172e020c198868d204a48bc927907b29c2374283dc443089a491407690948d1b158c2ad85611bea37cc9ec8dec8067191432086870c8e1e2c3c2878900661a327fdd1b507fe46da726d01f07fe4082346d46f1c9a1a346dc82bd194d1a36726946f0d1a3fec83d81fb29ce0af46448b3b01060cbc81251d1800641341279244a0f703c41008e4d28de5384a73907b094e1c4c957507b9996355c6e782170946000a7fdce4d28de07ec15e93b10402332a512d00107fe400a346ce4d28de08046668df5144a37b43468dd1094241ec7fd856303f62e5a83dc0f129fe000c5de82171ab13feea378ffa944b51bc1008df50aba28947fdc1fb172e020c8128249200d327e20191ca944b07eca3782011bea1574a378b9709a6393466694e703ea03aca708d59182604d46e88115013a41ea019c6870c8e1e2c3c287890066327ca8084d3144a08040fd91d10ac23fea8e8d4f5049247d2512c7890f0a1e2c32386870c8219140198c9f2a0228940788e4d194a1a8c8fe8d9a9b6b1eac81d91d1049e48d2512d4f71c9a36d41008a250aba540a6dad4f709a65394a828db50ac207ec7fd55058abe15740fd8b72aa03327c01986450c821a1c323878b0f0a1e24a8094f71c9a5414a7d8dab29ca37a42b181fb17115416726946f0d1a1f1c1008efc8d1b53f42df868d1cf1540e6cd86a31949407620c840d2456093c8e34e01a03a403411b8e00a01b1eac806501d8f5640ec80e83ff07ee4122a80c0330c8a1a1c323878b0f0a1e24a8081fb29fe08046f45501993e00cc32286870c8e1e2c3c2878903f653fc6d58b890ac653d419794e71a9553fe28780410116006c02081f529ce04c2a7ec5950b0e1422a7dccbf0d46371264fc0330c8a190434386470f161e143c48c9ea9e71784a0553ad8b6e4e5c2844c9f993e39342b3820103f603c407594f3275a539ca7d94f8a75b0cbc9d68b7b16722dcc10b84a1000553ee69d8d3316ae12842b192aea9f34eb46aa54f3a49e48cc92490990bd611146e64ffb97122e4c2ae8b72993f53842b3c56704aa092c8df4567a016092481440338c8a1904323878b0f0a53cc2b38c9f00663feca70c0f123fb03ac2394c9f8ace53cc32286410c8e1e143c481fb0d3e53c4a7291fd1946)) (q (ReplayFast.packedGroup 6 0x152a0a7ce170c6e053c7198e170c8e1e9c3d285890f46165c106818d1c6e19ac3c4862b0a12388c77f84dd15e50636323848123a1053e70b80fb25121e3c7018e230f221e147098e370a364c0207dc0fb029e1b34323818d23aa48d43c492430a0e3d4c240909b23a31ef471751138f4e1e8c39186cea137053c0c691d50a0e1b3407d92351ea6191c24087892486100c3de8f549ea73d4c20484031e893d4e70f83fd1c2d141e0a7818d23aa03ec3668647246a1e249218e1b1e8210547b084810f7a3dc2240c66925810636366814f01f6120429a92350f1216442cb901d0bee06342bc854d0f2a141c9dc909a8a0f1b340a780fb090214d491a83510f2a1e3c1af83031ea6426a0c6c6cd029e03ec2408535246a1e3c3ca835106be06340cc83031ea6141c8f1924ca03b166c2c48471013611ba240c4810d9a01343238225016e053c07d901d09021b348d8909b8a0e478c91f823f047a384a80ec4810d9a46c4944907b0a2619ac3cd45078b361624283885d08e21c8c23b44818d9a053c07d85890b2e28dc7958481246928de1a8858906be165c3b3850d0f2a0c0a283c36306a2141a366c6cd029e03ec80e8e271ed210243a4c2991efd1b3607d814f26c21b342078401146e385a366c0fb029e4d8470d8f6108360a647a0454b81da0a1a0a7c54b01f603c4036806f06b20d7c889814f21361b347b48789064d1b362a5808701f603c4889909b00da01bc035801f0f4e1e9410686cd0c8e18ac3428748a22703c42a580fb10ba41ec8ea835906c601ac03782a300da0d4404394010de21d247b08e831e163dc424191128e930d641b182a30de21d247b28ec51da639c4770847f22271c241478d049ecb0d641b182a30de23d947878e771e3e11fc38482931a093d962c886f106b207847b28e871d261c24148847d1a093d96378835906be2d0c7d3866b064d2d0e14785910b2e12246148b431a0a08f40a287091e6234047bf878b0a991d262038dfe8a97010c07d854b0c2a089c04583b901e20d441af814f21361d243c78f690d9b3d341fe8f7e8a97010c04583630b360d441af854b1eca444c36694631e55444e021808b01f6166c1b1854b1eca068c0a74f6581da039c04b454b80860d7c2cb820d0056152c07886cd8086022c07d85890b2e053c79586cd0a69053e0a791131eca0ff47bd511388220ffc7b0414f9e823d142028f4881f750cc9d8804300e2022c1dd83630b36083407d80ed01ce025c015873b029e433239dc36306a20884113864d050d152e9c8886f020d03ee07d94332762068402180710116152c0d191d08a9750cc9d8804300e2022c1dd87a70b360d941a885910b120d7c2cb820d0ca63cac2a587430e76049ca31850d268e444aa31d3990e91068602180710116280c1068f4d0ca61d0c78b823d03423cdaa19c0fb140609647a693ff94060834329874325f54f6634586f90d514ec610680fb1c2e194c9bcc7431c1e280c1208e26946f387c14cc46710b903ee1dd87a70b360d942c883590b120d7c10682990e861cec07d807b064d03ee07d841b041a0a643a18417082628dc8a9c2411c1d28de10683bb0e860d8c2cd835f0b2e010c1128a37272221bc083802b2856025c0738dff84823c3a51bc2411e251d2643781a706050a6607d841708360156328864d0c1e18cc1d8835906be0c248a9805500f601f40388e0f1c4638ac7198dff0cba495c717868b0532183471b878d0639183610387330c1a1d2411649ed87760d8c2cd8351041a03b40458097050e00ac0a7822081f7280c4f68e2700e2454c50189ed1c4e01c4021808b077608343a182271e2e03d47bf841103463e4a07ac20705ae022c0b283b106c6166c1af859701ce03b47458e5d012e01840158a3701ea041c75980fb2722137c7c94a03841a191c7cc49ed88323e4c4f683f514054bee11f8f1694071e341ac835f27420c9a4f6c3f51e6e0d641af89ed04863c5a4f6ca0307ed1d0e3d387a5077627b2352c8f90e861a9234dc69b000a239227ec53509fe13f28fbc04d23ed4b3e20084a8a50f18cc20d93ce88cf01441b1835108cd495e3d3836306b219cc96882a30de9119e2338ead050d016e1d7805a9f331e9c3d283bb1f31493e22683cea49b0d641af831ca48738dc7bb84031eb948fe7078f0b08063c1a91ad2351c463d942018f48a46b48d470b840d1e8148d61ff84191c3547468e88f4908263dea8fec4d30af1474620b841d1e89444e1ac835f063d426e84d840708263d0284dcf6108023d12846cf0f00d23d820c3c18726f141ee3d387a5041a0ee4329862a8c6b18d426e8443079540767b48f4d0806389a7fdc6330c623d62407c4430c6e203c2584f5784ea4222790c64f25bd3bd619f93209d2f16fc77a85109b6b177c1cd87590dca20e474b431386b60c4a5dec1131f023952461c4b70d8a1caa421c3890b7650ca40cc63f1085204e17b8f208d1b01b402088188acb05bc28e85648b33113401c88131185093e91c83ff245900ce3468032839f0f9c6be4033977a36d40e7824f0066191432086470f161e143c4907b057a0adc64c8ce90b320a141318f57016e0d246b984a31ff603b438992489ff740747fd80e327420a8a83dcbbd1b6a073c12780330c8a1904323878b0f0a1e2415e82b704aa092464c8ce90b320a147ab80b71ae6) (q (ReplayFast.packedGroup 6 0x39ac3a7c2d716a11d1e23e8059203a03ec6c94007800e3972300c059203a12bc392859b88fa03ec3d387a5041a191c300864708fa1e9c3d1866f0d0a1b3c366836306b20a942cd46cd88861bec6de459b9e361c241488d04895f016480e80fb0f4e1e943d1820d1e8a166c7a68647095e3d44367871d1eaa11f454d862b0cd61ef47ae44af8b363d3402c8f450f4e12bc37b86fb294a3d52257c0591e8a1d3c7aa847d0e9e3d5432f8059095e3d1480e80fb1b261b3422389071c9e223c1f6805d0e8d1d3e25786990b363d3432387a706c61e941a8820d0cd218ac00b8225050e34b4783823f0e8f037c70b46cd8b363d3432380fb041a1b3432a86690cde3d54783868b27a11b363d387a50c032a6c31544af8b363d3432380591e8a03ec1068e7f08fe1804257888a8c031e9c3d2874f0fb63c1c7aa8a9b26d112be23f87a70f4a1e8c45788c7095e217c7aa86690c5617f63e38ada8b37196c02c8f4501f6095c12c82410e323ca470b8f07268e0c3c7fd8f5d0d0623ac9ab8861061a3b322b2c2411e0d137e031847f26fd00063d287a30ee21e3c3c2879105ae3dec7c78f3109be00022a5c0590e5d0fbe319863b1f550c5e0758286830f00e4927414f81d63982064c443088a3adc04d8e3e80b303242a7814f01f61e943d180f1030e3d34713805d062e19449448e631d661dc402c817509be0bdc0d487e31e6e3ebc121831b1e2d0c5e0a781871e9a03c471380c901f63eac26e889110f622049ab88bf062e15947d78edb06364bea0c3c0f1030e067e12c8e16830f053c064854f01e21e943d18e0d030e1944944819b85ee398c3b84187829e0324078854f0cb6383431980fb0f4a16242cb8509030e193402682591c66380c26e824109522a847079305292223b48ad8e2e830f03242a785970b12142407880fb030e09647194187830e064e12c8e2a830f1e8c26e87ab1b5900060bb851b00021f8a064c0f10192053c70640c9830e064c3c980c90f1a3efa064c1930f26061c0a780fb03363ebc7ae865b1ff603c471b87170d0623b498292cf279e3afc269819f23ee053c7d7865b1dca03c471b8f5d0f2616243d185970bee032475f851109ca059c5c587c7170d03260788e370f263fec07d804d05ea4d14326826d06661c2c1998f5d0f561a0c47688f9260a17f49e780c90a95066e3c68193830e053c7c98f9f0cb6064c3c38f9d1e923e4c31980fb03363abc254930511da3bfa0cdcf9301f61e8c026864d1f2e1c2c3d58db883273e4c3668f4901f616242cb8043268e14247ce81931d5e14fc17a819b25d1064e37b86331f35061e300859b0dee198c0a780fb0b12165c0c387931c0e3d347ac8ffb0d061ccc47688eb26e24d5c4308ecd12aa385c1f7819309a614443a3804d0c9a1eac7a841938a2a064c8f04e078f261bdc331814f01f6381c4aa81931dc618cc79c84d323ee426c71991a111d64d5c7a951a18dee03ec3414f538cc63d4a84dc4d30c661bdc33184e50d0623ac9ab8e031ea70fbc28a91e09e733b8c319814f0dee381c0c989550f26198c1d980fb0b12165c79c804d0a223d4c7198e031f3718b42544f53a79e3d4ca57887a9e7303ec326830d0d3638cc1238f228d3718cc399868311da4c149b8928707a20f2c3a3869b1c553b8e0a786f71c0e064c4aa87930cc603ec2c485971f56389c31d87331dc621ec440935726de0fbc28a8f391ea61444026864d1f461eac3a34f53897215e279cc4d309ca47dc7594ee38c7603ec25493cf1d66134c8fb4e078ee60f9407d85910f46165c2a68e071db6149c2fb8db30f8e36ba703c59101f61dcc2cb83e50a9a198c319868311da23ac982935710c2381c2fb81a523fa4a1a703c0f11c0d3b5e9d18860830f166c37b814f1f2618040c386cd84b2388a300c14f1e7218040a78f371c1a08f43668f168c033b5c2cd86f70cc6053c07d86331dc61bdc331814f01f6091434188eb26ae21843008e0c9dc71a0c47593571c1a21844aa8ec88c0325543004ed7829e3d34679c2571e5118063668ec4830f010c7a486330cc603ec2c48597268e14247ce868311da23ac9829357259e21847578ed705ea061a2cdc7bd029e166c7c98fa7029e3d343008fa30f4e33cca538f1699e7053c38980fb0f4608f479b87931b721eac7d5460181f61e9c3d1809b0c9a1b3c7718e5d086e09b401c8601079e21fc67988011e2e18e46968e8a8c0303ec31d8fab0f26180476d89551c1933ce07d887b26ae218411f8edb12aa389a2cdc7bd0cc603ec3d387a319e63e6c7aa86331ea63ecc04d864d0d9e399421b80390e2e166a7a9c6330cc603ec385868311d64d5c4308ee112aa096471748df9d1e3d44031863311bd33ce33180fb0f4e1bb433a8cf311d6090478386331dff1c5c3414cf381f64d5c43082411e263b144aa82591c1d25560219390809b01348d046cd808601bc8b1459b8c5a0f3a2a5cf5d06661134735414f81d203bc323848106b20d8c15480fb029e399471d8293091233b20a7c64709020d641b182a9029e03ec2cd83510b2216242cb86cd050e434c00794950a964ccc7aa847b1f651b36323848101f61c8c8f1854b047e3c7a2a5c955047e39da0a7c0f1029e1c8c32380fb06c60d643d1848123c638bc70782a5052233cc3e28cf4829f141c0a78e2a8a0f4b6c0c6c36306a2) (ReplayFast.packedGroup 6 0x407407d80310e52016437d86db06c60d6404280df055218242b240858d320d8c1a882871c9e111c13b8cb080b3110c6cd4031800e1bec34c8f4d08861b6c0038493203a03ec3948d9a800f000402c80070d3200c404280f501e2389a07aca030a0e386a042c03100b2001c00080fb0f4e1e942c487a30b2e083407a8f411ed20ec431b8647021a46c402a8ea70a223dd425484e510f6043c042862a821f1954334866b0cde3dc47bb8f0b0d161ccc10387d8821b000412a8f2c81eb00c4501823f27423c5a018c03100b2096407a80f1030e38ba07ac00101e2386a02ac7a50f461944944810c80630164003869900620154021807101ce06344f694ab044901560cf80590062195c00386f90c5e1a6407d859901ea09646fd88131c6618b41d8865701f612a4701804d00aa137434d8e3704820c3c70740f58cfe3832050c28d0522182470740318002001c07d862f1e821664729825901da386a003c00101f602847a08f6d0c9a03d47b4810f1c36010c11382d700623dc438182571e5a4d1c17a8f75000e3a9a018c10f1c364b64136809b1ca600e407a8f6901f61c7c0648437006221fc40086391d0634b40c5c2411e15043e07a82591ed103d632691130e4603ec1b18359021e12047858f71054a0a4440140a1841a0eec50180a11e9a3e8c32687431e2e08fc713804300e203d41134187a742495a050d3a1048209640788e0e80b300041068f6114063dfc02c8f830c9a1d0c6ff405980023d845018f7f032600047b08a031efe02847c5805904da3d143198df701f6061c787807d061e3e3c399865903163e1c387868311d64f843ba851526ed062e32c87330c660ec434586f9090e23b447587c10f7e23e498288e527c24f643538209000a082c3ba843d08921eb496a83d0830f00047b08a0304823dfa050c0011ec2280c7bf87a50f46083432892890e860284086c7930335028678782451e6101660008f6114063dfc80e80fb00b2395c02d8f83014204347c540a19e8a11343d587a31b39016e3d387a3290501660008f6114063dfc7a280fb013601249c18f83044a0b5c3288f8b00b20bd4755870b000d01660008f611406064c7bf40078c6612a405093050c0e245a000c059095e001c0008f7f00b63e2c0c581868327095c798418b81f6026c326825904ae090470f8f311e1e010c187804d0e763e3c3a78eaa830f001c02c8f83095e00047bf86330cb603ec12b82410e1e3cc4787830f1f1e0c3476b8ed2821b1944112810d00863cc412d8e1e80b7096412b8e1f268e3cc2000c007095e016407d864700b64a2475580010f1e398a02dc059000e03ec32387a70f4a08340c3866f0c56005c113833906a20d6402d4187800e01647c5901d0c8e061c07c8f87095e03ec1b183590b12165c78782a5052208f479891b11d5614442728cee830f191c00384af00b20f9407d87a706c61e941ac85890b2e08347c183ef1f0e197c345818b0c5619ac3378f8f1e1e42340c38e57054a0a4411f823d1c3e3cc406f934723623a1c7c58eab0a2212241454187840e18dc1d9818710f64d5c3ec93b70e663dec3c78f8a8317001c02c8f8307de3e1c37e801721a60d8c1a8828706b2064c3958f31075e062a1f7c00700b23e0c32380fb0f4e0d8c3d2835106b20834334862b002e434c143819300b7016c7984193800e12bc02c85890f46165c8d888131d5614447c584e5010b1eac5794007895e016480e80fb0f4e1e941068007010a191c334862b002e434c07c836306a20a1c0c984431525064e0c98d2d1e3608fc06f8e2a832710bc74740f98f4e1e8c38e86ce810b12bc07c8443088a02147d1809b1cb9021600384af01f211143d387a50f46137c042809b0c9a12c471d9369079a11fc2fe4085800e12bc07c844509be196c22181930dee03ec042847f11bd064e02c901d01923e8c26f82c881f3016480e80fb01f203240c987471f45064e02c901d01f2032400380fb06c60d4416484df01320a1c0c980431dcd064e300819285931e9c1b183590dda1bc433a82a281f3001c25780fb0dee0b242a5809b1cba0fbc26f8e3a810b196c07d8e8f010a095c73d830f061a3a5473880f910c1137e69684b10482096406f8e0e8963090472343ef8c66196c9d184de8593016439784af0dee166c01c800701f6193416483ef1d1634b478b43ef895e016480e80fb0b121e8c2cb823f047a389c79b9347009a0fbc7d585111d660f3c272887f1b8e22bc3e384b08b37018c23f88d0810b3a2c1208e76800f12bc02c901d01f61e9c3d1820d000e1e1c37b80851f66026c32686d71cca11142cd8fa70593196c31982c88b371e9454986852859021600384af01f618dc221859b1c5e017401a83cf110a4c143fd88ed0fb6095411f80851e7a3c7c8d8830d1d76059c77047db9f4e196c068459b895e110c34c8787000e016480e872901f60d8c1a892db1b2611fc2cd8e928f0f001c02c84af203a03ec0648fb308861d1e38a8d9a8c031c346cd459b81be0a1a003c059203a12bc2cd847d000e03ec36680c91f461c046d240c98f4e1e8c841400780b24074257859b08fa03ec3d387a50f46083437b86010c9a1b5c0038a9b2859001e257847d0136016480e87a70f46193436b826d000e03ec3a3844504ae09641208e4b1bf6391c0269347008619e40648e69044e)))) (q (q (ReplayFast.packedGroup 6 0x6841ff840d1c2a043a105d02f0413105c82141a18326037c1dc83bb246a068470c810e8343064c06f83b9077648d4a50810e83270ee41dd92350326043c0cd419f95ae1f34536410f877a0efc087419b87760ee40cd903320820ff4826419b87760ee40cd8409082a49720cdc3bb077249a4201928a83270eec1dc94a11c4106361dd83bf2991062e2dc945a821f17d42f8859e81bf037c1dd83b9021d053e20d8e24824f00a400f8017004a125424d8ac2821f043481784052061043620883ff207d037e20c80de820f0df477a40fb8b7e1d2a07cc1eb13c503d641488b909d1037e1dd83b9083e103492d40d189ca0f4a064c0f101d602861f590a88127183c30c86d2810b1314733940a80bb4164126900680b3142ca08850c809b09249234035a60e50dc2dd8202800b16ec7d0400180b2001401a800120f60d641af804d01423dfa026c059000a064c01ac03500023cac17b8653009a16242cb850d0a69016614c8000806b0004795835106be13f400280011e560bdc0428f8b00ba41ec02c86791f1e18c439987a707721e9432993691f0e195416b80fb0dfe00d4341408580ba000483d80590f4e0ee43d2865326d23cac17b865505ae014407d8ead0a6a134c0428fb31f7a18bc3d5870b0d064dcc2ff40858002475421b80511d5a017483d80590cf2195442e826d01f61ef4199870b0c5e4f64477868280bb000483d80590cde00143a44059800a000442e846700b21e547bf4059800a000442e84671bfd00d647693710e9a134c29a4005800241ec795885d00a20d8c1a8835f00b2017433f8085000a4e6427f91d50606069c045806b00de01c4a0082c90f1a19f2002c001000a021402e867f006a3caa002c08500b2000432985890b2e4d1c00240858a6a000202ec05900ba000483d8f2b10ba01441ac835f23aa14d404280931ed20286335866f063d024e249836306a2024c093868d011601ac03794011eca3b1411e8ec881270d441af87670605021624980010a6a475402c805d1e56194c42e805106c60d442c883590b2e4d1c026890b27be069c045806b00de500415181e1059228dc78b8f691db63a2c5a18fa680bb00041e081a080b3000402c805d010a4ffc000907b1ed219bc11f8f0a810b096402ec00100b2194c10693791c35016602e87a700020ee43d2865300b24da483d86790cde09647d387bd1f5d01763d3800107721e94329805926d241ec33c8e2f0f7a38da02cc0fb000241ec02c808500ba19a497d405d80ba000483d865501f608fc78f847d07da222c45791e509b102161b183591c1e389c33482a51c5e11f41488cec80b309648a940318062217202ac47f08fa3a4a01ac7670f4100c605b91d4800f01344854005809a1432000c001274200140008a0304b24bea000c001000e3da412c8004800f00140008f41006a001c249901d01f6083432380311eda18dc22183cf10fe23ec02c826d010a01547b840858df64faa02cc0011e82001c0188f6d0886001401a80fb0c6e0f3c43d864707621e9c3d2820d2686434c00b862b0cde043c7858f7504860bdc7964005800e124c80e800101f60d8c1a8820d000a191c5018f411c364b6c0188f6d050e110c02a8f711b26037c02d40558f4e1e943348a930c5500c60008a031e82191c0038493203a03ec3d387a5041a026c07c8e531ee21114549862b0cd61ef47bb40058002001470d80011ed2062c00080fb000e3d047b480311eda01547298493203a01647b8872901be1b3402dc4831d05016600080071ed200c42498d2d0e5e0b2202ac6330b3211ec0c58f711a5a3a0a018c0011e8218cc0038493203a03ec04d80c900b6394c37b826d007211141f4887f260a200447686391d06062c6968f710cae1a0a002c20d000a00c402a8e2b0c9a1d0c8a94055812601540a780930142016402a87a71f6619cc319800707d24c1447691b900e203ec341865d010a3c6a02ac3bb0f4e1e94106864d0e8618ac339805481430eec3d387a5041a3d447aa864d0ce618aa049c20d01263d4432687430ac9024e07d8657000e1c04319868311da4c141f4820d029e026c326874309610166038804322c500c600283bb000e124c80e80fb0f4e0d8c3d28359041a3e8c7a6809b0c9a39743a1862b088a3c5c3398fa7054a0a44675400581f600c400280591e9a039474580eb08f6397202cc071008601647aa91630aca08343d287a7077619cc31586511e923d64003870d0c5e03ec679830d061e3b347ae86590e66147c464405980860d641af805900e221cc0459391034e0c8202cc05900e2021610687430ca219ec986910d0b22165c186860280b3001c221870d0d320eec249901d01f61e9c3d285890b2e083402a86730c5619441208f2300b23c4c28484dd0e5e371202ccf2300e216242cb886f1d3a144448c405584823c7a002c0310776001c07d87a70f4a08347138e2f1c2e18bc38686730762110c31586511c66015406888ed11d64c149f082950c6a0f2c0028e230d4a182c8a9867300fa4c3428a85390eea38da02ace270cba19647078e37061e3832018c0070062385c22183b11c4e195c31786fb0db61a641dd8493203a03ec1b183590f460d7c2cb80a10b321ca467d8dfb1ba20a940248e0d061a0c3c0498055020e38dc71982f50d361d1469d4031800e1bec36d86990926) (q (ReplayFast.packedGroup 6 0x7361be92aa834307ec0454127803e005c258808b039a12c44ba8127135e044452983ef03420eec1dc8767067e2ab427e8480839b12c44ba8127135e0444529810907de11ec25741278a9616642e48b0b06de2b542cc85890b063af421685c7155a049c2e18ae7078612c44ba811514a6172458585a1034219fc30e801f002e00940f181cd13c606bc2ee842f09b61a648af82331466022c06e80c706ad136e227889b1142218c49684da885f188c30a83bb077210bc36b926124da103c07890368b3312c44ba81090c4618541dc859915ce045452983870aca07440778ac701662ab41e18ad5196a049c21786d724d916660fa84af02120efc1dc85978ebe14420d0c1a10962007c00b808a8b2717740d784bf131252da2b2c5c7016a07422a5c1f5150106860d084768a730ee41df93548a0f172407784ff871e074226fc5c901de0742224c1f5135d068628384b112ea11243c784fd09be068227ec4b112ea042427f41a18f2a1e3c1dc902d0342407a224c507077213f481a8449204e1e4c83381a189ca2b9c2b58aad03422bd2224c4b112ea0424684832f1502294c1be81f5089226bc3b383ee8a0f12c44ba83bb08ee141c26f90428a0f12c44ba810907761e3c3ca84fd204213fe684832f1502137452944fd896225d426fc083155913761be844889b3171476344b183f611dc08481a503e226bc2ba8ae7022e12c452943038ec20e2418144b1895212be7788b0a89531d84243c389284d1206a59840f083648aa23dc3b9077e1db42e0851088ef021455644678f4606c42e492ea88930b2c19a8302887b0e7c18e442f96161a8c50a43ef95ce044c4ba43ed957e044c4b043eb83f629821f4c5c7017a11da1e9c11329d50f4627281c0879f125c53643cb810a2982199c3bd07725122048c593012217e217ac7cd1365043e042810f04022982087c08505ea007c048810f0f461f2455b42f5810a0e5c3e48ab70b76210c17a85f914822a842f085e31552274419981f713350cce2d794dd03fa256a145c28b15961a8c50c428b8d3a1a7c502424f849a08d490f41958bc21512073c7c71519037e1d0935e810b005c00f80df011603b407383bb077207f40fd8189032a2a042ab855d14f6021453940ed81da039c12783bb07fe104414583ab2471093e073824f0517005c00f890301bd093e1d583bb0772093c202922a848b17842fc41bd81ca43aa0c6ca67078629ca076c0f101bd039e06f861d0c2a0eec00f80170116039c0008227068203b47b1923b211608f490a40ed81be03c400b801f01be022c0738615044e18741a080ed07fa00041dd83b9037a4914845823d243103b630a80170c3a000400f83b91e8e48bc845823d2419039e1dd80e723ae005c00f80df01160eec124833d2475039e30e861501ce063450080ec831b037c1dc818c81cf037c1dc80e7031b03c40c640e781ce185424080ed802e007c06f808b077203b41fe833d051503b60018249067a4912073c0df048a1cac076828501cd0a2e8e58249245d039e06f80e7051647cc8f89089219209dc2448a0885170a2c13a829584e642c2145c017003e037c04583bb14120f9ca618a0e848b0ee414580df0c3a1854344818d24a60912145c401049a472a122d1ef258e4b2413a86fd143106360c6926908024ab20c6c40707fa49d206fc0df031a092c122418d87720eec06f86150c3a0634a509235003e005c845828b080608fc90a428b877208fc9064245831a037c1dd83b9193e475a105c7cb0f9e2a1a0c6c0df083210341dc83bb01f6528491a801f002e08fc12592092172471a07dd489081a108c20c925e81bf0a543d480fb0dee037c30a8029002e0ee417a818d206609143918721286e1acc82d905d044e04e431b868b200e3f9413a86a711fe1fac10c824905c640943c8905e831b0a541dd83b901f6037c30a801704161c8c0c686b3044e1e4451282491c99082e1dd83b90416064e1ff840b206906360c9829505ea0a2c07d80df0e461ecc2c1818c85eb1d7c14c429583260a5458583b901f6037c19982f507fe102c81a87230e4240dc81c87ab0f7a40ec3c2903c8667064c14a8b0b01f6037c12287230e4253b482e87850f7a418217ac3bb077240bc20b90430e461c8482290470f561ef4824878520950a563e3829485930f9c536429581f6037c14a84b701be03ec122872320b60ee48198acd089a03bc7e242958776155c2b18aff298626020cdc37f2641037e06f819a807b00f440c424587760ee4a4541a187ce2b520c2c7cb0f8e2c3a07dc0fb07720eec30a861d052903ee07d81a103260eec311861d07fe06143af82450dda15747849046830b0b241dd83b901f606841ff841720861e140c983bf05ea0bdc2ae85630f962be457689790a92061498742f78c46187430a8627144e1f1458542f58c46187430a86270ab6155c4ba8a27161607ec9a642c981be064c25d429987720efc98440fb87720eec30e861501f60a56a47868920b1091657687cb15cd03ee30a83bb03420ffc82481930c460ee41df824501f614242e086cf208a1eac58787cb161509160d084dd03262bb457387d514e6068426e819304890a2e5718af50aa62b9a12dd3a907e10916573856303f625b2121c08d109906861dc86150c3a40cc1dd902f08161a2481a419387720eec91a819301be) (ReplayFast.packedGroup 6 0x1e3c04286a48e1b27fc54986a115611be612490228c5b062c39644e38b8e03b21c0c3630df1016e2038421205d015602d80551f0e1224743405b83160eec7b8805b1ec1052e0c583bb0fe6138c0a58f848533527c001418b870203b40fb838101da07f43868e430e8e0e0407684b303161b1414c874b22161d3c087876d0eea2a344c08af313d6395441289330ada18b23bac3b9077a16e423880990ade2094499810f0f92272c4a9839d0fce15b453d476d8ae6043a3a5c70d1c861d1c1c080ed09660a644ca87c913711d261258235049a405a3a3c7470e1b0e0438647478e8e299c3a48a6d092a29823a4c38101da390c25c810f07760ee42b685730e911d1e1c080ed021e1d3c3a3874b0ada15cc3e489eb159a26045798aff0b262b6a3a6c10f0be603843a6474f870207b4076474d803e00bc975835106c60004140474b870203b408785ef0be6390c00f8017004a1e8ca0992eb017e00ba3a3c38103fa03b239dc7890e5d180e8d1823f1ffd0fae25f81130556218a1c0ce430702180c2e8873b07d61f3c1e582f70f8e1d2c3a181f513721d1c30081cd14b51d1e30585630e8d1d2e72183810c06174439d83eb0f9e4b841e5460b8a9e0214550855f12b50f2e17b8029002e0ee4073895314ce0f2c2a783d3071e32d44dd8a3d14e604dc08a818d225d0f4e4a98995077e18045398a3d07a61aac04e89fa85ef0bdc0fa860a87d71cec301838107760ee40fd87cf07960fac2b88749831a0b2492d418d831a298239dc7c70f9e0e041b7873b25c22b323a3c3bf0b8d1cee1c087cf06de12843e392e1156d18de923922d080248e2301ce430e3e124c1c0860301ce50dc17b86b31f2218dc042854f027215c42e887cf132a28f43008952827318dc07381390f9e0eec1dc899514ce29cc51e82c90786045c89646fb8abe0f4a31bc7cf14c1180e311861d0dea180c1c183a11f59180e72185c7010a153c38f84930702188c30e86f503ea1bec1e8c7c70c062b344dc8a1d0ba253a442543819c8612dc1c08e430532039c39d801f002e0ef41dc85c7010a153c31b89b90ba216a40fd87430116020c32b85ed20621c743c788d91cf211cc82a882715e602641e846379c860a6407381fb1c860a642e380850e76007c00b87430116020c32b871d0f1e41443d590548b8f1f1c55b43e98ba218021c0ce430532039c39d86230c3a0ef41dc83e90c6e171c9fd847107021bd23a1c7c713010e061c08ef5013603ac00186571482085c4ff40e78f9e039a39dce430f8e124c14c8ab709362b6a224c3bd07721122353c6230c2a1a9c369428b85162c3c50e86a115991c3610080ec8e03030404c80f28dff03bc14046fb84c60dfc07782868df3000414146cf86ee09dc0e246cd8d42233a353c5c50da11a963e58ab08893171c224469b82e64402341c5a90c0119ee1b68bbc8cbb32d410145fd867617f232dd4e91e690b2653d82c914c1195e1dd83b90cae514c2008659881e40c232bc3bb0772496c0a7928c8c6f0ef41dc87210e3a4fea23bce550226397a1dfc029002e0ee41df85c10ebe11da31ac8a111b918ce0728217001518c61f3848a8c5b2604a5b8afe8c4f157c2f688a71ca90fae2ba808507d50136126804c8c43291c4fa884b131d182e2d385a5151a0ccc53346078bfe1d62301c5a70b4a2b32300c5ed114e133a2ffd3190bd917f67ca92aa8b330ee41df85bf0a2113f61cc94dc879f0f3c55c849b15250fbe1be833f075d0f3e2508497153505fe088817e86df0f3c53342f78b5216944cf41278ece15d448840f98d8250da076c0f907de26bc00b8029004a007c17b836f06662b0c07683b9077e08cc50a80bf013a2ab409385c108ef21e40988510824f049c014801707722b9c09983c320ed08ce1c686c30f6903e61f78477135e03e454080ed12ea0dbc1948761027208ca26fc38d280511de1f789af024e03e4540836d002e00a4012801f05ee0dbc1998ac30b66070c414854101da25d43af84fd15cd0fbe1f78a5301da25d40fa8a81065a0dbc42d838f0b92049c1dd859909be074407084770f261e3c892912321760f34894459987de03b41b78017071e00a44dd813687df32d41b74333896e0a662e2833281db0dbc17b8029003e005c012829914a632d41c486ab10f226bc6558a1515ce03e42d78ac31502212c45d80ec853311dc0f8836f05321d7c573857115ea12fc2a7874105ae049c4d7813907de162679a854b917613aa14cc36f0a962b9c2ba82988a970dbc42d89af06e6049c16b813907de070c41488b901f22a04076c36f05ee049c1de83b9155a03b42a7857115ea12fc27483c3158e1b0425b862089fb049c55684db8ac212be041818286df0dbc2574481890252c481344a9a96e051476143e9877a0ee436283e8889302d4238436f81f2112217bc36f135e0bdc1c781f5150232d44dd84a889631264a1a44a983e20e3c2e48b050052005c09b81d101660afc50a442f816a27021f7c3b9077e16cc2d78ac715ce15d4987436f960a03e43e68a80827300a400b83b9077e04e4098875f0b823e221abc1d905734f1479a4233865a12a452940f9867603e45858383154503e656a82331466049c718882512661d6407c4233874207ec0f5897513c6177c1ce833b039a294c09383af06960e0c58585b529be537409e82b915e9))) (q (ReplayFast.packedGroup 6 0x7dc2dd8883149607f42f085f904220834237838d0dfd11be4a5898b022616bc4f9846f1052150426d8a3e8da716ec31286170f66506c25c84b50da5220e3af8e80910307f44a5487f8b763e443af85730a1e1434756939690e700540138213041a0c0417f8767026521860d887a3071e4bc242fd2e3063d21364be8a57065a2a22420c4992811206640c8ff522de05cc87f481990323f8c0b69124903305a40b39022902f0aa430a82a29027064c81740d985523bbc06c48039f0238c2400c12723aa33c23fdc2cb26f91fce2e985a90ac618023f5c8330fc7209c72c47878f0e20923edc5ab1d191f6619687ac84fb512c13e87e68f7f098c3df47c184c64c443dfc2a325de023c14047b98b7617842fc8f910ebe4b7c0c5804f1d591eb61ca8ec303b1152e2a581c28f0f24cc3ac4775a9a61d622c4c5af022e1622296c1450a5909f645c883484f709ec13e83668edb2e2c3e48b608ec716dc9d685f90b1a525c286474f8efe054c71440a384ee028a3a6c3890ec23c523a5c61906720b2c30d860f0b8d1d1e42e92d908e51d0e1c68e91264a4c1c35b836e827719c4983869102751c9603b932a8e1b1a44339836e82a317848e4414d829a054405542f18ba60bc42f646f990c2149c44146d7809611b41f1864f0f75005e00b93f08d7b005c4fe46a7802e1d8a352c0171db1195e00b87b88c5b005c76f40d9802e0362315c017123d188e00b8a988c43005c67b461d802e205a30ac0172921182e00b942c8b8f005c4844599802e239a29cc01711f9142600b946089c7005c989447b802e51aa233c01728ad116600b86bc87a7005ca2a43d1802e4c521e5c01728550efe00b8da0877b005c42043bb802e4da21dcc01708b104ee00b813a86df005c315402b802e00aa199d3290c3210d217ad32f001e22c2166c2cd21e611fc94d42cd88fa120c87342c986724ce2105c04507b9071e4788320838300040e08e130492382a0e0c00104960954776419f846a092c707418d831a1b9436e8d10831b340436f8dda831713142b485088297044c0e04047802e0e8c13182cb033a036c0db94cf008e00ac9e58f6682730dec04e81c6821f0d6c1a682fe81db24d400140ab802e02ac16640e785760b04658408f802e1934a484057802e015c017408580264e22014c029010a42a4221909e810b111c226926880534abc858844524ed009606b8202803f0cdc8684017803e03b43e78016803f007c2bb810e802f007c0478a61010a005c2bb80ec802f023c530814b132a021400f83bb002e0ee401280e70052082c2b8857514ce063409c86ab13f602fc04e82c9213904e60478a61029600a400f80850aea15c409c414b83e2007a052c8b9113d00a6047820b0666039a00fc01f005207b40f183bf01d9015606b83a7262100a600f80290ad6007c047810f01da080c29c81cb1376039a014c01f011e01542b9802880ab023c087802981da080c2f38028803f007c0768055011e1f3c536405580aa02940cf801f096e03b42e794150926182c2f688d9113a1f3c07694150c16124c2e7808f031a299c216844f07a61a64a1b40a5803e03b43e7819f00aa0ccc00f80ed0b9e023c1b783ca80ab007c04780e701d900a623380e6803f067c0c586230c2a0ef41dc810f0be617dc2f7801f25d61e8c014805501c21cac3a684710dad01560c580548053023c1e88a6c803f043c2f985ef0bee00a400b81f70266067c37b83bb003e0ee401282f5014a052c4d183d112ca2b3c0898333282639b47528ea31d5202fc2cd8e3c87a31f2456d42f58052005c099808f0776254c539899514da044c2718ea508fa3aa20cfc029002e11ec08781f70be617dc2f7813307a2067c17a859902261f3457645998f9a25e20cfc08f0776138c2cc92eb1d4a067c7544599811e0eec7558ea7033f11f40cf44e38316138a1e8c029002e04cc047818b12a629cc4ca83d10226138e75c8ebb25d511ee047820b01d911be08994a887db0e9c9c943bf811e0efc07343d1811e2a1c36e8a6c879f0e7c1e7408f811e0bde1bf92aa830b04240e1408f83ea023c249820101da061425b82f709c602142a783d085ef11bc10080ed011e06142e883a9096e0bdc0fa81fb092611ec2f688d9104e22741f6894713fe28245028601085a27d443c8a0d0d660f0c9d9447b840203b40fd91e90c150fb61bb884b0386258408483ed022211ec310446f840203b40fa87c725c226e2224c3771ca9061610080ed25c206121e7c33520dd0a2e1ce87e6834f2a54124824d046a4812047c1a7011e2ac410087cb01d9023e04781a7040203b414585c503090a2e04781a7079e0a2c04286230c2a0ef41dc846f0da20e0c4f8428b8516195a1e7c08f034e03ac1de83b908e21a9c239428b840203b424d84a715ad069e047820101da062c30a8029003e005ca6c81a7010a0a2c0fd872d0e861e3c3ca82250116539c04181310b32112424d83ce88931be400143cf959e268c56d8fed14910a2e224808e834f0804076808f29b2171a047c20101da0f3c0c5861d0c2a023c0d3872b0d11069e311861525c21b5a047c6230c2a023c31686d2811f069c0c583bb07724a3c95f926d256e1004316808e834f0a2c0c586990e4a1c3432b80850c2a007c00b82250006022c0d3804c85171a640c5872b0d320804076828b28de) (q (ReplayFast.packedGroup 6 0x1bfa31fc5c1110505462b48150831716dc0c542198c7e0862311c3550c45238e000915687030d441c042f380023ba20e5c0011c15065e0cb82f3039604d2185c3a30615171e1d185c68c5b0e8c31648df835e4fba144d3d50511188619c862085db0004176484586822112311c3630c452346169873e91930e1c2b24891871a2242463c0b7196522fe3d190868857037c07082808123024421548af841e0834453c603046a092c80748918d86524a447ca6f0aba2972442c7cf0f962a0a440c3a3064d21ce38f82a6802f210c00b485f867a3cfa426c36d0b66070a3d6c3a51d09009e3d681fd004e005c4398349041e084c3bf831e8fb350fc2fc47ad8672005a3b8c4bf0b11009e0fe8017041e00740138213067221cc1a4831d03da058a3a8c82510951b4e2f085468a3f17147d444ff8bc215a42fc4211841e08441d3845c89a31f1c54441bf8b9213fa0d0c39f067606841a883ae834306fc00a801d034106fe0df820f0422084c106948506cd117606b82a2887b46ac12091ee875b46fc1399098837f0eb40fd81eb037d02463e4809088572a243e28a82837f083c00e802704260e7c42f820f042610f2048c7cd1619005e00b81fd03ee080404881bf012210ac08884d1147110ae048851e85bf12e42fc401783fa080404881bf03fa07dc10081ed05be009c00a8131085626942b9801708ba26a42ad8996885707f40fb820103da0b7c0138015026202442158a8914de271c7188825126615cc00b828b14ed10ae0f6842b0f92279a215c1ed03fa007401387c915de15cc00b8afb02c60514880855b1565005e2db86250c3e185c31485e1098a17e428584b5002d0b7e16f8091004e0054098842b0a3f26443e489b4885710ac51c809109a31f2452b442b81223cd4414854108561d1442684db156510ae30b86290122134c3b8820f223e083411a911485bf02440dfc97d0f92253a048c61f0c2e005400e80270122153c2bb85730ada04dc9fe930d037e147c16f894b03ee17dc49e81170116074a16fc0910a9e15dc2b9856d037e147c00e861f261a185c00a93fd004e04dc16f808103ee17dc36981d285bf153c28f801d0c3e4c3430b801527fa18a401384d1026e16ec3d1820d03ee17bc2fb820103da1b4c0e980eb01ca002c017859f085611740d685af05be293c51c89c3097e39642ec80ce85bf16bc1b98f3508ee20a419682df1172512c53b445d931626a44c8845d13051b4e08981151315147e51f8957154a045410081ed14ba273422ec32d0951074e0e9845d226e1054896445d8806102489741d39fc23f7c1fe8fe2837f02442b9856d0aee06fc0f689d8837f2b7c52589690a9e17640a281f70402269453781110fb102460fb845d002a009c0fe81311102223c3d68373012225a4088820114de074c04c81bf104a24cca5b80ef0da5074e44789690a3e223c0e9451f872a16ec2fc85e115be53743a885b310fe2aea0e9c4b90ea102460e980910ac215541b98e55104a24cc36980e9152e1d6428f8a208da716ec2fc85e115a220543ac80c1145a147e1d194668123074c2dd801d012216bc08b861f04023cd44a7882510520e54499882d11721b4c2fc85cb0bc207640ed896f261a258c28e851f226e120c3e146d38b761e8c31280230be21b4c25a8741086a25744ab859f078612f427741d383a616bc08b85bb0c3e00741008f35129e20944148395126622e444285f92282172c2f081db12c64c3423f9138910b1b4c25a874112ba3ed44ab41d38b76007404887a30c4a008c10081d30bc217e436984b50e8210d4471858883a7045c107911b041a443c1b981d3003a009c0b19101028a29dc19688848f5b009c00a81fd0262223c440845d0f5a2692447c5bb11211eb649e820113220cb42dd861f0c2e005400e84d3022a223c89387ad0bf21b4c25a80f10f220f8c4cb932901f63f923d6c5cb0bc21eb40a289a8911f15844cb4881910207b44c14881804e00540fe813108ba07b444083730b762504088888f13b222463af850d0da64e5a447c5bb003a02444a087a30c4a008c2d78e55105222e444785e10bf212d421a89d3139a167c2b083c3097a13a2447c941041e08344ee8555221e446c442c23908ed22060f68941065a08044e3487f8b76203425986c12845214e5f3885323ad1d463e68ae88dff054c43e445d88ba1bfc194820f04261dfc18f8cff1386117437f81f706520d241c98885104a24cc107887d027a1d4237fc6ff14961174194820f003a009c52781ed138621fc43081f30726252c0b1942f0a5921fe4c586ff1496117419489c310fe22144128933073a1f9c440488593161bfc52587a30422084c4428367111e0e7c51c488f9cb22202442c5bb003a024243fc34906d20e0c51c839510fe20cc4138e55110121fe2ec820f042632740ec46ff802a009ca27887f03fa04c2237c42d238511760fe85bb002a009c22e85f90b1a11bc525875f289e4dd2237c1ed138611bc52785d903fa252c0a2839d03b220d42a08027003a058c107820d0aaa45a48ae8239030111760f689c303fa252c2378a4f028a1764013801d02c606bc2dd87a3002a18a424986d30be21d7c525813709a212fc2aa91011daa044c2cf898b08560e3ca1b81d10d32117404c9445148511be0fe85bb002a009c2f085f90da611bc3af813688df) (ReplayFast.packedGroup 6 0xfcc995860f001e0f7a466c3df0315221644285610ab62b82442c96b0aa625c23a8c8ff119a1d444428437120f16dc2fc858d0ebe3e449d693510a1923fe0f68493119a1d443e683b7076a12e44f281af0bbe26eca278f91071a26c434c8a170b6602748e148cd83fa07b446688ff092a1f2456c48ff927a23fc44d8825120e0ec41da844f08a21a6404c81f7128606b40d78984927b177c49e4943876e0ed43f0883312861f244f44943902a1f244db897f15b2212c45680c7143629648af8a3491ff241c1db83b512de23fa483c5b30b6207dc4db48ff876e0ed44f489d70b62176c0fb8863035a2612466c7c915691d460f68397120e1d444ed85df035e0edc1da81f703fa269c4b585b310c62334412816b10991d460fb81fd1286177c3a889990ac223fa4a1c9cf0ac2250a3a8c36d035a16ac3e683b7076a218c4128e5512b21d443e48964920f1f3448381f703fa25e2483c90713b625f42ef81af076e0ed42d98863104a212c50594130f922bc2483c1f70b560edc1d883b512c206bc2ef8863116a139c3a084e90fc220cc4128397110a1f340fe89070f9225d2483c3a912a6241c08a898d0efe0ce43cd496183fa25824c3c9ab12da24fa4b0c98512c2250a4c1c1fd03da25dc4b689e4930325fc57e896d13d125f60fb89a692f325e44d8496f835e25a62ef886292c746942744885910a1f244b1856d12de07b44b4496f876e0ed40d685b3109620940f688630bae277a4b1c5730aee153c3e6896312de25e4a0981ed137925e64bb895315d5258e0fb896292df1f344b789b103ce27924b7d413137a079c4c348858bbe1f2444285730a9e25bc4b6856d15c122160d7854f0f9a0ec41db83b50b56218c41288b509ce1d042bb856d12ea25b44428afc92eb25dc4bf941310b62514425893e92df15dc4b540a5889e0294273496d8bb220149a594b692d307dc4c2496595e225fc2b08963936e2bc44a9897e92c3254c4ed495d8f9a2b224adcec7138a0edc36094db0f66276c4abc7410b1125562dd85f892a70ec41db894f8b5e044c07a8e58929707b44e4493d8bb6275a0f7c1ef03f22612460c5df073a1f9c2aa88c0920f1f9c53c8e5913551d461db83b511fe25dc2d9941310c61d444a248ff83ee07f449f48cd835e0edc1da858110760762460c8350fda2012457c1fd12a107ce0f981ff13252266460883b051522463e68af6911f07e44d548858a9e0ec41db84e709d21d04089885b135521869ce8898900b0edc1d981450a5513b6276857b09e110f60e491df026d093e127843c8f8319bc011404984c60d2c168828325de012400e42df8ada0b7a3a5c42d11bd1d0e1318f248e1b1ad401146a7871602cc97746a580ee4cea32bc7cf18e114fe038853e88cb11949ea462d8d8a4c0a312c7cb0f8a36da310c0d7054d187e30f8621162a045c5b64621822204545f4461f97922d3c0898d2e802b005449e461d802a241a30bc0150f8106d600a81b4829b00540a6460b802a1c3209dc0150275171e00a87428b3300543a54047802a011a055c015015514e600a8f988a13005435344e3802a1a9223dc0150cad119e00a862c88b3005431043e1802a18721e9c0150c150f4600a85c6879700542cc43b9802a14e21b7c0150a1109ee00a84e28427005423d4211802a119a107c01508b1083600a83d2834300541e84091802a0f2a015c0151199009e00a83b8804700541b7401d802a00aa00bc27b0449005600a81a1012100560118015003a022c0d1802711220684402801714fa0f8400e8023002a022c30f888f0c2e4ff453789f70426189451c821714ba083c10691ab239608f41e191bb0422298a30fc617002a1d7ca6d857526b10f861f080228423171436084b70e5e1e443d940238046009c44881a1002e218440282af143e08441d1861e900b009c448801705762182011c027112207f443082bb0046009c44881a1041e084c1068a7d0c4a28e410b8885047a08fc12088af100a4022442c20f041a3ff412a8259115e46b4402c795111e5012011c027112221e401181f103fa2184a6d880490c306844fb87cf142120160d0820f041a0aec51c894b042e3f0411f907e8047009c44880150046536ca2780be8e9b093488e40278342009a268c23d04923ff2013c02709a10f8600a801d07c118a640288fe804f07dc013461f90c2080a048c61f002e0242312c3410e99187e312861f0c2e18a44428a7d0f9a289a4a5c9f71322027453149478bc215b440644d189a22c1a4a0c4c50ad2151a268c7cf09a124f635385c307a23a0249ac72d0d221cba16fc5e105bd247e07b805f0fad0c9602f808d06492466168944080fb01f444148e580a2239248bc7670f3524463bc82d3064124262d7811709d5241e2e0875f1f221aec35787b70f2e0d2c34292e706dd240e2d8842d0b0123f61c7949c91f7190c32087b291f3010c9c24007a68e001a0dac1b50796533a478c7cf0f8e2da2477cf2b08e5013602680028f830e8c13182a3045e1e8c1c687c1079606d47ad47c1871a1e8c1d18263299e4cfc3e048eda24e059c81248eb87460d6c16988168c5b0ce4316427b800209ea0a5c5af029504e62d9813881a300ec0684193881a064a086c4190219053e209814e86270d4c18948e780024772472c0012185220e00090b889ff16dc27f46ff867a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25da260c1f3019e16a41da83b70ba206b4431889b1e6a09148f483b129b220142f584c10abe218422786990d6607ec4a6486192be22445224805a9b207cc06785a9076a0edc2e881ad10c622d41d886d709ce044c3a08233100a07ec4af480583e6212c0fd8944848b224c0f980cf0b5206b41db83b50ba21f1c430886315162094402893914e2091447e493983e61704a6d84df14ca212c4fc48fd83e6033c2d483b5076e06b443188b5104a0ec436b8f3509ce04240898a3b0e8225441c48341284d20160f980cf0b520ed41db81ad10c6209447e8a71100a1b5c79a8113147622444a848fd83e6033c2d488790c7e28ec08494d0900b033c0f98a71100a3cd44488a3a91831e6434388d1004522be28487990d0e3d3c01148a985a652ea449c7cf019d22462b88e2d0d661d841a0821110e31dec3cd44c1819e13045708557153d130606785510aba2a9a243cf910ad607e630e86bb0d5e07963bd87770045033e26081e5019e29fc0f981ad07620edc1da87c90f9a2c2458181f9158a16cc4318825113622d42438a510d661aac34c8a13013a115a243c1f30b6607942438a1309be08cc2e0874110e22b92243c1f30b6607941d883b5013a4e6c22b8ae5066b1a647c841f983ca033c53f87cd16061f2458484c103e606b41db83b529b617143608ae51d8e1ecc2d78a510e82218c44840cf83ca121c0f281f3035a0edc1da8ad30bb6033c56285b303f21604412883b03d627843ac88ad1462041c52840cf83ca2b4c2ed81f3035a0edc1da80cf02120444528837d11262c242da81f90b0207ac412883b13c215bc40a87c50eb202640608b03146218b425b833505963c0c079489383ca224a067c1e515a6176c0678b09112753644498b02819f07cc0d683b7076a033a449c1e525c21f1458444c183ca224a0fcc1e5098207e2448c8b510e1223e25b8c1c8f771b243dd487183e60ec41db811709dd121e0fd897283f307ac4f041f383ca121c0f98ae503f221c44b98561155521c624381e503e226b2260c1af076e0ed44b441f383ca121c4d684c103e51a062f2836f03c1130624381e511220794243944f1359121e243868103f6121c49f848703f2157c4d387cf0f8e1302430c7cf115d121e24381f903e207d43e7880594e2157c4a844878f8e513c3e7888e848b29e42a88a7083f320143e3887103ea20140fc88050f9e22a42438109100a1744438944f14e21b5c0d78244890f20142438861115f1f2c542448790e220142e883b1289e32d407c84870f9e25445388a3b022a3a8436b48a983e221c2430c7cf100b21c40f281f514fe2244a2781e503ea29fc0f189e10bbe06bc1d883b7076a2b943e48b090f9a216c581874101f2201443048938bb62b4a448c7c91611223e0fa8a8a90e307944d6868103ca26b43e389b70f9626c4a6c899d23d250e44d381fb127e21c40d7889090e326840f289ad092e173c1d883b7076a21c436b88a1022a113c4c686990d6520160f2880515ca16ac56248058b46169455e46d787620edc1da85a312c51a063e789928983264c8f489b6890f0e3c2e486d7037e013c26083e30c9623f2213c045283d0ece19c8486848b078c4e441f98f9e2a2a0f9c1f514fd079610081e483df22dc27641e5848a22bc0f28427048a29e452f855307620edc0f78993035a16bc08984e9116a0edc1da85d710c507be0f28427048a29e40f388c1139107964498427048a0edc1d981e514be29e44c985d703ce07cc4e48951073a05142ad89790fcd079644981ef03fe0e74447889303ca1a04213814503b220d43f6880503f2255a447c893084e223a0f2c4270bae177c4d581e513bd224e100824514e2252c0d68427048a29e42eb83b5076e22a453285b30fc220cc1ce88929153109c1228a790bae15cc52f83b3076a07b44e4839d12822a2c3af94db150a29ac36e849d091622a43f7883b12721f9c3e189510ee60cf43cd4941873a109c1228a790bae06b41db83b50b6a1f8441988938fce22ba340c1f9127d109e2b682450402297c1db83b512ba29940fe8951084e124c2518a8503ee07b44c98941139216cc2ef8863104a212c4fc94131516206c27f8a70884f0804122895d14ca07f44a88a5f07620edc1d983b503ee07b44c989c9035a16cc2ef87e11126020c21284270ac21a045388a850b6e0b7a4aec5b90bc2256e25a85f892b305ac7ef49538862008a067ce310b6a033a4a0c1ad035e264c448c1eb130922164bc81d88ea317844a0424583fa22144ae81f70ea207b4122889113aa26744b68953158213fc55e4891848a25740fb85b912b222444ad85e10ada17e24adc96d15c2254c4c3489192b209144ae84ff12da1f2457e94db112125662dc824503da07dc4c2895913be1f344c1895b0f9226024acc1ed0b722582122c75112b209124b0c2df0f9a27924acc5b70b722a442b08abc848b25742a782450a9e25743a889610f9225644be896f12c925f636094db16d621fca5e94e292b32bf42ad8ab492af26ac2ad8998910b1d444ac895f0b72255c3e6897705be2214a6d87c912fd25e69a5852a92af1d444af81f7127e0edc3e689770f9225fc36094db108609744b58957129925d639589718ea60f2a4b7c55b112125963e68aae92c32a442ad8ac092bb1d4425a84b912b9250e97b9469077524f6084884c91ff) (ReplayFast.packedGroup 6 0xe1402340978f9e025c275c3e91ad2126c6ad43e98942125c6ae43c98222537a1e3c497139d0b1e24b84a51af5050e0a18d71092e35ea0a1c49f094a35a2061cb5d092e2d7a04bc7cf0186025c66e8b3f184a1ccc2e985a50f96339c2438ce10abe17b446c8827113a22dc1f48bbb10b650dc3a086990fb6336a061c7cf012e030c4b289cf09822672061c09713a20f242e980c3139a121ca438d6b0abe17b446b89330eb235a2061c097079227443e587e50b920e3c42d94371d8e26ec3a08699098216941cc85d3035e35ec5348d1f1aea084c65681150abe195464782f10bda09841b88143027e235c46c88e110ea24cc45b82c7102a13c427580c3078e15fc371868e8793025c4e88c3f0b4a17443e58c47090e31042af85ed11b2209c45b83c9187927465908b5d09822d7a3f2c097052d0fa64258f3507d10f262438c4107860f2461789d1022a216c3a084f087931aac65a8c16878f0f241e387e493ab32b410149d1973622b4617454d8b4a15321b3c84b115a31fa04bc7cf012e0d9c4e7c7c71af90d9e04b83670e651ea63e38be28e671f1c6744367812e27444ce83670df7158c31ec7c71acd18063e38d8486cf4f241b3409783c6274404b8bd71ad216a42e7863d090e35ac2af85ed0c02236468e88270d561124646463d939a025e4e885a5012e337c5dd85cf03f2121c670855f0df6180404e83e9999e1aac63841f98f96339a04bc5a513a2025c24381f917b62f642af836683f3121c2d283e903f2323c6ba85d10a9b027437d41f98a9a153c0fc94cc8a9b173c2d285ed0c022364413889d109631fc35988790d323244a0b83c319150fa62d289790d5653342a683e91a3d15362d283678b9e17b446b8e7311461b944e74097812e0ace3e58be0812f27442d283670b9e025c25d88cf0566027434c86fb1f22360a25dc7cb192d0d9e3e58d7a812f0e3437889d11376025c3e58990812f1b942e781ad0b4a17b430088d711b2227404b821b8f96349a04bc5a50f5238b43b08ec70d66252c2c285870d32505c465803901321dec451842d0b9e09b42d285e50bd20d9c24580c107ca15340ab84bb012e4b0c962821b10c61ccc00184d70c79274e0898d2093a3078c4788b1316ba2d7c59f87cb0dca2d9c4e8848716c107e60fc8f9093a3173c4e88b2b1096209445189cf1ce527463558b4d0cb62d6a4e7c0c106cd27363e58d7093971b7c6bd404984c601223d6c7ad02be51fc739410f808601040878dfc93931824187830d0a91271ea65800287c701141f143678b9e5022024c22f0092015c1b3478384621e0a024c2d304620122176c2ed050127160b691929387190479d49bd8b064e9a3c1c7830645142e02280410a1526e626589b89233056448c49b98f022342113c611044d18962f486250f8e36e24dbc7c71bc126d63e38dd090db183c43649b393624adc38192be93631bf438792b8935f1dfc35c49ad8e5a24d437a49ab8f8e33d24d4c7c716e9269e5a2855d168126968a0904d02ce464a1d8c13d0761268e143864d050119664598658934308bc0b0887c933f1e1c79a465b8b52157432d499d8f8e35ca4cdc7c71a51266621184172061265e2b182f0932b1f3c3e387cb1b2126466c1855f16cd0c0e3b089910605264e396872b0d0a0f4a4c8cf19269d24a62c28928931f1d9434387a09297252c359428987b6193c144498da09a08fc90c498b898a150c03d939e93130b2c3bf83a3067231ca37cc6630df1261e262856b28d926162d385a917c5260e2d485a317b526062b592fd12db15ac3bd896c92ff14d4142497d9abe2f5479a8d1a92f31b0c7c84977808a248a3ddc38d0eba1eea4b9d3a1243125be34a8fc28d9705840ac801c8d7b1d3c9d086fe8d73161486746598d961ae401143bd843a1af217cc79705f21e7a177c00105dd0dbea29814f0cb2496a04bc15d06de0ef404b496d898a14240f283d5240d054e265873e803f054c00f496b8d864bba4b4c3a3117d25963e38c4892c31f1c592495f8f8e1f2c63749578f8e1f2c5cb41378036003c09b443d8362098c21e8101117d25463e58de4910308c4440494d9f223cbc35a83b88e870e344dd4635871a1b0c3a1823288a716942ae83c30bda18d422942d185a200724a5c6c90d6e008a4a2c7cf0f9636224a0c373038911461e1845089df1d0427747e58fba1f9248fc7cb181522ce3d2933e819f033c48f4325819e0c92306c0cf0c191fa606787e88faf033c3eb47e5819e22ca3eec0cf0fc90e0606787dc84cb099427140db8222044c6a340d98b5a1d1485a40bb874e06cc362838504c623dc8af8307070202ec1e580db01b124fe08994de927316d445648fd817a32ca449c7cb198921862d48c0c900b4f1426746e18f961f1c6f9404987a6012236bc5dd0dc2031c3ac931f108113761978217238113062e88497079f10b41dbc759018e1b949fc43b5871a13841ed93d50c9e1ed21d8c77f079d091624985ec83e71d9c26e40cf8762033c12287c703f60ed441780cf03e625fc26781cd14b10ec61d8882f076b07cc06785a9035a0edc1da85d10b010ec612291e903e6033c2d483b10f962baca6c8abd1096282c3558a4d115a07ec4b543b183e63cd412280cf0b5206b41d883b7076a17443e588631136130452a86b31d8e1a642e28ac9089e17ac36b81fb0226)) (q (ReplayFast.packedGroup 6 0x1f1c6c546e3802a2684371855904661aac3a084df0b821b0ca1b82f7113a232e6178b9b0ee2310244ec5a5028a0e7414589971066209c4be46e38d8650dc26f85c10d5604d430685d10b4a17a406d83b50af21b8c8a59131134e110c44e88ca8dc726c437149a78b4a452c89884430bd9268600a85a50f8e26844d3855903ea25940a289d7873a0f1c17849a783ea362a4d0c5e905ee080a4bdc49712f52646a7d8dec81b7036c5e681151801227646b88d91266209c44e497b894a376a44ec97b0eb222724c4d0c717b525ee5fc88ad1a7d25be134824484cb099427d49178672245a1d9c761076510fe45b88270ab2169425f81130296517c21f84e892d747a46a549618ab23e92465ccd30d062efa44ecb9f115a30d2402c4971aed1fa66718731898235da30ec3070795141e7c8861d02b31aec35783b8812f1e7c190831f0d0a2c9a00ac0150a0e025c3e78b5c808f11641b28046812f1f3c2838015012e267439889e9139904a63bf83a303620e1c19c8599059638b44f089a11dba008c0ac84671d6a04a400e830104d20bba39ac269069a170c0e889e701aa0682398c7cf012e00542838bd7139a26742d4860d090e17446468d6b0abe112437dc82711b213ac2f646f9915a3472283c0150a0e1f1c9708b7c8a0f07ac0fa8097002a041c3e392e117ee31642fe8d3d100a3c42261c8ad089234da21ec96b17590b1e3e782c6878b1f2c3e78b6684271f3c3e38c98802b025c00a81ef81ae39ca062c6a11b21030e4b7843d0869005600a80c3018a03f63e78b20818b030c00a8097074225841c18fac818700543e787cb0186255c9708b6681871f3c2e98015012e1cd406288f11656030c2438b61012e169407e8b1310b6084c3a086eb0d0a1cb45ad94cd0a0e0f0c2f6810903de236207ec4870b4a212c41388d9299a17b2062c7c7018a125c9708b82818b4b842e987c7012e0e8408386fb0b4a07d437c85ed035e14544bd8b1d17060274425842d119e209441588630d3224cc45188a11e2220543b489a900be03f406080c509aa0ffc1e2848b0fd21b6c261872705521cc434288658d0e188a37dc1f5167647a437d46f991b2209c08386f910964b8458e46f996762c4459491e90df11cd617b860d11e11bee4eb8b108997132ca5d46f99e6a2cca25dc7cf09750d1e61086a318dd09161d1936c802b27944d385e9002a09144f1863b0ba60e3c4dd87cf1321091600a89e5134e025c37c87cf0ba6025c2d28347289e084c37586850e5a533412243478ba6169437d826f878e17b200ac9e5134e236400a89e30f9e17a431d943710b61d4c3ae8741071e26ec2e48ec70f4606c404b83a30172024c31582c50d3206bc44e8865073a1f2c6938d83192e35ec1b88115119609bc1a3401593ca269c04b80150df327a44b240158f9e025c4f489cf092e1dfc4f488d71266174c0d788db0a82228c41688d90b4a10b41ce8f1113121f8409e899b065e005436d848b0f860f9439a85490df2153c2b5808313d500564f4877f0746235c49988db0a821f1c78888151312359c09e80c11336158c156945d055208c4117826b065e020c00a89eb8306045430049e984261bac3428231054e03a439648bf874606c41c5826301664bbc4d188b307a60f2c64d443d84d60a9208fc12b023e0b4606980d5003902e605c838f0f460e8c0d880b3033a10f40df40b9874606c41318617117e02e406980d505a10126000804893cf0e8c153945d045e06824f2c9a7052d278e3e787cb188d25963e7896493231f2c2d28991058e17b24c4c9891e21278619c90d0808f0ce402349a783ea269a4efc7cb1825269e3e389df134e4b845d249a793be025c3e392e107420fbc61d8c5f092e269a4efc0970f8e0e744ef92e1074216943bf833b25560d2c190813d132e2fba4efd2e10b4a1f1c04b83a107de0bdc3bf833b25560d2c190813d1e2220cc41389ab915a212c64444ab851e406a04bc4ab012e26ac3e392e119f926ae04b92e1135527763e387cb1a3126ae04b84ab0f8e26ac0fa8bc4935717443e380970956169417b8c7d277e26ac4edc84b094253a2255c4ab012e07d447049d98d424eaa16dc3790d46212c04e8825105624c40a4885505b51fce25087f28aff125ca7444ab812e4b8404b81eb0f8e15fc5be8c5909561f1c6df849b1b3917f609e839f0efe17f2255c5d11b7e1d646ce89330ac612aa4cbc4a1132d15fe04b81f50afd275e5948b3313a22cb22bfc09725c215fa4d8c5630abe31342608d9e8aff15fc4d8809693a3128432d49b18f8e0bdc2e889b1174a317c611842d092e1b9404e884b104a20ac41388a31142236424587690bda0ffc62949b1873606bc2608cbb17fe09844258377104a24cc0a48f11058a04f41cf877f06760c824d3c5d10d06158c62948e191c24f924b5c8ad190123868f494389153212c5d248758d7e27ba32ac65505260a4486a476f8cea2c9a10fc76f025e087a3f2c69d0d42308a3edc0e921ad0d4e1c187610d661aac1f7833f06a63a7a371c9a70ac6157c677468f9842212c5d146658dba30a232ad21d051e43ba2bfc1eb012d005e326801680cb01942bf42fb8e2a26c2177c2fb05dd18ee4ca93488c6b0e344b5460d8d5618d2085c779115101f6085807c8b330e8c2cc40d18c7603422bfc6650c1913c62b987b8808f) (q (ReplayFast.packedGroup 6 0x177c58e85b3035a12e416f8b91170610b42c084bf0a4a148c28c876d0f8615cc36d848325160fdc15344d78ae6241a22bc741085a177422b89030782135c3b685732759225e3e48b7c902710b4402c49511bd1fce59d82b116951fa63f482f70fd22de44028b37172a1a8c2d881f516320274425882b11422dfc21687f308a9201697087e9821a1fa45b288050c1a1f245ca4805966e0aec5b247e9968e1fa45ca87c916c91fce24a8b708fd32de408687f316ca1fa43558cad12f22d5458c8b87035a3cd4412882f11462dfc5b8842d0dca176c3778495097e123c7c68b8c8fe704345b289d50fd30ac459b4597917e080a086c59725c20432258c5b30d4202744259381096104360868b930f9a2d92086c201021a1fa459c82bb16cd1fa63e68b5d16561a840fb8b130b66212c04e882b114212c45af46f98b665262086c6f9021a2d9c15a8b488df3165c1c685bb260e1a6400687b70e8207dc131810d16ce2c6c42189bb16ae2e241958f27058a25a2086c10d0f9a2d72367d26b255a1064827410d821a165a34ed4ad01f6204a086c10d056d1a3e5898b61022e2d32086c5bb0b8e0e344dd93070f6e19241318e450d1e1a74251810d01ca185a086c10d0ada1e3c1b786078ce60fdc15380d52655043638386070cde19a4336898d021a49ba303c7170e0e181c33992b88d3b1f345ad468f81d2185a303d4ad01f61c5c0c990428b934e8415342b7856e0b0459f45c1801e03722cbc597172a2de42d88b930d3a130c17b8b370b820274425882b114212c45bf45c183ea2c622cbc201098515360f68b208987130c3e287cd16d1130e5b387c9172d129619787f311590bbe1778bcb022a2fc2177c111022634da0bfc17f02860bbc21ec7cf13990bbe0f581f505de0e0c0bf8143087a1f2c4dd82f718ae2fd46e28cb1087f0a2c9e28448887b050c00a87cb1b910bbe0a1817f05dd10ee08481f285df1f2c4da417f88760bbc0bf944f0f9e4b84a4342ef82fe10ec65a817f03c605fc21d85c9071e1edc3a087cf02860bbca2792e11a3a30fc6b5839d09490bbe3e7817f02860054177443b8f9e05fc0a181f513390bbe0fa8d6c82ff1f3c0bf41c5904e1b3a0bfc143038a05fc0a182ef03d60d9c4ce43eb87d62092177c2ef0ab205fc0a181eb1a3a10ec414854117ae044419781830106356a21dc6f917ad0bbe0bf8143002a07ac6b6417f828607140bf82ef06cf1aac37142ef82fe050c0e6899c82ff050c0bf8c3f0f8e4b8462c417f82fe050c177836725c22f5a1b3c14302fe0bbc1ce828b29ba20cc68e882705ee47a4261843c85df0bbc3e38bf685df0e743e394dd1a7907162d488e117ad05fe00a81431ada1f1c9708dca82871f3c0a1414b865a05fa0a1c14303c60aaa0a1c7cb02960bbc0e285a5002a2f846c48c970b9a15640a1414b8f9615341c682ef038a00545f08d890ab217340d685a51376360c25f8113087e23642f683670296111421d89628287212c41388d90285153617781c513290fae45e8d0686cf20941f5882885df07ac1554143828617b2155c015038a0bbc155836710b61d041c785c90b4a1f2c0fa89e3051626ec76388331b06349c45b90c6894b045413e436783ea2512155c015038a0bbc3f485d10b2e15342e084a50b4a0aac4f18ba30d1e47a4412882907d6318a155c4a50b4a06bc1458833104e0aac8f4887906ce2f82155c8b7094a16943038c05097e1f841558109022a0ecc5e84607904e212c21f8cbe8a9b17444a28893070626ec4a8891f12f615322cbc1c50b2e0bdc4f14597802a071417787e90c0e12942cb838d05ee2f844dd828b1b0610fc41947f382223e023f4c5590abe25148f489508c0f17442cb85c18b82278c8f485a50f962e8c631843f277917062d283e9828a0fa22cbc2f712890bbe00a82ef0dc110963e38c1285df257c0a285590b4a0bbc24b83e9873a0bc2177c7cb136d09be24b8606838b07140f181c5002a07d41378cb507d22272137c01505de07140fa826f084a216ca2789e90e824f042ac85a5028a0e7414582f11066125c45b85971a3e431c1578ce08b2f31fc8638c90884b00540e281f504de0fa64b281450ab216944eb426f913a310c4f487e8838b0bbc00a83e903d60714371826e87d722e41f5426f84de005417783e903d607142e887f3084a125c5ec44258ab216942f688db0a82237444b88d7117a228c5e3832f084914a69a1872e884b2f545ec83e7010610b4245842503061ef41e083c3021214a45ed84bd0b82165a3f9c5590b4a1bec1b3426f802a0bbc1f481eb17ba324c425882711b2174440285a50bda158c6b041c58ba2169410987a9113a02741bb8559038a209c46c826e87d706b41f543e985de0fa414b46e387121d84359833905963a7a1f4d2e1002a1f1c2e883e9039a15642d287c70dc617b424b84a118be0a2c419882713562fba371c8d711b224cc413828b1152308a1f4cc69181a07346a987f31b650bbe37185a5002a0bbc1198cad0e861aac3a081eb0ba251344cb83e90bda23642d28989178e10fc6904989916e209c2678988932f2f7469183e90d050f1e3a290c685df005437181eb113a17440f187a90ab2169413787c7078e34a446c843f0c0209963b3838503660e9419c82cb284e3c641808be5043a0bbc1dc8264878f15641e38682913b) (ReplayFast.packedGroup 6 0x19bc07182a6833b19c40114025804a0d1410a87a30c2e067406a81b4842b009416582b902ca0d141c6876106720ecc78c821d0e861acc42d830302661adc00d83b90f3252541914025a5c2009205cc00f0261009605c8215068a0ae40b280250c2d02e610a83450572059405c4215857205941a2845112f232b41198135076a08546928d6f1b02358c7798561078644c43c9832f22410856228834504661d046568979057208545e78d391a9234c472c8113091d08561a2845112f20ed415c8165195a04d4119832d1de612641a28979195a0ae4779832d06d61b0c11984df0b42160c3a0816504060e94456882910ce0bac10a8285015202bc07084e303c112665f98c0317d615841e191310f264482247c5610786252c414445188a215246c68ce51a4a35bc62281e317be16cc15c8111035a1b7c1cd94d1104a20b44518d790bb610b424c884109161f0c43180c10a4239cc6c344518a9222ec6c642b9868a138408681fb068a0ae43558345057218344bc810d03e207a435e84511f720e743058ce51a4a2f7c6b78d811af2361c063848e8c170d1415c810d0d7a3ee430681e908a2182c69c8cd51a8222a4698460b868a0ae43068979021a07c44098bf319f2225c6e14451988a31544098c3685730d14270810d03f60ae21a2c6e30c160d140fd8451192a1be44ba88228df30d140fd8451192a059437c8cae88a30d140fd845105763492228c4510c1605641a2448f8dca123a228c4510c1625d41a281fb057625a2228c34503f607c415d8d811ade2f7c369939b105622846b184511af12626069945c92934f1478848eb81e21cb21a2d2e10689136e5f98bfb092a2faa1a2c8eb192a349410b8b65065e0dc4305894913122f7c08889751ade212c36985b3105620a417288550a820d1413c86991f22136c6c048eb8c16252415d8c85166e27a45da81ad022225d465785b3109a209410180d71ce623ac6618cbd116a32da4bac5c50d8212dc5b589750f6523ae1d18f9113761abc35d88eb069a0ee47a588169313182c4f48949929225ee64a8969855e33924a4c2bb10470ad463c43cf8bbe0f3a305c8231292182c0e68d8c9293208c3058d8d03f6208c3058d8d23d237a46aa8383172604548fa94f925da47a419d81f52729208e3058823057a07ac64a4869a5ea088a411c60b10460af40fd8c948a9716bc1658949060204243a0854a9047208c30592e11929208e970865d0406182c692837116ca0e3c42d89bb0e82360408a832f042e0bac434882309b7136c6b149638af614aa45dc8bb1add253619e8b6b129913be2e286b525ba1ecc1e084ee8c171f3430549518aaa2ef2484d3f5064d204e37c82b9021a1d0c26f82330b421d044848813035a07a435e8c61189e316c6338117078610b425f854d25ad204e35e881291531b9421688a8902706b44098f35104a20a449988b912a210b43ac854d1a1d25466d18dd9078612fc2a984e69027342c6ea8da91026378a484c1f117822fac5fd8495085a24245fd83b78bb60eda4a5c8b909d924c638e82a68df30ae408681f102b21b8c498894b1a92321404e86f9105622846a084511a61252e0f88159126216cc0f4930b057632f479a8825196e10b42a686bd198524c615d8bb4916b10b42a6448f885a16cc0d68117097e15343f08825116a24dc452931b0f86123c24884450a3613a2484c1e91741056619e8f9102b23cba15cc2b91ade1f346e64897933e36ea15cc63b021a07a40f888971b1a31145ef890912621d0c6c08617008e030415c8d2492630af464a4909821a225c0f48c451b1a22ee67286d71af1225e08681f103d215243e68c6b181e182c3a18de90c2e011c0608d5505730ae440a460b857633222a4c7cd056a3452091c5490d72182c983411b8236048c00e48718aea143a3f4c5711c5a1d841a0887112951b4e64a809d17bd18c698d88bb12110de61bd8379162115362ea944688a316ac216849508a1146634383ca88af175421684950c61043608682010fd104363f4810d08ae153428c8b5d28262da42d881ed164207dc58984b911ba0e742ef81af0746011c5a68b5f085a225c36d86e907960ee41698f4b16c23cd408b882529be20b4431813d0f8612f429289110e7e2d8c3c986d2912f011c5a683a32622264c060877905a6076c7a588331f622d8228cd413112e1f2428c49078b6e1432470c09105091466a098b83085a176ca0981f7163a16cc0f68b25035e0e5c25c88dd0746011c5ac88e10dd20f2c1dc82d31e962e2c79a8825105e24cc41688631e22205425e84bf027a146439f8b9112221e4c35c48e1808e2d641d182630552264c060877905a6076c7a588331f622e2a2a6c7e9021a115c2a68b5d2826225a46ec6870d7e1cba2a6c7e911ba153459f85df16be10b43728775092a2d6a46fc7450b1123763f4810d08ae504c15a88db8f922d2a454c4950ee9115e3f4810d08ae2d7415d8b2e88af07b425c88a916562c840d788db16d216c435181f71626212c04e882b105e24c4450845716bd236e0f68b210bbe06bc25c85bb03ee2c4c16f884b16c620bc26b8b5f16022d82454c2bb11521f2459d46078c0e0fca454c2bb03ee2c4425c85bb10860b7c5948b351152135c59948a983da2c7c2ef81af097e3cd441786ef1661148e9ea91eb0e5d146606081ed164a)))) (q (q (ReplayFast.packedGroup 6 0x7e3bf801e81c70b2c728811b036e25ba00ec65d003a082408383c501c623c2104c01d05ae1974104817f070a098ca0085ce8413007416b865d02fe0e1413183a11da202dca6782ec803b00740bf82d70cba041c10443078f9e2d8a0abc62321e9007626c82d70cba041c00e88f0825f1f3c300401d825e055c3e782d70cba0074083842f1192042435689650252180444e9459073a26d2097c12f132a0a5e0fa815785ae197400e8107052d04be16b865d07121d8409784d90f6a216c34c817f02ae2dec59c8b1b119e2e020abc17f0faa2d745958b130d9a2d7a097c3891de902ee96e86ec803b0b5c32e801d020e04bc05d860d02fe23c2097c01d05ae197418382d70cba041c45d401d8672055c43c82d70cba07ac478817f01ae1d9c1d3812f0039087e3e7863c82af07ac0ab817f04131b8c478415785ae1974104815703c612dc06b85e90672087c1d3861d05521ba44d883e1077200cc3974433859609140008300843f1d943ab83cb1151055e25b80d71c5a055c45480b10dd603cc10788e4841313640f5899483271f3c3d441218f9e273a07dd4ad0d3a03ec0c98208803b035c16581211df210cc00e412f8b7e0f5c097821f13ae279428884c7102d27961eb812f1d963c324efc5790f2d26de20492968c3b0d6c1a68a8f136e3a7c42e861c8d031614a0e415d8f1e0c120abc0d7074e39f40ae81570d0210ce055843293af0d6c1a68f1893ab434c18249cba8ea28a24dbcf191dd523de6eb811317f918764de81e080ab0e9c0d9826311ee0e1430e80548f7f010c8fd437786ee16a40e147038f7e1bf438192c68f7f4b3438792c8860f035c1d381b304c60e1402a80b7060e1efa430d38d04591ace131838527d110ce13484328cbb073432e469b8d363fda32ec6b30cba0d9c47846b38cba01f4155846f0f9e2184359817e90c317a41018861073205fc46481090d5a1804a2c89b58fce20d42a08833116e14b43b985150bd22584a2583290e8226c62bc879a90c321840bf465d932a11bc2f4865c93571f1c5c849a78f8e31a23e8c7c7181910964ef87d1084926163e38b828bff174c3ac849b0bfd04b6372812c80fb073403e48a98e561cb4355c685041d04b636f8c5c80fb11bc03e812d11521f3c6218d6d0ba62274229c3890ec21aac65a88790f6a324c5ee8d7f0d32114c6b048a9825a217c00a412d825a1f3c26c889c8eb7126c6b0412d934e01f415587cf025a1ab44c289cf11521ea43ac910b1066209c0e181090eb6180472a87c710be2da2096c7cf025a1ab430089ab0aba1f1c3568d6693571ab409689cf0eb224cc46b94590ba617b424d863c934f01f423788618d5a2592359c5e90d6501f64a289950b9e01f400a474f9af6126c6b245a78b4e218237fc7591af51ace21782028caf16a42d18c0485570aac0fc87cf03f6333a0fcc1f903f60aaa0fcc7c70cae1acc35581f88caf195c43c86b28caf11bc4d589a70cae1ace3e78ce88caf174c1c487610f6e1acc2e286990cae1f3c6708bbb19ba114c66d41f98f9e07e2229c09d0942114a03ec5710ec20e241a082cb0e9e1dfc37f8f19060201f43ce49ab83e20aaa4d3c7cf18490aae4d582ab0f8e3362155c2ab1356269ca6c87cb19ad0aae4d383a913562cf423782ab19a126ae0e689ab0f9e2cfa4d5c17f09b21f3c3994953896e254a0c2c377030911be0f481eb08de269e3e78ccf167e05fc26c873292972d5c0a18d3a88df07a40f5846f0f9e2d340bf894b08de1f3c1578c7e93431f1c6ac499f87ce4a2a4ccc1a720e239024cbc7c71a6926363e38b5893031f1c5e9496d8f8e32224b4c7c71a89252e270899a87d70fac72a48e581e23c12237c1e908dd210637289ca8c4f2f6424d8bd48b9f26542e2894a89f715442ab8d5e88df1f3c23781eb09f6078c58944fb82fe078c26c87a888df1f3c0d685a909f621e40f58ec70d66171434c801502fe2d7445d85d116c62d8435584bf165602745af849708dd13ee0f588f112d2173c0f5899502fe12dc454821322160e6c3e386e509f6126c6b345e58e82189a27dc7c70b5213ec2f28d8a89f716a40d985590bda235c46c882d104e1f0c22494c503861dcc300809902120e9419c93390ece3a5c3cc84fb11ca0c12313c3390f3117962f286270c0117962f281b310821e9c218853a92d307ac4e7429b84560a6a4a9c0b70d8a52044634813870a204a4a5cec7132904860aa8120917705fc1e248a9870a225e36284b72802230c39782670d0a1bd2420c5e50ece15ac4c084c512da1e5c0ae932f0a8515fe2bf884a90471de47a748138ece501a3b5c54f0f351d6e3b38ece8df312dc05b86c511de231a0eec39903b91b0e31182a48d2f12dc9d74635a8764d0c3934617848e42fa305c3750e8a16b430584bf0aa650c20d4c575067a06a2305c745145d1706239933d07aa254a2d0c0250c75123e2a4848e8b0f0d2c77b45498a92266436745498822107420f903489bf01cc99a827e8933413c9ed840b207d123ea63904c88a315842ad8de2876b013c1ef4345a0b64b1c1239220863b307c10b8c36860700442e04025868a138401242b985720c0c0bb81791fd50c0e8a6817320b90ae6928912b02ea40aa10ac0ff26d5083677d8d62838f071c18e40e38ed6098c36186350466137c3ad858707961a5c393872b041a) (q (ReplayFast.packedGroup 6 0x38c6718d6d02861cc4621414381c605fc0f48306824f2d8c0a18d6c81fb4b8421e40e38f960a5c07181eb07420fbc0fd812701fa0d5c1f4894b087a138421c435781fa049c07181eb03f60d5c8f48957084a10bc4af43578cae0d5c970895712be0dde1ce94dc86af4b8421240e38f96049c4ca80e31176138425d82bb024e038c07e8457003a12141e285cd06ed038e0938995052e0d5c07184858f9e349a1abc127132a0d5c4a687cf024e0d5c4ca87431f221a6425d80fd08ae27344678d7a86af03f4093845703d2278c3e78995073a0cf41ab446f8cb6359222bc7cf17c1046e1bd8145035a12fc0898e5529be209449988bd0a9a046c0eb443f8b5215fa21ccb5712d630e421f8c8687d31f2c5e84297852e4b841f48601024e10e421ec7cb134110e609380fd084a16a41f4895713ba0a5c27e81eb12bd10be2ac81450b5212921f4c1fb052f1f2c3e782970c02049c07e85cd16ce349c5f083778ab20e2434142978f9e1f2c14b43578b5206b42e6851505ce1b3425f8f3506ae1dc408b88251052209c09e874110c622e446c84e90bda124c21c843d0b8a2dac27787b707720d9e1a594c0852f049c67380fd17c20a5c6bd81e9188e13043ac843d106625340df88271e6a0b9a14bc127132909f66738d7b0bfe3592119c37f112d049e09381fb052e049c970812705ee049c0fd80fd0b9a09f425b817f046604bc17689a90aae069213ec3670b5209f409381eb06ee1f1c61d8d4507d2126c69a43778b5215642e688ad0d06209449987c70516317c24d8c5286cf03f413e817f0cba088c00187c717fe126c5f7427d824e07ec07e812f05da26144c6827d042e197415542ed8f8e2cea155c9850006126c4d4427d931a08cc24b87c71676085c46780030d3214a2137c3e10e7508ce3e38b7c84471f1c13e412f8f8e2c72093c12706ce1f3c09741a38d0a1cb2097c1a301fa049c09794db02fe2c4c5ae897916563e4434c88cf094d07e6347874b13a506962d489da834704bc0ac8126825f049c09785c50d821ecc27084b701fa25d45b5822303461d044c184fb034a12fc2c48d1b055611bc68f85ff119506966908c911abe35d424d94d683470bb45e3412f81fa260c09385cd09f604bc0d1860d04661d0427585ed11ae23644518827116e25f424281f91aea1b940d241f9897e3cd427383c31a3906966ba84571ad5068e27d85cd0df60dda097c4fb01fa260c2e68bd717b62f5425085ed11ae228c45e85cf17b1049e093801d025e06063e7899a825f173407e8193024e23c42ac868304de087a093c7cf0eca04bc0938cf110262172097c12f0aa2087c3b28181096e03f40c981e912ca16a428a81210bfe0f9c24d81f90c0e10bc0d281a304aa40fa3b2c18113361be4109821f0ec209be24d8120830303f40c981e912ca16a42e6899d04de200409785510eca212c109821f094217b4090804703011d9641388d901fa064c2d485cd0aa21d92137c76901fa064c0f4896513361ddc09785750eea16a42e6826f04c6048424b85ed11ae228c21780e9043e115c36d83a3055110be0908515085e087a137c73304de04823bbc5a9035a17342a884bf1e6a045c4128829104e22e446c84e90fbe17b23bac0fd032616a42e682131096209c46c87650ed3155c10f47658bda128410f4761896e1974a6b474b822204545ed4701841e1caa371c4bf11bd15961078c1c8303235c46c8933104e1d640c0427d9772085c5e94181890a2eea07ec1f501fa1c0442d8741071e07c445d83c51376078c2b289e302120e740c087cf05cd06062d1827c81fb07d43e78701030207c407e80f902fe2cfc5ae8b5f0b4a1b8c3a540fd8e0203e40bf81f103c603f23a7c74523511c060f881f511e2156410f81e312ca0e740a287e7106a1fb409085cd09360f9c4b182f08dff126c10f426f8b4a09ba371c49702fe2d72253cb5f028635a20c0c18103ea129c313c1f111e1173e25f855108ae0f9c3de91c4894f27a40c081f503e20f12173c7cb1b0506063e78181041305fc0fa81bf01f21f1c1048d28837f173c10d4181837e1f1c0c041bf85ae05fc05a816503c607d428a838f01f2138442d9437037e278c25d87410ebe1d7435a810908f60dc409b937b07460ee41188323064e0ca416282e712c106063e7855903c607d44b28145051620d42a0832f0302020c6b342ed8c4e0bb2217c607085d04b609684a71859196e6c1865b1a4d0e261c4874e8d9b360c2a88d888d670e1442244d589aa1da20edc925125e24cc3f881db0e022502144c80105111ab636288c70cba02dc8af442f8aae10ba34ec3a328850fa62ac83e88d2f17743ba44d7a9b6135a332c5af1c9115262a7854888a3158c228465d8df21a5a1e3c5ad078d18f605786b289971ddc265461d85563352104c1650411180616b865c803b0b5c00e407d85ae01f20fcc2d703f1050e21b814282ff05940bf45d3a8f6000a26cc2171a99129e0968664852b0a5413b8f56852b0a548f843578ba60d5a062c6a30189127e126824b209d12161558f3519c1069621783e70936069491c442f8936267a1d9c6ff19cd0e26253849f1ab90dde1bb8c911e6a31fa1bbc84b06ee35ac08b8d1c85db2ea425b869729ad049609283d710e1075628487a0836f012c60e40e386820e243d180e30765046e0ea84850a55) (ReplayFast.packedGroup 6 0x359c0fb81fd17c62da40ac82eb1b0a158408982f11ae60f0c8988f1d060e4d3c0818545200a151a183cd671b0a35cc1e185610082020c81942f1802a25746c742ed8b72256a175c0151b1e13fc00a8d8f02b2062c26285b703ee2f8c0f68c490bc212d425c80ef01d235cc6be8d910dae12c46748c9904c6533c486828504fa194498889430545056600a8d8f03ee2f8c2f081591b0a16dc26282df1b220bac25a80ef1ae647546be84b11932533c486828485d700540ac8d8509fe363a0acc0151ace363c2f081fd16d215840ac85f9002a134c29a8d671b1e07f45b4856101de119414a828519310b9e1e5862305510b1e00a81ed1b1d056600a8d8f0b7216dc91483c10b7a2f8c6b983dd24b247ac9ea8045050a32640ac809d097242bc7e28421058d056600a8d8f0b7a2f8c2dc8d731932056404e90b085bb07b462442c7a4d2496485442b398921f1462342ab9b161f146c4429b8f4a1e9c01142978b76171a13ec34920f9088e2ea84bf0aa60f9c295421f875a09d413b90808437005410480251b1e1f1400a820917be361c0f48d8d043600540128d8f0b6a087a0a4c4bf0e8a045c0d6854f029218c210fc01519ca31146bc86f91ade10b44028d6284370824109c01512f5082600a81bf0dee07f42d041bf802a07f401281bf0f9237d46e78015004a1be415d8cca837f00540fe80250f92355c6fa8015004a07a46368df11bbe0aec1958ccb067a36dc0df83e7092a345c1d18607247203a4078931120421c8412c923c83df1d7c9a98f90837f17643ac842d07ce1254063848c834b00547584193891e15240c986cf082a49d20c9c4212935060600a9387192905fe00a831c82f70c242e4415f8ef223420accd9119321a846b94149802a16b425f854f0e9e358c220860a82871b7c3728de081fb210407e412f841e008c3438728824b02dc3164027804e2482090c7cd18c504760a383228093098c1d188b30796098c1d188b325f208c402483d3050503f667386dd19bd03e6131837f2606533c32c40e3a78a24e203ec2dd001501b60368162803b03940054015802a01f407180f9003a03f2050c2cd0141038e07192e100f9038e00a80e300fa07d421285a901f2255c3bf839f06764aac1a58321027a12942b18624802b01f40fd801d01c60054a6c811d132e048424d8968824301f407181fb002a536400e811d131a04842b189968243038c03e81fb002a12dc00e865d0006536437c811d12da26340fa8981024a15ac0908113089220a412582491cb5049600180c904964132090c7c709b1047603e81fb003a038c00a865d0df2536425b811d0b521dfc1cf833b25560d2c190813d02420cbc2678111094a20a42f585410006092c0bd412185da085c155411d80fa07ec00e80e3002a197437c94d9096e07d40978223065e000c2f5833b237615ac09a91070f8e045460340e380fa038c08e86e1070647a407c801d024a04840bf81f50b8a247c06d87b7099e1d04414886709c2224c093c371042e0cbc17541258f963542090c7cb171d047603e80e303f60474a6c91e902fe17441a98b8516ee2d4c0fa8b1713a22dba08ec0e300fa07ec4d5817f03ea1f4400e86f9024e048408e85d1134e4aac1a5833b073e169c25b865d0249049e3e38cc6824b0cbc26788290a8220944998111042e0b9400183430bd607640c191bb027a09641908789237904863e38d52823b07ac03e40f983f601f63e7807d01f2047410d8cb5056606b409081bf11761fa425d89cd0ba2050a08ec11d0bd2049410180f9024201f408e88bb078a049415984cf0f9620940d684e1097607bc42b882d0ba20dc4673839b108209843e181490ee60b14739815f074a030414d8326824b01f407c811d11762dac1e2812103c60e3c42d89e3137611ec17385a30abe049411883a30ef61d4c1ce8127027a1e0c193879306b6048c152412787120bc2092c7cb04f9047603e80f9024e07c4159812103d2278c0ac811d0f96060208ecb6b0ebe3e444dd863f024a0d2c1a4834d023a0b442658816830301f40f882b30ba20b5c1c4846e82b31f2c1d98833104e3cd44a682e6824f01f407c81590e8607c415989cd05ae0b1c2e8812682b301f40f882b3139a03e425d81e913c617440d781439096209c46c882b114220bc04e85a5058e17b43e58d7b0286233c19a82e68287064c6bd41278f9611ba090c07d01c6251207cc99500fb1f3c03e80e3024203e40a18975024e18344ba8159090e22446908bc71a3a31fc2e881a51a3505662e88d2308a635b20a1c0f90302050c00e40f980fa038c07c8975024e1af403e80f90242038c2e88bdd035a25d46b6860d192602740ac8d7f273620ac41788a11aee10fc0c9c4d50ddd03e60a180e301f222720a1c0e30d7a2272090c07d01c6050c09082090c4d050e4ba81f1024f0054093412181c622740f880f9802a048416b86f904261bfc3b0407d8f9e050c14b80150bd201f439980f9032501f60a18297002a17a4183807d032732ac28f820306961dfc0af8cff0b0e1e4c4e4407d860e064c14b88f101c601f40c084cf105215040a180150df2084c0888761065e17ac0c18083043d0c1e071807d02860a5c00a86f901f20abc10941a58aba069214bc85f0287038c03e8143096e197437c87cf01c6348c6498d77042e1d6c00141438f9e))) (q (ReplayFast.packedGroup 6 0x12bc20a83fd208512be81a840924bd10e606393f903b9009e0138022844710e40f782011ae107be0f784390eea315c3bb8771021a10e42b685731b9237143f594b683df10e43bd8d9b1b7a176c1cb8771021a088c6e481ef1b8a15843b48bf5022639644128829126615043ac81d919f604f43bf89e1095e06123b4c1f7087107be6de84390446372426285b703de1da2111cd9b0bb61dc40868439028a52dc1f3855b106a1f243f68dd1044614ac2dd8dc5097a07ba3bdc1ed18ad1dde0fb8bf48eeb07b421c477183fa10e23b4c7c91ba11ae60c2811518091626012860c8a8f02444e143958f8a13621c9c7c909750df60f580250dee18ea19fc1ed004a0eb43e981eb0aad07fe9ea897e814b12fc21680a483e70094269411b82361624610411b8236331425681af0bb21ae425381f3192e0e540ff8b39028a52dc2a38833030a209c4218e59199a32fc2da94df0b6e1d9c084850d097a16343f085f9096a32c42168cb883ff07f425641f3895a07cc0ff8b3883e712b435c8547030a0df419f81f307260eba0f9c4ad0d72151c0c28843199a33140a284a70bb2537c1a9810903e632fa3a8c5550ee1046e66284ad0a9e15dc2b98b39197e1624610811b094e1ae60fb84ac8237176425681b90b5e151c0c28843199a046c65c458983da12b22a3c4a70a8e153c2b68573198a32fc0a285af0949151e2538751197e3cd441289330a8e0a2c66245479e6a20942f08769027a1dfc2a384bd0d7233343a285888d73178479a88250ed204f43bf8547097a1ae498b87750e8216262c4856119491dd63cb88fb21791da64998f108ea3129c0888769198a0e742ef875129be1ee46664751827a1dfc3a84769828a17642538111073a0a2ca6f8835199a15048f48c970296156c652476585163282257c32f095d1d8625c8c96894f0b7c5cc81ed094d0b7e25382df03fa2c42283c5df073a38d40ec42df85be1d845d442df85be1f345db42df85be1d845d484a70ada15cc5d98bab17622ebc0a28765296d0b7e3b08ba905be2ec4283876885bf05943ba87611752129c16f85bb0ed11dd63b08ba91622129c5d985550ed2210c5d38771865a045425447698f922ee23b2d34b04451d8610084a68eb74654923816922851d3e2fb869b8e9e1a6c0bc81771fb11d3e7f7917102ea43e205dd31d01751cee5d6869f17ed1cce3f28c1b0d3e31621a3c34718ad1cc65db89d917e91c661af800105fd05262ba81490bd11c0625b87008dff1914325872e890f38c424346fb90da234a17dc2fb13661c2438c92d28dc307c410d46df86963822369c0b708e614d4a7846bf8f92182a243c84d0c1511062208759090d16ae30585d507860eb22c0c7c9094115ee21e875908dd13ee05b86c5096e11ca1abc4150d7d02962d580a4830b13ec0c281ed18710d4e2ec8145127d06161ab8bd106a6349c1ca84fb03fa2d5c0c2857b1aa21f9c41988271cb215cc6a5457b89f615b40c2c4fb03fa2d5c1a98d2706ae2f440d781851a9616bc72c8825105e24cca5b8d510bc2177c788813d0efe151c35c84bd0bf2160425a93e71a75061627d81851aa213fc25a84c509f616dc1a98d270f9207bc6ac418589f616dc0fe8b5706ae2f441a98d27072a17640a287e7106620d441387ed0da6321c4258d3b096a17e46a1858d1a661f241f3855b1ab214ac3af857b030a242a369c7430f92356200ac0151de5136e00a84da841b00541064025802a0092086c01502191b3e00a86d28d9b0054a7c46bf802a203a341c01523e9196e00a930a8cb3005477e43cd802a0f3232bc015102118fe00a8b228c63005459b462d802a31e2313c0151855189600a8b468c47005468b460d802a37d2305c0151b9d180600a8c108bff00546dd45ed802a31822f5c015170d17a600a8d808bab00546f545d1802a330a2e7c0151bb1173600a8dae8b93005463345c7802a30222e2c0151b0d16f600a8dee8b5300546f845a7802a313a2d2c0151741168e00a8c548b43005461b457f802a31122b1c01518d5157e00a8b648abb00546c74559802a35ba2abc0151ac5154600a8c848a93005469c4545802a2d52297c0151a9114a600a8d4e89fb005469244fb802a3552277c0151aad13ae00a8b9289cf005458c44d9802a2e5226ac01516e1134e00a8cca899f005460f44cb802a32da260c015195d12ee00a8c94895b005466444a7802a2ed2250c01517bd126e00a8bea892f00545e7448f802a12b2246c0151bbd121e00a8ddc890b00545fd447b802a3752237c0151af1115e00a8cf888a700545e04449802a343a220c0151a2910fe00a8d02887b00546724439802a3732217c015181d109600a8de887df00545bf43e9802a316a1e2c0151a810ece00a8c6c875b00546db438f802a36621c4c0151a610dc600a8ca286af00540fb8d5486a700541008d54866b1f346af431d8aaa11da183d12f05d7450c200913685bb41b46dc41cf8d321afc006804882b300546c78159039e15b46c541cf802a363c16e8d67039e00546c785d902b215dc5b4814511320baa178d18529aa4652175c0150a9e363c29584bf0ae636120acc015058e31246c7839d02b2362c6be85d51ace0f9c0fb81fd17c62da43f382eb028a20d43f682230a5614bc6c2857b0ee6537448b8d2885d7359c2a7855b1b16056600a8d8f0bc2) (q (ReplayFast.packedGroup 6 0x7ec17b80570b42151429485510bbe0e740a2828b071e20e474d870080af037c026877f0efa4aac1a687e5261a0cec17b81fb03ea07ac0698057020e04e407c84cf02fe18fc1f485c9022206d48db83e70b4d03e62ef85b50efe1df43bc87730336043431880f90cba0f8410b8937038a46fa0cdc39d0b6a044449c94dd104a17442e78933105a06d410b88150f8612248db413986760bdc3bf87730b4a129c27385c70bbe0e7410b8145051620e449d87c30db615f431a831b22a9037e0fa8057004a0134083877f03f607ac1ca87c5085e158c0c280df0b79034e08381fb03d6034c19481f500ae01343b987790efa1dfc2ef81390a8a14a40a2828b073a20e449d87c30f8a1b6c0cd86cd0aa21c041c741398bbe0e8419481f503d6196c0fd832f09ce0ebc1ce85b506ea07ec1bf863101f224dc41389270ade38c417082d904e21eba07cc39d021a1f0c3e286db0e0213aa06fc5b506ed034e2d0832f0c7d015e01281f50c02041c277804d03f61364088832f0272015c06984d3067606d2069c04d07420dfc13180df25f2038406986712606268c07c81cf10a1015e000822f061e015c0da84d306fe098c18a41b584da50ec9a193452706088412c827720e904e6083802509de07ec26c832f03ea18040f583b3009a076c18d8231061e06d42698139042e18348aa81450b521e040e080eb0fbe4204107809d0c1507067ff8083075906d6026830f045e0dfc1318281036a0c5407581c083b700940ed84d306fe098c21541db804a09b40ed81390c19076e083802509de085c0fd84d9065e0cec0d3860301ca03ac498821e83970bcc11f81ca80a716ec012404d8676041c1008025009a1fc40268201004a07ec0f5810700a6066c1ca83a303b6183434185630d9a16d449c82e5104a0b144998321027a3c420edc7c502730af42694053809a08040fa842f03ea080401287c50c010136100802503f607ac026869d046208bc1d181f5020e066c1d7863506960da41a6832105d204f407480e50e561a64029870105aa1d0409c84ef0b42125c2da88311e2104e6012813909ce136431f85b50bbe0e740ed90b4827313741ab4053821a0d5c26e838e809b0e8c0fa81070fc207ec0cd83af03d608041a58383063e0c84150813d009a04343ea835700a61b6409c8371071f168424b85491292212a1b8c10d065e201410b80ef0006441c08884da80a7041c1d181f5033607ac10083af07060d2c19081fb0fc21f9418f82a1009a0fbc3ea80530273184c9ad881680a704f4086835700a61fac2b3872101d61f7c1c484970a920f1404e84952159014e09e810d06ae014c19784ef0d461522029c13d021a0d5c37b80530e4204e21abc4d3094e133c2a89323073a0f2209cc02d043e03ac02582751ffe46d41ab800280a7043439780ef01e223cc3cc874108f6014c2408109075a0dc424d8139071d11ee027821f0fd2129c2a88111220d0fbe0fd810d040221a436a86590fd6159c48280f101d6204419788050ed21302026c3a3075e0d2c18f82310336041c2df86e9115e07ec10083a3075e0d2c190831f0462041c3f087e503360a842df86e90cba203c0fa8135096e04f41a8834f06d251cc026879f0e3a1a1c1e5847b08e603ac1f7824904aa000c7ed88e90c3d11ee9ae8847016203ca1f7c9bd08e646cc07583ef08f6121423f9479000512168db824b204111ee860824b1f990fbe242847b0b9e25441f7404d826a12dc37b878f0af214dc299872f009a246423480ab10262104126923d212e436c2cd92309083420486091b70b3646d2409c1350492095c076861f2221203e3cd88c10a6615e216ac15305aa058a2dfc3af06960c841c1820103f607d42df87d5a6c64d0c3cc45bf8faa04d436c804f0b7e02ec98e880e9023154415e81848fab4c7440884ad0faa1fc627787c503091f5619787d5042e159c88387130fe1204631882bd09d5203e07780f10ace12b44078805072b0e54275480f89de1a7c0c244ad89a61f142564805865e087a3f8c111085d1fae3f5824904ae47e23f5d255049a46fa3f4c275049a129c2a8811122511f961d1940e84b349541268259237e010c81447e1853a247201ec4e505c609cc01e47df865e1f56075821e8fa30e8c484474b8fa223320fcc1f90e962f1a3e8c18b009e4b7a35cc18502221ae23e7c7cf225a44ec20b91388f9f1f3c8a483ff22651f3e205840122611f2e3e587cf257a0ff494147cf880e100493947cba52a499c20992a68f8f4a94949841324c91ee63dc9187247605b482047b98f7245b40b790208f7305c40bc8ff28eb748b491c840320450bae3ad82eb225e05a48bb42eb8802104c175816923091ed61cb839b08791ea6342868705351c36089852e8d8f1b1c38647a5834a12ea2c0c5810c010cae19585448f0717842b689548bb335845ea85d9028a537a30bd16f204605bc922423b84763f5486c8239219508ee30b8fcb04763f2230bc2530c2d1dee3bd9217047247623bdc253048e469a3bbc775080e41623bac4990a3a107420290428a3b108420f89b6893312649ed8423081a4a3228dd215244a149c8b444af96d22d343a28b6086df146c28e919e829f02149c8405b895e0dbc0a7805a8ee346548c483fd22f51da69199249088a4262298c53127991d663e48c6e8daf1b5c6ae44af86de) (ReplayFast.packedGroup 6 0x424a02dc05b004d084607d802683870f0c0134123925604544338126809b13cc4944027809a070c16a8c3d0aae09641088d671086009c4be882512663c4409e82d916b60a2c0918d61096a1dfc2b6810a85b3070c02681fd0aad009e0e1804d0aae009c0fe8b5a842301340e182d5187a0e742ef855704b20bcc3e28d65097207f41088b5b1ac21dfc2b6810b09fe04f449f8d5e8423145412c82f30b6a070c0268557097207f45ad85d929ba0d4c0848d1b0422357a16ac1c3009a07b42ab404d840207ec26a81cd071209641798025075a24e441289330b6a0e7c19d81eb009a4aac2d38c27069653747888f010b9909660fa81c303ee155a0f7c4c51219070e3e681c300f207bc12c85df03de0b542f082d9038612e41cb87c909fe2dd42b68dad0bf207dc17992e51caa209449981d9027a26ba16ac2d905ba1f2416a8b7485bb07bc12cc1ed0f92314a0e1c25903de0b7425a81c285bb07bc1d482dd05b21e0c42181ed16e636c46998c51004e0ba216cc1fd03dd09661d487cd05b907be01282d88387096403c83a9004e070c0fb87cd03da0c1c0f78c510ea236c20f7c3a90bc207f408680270ada01e417987cd03da0c1c0d68c5103de39642ef8825105e369449986ef1e2212f409e9428860f01e419a8daa824707b409182011abd048e03c8123040235946ad8c3d0dae336a091c8430246080468d412385e616bc2dd8f35104a20a449988b9060e506c3dd838d052e3a441008741187a431c40a8f111ac2030409e877d046215b409182ac860f0bcc10080790629070e4218079060d009e4218079060e009c03c833f0385009e0b2944f09e2210c7c8875f0ae60bcc19f8d61137630f41ce94dd0b66356c25a8b6b0d6a1d8c1dc80270b0e19bc3cb433f89e201e43e681ed05aa3142183c1850f9a346a16ac7cd0f920b54071807907590b560fb82f3073a1f343e482d506da0cc41d4830705ba36cc25c87e7028a20cc4a882b5104e36b467a85b70ae61ab40e281b51b3a1d5449e850c860f5094a0988431b620614174c7511b550b563e682bb194a01e4653425d8aaa044c73a8e54848f22d441242118b6e15cc0da87f683870cfc6b241b787b64ff40db880c836b16149cb410b8bc21f6206fc3db27aa0ba204bc09701be108c20c913281bf3f9c20b8fde812f45247f2841b226101e604b86bb0d5e0ee401285bb027607f408580df0d0a1e3c3ca82110f6e0b4c1a4831f064201e416a40df804a12e406f872c829f0e0c183411d8b0e0472085c097004a12e42dd80df0bf2163408581a3042104ee0f68024812f009406f87270e5616ec12e93070f221e3c3c2834b06920d344df809681bf037c012411786620cbc27e4015802a139c2a281170bd5005600a870d092d037e06f81c30b760dac1b987b102761aec3a9861506e2091c07286c103fa04340fb82010bf2178c3c194131086135c99883db026a05fc0a7861f01b6156c0da851b04824a5a0a7c7cf0742053c179417f810a0fe20a7c14f02fe05144198d610fc6369a1b9c37101be091c07281c30b761edc3cb87a106920d34338830f054626b2123c36b01be1abc35d81c3048e0ee43cb424790860dc406f81fd03ee135c0e187832662066c30f813506d61aeca0987530c2a50ec3a491052222091c7ed436b83860dc439741c38e3a09741b5879101be16ec983834906961e1404b40df81be1c743c7825c81bf15cc2bb854f06e21e0ca0988430b760dcc28f885b04ba00143db810d026a1aec357836928764cc406f82f30c3e07b41ca8375027a16cc1dc81c30f3220a41948ec0872b15dc08685730a9e504c42181ed06ea16cc0e18825105224cc2a0817f220643dc129817c82ff053c0a28765057635820a7cc3d0576306206fc57306e6147c12e93d50aee0dc43c1805b03da053c2bb857306e6147c12e93d506e207b44219413287603b435786bb10b604d4086878302fe0e0c06d80df028a0ee43e585270f8e0b8c6188495186505fe06f817f0f1a1f2c18380db049a149c9464383870644ec1fe91328707101c1c140df81be0e521d0d0ff220643f41e690b6872b46548bb840123090e0e209912c86ef1134223912e86eb356c6ca8d2b18961d446cb437386e21d4c3ae87932826210c49a83bb13310dc625c802486df0974012436b8eba25c21abc6850efa1bac118867c862b35946458d5d0962356a179c35717aa0bcc3e68bec85e70bcc5ce831517de126ca0982bb05bd0d5e100849a862b126c3e4820117a90bce0f6849a85d710b434b42e98eba0972170c3df1e420f7216cc7c9075906d61f282d9036a149c8cc840723250b66205836e858b16d410b811112720b9441482c510ce0c84093813d0e821dac25242719e6a4bcc06c426d80ee4dda12cc1fd0219087e367855883b7076c27e836d092d076e1b583730941073e13180e901de21cc13e82a2838b23741e5899281c7009407181eb0c75038e0e28589004a06142b1863b01a607ec0fa844109d6038c21741c5804a18ec2c481fb03d613ac0fa8563085e07144198827103638c421d8424838b0a2c78883b10b7907062ed846e836b4ad49658407253d066e24c87750a3a1ddc820417f85d618da09cd327265103e6383919c81bf1dc4209840722e9034e100804c80af0a6c315404d809a1dcc08380df03ea07ac3bc877d0efe))))) (q (q (q (ReplayFast.packedGroup 6 0xebe2038026875b101401343a98806009a1d3c401004d0e861ff8026872f0ff401343958846009a1c9c421004d0e3620e8026831f063c0bf438b8bba10e2119c7610975049609282328713066c34740698cce01a20ffd25903fd08261d48208803b03c400e438386a21c621bfc64526b90b6e421802484b706b416d40c3812a030a034c06904b608b21bbd14506ee41e21bac7c91be50dce3e48d1286e319141da40b9803602e21b5c0551e650d5e04286d8868f10440134343857618c219fc16101aa08bc3e84335892a009a196c2bb056a18b2195c303004204ca18ec2790c2d0c562b08026834b069407143138e660d1a123c4a10aba156423785c50bd2288c123856e85b315742bf856f278a15ea15cc6930b3d0a5e1c5828683cb0c4c16c869a829f016c968872c8107053c078838d1376020a04bc2d1054d020e012814f0be2014c1c687b700a600940a7838d096a0c54041809703ee1e8c98386990d6e07b40fe800d021a0a5c0f2884302690a5e46a843500324cd20f2c31305b21d3a041c025029e17dc1c689bb012e4b84012814f004e12d40fb941300a60e340fe80e9260e043435b86c9052e210c0f281350f3e19a433782c105720a9c07e83ab01063f7204bc053071a1edc0a78025062a12d40fe810d25c2009c0fb94130e86210c06f879123fe0b0404b4315804a17dc0a743138d3623b40b5816f1fb909e613c81791389074e4d281d302d605d47fa40a98152009a096c12d028a0632010c02100360372185d14f02d64b22183c053071a1eda0e9d14121fe05bc7f1414f80a600941c693250e86506c270930703da053ca5c846d07c60c1c722414f804a0e34029814f028e506c3c881d30327064c01341d3804a1e0ca0981f70e86210ca0d84e103fa043409a838d00a6053c0a387910402074c1fb93071e86007418582350e990c2e012884303fa0804270810d0e8607dca0982c083a7009c16087ce829f0094421874303ee07f409a84e1021a014c1c693070f06506c992829728260804185814f0cda1e14337802703a63d0c075891d0501074e16081d2829f08040fb814f061752e423683e31c8a07b4183c011001e5084079414f829e0fdc8668e40829f059409a814f004d0bce8c9870923350b0635c82c103350ba62518026829f053c17786b90336128c1d5863685bf311c0a28d8885b305a40b8816d1fc90b162238c7484f341340b88ff484bf00048ea853508b614ea00fc01f10bd069637b8025034a18ea07cc71701f1087e207802683b7076c16f41f98ab6009a0f0c3e7004d076e1cc83c8834b1bdc01292ab06fe0af4256419b82ca07e20c1c1110226320a07dd02122da059c89140ed81da421413a90a681db09cc13b91da81af22b40888e5e81531d6ca28901f081248aa024c0d71ce607a40f6837d01c6012425b810d0c0e009c07780f103c607ac0128083015202bc3e485c508de087c7b740af8aba0aec26940a983da0df40718049004e07a425b810d004a07ac04181e30b02181c07780f101ae0e9c0d9931108b2073c390871f022e0a148ea80fb0902153c2bc830d0f2607842c685830a2204240c1881f104e121c718815880ab004c00d808a8093035c1d380ed03c201240f6837d01c602a402a80ae832f0ce42338304815f16340cd80f30dd20ce42338e1d05961fec48883d10d0e263c397808f10de0c12054c1ed06fa038c06b804901e60e9c07681e10b1a078c0f481eb004a02a40ac85c50942157c27e8939105222e41e385e904f207148388181003902a61d380d703da0df407181eb03d2078c07681e103b60124079858d0f92020401284ef09b216a4300832d063a175413c81c520e218cc2694049874e035c07681e10b9616340f181e903d607b41be80e303660694162825f05b20aec0f9826311ba071405780a900920a8c3f28279032e0efa173c0250b010b663e4825f874e035c0f6837d03d607a40f180ed03c2172c07581a5058a009404c80e305b216442c681b302b2171425084fd0ade20ac414885510ce22e41e385e904be071413cc75502bd097e25084fd022200940ac81db01320e449c1839303020c2c093825f0e8209e480682e58106009a162c0250132038c16a82d90b020b9c0ac846f09fa16d42b78825105a24440e2938307260604162800321820b943b9848306861f0a173c0e30f92244415d81c503e50b6616e84d885ab045c195855e834b03ac1d380d701da07842c681ed06fa038c02a819b0dd20ce470e90d107ee0ee434386ff00b5066e154872d06b60d34342868705ce1d5c515878b139505560cd802681db055499b81ed06fa038c1ab80d705aa138c3df8027062607ac01283a705b2188422e86e904c60ba47a582c900461a1c1ec80ed03020aec0d242e987720c4434381a685b30c4c186831b1e9622bc30882e685ab07b41be80e301ae0e9c4c482690dd21bac151830d063622ba163c6ff27f905560aa815b03da4cdc01381e303d2035c16380f3277202ac16a925905b10b1e0f6802703c607a40f580810d1a0b5400a81db004a160417484ef058e13642ea832d08a211da174c13d05ba045c228880285bb1f242af42d9802a074a16ac3a701ae0df407182cb05aa0d341f682a30dd20ce423383050f7e0c6c0ad81b311061e6216ac3a703663b7419c8467284d09663b490910886) (q (ReplayFast.packedGroup 6 0x3c438f8721037e0e1443a915f050e3dcc13383bb068239020dfc4b701de1c7c14291d5097207ec37b81490ace4e844798673039e003c11386f4829307c417380250ae206fc23785590aba13f42e285db0291070621e81b388de15641e7857e835b120c0adc15b03861afa0adc7c90ba900560f5801481c7069403c80af8f9202ba00ac049002a0cb400a84bb00920abc21e401583d2069403c8015130e099402481e30f6a0b9c0d680e3021a056c2e284fd0aba10f42ac85d7144624e4412882f105a11bc37289030f86145c29284a482b701e409dc7c908a5038e13286f8802b00541be80e2802b07ac0f481e302b6005409d81b30bd213f43a2855f05ce3cd413888290d3222e433283150b8a13b47398485078252fc24141b38f9204ea0adc339074a04ec0f481eb009214ac0f182e70366056c0ef81c705921dcc09e837b0f9217a40e0855f07d617120e3c609292a23d447581c7096e15e427441c781e6016c2368556836707a4024852b0596078c1d281b31c3a41bc0e3891107ee19e46fc800f1e3a0e0c1de82ab0f0a2752155c57902aa0794155452b874a1eb2274d477042104ee09d81eb0aba0124229417d8aaa16bc08984bf0bae05141458833106a22dc2a087ed09d205f41d4852a8b031aa431480a289df13bc2bec7c909f90f1e27e85e90afe157c145883300f222dc1e3855c8af70eac8b845678e42158e07882108ac34754911452187720c9a093c1150e8a0c547be81268a37146c290455b8b724fb220bc0f108f2156c20b8347075a49822add2af24ee0e5c94c45578e520bec07145538aa6155c9508397256d155e1f183a7251d154e93e9261075e49b22a2d22d248a0ff481144e389c6414a0a1d05120aa414c3d581428a774b3495483a1250914de3d581588a6735ec0638c4685231bf434582910cc21b9a294c52924d240c41e6925a8a5314a41fe83a9251514a681f83a120991486290926c89c7138c9374521a51e0ea4828451fa742405228ec7150a37146c1cb83b1206d146e93083e720890ffe1ff8397080514666bf81590e8a348a136c72d04da016a279c3ad068e40bc7ef915102d63fc21dac3b50a0a183c24b8019265113ae7f383af1fc1139e8ca83e722f5138e1d483e72521136e26d905a89bb461c8c983b11fed05763ca815c89b70ec494c44d98f9a1d6226bc3a923090ab69fb9331266e0ab220cc419252641541d4927089ab0f8c1f79054897b4adc1f3906289630f8c1f79050895b12b425883c3043e416a258d045072a4a62256d063258e0f34950442b88564922253d2a9079a41aa251c4a120b640dc1f690628943128493b839524f912861f783fd258d12761118de10d4632e224dc3e707b249da215d02907ce48ca20cc41924ca0ec481d441987ce10aa162c331083109663b482c504b11266815924b0762490224bc61107aa10d224ac3e905d235a2248c731094e1a8439d441d980e0444171cd4d02262f4a0c1c183094d05d60b2813505de4f5410583db0c1e124417181750a461ae20bac2e9265a05d40b3821f0e164abc94791e7232d0b8e24883db0c9e082c92c93d50ca647ac1778165026a10740ba816702e6125429186b905d24adc0b2801504020e242f987b300064aec17187ab17a619ec6a64495a15e4b1c22392ac89230f6c327820b27aa194c8f58165002a0b9424890632012419c17187ab0bea17dc3d99059062a3532248c165002a12e438b86b8883b1074831417582ea0ff41ca83d9225e47ac8a1448783264d9c2004485840603a473942eb866a0baa241c5e903861562109c32d0425114e15a862284131af410442e788a60b9a240d247245a0e9c91c445385ee129c06982af08a5104e2d9884b2702104a0e5c201024b049431882af01a61892092c1a5024a04320cfc19f03950af624082bd0985120610080e288f71c4c00644778f9a2d7a22ec34927e50af6012810d00f2138410082bd021a138403c87cd05762ce215ecb67057a2caa22ccb8f0f9a2d8a22ac7c9091911462f0856d2991110e2fb8442889b055402d857327f9053e4548519029d110e18a8442829f053c39686ff0795110e0e19032801300241a4931088830f341ca90e8887743b41f690de887340f41cb904a885f49cc94a83a920ad10ae824839720a910a601f80430dbd10966ba81c31ad1108e041886c8843178429d4375836a0652155c4b7021907260e48f1c8503003c9fe41858fee0612131c2ab0f9a0dd200bc2cb070a533c131863d22be0e8c00b8280883f1bfc97a441da09e111c7e3440f906e20e441d87ef1276103c3e1419d8f421e7c0ce872c88370d1c8124419862a0b9423b41218bda1064090841b188201e43e48c64883708042f644198402310220bd28f074249b220ac7c90bd1104e04e86a308a9104613e9310881f10b4481852109211036065840d120d067639b819c881b19c4015435586aa3dac13e40658d160192205c04505c11026204840b24e20e84959440b875a0e5c93d4409a53a49941a3929280b316dc02c4407875e0e9c93844058ba60a541d680ec8807485c11a91d88803093c4e3838d068e0ffe90782352399009e214802687fb106401343ef8836009a1f6c417004d0fa624e802687cf105401343e38826009a1ecc41f004d0f462a98026879b103401343c38816009a1d8c409004d) (ReplayFast.packedGroup 6 0x8341ce938a80af015c35e80d901a6171400a857f073a177c04780d5045e08c41d18699001a0024237930d03c2038c19a8559041e208c48885e9027a12fc1e8888481c748e4124825504ae000c81f88e325190366069815680af035411880d302b60e8c34c800d0012009405787a501b20b2c0dc8149041e015c396829d048a055c1c3855908de0b9c19a80e280af1a1c02b8387038d03660698025015e1e9406a823102b61a64004857d28760aec10b80d90006208c10781b2815f034c00a8596811f0354069815b0d3200241878339061a023c3ca857d015e071445f882305ce09c420a40af804a056c2be943b0f4a02bc10b93a1262e214c2e240d98abe12ec27e85e901b21d14091408f8672035411880d300121cb449a8d2d023e0fdc0d3882307a6008c04786ff0346016a0d3c0d500121cb408f83f71a5a0ce4187833d01a61a640d388bf13be50ec004879302aa068e00581570301047e06a80090e5a0c340d1811e834f055c0e841a381aa0ce411880d300121e4c4dc83d3041e023c0ab818108de156419a800281ab069c06a86910e3a068c0ef833f28e607a42b581a70672035437581df01a61c7434881a3067e51cc0f4879313720f4ca1d820f27aa056c0048025138e02bc2be841507fe06043a28407278d07a619c8009262e05547a19159008a10020efc1a701aa1a4438e81a30dd60cf41d18009002a181c0ef85791046008c37f805b031e03943e841df8f2e0554324818f00460b4c29041a380121e341dc86ff0c9a100206ac1a7001203543c5872c81ab068c1d182a506b6069c19e8009064e035439683a30f2226e40ef40d5854e0354152835b002a058c08281e30f221cfc0ef41e380121cb20d1c0090345069e0d3877d0dd61a720d3c3a303aa069c0efc6870e3a1b0a0d3c3a303aa00240d3872c83ab1de47dd41a7879619340d341d185ce00940ac85e904e213f20e7d00b047e46ba0dfc2af03e5055e3e4815a825f1a1c34286ab0796055c09741b986721de43ab8e2d104626c20adc1bf004a123400a83b302b206e431182b1034a134c37c860b066a056a0dcc1b905ce00940ac863b117e073a0dcc0150372080c0128159041206fe0128159037e073e15d81f2838f005410141bf804a05640238452836711bc19a8558835b03ac2e041a9a81a21dc39740bd8d8a23f405e88ee83430e5c7f9419d8dca0bac09041498f4e0d8c1b283510672119c219413b897e15544a741398f9a35ca095c3d9068e400411a9010823f0c3c654407f87b20eb41a3902e803f47b41ef84970a09005e49a819c801312e400b82e7003e01fc01284b70012124c3d280e38f92038a00bc07f0f9212dc0f1801f0972124c0d980170879038e23780ad0ab1007e25c8027039a12dc25c812b0272038c08f826100fe124c00f839b04b504e600a85a2825712dc0fd810d01c6047c130807f0972124c1cc81cd003e096c49c87870bfd047e071807f097212dc2498017087e115c2168413004d038e25c84b70012124c26084cb085a01241db80170c5902b6216841280ff12e401284b70926005400b815b076501260f584ce804f07d41734017802e034c25c8025096e06b425c84b7004a00240698017004e1af430387a500921c8c8f582bb08de15742e280a703c24982024c4b9096e0094004804901a6005c3d286f700fd029e15d86a30ab1009e06984b9004a00243d284b9004a12dc02480d3002e009c37b800900ff0aec249823308de15642ae84830bd215fc2d886a3085a113c0d7889b1142153449685c501b2221c3bf85e509f9009e25b810d002e034c00484b9004a1bdc249867f05ca01fc119846f0ab2157424185e90b621a8c216844f062a227c44a802680ff034c00484b901c5005e078801700fe029c37586e90aea0cf40ea40a7802e01fc07483a313120a9c154822f046209ac13d81a9067a15d4284831b0f3901fe07483a30e420a9c15482311046219200bc01701a6012425c8202802f03a400b83a30fca04e40698009096e12e415182a90e3e1c84078807f098a047c05680a70d9606841df411f8b8600944e081f1021a047c8ea934526c6144203fc0490972002401284b701de07c44e0810d05aa01fc8ea811f89de1e9410b82e5201609dc7e0407f8422153c3d282e5057615fc2e281450a0d005e07784b704d209ac21a8363069a170c0d880490972074439a81a1023e04ac14e80f1002e0ab42f384f50a0a159a00bc33f0d9614f403f400981de005c14282f7027612e400481c7037e52540078148837f12e417b80170012071c07781bf0275071e02486a7040506fe39386750dea005413382970405052643b83390291005e074871f002e0e8c9884017896e005a0ccc267077224720adc60b091a0f3c311413b896e073c00bc4b9004a124c00b401f802a15241e283cf0b41005e17b801502760702004c4b903f6009425b849301de03c40f481bf0012005c0e0801f014b0d04400828902b638e200fc49303f607041c293a1066e0b2c22a85610292007c052821082930b2ca6787230cde1ea413e8b2712220ef2052c3370332509c3a0854f0aea1e3c39386990f92182c2ea85ab014a16a200bc0ef002e00260df80f101d203bc25c81fb096e1bdc0a481c7039e4e8400441c783e212e40fd885f0435002620880090e46475410841bf81de))) (q (ReplayFast.packedGroup 6 0xe5c1f1929683bb000c1cb91d6802b156c00a41db85da00520eac40d002907462268014839b110c00a41c7881600520e2d4f3002907061ba8014832b065400a405980b20052065c0cb002906fe21080148377114400a41b9928e00520dbc8c5002906d6a0c8014836706d400a41af836e00520d4c2e10029069e3a580148217042c00a40df81be00520d2c4f1002905460a88014834721fc00a418b831600520ccd3ad0029001600280148303203400a417b837600520b0c5e10029056e2b4801482af15cc00a41538ada00520a6c5b7002905260fe80148283079c00a4129896a0052093c5f9002904962fa8014824717cc00a411f8be2005208bc5b9002904462bb8014821f125411183351af5041e1a3922a81c702fc46940b381660af205fc423012502ce00a8201002a043425a80bf0166005437b84c30f9a1e0c5af860716c60fa40f08717251903662f78014817f005437b80bf0cd2080408684b50b7202d4376931d0d2a11d405893bb1f22130a063c4ff002902fe05f80150402031a05fc015040202fa06ac66d02f502fe00a80bf021a12d437b82ed0bc2535438d87cd08b24a440f08b5e817f005405f81f704021c1c00a86f709861f342b6857305b62d8c5af838929aa04d40f0913c818f1b7423b40bf802a1bdc08684b5002a19a408685b90ae602d4376931d27761a5426640bd8402005205ac0150b7219a405d40b3802a080415b40af815e02cc82b83e320d102ce1f783e7257902be941903d072649ca053c1ed0029029615182a925ea0eea000c00106be1e543c783008123005440684b30ac9023e0fb8014810f45ec941852724bd015e8bb9185074e4652024d13322f605ac93a40478bee0052013c4d90565005600a81a4804b229c12a84d0802b009c0ab8027002a009410180a7008e01240d981c08093002436280bd12261b4a012c0090092021c0798099014e015c047802705961acc0128953002a07c432d8157048d021e0538057011e009c02382cb0d660d040128953043a0f6c024800904da1c94a3280a50169015e023885e8093009c0238087009202443bf8047014e002402b899325fe021c0138015004a055c057813d017e026405982d905cd02fe2c38355064e10a40d486de815f029c04386f9004e002402b81570ab211bc21680150afe011c21e89930db606cc1c54091814e021c37c810d0012015c4c986db008e009c3da815b002a055c2bf843d0b8a156423781af0bbe0514063840f03b9015e04380a7008e186c8b980af00ae217c3bc82d302a60024396879100aa0754191834902c202441aa40579046021c01380470dc2015a057c0471ee5015e0438027002a015c1e385c4810f02bc0538339021e011c165821d070a002405f8087031203548b988f50c36264a06ac0a706720b2c10e8199070a0c8c3be877907a60c5a05fc0a7004e022c0378071033250040ab80b4815f029c19c810f008e217c04583f900de21f2053c027008e084a047c027008e1b8202bc02702ad012642f86e0804f073417b81fb0012015c39580a7011e011c0128049015e188c30e839d0bbe0f2401340af855e002402b81bf03f61cac0538049011e15442ef81f503b5029e0238625021a1b141578630811f17f40474049802a011c0248626811f029c04781fb024a02fc0a280a7015e02fe17b8049855e0122057c05703f60494172808f03f20024396872b002a0bdc95581cd03ea0da428382e7017e0cbc12e838f0a5e208c35540a783f6049404781f9008e00543138145039a0b9430e832f0a0d023e023844905ee0abc2e8405783f6015c0928047001200541cf82f725560cec0e681f505ce023c0538141027a02141ab81a9017e26643c4817f015d02fe0fd8125008e009426980490c5a15442ef81da815f02fc0888217015d02fe02382af0c3902be883910f02f23f6a053c39f25560cec047877d03ea073417b81fb001223d48b98e050636006400780b901e6079413780be811f0d2c1b3876f063d015e023839f25560cec3bf834b06ce0c7c0b088f4808f011c02b81fb0249015e0ad804705ba02bc0048057011e1cbc19e83a3001204bc3c7815f12220534340408f815e002419e81f10d5a029c37483a3004a023c3d48687025e0ee43cd82d30eae24449b287e1072205349d240af82b6011c086833d015e181c3e480b58012171423781b303c23d7c0719239047a484a055c009025e02ac340815e815f029c02386e90dd6023c34386bd004604342af8e2d0df20d0a023c01502ca011c05781070252080a057c08f0d0e034c08b815b02ca036427e82e5014e0f2c41185e9024e02bc25d40a78012015c395408f8012015c397404781a6055c04780a7008e1664004805701a6056c00a857f0b8a12ec1ce828b1066209c05a82e706a6212c2b785e90ab2026441185c0816b034c0048057002a15fc1ce804705960ce40d8883f070e17a421989cb0a5a155c3b987e0814f034c0ad801501b215fc2e284fd073a177c0a283c905ce22fc053800910b208848389343001e4cac02d40a7802a034c2bf85c5028a015c0ad88bf030212ec08b801d01aa029c13b80b505ca3f0206ad1bf22c20c340e7408f811e015c06a86e9004a034c23384ee811f015c06a86e90dd61424069815b011e045420a40d580121caa047c2d7022e00540ab857f0b8a) (q (ReplayFast.packedGroup 6 0x2fc99483f3003207bc26286930f46167a01ac71701d1006e01a8009271e00d4094800901c604a400d83db003e029402387130e0e14ea052c0350036002485e4035808e029405680350252006c1ed801f01d2007c4878713094503a6389870725a502b600d8033001204a405f803507b6007c052891b008e1c1c83292c907fa49fa052c01b02520f6c06240358e2e007a019c1290012214404193d28037007c38b801f00124bd4019871300361c1c96986490069017602a8e88806b011c3cb4033817a1904321836f04ba007a00dc00925ea007c094801b0066119402380348067006c01980c48037002401992f50c1e007c435932907f6023c00d800f029204cc05987070e2e0c2c07c4035a3d6082c0f6401f8252002400f803500ba4bd41ed405d824a03a408f8035003e03bc094800900ba193c27b83df0022003c410802f0a0651a439c835906c60294378405d80120524059808f008e04a401a91d501fe007c11180ef09260dbc02e92f5034d0176142811b052a07e46ed8c0b015a37ca01ac047003e002401a938f0ac500d600f80090de2002400f8149016604a404780a72662243c9d092d107ca03fc02e86db017a03bc249845d006a4bbc084938f094504261118491093a0c4c21685dd091622944138e59109a264408481f681ff007c094800901fd0316023856280bb017400f812900124bd41ed80c501ff02fc98e40c5825201748ea8009017a023c5f082231af610b40778493050a3e44119841302b10176004801f01e2011c02e938f0421017605e80091af604a4111842d003e1b6c24980a7188e1a5c673808f17c203a42ee80ef07ca4e84339848b08ba4c7445292ef104e212c119401f818a04a40048223008e03c40a480b3003e475410893a100ba0c540e192750482483202ec0470292023c00f812923aa03fc06280f104220fcc994805d01d24e841538009014e0674686405d83ee062c17e80b8803f00240a480b301d2029c078804701fe031405e8129044603bc00f821127420fcc153819f034a0b94a428083050a07340f78d0c803f00240a480b301e2011c062801f05ca017200fc0e904760a9c1468009025203bc05e80c501fe047c078801f029202cc0fc816f04860f0c1269002848707a48218fc71faa018c32f8489048505be0bc83cd02de0e5491e830d231108ee004812901de02f406280ff008e047c07880e9003e08ec136826f072a0f0c82382931fa109be0f4829308823f52136c26d04de087c8788293259109be7e9829320b909b694d829321cd08ee0048129017a031402380f101d2052405980ef01fe047c00f823b011e339c5e1836d05ca0b14593805d1a1a502c0fc8d1084770b94a02874920060f0c804419f856a14cc11d401fa7420fcc99482a70032003c49181a9050a0694a46819f003d069667382bb18f503fe0238009025202fc30c860f018a02f407780ff274219e408f80f1024a084425683db07be47540a88011001e0a1421a802f034a098c24e81e101da046a0d2c7a30a061eca07fc0f1001203140d28149016604a405f86190c1e02f4077811f014e023c07481250fb60c540fc826d042219dca46819d04de03fc7c8826281ff07dc9cf80ff05f204c2137c2110022003c21a932b098a067c2cf419d82520024111819d1bad09b61ed83df23aa00440078285086a00bc13681a7033e140a136ccc504d30ac46c441a5829203a41538009018a02cc1368d11017a339c1348315034a3432136c1f904d303c4a3841a5834a099e3e48d18818b02f400480c50cda19ac337804701e2052407480b3054e099c15382e504d212ac7eb4269856a03f2133cd0501aa0b947e9905d0912410206ac31503f234340a88d10818b00240778129018a038c34489c30c860dbc06a80bd0012339c157823284cb339c6828c2d1a22164c68640c5818a002409480ef01c61a244e1864306de03563e49094818b03a400480bd011e2f8406a82a723c6002405e8d7b0252088c07780e30d120a14321823306de027407680c52166122483942618dfe0f7a12ec7cd0f8a056212dcdf318de12a40ac425791e61cb2123d13307263f7a122c153023508f628e84e30dfa146a110c221047a0f8c1cb92a4847b49941d792808427084c8a14231875e45ea117cff51fe20f8c7fc4227a0ce135481d4221a576101c949421da52a4af41d392728437484c1d3920a842f1ae417482ee842744dc1d3912e841b04343fc81d283f707e416681fa8413082406388fe841347ac1ed820b07ba183c161815483f707e40f0928a83bf07ec0ef4203822e11c42c7812683130624053817e80ff14a403f8529040640cc1cb9040840714a41d883e724b907f690f8479242907ee0fe838d03f507f60fe83ad068e497a0fec1fd24d504e63e28138840305840c041fd87424a320fdc1df07860fb492d41cf839e092c11a901882570a64095940483df05840f741f182c207c20fbc4c5019507d60b080c70302148a0f9c54503e60f9c20d41f3a03e0f6491741f1822e049a0f7c14d03dd07b625687030e1e1bf40f4d2a3079a4192083c1e903da0eb408341eda45a0e8491c41eb83d607b495883c3252107b61c683af253507ae96492a3075a4ae20f3c1e71b0507a691d9245072e48ba0f3c1c30445077e0ef926924ba0ebc93a41df83be4a2c1d392ac83bf) (ReplayFast.packedGroup 6 0x52d406393b8805b006400481490166064c03f915103a500a6014802d007a00fc00c814901660024897817702d648b48bb80a701d2063a01ec479007900fe1d08019029202cc014802d007a00fc0bb80a702d6002423c8107230a032c0c7403f801211e489b403d801200ce0a481df00e2007c1158486805b00a40a48009008200b4004847900661a348bb83a1230900ce00c8149016600240b88107011e1e4402a80e2805b4f8c0ef40298292007c11580090052077c038848680530eb41a38019029202cc00f822b018200a433686690cd60a9c931828f0e120352014c01926820eb41a3801f08f208d48e3401f81820064004801f005200b40a480b3007a0d1c1c683ad241e482484780c7017a023c01f911702ee00cc900403f808214fc9a7920102e2459201ec019001200b40a480b324160fb41d0921b2426423c06380bd011e00f488c80410a7e4d3c901817122cd00f600480b302ee480c019c339058100b6016920b07fa404a016c34707b24042014c00900524e8403f402980520e341a380190012052403788f901660c54700802d0cde4e1434488d300aa5254069803f0c22190c2a38473032e143c0478217221241dc1398032805b44cc0248177061a48c2014c019001200a40a480b3062a00b49d081de806732443e68cbe805b052447c806f0032002433793850d12234c02a949501a600fc02086430a8e174c287836f192232fc3e98cc080530064004819300fe03cc1fb81490052031c05981f304f205dc0bc93b91fc5007e004801f12e6007c01683e300664e8490f4033803e00b41f384790a3d00b600f93a1241900a6186878b0215007e00c800903be01fc0a4802d241a478c33793850d12234c05e803f138611cc0148405003d00b6016800900fe05240ef8019072e48548f1866f270a1a2446980bd007e270c239802901da007a016c00900fe05240ef801924d248648f1866f270a077434488d3017a00fca3d89c308e600a400fc0e7191900660048149003201ec052801f01d602b401e8043005a00cc934921911f20c3402c81dc8067002400c807b014a007c07580ad008600b401e80330cfe052403081fd11f20c3402c91d680c3002400c807b014a007c07580ad008600b401e8149072e483447c830d23960166124810680874384873839721d500b60048019003e03ac0568059005a02340214059a152427c1cb90a2805b007c01e8149005a0fe2021c009003e03ac056801900661bdc02186050bf6199c330928b24ba428c94d84450e3a105c13b85808087007c07580ad007a00640a4806100b208d41fc804323ad018600f814900aa002400c801f01d602b494590a9051e018401e8033014e0524036851500d208b4244884925621ffc38e84170052028a01ec009003e03ac056807b014a05240868019007a49a485490eb23264a2c01c808d00c6027c90c828f0cce02fe05f813f10c102fe10387dd109e08b204fc00901d642a404680390102052447c938503ba032402082052282033c0b487fd107a18e404f82190896035a01ec01f01d602b403d80a502920064019803d21c2427c8bc925d011a11fc02c920d00de23e4a4a938523960a340168041040a0c9407b913080b311fc379403d803e03ac056807b014a0524086801900661bdc1cb90e72146461c0468039088a017c01e913900824e1490a8207051e195c166871d082e028c3fe8807103a1f5a01ec01f01d602b400c83972146111401c807b014a439c01980090292043433f8169020e01640fe88f90f22475c01e840880b303dc046801f01d602b403d80a5003200cc103828f019e0c943fe82cd0146016200fc07b02920434019800900fe007ca6a407b8012031410140198066002403d80ad01d6006427d8a07274204aa00cc07b015a03ac0a4810d003202fa03dc0330cfe023c0a4800900fe03ac02a8203021a01ec1a383a101960624178817102d6041c89b879101c7066474440cb836601fc0b081c10a861a3418880e3226d01ee0a4800900fe03ac101808f00f6032a074c16100fe06cc0e085430d1a0c4489780e382ee041a065c07f00aa06240d980e3029a142c0cc8767019602e404540e3821a07e418a8dc11ba63a2419a912f02d645da03dc1b3037500661ec834701d6002403f80e300f600644ac8ff081c74cbc019401980660024075807f029200640e440c584020024075807f29aa00ca05fc033001201fc336808f0292006400f933b296a3c740e940ad801200cc10180a501e60524086801f211d02960a4810d00660024072807f003e1a9202cc71d082d00ce00481df032601c412b401f8066002400c8059014a1e2c00f40a58012029202cc66d06521e6c1fd8479011e0ca40b2805903c9029623c81f280b33c74994403380121e1400fd1510215006e788883505ca0cc470840198012031ca6a40098252006c023811f0032002417a932f29aa062c3c2898a801300640048047003e04a4019805901c61c4c38392cc80b30064004938e80670064004938f01e2007c01987130e0e129a019c01902520024071401981e2011c00f8019018a1c4c38b8707095a00cc0f492c88067192c0194019811e0524078811f008e006c0a6812927420294998818711e6131400c800f00b2208405c859f27ba5212052c11f008e006c0a6801f025200243898035001a)))) (q (q (ReplayFast.packedGroup 6 0xbe26281028047246c0ca402183b6071a00ac01900120054079804b007a00849fe93bb0c1e05541f9816103b50086004801501e60064025803d016e11ac0538149007e3e440108023008253540178685006200cc60a804903f2051426e8b27280901263e487f280670024019402f805e010601180210032002400a80f308d63e4401f814902aa4e84998860705f61ca405981f921ae099a011c00900320054079804b007a02dc011403d841222c40aa402380420064004801501e611ac01f80bd0292008c05981f9005e05549d093310c0e435c17d8ce6805f008400c8645001200540a480b303f203cc01886890cde5012011c01900120054079846b1f2202f40ac8021007e012c04c808f02921cbc37f82610e565354017856f00462092017cbd9162607840fc82e52081008e05e81491266008c1458b2b055e208c1e58b3e8047029c05e800900664f02010c01900120054079846b1f2200fc0258099011e029c05e8149004222c405b802f004605645b18bdd1886177c1ce856f104a24cc0ec87c505be00ce411812e804700fc0108009002a03cc00c804b116202dc2358f910576008a017c029005b0dcc6714029a7860ac4011c7c9198d00860048019002a03cc01f846b017a055410493310c0e02dc17d8729023609a468840158032002400a820903e21c9200ac01900120554322801501c2029c05e8149005200bc01093fd009e021401181a3005a00cc1e8876c80672d8c3e48b90805b0c540fc8d7f00571f246f34023802a052400480b3062a07e40e98dd307d23792010c009003205240538015005200bc05e802d0042020c36280488043029c02080210292023c00a800900520064017802b07ae053401184c7059e04c43aa850c8047002400c8149014e0054014802f005603840aa803d006600b402880190c8a008c355866f0da2161c4dd4051805a052405e80a7002a00240148019005e1ac435a8048805b029c004801902920054014802f01c2053401640418292029c0708015001205540148019005e00f4015803307ae0b4402081011102002405e80e102aa00640a480a7002a00a401783d705a200f40158033008204048e992e70b821b1c1078049816607e4131404189922a72019c14d00321914039937b02c6137c264850d006619bc3448823012100ce3c8869c80570534070800902aa00640a480a7002a00a4017803d0cd600cc039937b02c6137c1d1831b09920a94286826b005500ce004801502aa00cc3c5831d075a1ee2019c149003200240538015005200bc01984f923a60554070803d01661cac335815f041d00ce00480190292029c00a8029005e05543c281b3121500be0aa8645021a0f7c1b88013010a08341ec83ad1fc205ac7f94029803200240aa864501c2029c0b08029029a05440e284c50cd601cc14d802f0b3e025413f803307ae0c6418d80c2806705840a684c50b3e02543654029801205540b0801903b647aa00ac0e1011e052400c80090052413401981552082191400a804123d64ff401e804f20ba3f94384847d03ea010e47b80b28083005401fc009018d0056004803302aa052400a810d00320dc4053864507be02140f283db029a06cc3c8850c802b0024019815500524134070808f014e02f40a48019007a417438490410012413482e847d022e03041e08015007e02cc6bd8ddb17fa31740eb813b028a20d46eb8ff70a8201cc9bd8163029613240c2403f9f8a068c362801f04e6401c028943c803f323c3e48cba802b10dc0048015003d00f6004803d0e3a30740c0403d8cd2045c004891508ea10c4376403380ee4e849979470805300a4019807725a24cbc0f14029803200240aa802907623de4125823f0006486403a88e6805300240a48019251600a426d803305ca092c08691d70d8a2172019c14905ca02ca014c0e12146002494581550d321c5422380290446045c016cc1d024d00a6004869901c200643228149035e05340938c1d05ca043200fc009209a416c82e90410d16197c23e848f1156240414886e7202a0a3440440198052007c00c8009005a039423c8042805b00a400c8009005a438487583e71fa500b600f80091f6e01fa014c01f005200cc336803d061200b201ec01f08f200ce0148019001201fc07290e50742437a014c01f003200241a383d9005201fc7db8fce80530eb41a3801f0032039423c90dc803f00640048193003e00a41a3838d01ca438a014c01f0012064c00c80e50875007e0048193003206f400481930032039487883e321c1006601e8009006600f423c8019007e4d04014801f008208d48e540418012006401f93410052007c11a81dc807f00fc014801f0456030400c866d0cd20a9c86b82cd1a0a1c2494d839724f100fe014801f0456030400c8009051e00fc020866d0cd24a2c15381192561010601f80090032007c9a0947c807f007c014800904824ab201ec0c1007a00240a4819300fe03cc01f80c703924cba01fc0090326535403f403d803200240a480b3032601fc336803d03ca1e2c08583f2807b00240c9915100fd00a600f80c100320024014819301e60524059802d068e0f642798019029202cc004819300fe08ac01e8ff102e207cc8d8812a805b006400481490166064c03f866d011e03cc016803d063a1e2c3c8810b261a066478e403d8cda) (q (ReplayFast.packedGroup 6 0x22e1f083228113045c33980ba805f00bc00c4083808e01d203fc819076203ea017c02f1032059c0b983b122d901467fc83af1fe900be00c8051103205a47fc83af1fe50066017801922760ec48a1407b86720c1200cc02f00320e4c89b407788be4f5203ac15700d24f7c0a9814907ea029c04282c703a201cea0f801680d301a4036c191014e054c0bf40318062084a034c3f500b5018e11784e707de0e4c8bb406183423fc202cc3b1043e4652028d02320420ebc813404d809a120201cd3310e590026004919521da42ac935928d2436199c046828f007202fa026c04d072e0f8c91e404da4620ebc915404980121c5c95b4043811e04d2020c3890d720afc0c140338066002400fc51b0086007c29a80410762092c8ed4041801200cc28d801f0a6a000c1258042803f01040ab801e808700cc004904520a20eb426d80d900120224019851b008238ac8229051075a136c0248149011e029c079871b0a263fa4026853527760c0c0e782a120d61cac23e8042809b0024019904520a20eb40ab84da8093012c45893bb009a1182020c009006601048229051075e418a020c04107260ec49504041a56e087c947403f8396130a019c033078200fc2518047007e00cc25884bc807f53540a98006806700cc01f93a1008208fc913404180920104019805101125354997800f277606fc22d80c680934e840208033007e49f4908804929aa19b40dc86888093191c11c91ce808300cc028803f0112010493e866d22a20024936849b02f60124086404191fe058402081a90022003c99483330c1e0f6c28181a680a33e8c7a886450a710126936917d093605b43ca842a806700cc01fd037000e00f60a9803c806700fc0194041876a47b201fc3950cfe00fc02083f7068901061ca8393007e4abc044816104be094c8f8403f8726011c01e815b0a6a094c001403d82ae00d699583f30c1e0a02019c3930cfe1284023926c806300c41d783e3225900c689d8397226500be2758fe28053011c022837f26ba507c307891b005100b69fe80298e5e005a011c42f08720f9c1d892668033087c1d78fe2802f4bd40038009029202f4053808f024602cc00c80eb0046016c32980168047001c00486450c8623ec11e851b02ae054c20c802704c61eac6f6817d1825005e00c80eb029202cc97a8009006a016c327836f004600a41d883af20ca418c833847d002d00a6004800305ca09348274023806a002401182e5207d008e004805b000e055c92c80b7048a008c1c992a104ea4762011d04504ea400a00cd2f50012006423983d50782191432786530da60dbc01a81490166023c05e800702a60914010c0ed04c600760f08bfd1bae04ec6bd4019829202cc0038123011e02f497a800902ae054c00c82850042191447d8795004608f400e80551d12057409c800905d20ddca3d818280470a140038149016602f40048223048a09642e98331021d0086142800702ae002401a8223048a174c00a833517f900660a480b3014e02f497a800923aa191c328805b0aa600d4110836f01ca23e411182a704ca195419a80178f56378200ac00901da174c04e8397075e0ec47e3820b2141001e0048019002a011400f800723aa0f7c4bb80eb0e5e107c0114007802a002400c80450292039401080eb03b63074a0f864b0b1a005c003800b270a00a4126801f002a0084866802d075a100a016c009138d00a600f824e802f029c0ed858d001200540758c1d002e006400a8045283e023c05e802102920154045818900de00b40148322805b005401090cd003e0064022800903d61cb404b80fd031a04b40fc857a80531a4433881d50dea1fec05c40178032002400a80eb03b630743258149003e02cc00b800903b600540a480b301d630740d18019008a507c325858d017a001c9c2801f001200540a48021219a00b43e48b6300522d7a016c0150042433400f814900122e445c1802983c2093c4e3838d0805008e00a8021219a007c00482fb050a101408d401f802a007c3348019120a008c004931d06fe4bdc0d64023822e002438e812701d6307200fc019002a00840a48045270a007c014802d054e008c68880bd0f9a338a011c015029200640229385014e0084011888d003e00a401682a70166423c00481f903f63414614814505e500b607280148053005407280150292007c05980190042008c022938506fe435c0fc8055017a023c13188791e65007e0048019002a2414053802100460524022938506fe02f40728079011e230c454836b059e1dcc00f90d7005a07e4014402d805a1f245af8db5164100b65928db51705007e00c8015029201149c280e5054e01e405e801f11b62cfa00fc019002a0024482872b11864b6407580e500f202f400a8149003201149c282a70042423c004801f005e07e4016401f803e07ec63b402f801202842804023803200541bf89050012008c2c6890b005e00c43aa86ab0e5500c600a801906fe2414011858d12160524059802f006200848478045270a002405e80e50ebe098c0fc81fb21ae09746824031803200540a48045270a0394153402f8046006400a8905005e1c74075888e805f19a400c8015120a008c2c7811700124c748624023803200540ed8904804300540b0801900420024063801502920064022808f005e4ff410a860f0045) (ReplayFast.packedGroup 6 0x2c03c808f02a653543c4878f002202f45b18b5f16d20784006805525b63a240ae84af071244fa006c0a90832008c3d587bd04aa007c3fa90468003054c00594d50f121e3c00d8011017a04440ab8001011e029c042934f02fe02a420c80230122003403c868712a6014411287ab060a007c0cd87f500390036008800b02a65354088801b014e00040bf8091011e02f40ab80b5013e36245f08d8302fa311a000c00b0f121e3c00d8011000206dc239859508621904191815f0f8100060758153001653543c78011017a04440ab80610832023c048802b009e04d40ac87ab01b200fc000800d004900061a88000807f002c0a980110f1e02f4027801b011e04440ab8135014e1e240db80f30b2a0cac515814f008900ae054806102da05a440c8fe1072e3f7a012c01b016200440058091011e1e3c20c8117017a04440ab804f020605642cf87ab08c6007a005c1530022002c02d83f71c81002e0a98011219a002c03a80568017004402c8071009a0eac012801100b201c400d806b009a01bc01580bd02a604440ab8b6316be0784075800b12a61d1a005c1530016094411b9216804b004402c8071009a01ac007802b003602f40a9811102ae00fc01282db16d6138409b8b4d045201f4018405981d600440a9801b265601342398111005604f405e81570a9e00bc03c86c5011e0eac5b08b6916c62c4c25f83790dc60f840458367169a23e42a5402f822202ca015c153219a04440088157009a05a4018802b011e3c72015c011009a05a44378030803700bc0a9801b07ee00ac720402f82a600ba022c0ad04c500bea6a801a8057006c0a990cc8037004400d802b008a01743c79181008e01fc1d580bd00b200bc1b7853722f901663c4801123061e3c8c080bd00f205643d5917d0e3a1ef48bf404580ba011c00d8011005601fc1d580590f121e3c05e8157008a0e5c38d918f2322079c03c81590f56462c38e87bd231901160ab804523090166008801b008e00ac02e80610f12044408680bd02a6055c047807300b2023c6b68d7f17ba070c08990fa80ff45bc8b6839722d501ce047811102ae020a015c05d0f12011c00d8111021a01fc047802b014e01cc02cc0590645020e78e886e80b300440a980910222055c47c93d702ba036c198805880e71e243c7801102ae05140418121009e04ec3e48ba48057054c039807f00ba1e243c7801b02ae0d9c0da802b03861f246e54091875602a2039c111021a051403f805d0f121e3c00d8367036a029c0ab8121038601ca041c0830a4e48ac0b4912c810748dc0b4913480ff023c053805d0f121e3c00d8111021a02f40ab854f010605140908b9b06ce044c0da807f1891020e02e87890f1e006c088810d017a054c0ab854f17ba35b46bf832306ce070c08981b51b16206c41488b909da1464a1389e11e3a525202ec0470036004402e805680ff05140908b9b187e12fc2d6881b038603d2039c7c918b1015e039805680bb0044023808f009a016c088810d02ae05a402e803080e70274048917480b3449489083972245013e088815705b6216c09a402f8c821bec34483070125006e09e8111021a004405e815302ae153c02380a700da02a402d878f0f121064011802f009e02540b9903109ca04843de84e30fea0dbc019801b0f563612027c011008e01b402d878f083202a405e804f0fea0dbc01987ab00a30eac0ac404f82ae04440a980bd0022029c036804700b61e2401780230152048c06c808f0756043c3d4872b009e03cc04d815d071200763de801c809f1a6400684df0ff20e8c4c48105057100be042802e808b0784212402f811e4d3a008c11102ae00f40238011021a082c8f5947723da006401781750282020a021c0511fe5005e02c918907264612008c0170022011c0ab8535058e1cb4025804501e634b47374017807a055c021935d0c96005a024c71b0e260122021c03d008e00440ab811100860b6c01f804f00e64ff2027c04f00ea00ba021c1570222010c01e8047002204440538083005e02ca012c7cd057900460538010803b3fac8a383b1227900460ab93bb001e004c289853502ba0dfc3c78047007a0f0405e8153010602ac40c80b9011e00441b7803311c21c4400e872b1a5a009200ec02704c6025c0a2801d21f900460ab8111017a00f40238513011e0dfc04180ab103214d40ae81530fea004403f80a1076205cc0b690fc814302947f580a10e0a0eac16f40a587560e2203fc81900fe03ec24c871b1fba11f447b401182ae01dc9dd8011001e02e406e837f010614d43c4812301b2029405b40b982ae0dfc02393b48157055c9dd804b001e004c008837f0f1e011c08880b900ee03cc06e80ab016502e602381572776012c091847502220dfc041800f002214d43c480d9014a03cc05980dd016f1ea4355859f0e7a009414f8320815b130c0a28026814b055c29a811106ba0d3c0d582ff022206ac1b0834f0362055c29a8047001a1a6414180a50e5e11ec05986b9048a09d474c40a58b3a162c9dd84cd23d5028e7ef83e31fcd0186030917709ae3fd2030c06107620f9c8ba40a1a1fa0ec47ec409f8e361c1c271409d87c60e5c8c4408382a6044404281572776020a04bc6b9012e1a7c0c14097812e0b8a04cc7172285025e16b8115083902568978fe3075244da048c23100ad))) (q (ReplayFast.packedGroup 5 0x34443d87d715ba05144b3400d801200043ca800b008e016c039803100da015c07b80030f1a054c92f9283010e198c03380bd01ca03ac87190a108fe023401b83f11112222c1c0880b14ea0ad406640098016000c02380010f2a4a343c6821d24d61e4c110805b02a604440ab806900aa015c04780e501d6149c0338e89006213945c2800901b623e403d40038002011c005879500b6044400683af049a090400188f90435003600087950016011c02d8111001a0f8c1268241000623e4909400d80b6093412091c711f24822005c00d02ae00043ca8047000a002c01e85350e5a1cbc23680f31a5a1d240079003075e4022007c3b10ef5003602380010f2a055c002800b0a6a127c001400b884e1cba002c04700021e4c3ca811102ae00bc00587a300a6051c00282db06de013c42d834f0022037c006941f001e004c325935d00ee006406c853108d1004600087930016216c027830705b6001401780470f2a054c08881570022005486680410061005600a80410145005604083e70082091a008c00b005e00043c9885b009e0c1c16d8005008e1e5408881570022010404c4011802a00043c9885b009e0b6c02980470f1a1e540a981570d7200c41fb811c801b0e243e686b88017029c0068153219a002c0888153001a055c008941f017a005402380010f2a01140314015808e00043ca80748023054c007932a801b002c006804700021e5402d8157283e029c02380010f2a054c088808500220cec0224011802e010a006c00b02ae109c05e80a700021e5402381530222063c02280568017055c006802900021e54017800b001a0124023879302a608842a980a70f56063c6378df3028a015a006c02f00021e54005804700b600340ab85350782011c0008795017a023c02486d30022012c0164011848a054c0ab8020801b055c02380010f2a016c29a801f24b2023c0ff8049048a124400a82228017054c8668153005e055c005803500661c4402380010f261e540088393044e1eac02380010f2a054c1fa800d00c500460198711008e00043c9879502a60fd4031800d0f564a041f38226801b37cc0a280bd014e009a005c033005e011c00087930f2a0ca40a981570a9e00f40058011003649ac95d87ab0e26003200dc3ef0e1649c43d580bd011e029c12d8ded0226304a008d04f044e40c438587ab001b088c0e18dec801700043c680470f2a02bc019815307ee1e4c088815708e602241fa932b00c60724005904f044e404c0a190530c5e0192005c16722860fbc8974001808e000400d811102ae02cc03c89530016003415d8b3a801b1f24005c01b02ae000408880b312a6) (q (ReplayFast.packedGroup 1 0x1401c800b008e00043ca805b00da015c039803100061e4c11081530222055c004800d072e00ec27280f701ca03ac05390e9214a048402f808d088a) (ReplayFast.packedGroup 0 0xe0004023879502a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39452 : (runProg 6 (evenMask 217) (s39452,get4 s39452 0) p39452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h24 h27 h63 h64 h72 h80 h88 h91 h100 h103 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z6796,(R u1 Z3 1)⟩,⟨(R u80 (R u72 Z823 72) 80),Z4333,Z7578,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1821,Z5172,Z1821,Z1821⟩,⟨(R u49 Z2493 49),Z5962,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z141,Z3637,Z6948,Z141⟩,⟨(R Z1142 u88 88),Z4536,Z7756,(R Z1142 u88 88)⟩,⟨Z1986,Z5434,Z1986,Z1986⟩,⟨(R u20 Z2647 20),Z6134,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z440 65),Z3818,Z7181,(R u65 Z440 65)⟩,⟨Z1355,Z4694,Z1355,Z1355⟩,⟨Z2178,(R Z5560 u103 103),Z2178,Z2178⟩,⟨Z2846,Z6394,Z2846,Z2846⟩⟩,⟨⟨(R Z590 u16 16),Z4116,Z7359,(R Z590 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5032 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5733,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u91 Z3041 91),Z6610,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,Z6830,(R u65 Z28 65)⟩,⟨(R Z930 u84 84),(R Z4382 u100 100),Z7613,(R Z930 u84 84)⟩,⟨Z1837,Z5218,Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z6002,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3675,Z6995,(R Z269 u8 8)⟩,⟨Z1193,(R Z4564 u100 100),Z7782,Z1193⟩,⟨Z2041,(R Z5467 u100 100),Z2041,Z2041⟩,⟨Z2750,Z6193,Z2750,Z2750⟩⟩,⟨⟨Z495,Z3866,Z7238,Z495⟩,⟨(R u91 Z1409 91),Z4926,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2203,Z5601,Z2203,Z2203⟩,⟨Z2872,Z6438,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z608 80),(R Z4159 u103 103),Z7390,(R u80 Z608 80)⟩,⟨(R u93 Z1581 93),Z5068,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2329,(R (R Z5762 u100 100) u103 103),Z2329,Z2329⟩,⟨(R (R u124 Z3104 124) u128 128),Z6654,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,Z6849,(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R Z4432 u100 100),Z7701,(R u24 (R u20 Z996 20) 24)⟩,⟨Z1934,Z5261,Z1934,Z1934⟩,⟨(R u113 Z2549 113),Z6038,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3724,Z7084,Z300⟩,⟨(R u24 (R u20 Z1219 20) 24),Z4599,Z7810,(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u45 Z2090 45),Z5492,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2774,Z6238,Z2774,Z2774⟩⟩,⟨⟨Z516,Z4054,Z7265,Z516⟩,⟨(R u124 Z1455 124),(R Z4969 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2235,(R Z5627 u103 103),Z2235,Z2235⟩,⟨Z2946,Z6536,Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),Z4197,Z7518,(R Z693 u16 16)⟩,⟨Z1712,Z5110,Z1712,Z1712⟩,⟨(R u109 Z2361 109),Z5796,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u63 Z3229 63),Z6717,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,Z6867,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R Z4516 u100 100),Z7736,(R u29 Z1044 29)⟩,⟨Z1957,Z5293,Z1957,Z1957⟩,⟨(R u49 Z2588 49),Z6084,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3764,Z7130,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1323,Z4651,Z1323,Z1323⟩,⟨Z2152,Z5535,Z2152,Z2152⟩,⟨Z2797,Z6280,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z558 91),Z4088,Z7315,(R u91 Z558 91)⟩,⟨(R u93 Z1496 93),Z5005,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2257,(R Z5711 u100 100),Z2257,Z2257⟩,⟨(R u124 Z2985 124),Z6572,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z776,Z4235,Z7537,Z776⟩,⟨(R Z1762 u100 100),Z5144,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u109 Z2409 109),(R Z5833 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,Z6755,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z6800,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4340 u103 103),Z7588,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,Z5178,Z1825,Z1825⟩,⟨(R u49 Z2498 49),Z5974,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3644,Z6952,(R u72 Z178 72)⟩,⟨Z1146,Z4546,Z7761,Z1146⟩,⟨Z1996,Z5441,Z1996,Z1996⟩,⟨(R (R Z2677 u84 84) u100 100),Z6146,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z459,Z3830,Z7205,Z459⟩,⟨Z1359,Z4703,Z1359,Z1359⟩,⟨Z2183,Z5566,Z2183,Z2183⟩,⟨(R u24 Z2850 24),Z6414,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 Z596 80),Z4133,Z7364,(R u80 Z596 80)⟩,⟨(R u93 Z1533 93),Z5038,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2316 109),Z5739,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3086 124),Z6618,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,Z6834,(R u65 Z32 65)⟩,⟨Z934,Z4395,Z7625,Z934⟩,⟨Z1844,(R Z5227 u103 103),Z1844,Z1844⟩,⟨(R u113 Z2519 113),Z6010,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3688,Z7009,(R u72 Z276 72)⟩,⟨(R Z1198 u88 88),(R Z4568 u100 100),Z7787,(R Z1198 u88 88)⟩,⟨(R Z2052 u8 8),(R Z5473 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2757,Z6202,Z2757,Z2757⟩⟩,⟨⟨Z502,Z3875,Z7242,Z502⟩,⟨Z1413,Z4953,Z1413,Z1413⟩,⟨Z2210,Z5606,Z2210,Z2210⟩,⟨(R Z2889 u88 88),Z6496,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z615,Z4166,Z7493,Z615⟩,⟨Z1606,Z5091,Z1606,Z1606⟩,⟨(R u45 Z2333 45),(R Z5769 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z6662,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,Z6853,(R u65 Z67 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R Z4440 u103 103),Z7707,(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1941,Z5266,Z1941,Z1941⟩,⟨(R u113 Z2553 113),Z6058,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3733,Z7088,(R Z321 u8 8)⟩,⟨(R Z1278 u27 27),Z4607,Z7819,(R Z1278 u27 27)⟩,⟨(R u109 Z2116 109),Z5499,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2778,Z6252,Z2778,Z2778⟩⟩,⟨⟨Z534,Z4069,Z7272,Z534⟩,⟨(R u93 Z1484 93),Z4975,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,Z5633,Z2239,Z2239⟩,⟨(R Z2968 u60 60),Z6544,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4211,Z7523,(R u80 Z708 80)⟩,⟨Z1730,(R Z5117 u100 100),Z1730,Z1730⟩,⟨(R u109 Z2365 109),Z5803,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6734,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3569,Z6872,(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z4521 u103 103),Z7741,(R u93 Z1082 93)⟩,⟨Z1967,Z5301,Z1967,Z1967⟩,⟨(R u113 Z2602 113),Z6092,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3774,Z7139,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1332,Z4658,Z1332,Z1332⟩,⟨Z2158,Z5540,Z2158,Z2158⟩,⟨Z2817,Z6352,Z2817,Z2817⟩⟩,⟨⟨Z568,Z4094,Z7325,Z568⟩,⟨Z1500,Z5010,Z1500,Z1500⟩,⟨Z2269,(R Z5717 u103 103),Z2269,Z2269⟩,⟨Z2989,Z6580,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4247,Z7542,(R u80 (R u72 Z808 72) 80)⟩,⟨Z1774,(R Z5150 u100 100),Z1774,Z1774⟩,⟨Z2435,Z5843,Z2435,Z2435⟩,⟨Z3327,Z6759,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,Z6808,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4350,Z7592,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,Z5185,Z1829,Z1829⟩,⟨(R u113 Z2507 113),Z5986,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3651,Z6982,(R u1 Z201 1)⟩,⟨(R u24 Z1155 24),(R Z4555 u100 100),Z7772,(R u24 Z1155 24)⟩,⟨Z2003,Z5457,Z2003,Z2003⟩,⟨(R u113 Z2708 113),Z6154,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z3848,Z7209,Z471⟩,⟨(R u91 Z1396 91),Z4906,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2187,Z5573,Z2187,Z2187⟩,⟨(R u64 Z2854 64),Z6422,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z600,Z4146,Z7368,Z600⟩,⟨Z1552,Z5045,Z1552,Z1552⟩,⟨(R u109 Z2320 109),Z5748,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3093 124),Z6630,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z6840,(R u1 Z37 1)⟩,⟨(R u91 Z980 91),Z4403,Z7691,(R u91 Z980 91)⟩,⟨(R u109 Z1905 109),Z5238,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2524 49),Z6018,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3696,Z7017,(R u72 Z286 72)⟩,⟨(R u24 Z1203 24),(R Z4576 u100 100),Z7799,(R u24 Z1203 24)⟩,⟨(R Z2056 u8 8),Z5477,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2763,Z6210,Z2763,Z2763⟩⟩,⟨⟨Z506,Z3879,Z7250,Z506⟩,⟨(R u20 Z1430 20),(R Z4958 u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2217,(R Z5612 u100 100),Z2217,Z2217⟩,⟨Z2893,Z6504,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4175,Z7498,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5095,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2337 45),(R Z5775 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3202,Z6674,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,Z6858,(R u65 Z71 65)⟩,⟨(R u20 Z1004 20),Z4451,Z7714,(R u20 Z1004 20)⟩,⟨Z1946,(R Z5273 u100 100),Z1946,Z1946⟩,⟨(R u113 Z2557 113),Z6066,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3739,Z7092,(R Z325 u8 8)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z4626 u103 103),Z7825,(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2133,Z5512,Z2133,Z2133⟩,⟨Z2782,Z6262,Z2782,Z2782⟩⟩,⟨⟨(R u91 Z546 91),Z4079,Z7285,(R u91 Z546 91)⟩,⟨(R u93 Z1488 93),(R Z4983 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2243,Z5639,Z2243,Z2243⟩,⟨(R Z2972 u60 60),Z6552,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z722,(R Z4216 u100 100),Z7528,Z722⟩,⟨Z1736,Z5123,Z1736,Z1736⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5812,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 Z3278 64),Z6739,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z6887,(R u65 Z118 65)⟩,⟨Z1105,Z4527,Z7745,Z1105⟩,⟨Z1972,Z5420,Z1972,Z1972⟩,⟨(R u113 Z2612 113),Z6108,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3797,Z7152,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1344,Z4667,Z1344,Z1344⟩,⟨Z2162,(R Z5545 u100 100),Z2162,Z2162⟩,⟨(R (R Z2837 u103 103) u127 127),Z6365,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z575,Z4099,Z7346,Z575⟩,⟨(R u29 Z1505 29),(R Z5016 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2278 124),Z5721,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z2997,Z6588,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4316,Z7547,(R u80 (R u72 Z814 72) 80)⟩,⟨Z1791,Z5158,Z1791,Z1791⟩,⟨(R u80 Z2470 80),Z5855,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3337,Z6769,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,Z6813,(R u65 Z24 65)⟩,⟨Z908,Z4356,Z7605,Z908⟩,⟨Z1833,(R Z5212 u100 100),Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z5994,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3661,Z6987,Z247⟩,⟨Z1167,(R (R Z4559 u100 100) u103 103),Z7777,Z1167⟩,⟨Z2033,Z5462,Z2033,Z2033⟩,⟨Z2734,Z6178,Z2734,Z2734⟩⟩,⟨⟨Z483,Z3855,Z7219,Z483⟩,⟨(R u91 Z1405 91),Z4916,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2193,Z5582,Z2193,Z2193⟩,⟨(R u24 Z2859 24),Z6430,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4151 u100 100),Z7377,(R u80 Z604 80)⟩,⟨(R u29 Z1567 29),Z5058,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2324 109),(R Z5756 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6638,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z6844,(R u1 Z42 1)⟩,⟨(R u20 Z992 20),Z4426,Z7697,(R u20 Z992 20)⟩,⟨Z1925,Z5243,Z1925,Z1925⟩,⟨(R u49 Z2529 49),Z6030,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3710,Z7039,Z290⟩,⟨(R u24 Z1210 24),(R Z4592 u103 103),Z7804,(R u24 Z1210 24)⟩,⟨(R u72 Z2076 72),(R Z5484 u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2770,Z6218,Z2770,Z2770⟩⟩,⟨⟨Z510,Z3884,Z7258,Z510⟩,⟨(R u124 (R u91 Z1443 91) 124),Z4962,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2223,Z5620,Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z6514,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4184,Z7514,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5100,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),(R Z5784 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3208 u128 128),Z6684,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3545,Z6863,(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4463,Z7725,(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1950,Z5283,Z1950,Z1950⟩,⟨(R u49 Z2577 49),Z6074,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z340,Z3759,Z7101,Z340⟩,⟨Z1310,(R Z4643 u103 103),Z7846,Z1310⟩,⟨Z2145,Z5519,Z2145,Z2145⟩,⟨Z2786,Z6270,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z554 91),(R Z4083 u100 100),Z7311,(R u91 Z554 91)⟩,⟨(R u93 Z1492 93),Z4989,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2249,Z5648,Z2249,Z2249⟩,⟨Z2978,Z6560,Z2978,Z2978⟩⟩,⟨⟨(R Z747 u16 16),Z4226,Z7533,(R Z747 u16 16)⟩,⟨Z1758,(R Z5140 u103 103),Z1758,Z1758⟩,⟨(R u45 Z2395 45),(R Z5823 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3318,Z6748,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z6909,(R u65 Z128 65)⟩,⟨Z1120,Z4531,Z7750,Z1120⟩,⟨Z1976,Z5426,Z1976,Z1976⟩,⟨(R u113 Z2616 113),Z6126,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3811,Z7177,(R u1 Z414 1)⟩,⟨Z1349,Z4680,Z1349,Z1349⟩,⟨Z2171,Z5554,Z2171,Z2171⟩,⟨Z2841,Z6374,Z2841,Z2841⟩⟩,⟨⟨Z585,Z4108,Z7355,Z585⟩,⟨(R u29 Z1509 29),Z5024,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2290 u100 100),(R Z5727 u103 103),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 (R u91 Z3029 91) 124),Z6602,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4327,Z7552,(R u80 Z819 80)⟩,⟨(R Z1815 u100 100),(R Z5166 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2482 u128 128),Z5954,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3355,Z6773,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z6797,(R u1 Z5 1)⟩,⟨(R u80 Z826 80),Z4334,Z7580,(R u80 Z826 80)⟩,⟨Z1822,Z5173,Z1822,Z1822⟩,⟨(R u49 Z2494 49),Z5964,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3639,Z6949,(R u20 Z161 20)⟩,⟨(R Z1143 u88 88),Z4538,Z7757,(R Z1143 u88 88)⟩,⟨Z1987,Z5436,Z1987,Z1987⟩,⟨(R Z2649 u60 60),Z6136,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3821,Z7182,(R u65 Z441 65)⟩,⟨Z1356,Z4695,Z1356,Z1356⟩,⟨Z2179,(R Z5561 u103 103),Z2179,Z2179⟩,⟨(R u24 Z2847 24),Z6406,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z591 u16 16),Z4122,Z7360,(R Z591 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5034 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2313 109),Z5734,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u91 Z3045 91),Z6612,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,Z6831,(R u65 Z29 65)⟩,⟨(R Z931 u84 84),Z4388,Z7614,(R Z931 u84 84)⟩,⟨Z1838,Z5220,Z1838,Z1838⟩,⟨(R u113 Z2516 113),Z6004,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3680,Z7002,(R Z270 u8 8)⟩,⟨(R Z1195 u88 88),(R Z4565 u100 100),Z7783,(R Z1195 u88 88)⟩,⟨Z2042,(R Z5468 u100 100),Z2042,Z2042⟩,⟨Z2754,Z6194,Z2754,Z2754⟩⟩,⟨⟨Z499,Z3868,Z7239,Z499⟩,⟨(R u91 Z1410 91),Z4932,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2204,Z5602,Z2204,Z2204⟩,⟨Z2878,Z6440,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z609 80),(R Z4160 u103 103),Z7490,(R u80 Z609 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5069,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u45 Z2330 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6656,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z6850,(R u65 Z64 65)⟩,⟨(R u20 Z997 20),Z4434,Z7702,(R u20 Z997 20)⟩,⟨Z1936,Z5262,Z1936,Z1936⟩,⟨(R u113 Z2550 113),Z6046,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z3725,Z7085,Z314⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4602,Z7812,(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2107,Z5494,Z2107,Z2107⟩,⟨Z2775,Z6242,Z2775,Z2775⟩⟩,⟨⟨Z517,Z4055,Z7266,Z517⟩,⟨(R u29 Z1473 29),(R Z4971 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,(R Z5628 u103 103),Z2236,Z2236⟩,⟨Z2952,Z6538,Z2952,Z2952⟩⟩,⟨⟨(R Z694 u16 16),Z4202,Z7519,(R Z694 u16 16)⟩,⟨Z1723,Z5111,Z1723,Z1723⟩,⟨(R u109 Z2362 109),Z5797,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6722,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3553,Z6869,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z4518,Z7737,(R u93 Z1070 93)⟩,⟨Z1960,Z5294,Z1960,Z1960⟩,⟨(R u49 Z2589 49),Z6086,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3765,Z7131,(R u72 Z383 72)⟩,⟨Z1327,Z4652,Z1327,Z1327⟩,⟨Z2154,Z5536,Z2154,Z2154⟩,⟨(R u63 Z2802 63),Z6282,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z560,(R Z4090 u103 103),Z7318,Z560⟩,⟨(R u93 Z1497 93),Z5006,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2260,(R Z5712 u100 100),Z2260,Z2260⟩,⟨(R u124 Z2986 124),Z6574,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4236,Z7539,(R u80 (R u72 Z805 72) 80)⟩,⟨Z1763,Z5146,Z1763,Z1763⟩,⟨(R u109 Z2412 109),Z5838,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3324,Z6756,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z6801,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4343,Z7589,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,Z5179,Z1826,Z1826⟩,⟨(R u49 Z2499 49),Z5976,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3645,Z6953,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1147 u88 88),Z4547,Z7769,(R Z1147 u88 88)⟩,⟨Z1998,(R Z5454 u100 100),Z1998,Z1998⟩,⟨(R u49 Z2682 49),Z6148,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z460,Z3842,Z7206,Z460⟩,⟨(R u91 Z1388 91),Z4704,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2184,Z5567,Z2184,Z2184⟩,⟨(R u64 Z2851 64),Z6416,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z597 80),Z4138,Z7365,(R u80 Z597 80)⟩,⟨(R u93 Z1534 93),Z5040,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2317 109),Z5741,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3087 124),Z6620,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,Z6835,(R u65 Z34 65)⟩,⟨Z936,Z4396,Z7688,Z936⟩,⟨Z1871,Z5230,Z1871,Z1871⟩,⟨(R u113 Z2521 113),Z6012,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3689,Z7010,(R u72 Z277 72)⟩,⟨(R Z1199 u88 88),(R Z4571 u100 100),Z7789,(R Z1199 u88 88)⟩,⟨(R Z2053 u8 8),Z5474,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2758,Z6204,Z2758,Z2758⟩⟩,⟨⟨Z503,Z3876,Z7244,Z503⟩,⟨(R u20 Z1424 20),Z4955,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2211,(R Z5608 u100 100),Z2211,Z2211⟩,⟨(R (R Z2890 u88 88) u128 128),Z6498,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z618,Z4167,Z7494,Z618⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z5092 u100 100),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u45 Z2334 45),(R Z5770 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3169 64),Z6664,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,Z6854,(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z4442,Z7708,(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1942,(R Z5268 u100 100),Z1942,Z1942⟩,⟨(R u113 Z2554 113),Z6060,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3735,Z7089,(R Z322 u8 8)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4608,Z7821,(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u109 Z2121 109),Z5501,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2779,Z6254,Z2779,Z2779⟩⟩,⟨⟨(R Z536 u27 27),Z4070,Z7273,(R Z536 u27 27)⟩,⟨(R u93 Z1485 93),Z4977,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,Z5634,Z2240,Z2240⟩,⟨(R Z2969 u60 60),Z6546,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 Z709 80),Z4212,Z7524,(R u80 Z709 80)⟩,⟨Z1733,Z5118,Z1733,Z1733⟩,⟨Z2382,Z5805,Z2382,Z2382⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6735,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,Z6874,(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z4523 u103 103),Z7742,(R u93 Z1083 93)⟩,⟨Z1968,Z5303,Z1968,Z1968⟩,⟨(R u113 Z2603 113),Z6096,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3793,Z7145,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1333,Z4659,Z1333,Z1333⟩,⟨Z2159,(R Z5542 u100 100),Z2159,Z2159⟩,⟨Z2820,Z6358,Z2820,Z2820⟩⟩,⟨⟨Z569,Z4095,Z7343,Z569⟩,⟨(R u29 Z1501 29),(R (R Z5013 u100 100) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2271 124),Z5718,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2990,Z6582,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4248,Z7543,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1787,(R Z5152 u100 100),Z1787,Z1787⟩,⟨(R u64 Z2452 64),Z5845,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3328,Z6760,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z6810,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4351,Z7597,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,Z5188,Z1830,Z1830⟩,⟨(R u113 Z2508 113),Z5988,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3653,Z6984,(R u65 Z221 65)⟩,⟨(R u24 Z1158 24),(R Z4556 u100 100),Z7773,(R u24 Z1158 24)⟩,⟨Z2030,Z5458,Z2030,Z2030⟩,⟨(R u113 Z2713 113),Z6156,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z3850,Z7210,Z472⟩,⟨(R u91 Z1400 91),Z4910,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2188,Z5575,Z2188,Z2188⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6424,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨Z601,Z4147,Z7370,Z601⟩,⟨Z1553,Z5047,Z1553,Z1553⟩,⟨(R u109 Z2321 109),(R (R Z5753 u100 100) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3094 124),Z6632,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z6841,(R u1 Z38 1)⟩,⟨(R Z985 u84 84),Z4404,Z7692,(R Z985 u84 84)⟩,⟨(R u109 Z1906 109),(R Z5239 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2525 49),Z6020,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3706,Z7027,(R u72 Z287 72)⟩,⟨(R u24 Z1205 24),(R Z4582 u100 100),Z7800,(R u24 Z1205 24)⟩,⟨Z2070,Z5479,Z2070,Z2070⟩,⟨Z2764,Z6212,Z2764,Z2764⟩⟩,⟨⟨Z507,Z3880,Z7251,Z507⟩,⟨(R (R Z1436 u27 27) u60 60),Z4959,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨Z2219,(R Z5613 u100 100),Z2219,Z2219⟩,⟨(R u49 Z2895 49),Z6506,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4176,Z7499,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2338 45),(R Z5777 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3205 u128 128),Z6676,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3514,Z6859,Z87⟩,⟨(R u20 Z1005 20),Z4452,Z7715,(R u20 Z1005 20)⟩,⟨Z1947,(R Z5275 u100 100),Z1947,Z1947⟩,⟨(R u113 Z2558 113),Z6068,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3741,Z7093,(R u72 Z329 72)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z4631 u103 103),Z7833,(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2136,Z5515,Z2136,Z2136⟩,⟨Z2783,Z6264,Z2783,Z2783⟩⟩,⟨⟨(R u91 Z548 91),Z4080,Z7307,(R u91 Z548 91)⟩,⟨(R u93 Z1489 93),Z4985,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2244,Z5641,Z2244,Z2244⟩,⟨(R u124 Z2973 124),Z6554,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z724,Z4218,Z7529,Z724⟩,⟨Z1737,Z5125,Z1737,Z1737⟩,⟨(R u45 Z2386 45),(R Z5817 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3279 64),Z6741,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z6896,(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),Z4528,Z7746,(R u24 Z1107 24)⟩,⟨Z1973,Z5422,Z1973,Z1973⟩,⟨(R u113 Z2613 113),Z6114,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3799,Z7154,(R (R u72 Z402 72) u88 88)⟩,⟨Z1345,Z4668,Z1345,Z1345⟩,⟨Z2164,(R Z5547 u100 100),Z2164,Z2164⟩,⟨(R (R Z2838 u103 103) u127 127),Z6366,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z579,Z4103,Z7348,Z579⟩,⟨(R u29 Z1506 29),(R Z5017 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 Z2280 124),Z5723,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z2999,Z6590,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z816 80),Z4318,Z7548,(R u80 Z816 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5160,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u80 Z2474 80),Z5858,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3351,Z6770,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z6814,(R u65 Z25 65)⟩,⟨Z926,Z4363,Z7606,Z926⟩,⟨Z1834,Z5213,Z1834,Z1834⟩,⟨(R u113 Z2512 113),Z5996,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3671,Z6989,Z255⟩,⟨Z1174,(R (R Z4560 u100 100) u103 103),Z7778,Z1174⟩,⟨Z2035,(R Z5464 u100 100),Z2035,Z2035⟩,⟨Z2742,Z6182,Z2742,Z2742⟩⟩,⟨⟨Z488,Z3856,Z7220,Z488⟩,⟨(R u91 Z1406 91),Z4917,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2197,(R Z5598 u100 100),Z2197,Z2197⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6432,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨Z605,(R Z4152 u100 100),Z7379,Z605⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5062,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2325 109),(R Z5757 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6640,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z6845,(R u1 Z44 1)⟩,⟨(R u20 Z993 20),Z4427,Z7698,(R u20 Z993 20)⟩,⟨Z1928,Z5245,Z1928,Z1928⟩,⟨(R u49 Z2530 49),Z6032,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3715,Z7042,Z292⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4594,Z7805,(R u24 (R u20 Z1212 20) 24)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5486 u103 103),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2771,Z6220,Z2771,Z2771⟩⟩,⟨⟨Z511,Z3885,Z7259,Z511⟩,⟨(R u124 (R u91 Z1446 91) 124),Z4964,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2224,Z5621,Z2224,Z2224⟩,⟨(R u113 Z2933 113),Z6518,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z688,Z4194,Z7515,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5104,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2358 109),(R Z5791 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z6690,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,Z6864,(R u1 Z91 1)⟩,⟨(R u20 Z1009 20),Z4464,Z7733,(R u20 Z1009 20)⟩,⟨Z1951,(R Z5287 u103 103),Z1951,Z1951⟩,⟨(R u49 Z2578 49),Z6078,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z3760,Z7122,Z343⟩,⟨Z1316,(R Z4644 u103 103),Z1316,Z1316⟩,⟨Z2146,(R Z5532 u100 100),Z2146,Z2146⟩,⟨Z2787,Z6272,Z2787,Z2787⟩⟩,⟨⟨(R u91 Z555 91),(R Z4084 u100 100),Z7312,(R u91 Z555 91)⟩,⟨(R u93 Z1493 93),(R Z5002 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2251,(R Z5708 u100 100),Z2251,Z2251⟩,⟨Z2979,Z6562,Z2979,Z2979⟩⟩,⟨⟨(R Z748 u16 16),Z4227,Z7534,(R Z748 u16 16)⟩,⟨(R Z1759 u100 100),Z5141,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z5824 u103 103),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3319,Z6750,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z6910,(R u65 Z129 65)⟩,⟨Z1128,Z4532,Z7751,Z1128⟩,⟨Z1981,Z5427,Z1981,Z1981⟩,⟨(R u113 Z2617 113),Z6128,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3813,Z7178,(R u1 Z415 1)⟩,⟨Z1350,Z4686,Z1350,Z1350⟩,⟨Z2175,Z5555,Z2175,Z2175⟩,⟨Z2843,Z6378,Z2843,Z2843⟩⟩,⟨⟨(R Z586 u16 16),Z4113,Z7356,(R Z586 u16 16)⟩,⟨(R u29 Z1510 29),Z5025,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2298 45),(R Z5728 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3033 124),Z6604,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4328,Z7555,(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z1817 u103 103),(R Z5167 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2490 49),Z5956,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,Z6774,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,Z6798,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4336,Z7582,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1823,Z5174,Z1823,Z1823⟩,⟨(R u49 Z2495 49),Z5966,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3641,Z6950,(R Z163 u8 8)⟩,⟨(R Z1144 u88 88),Z4539,Z7759,(R Z1144 u88 88)⟩,⟨Z1990,Z5438,Z1990,Z1990⟩,⟨(R u124 Z2659 124),Z6138,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,Z7202,(R u65 Z447 65)⟩,⟨Z1357,Z4696,Z1357,Z1357⟩,⟨Z2180,(R Z5562 u103 103),Z2180,Z2180⟩,⟨(R u64 Z2848 64),Z6410,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z592 80),Z4123,Z7362,(R u80 Z592 80)⟩,⟨(R u93 Z1531 93),Z5036,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z5736,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3080 124),Z6614,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z6832,(R u65 Z30 65)⟩,⟨(R Z932 u84 84),(R Z4390 u103 103),Z7616,(R Z932 u84 84)⟩,⟨Z1840,Z5224,Z1840,Z1840⟩,⟨(R u113 Z2517 113),Z6006,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3682,Z7003,(R Z273 u8 8)⟩,⟨(R Z1196 u88 88),(R Z4566 u100 100),Z7784,(R Z1196 u88 88)⟩,⟨Z2044,(R Z5469 u100 100),Z2044,Z2044⟩,⟨Z2755,Z6198,Z2755,Z2755⟩⟩,⟨⟨Z500,Z3873,Z7240,Z500⟩,⟨(R u91 Z1411 91),Z4935,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2205,Z5603,Z2205,Z2205⟩,⟨(R Z2887 u128 128),Z6442,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z610 80),Z4162,Z7491,(R u80 Z610 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5071,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u45 Z2331 45),(R (R Z5764 u100 100) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6658,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,Z6851,(R u65 Z65 65)⟩,⟨(R u20 Z998 20),Z4435,Z7705,(R u20 Z998 20)⟩,⟨Z1937,Z5263,Z1937,Z1937⟩,⟨(R u113 Z2551 113),Z6050,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z315,Z3726,Z7086,Z315⟩,⟨Z1254,Z4603,Z7813,Z1254⟩,⟨(R u109 Z2110 109),Z5495,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2776,Z6244,Z2776,Z2776⟩⟩,⟨⟨Z519,Z4063,Z7267,Z519⟩,⟨(R u29 Z1477 29),Z4972,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2237,(R Z5630 u103 103),Z2237,Z2237⟩,⟨Z2965,Z6540,Z2965,Z2965⟩⟩,⟨⟨(R Z695 u16 16),Z4203,Z7520,(R Z695 u16 16)⟩,⟨Z1725,Z5113,Z1725,Z1725⟩,⟨(R u109 Z2363 109),Z5798,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6724,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,Z6870,(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z4519,Z7738,(R u93 Z1076 93)⟩,⟨Z1962,Z5296,Z1962,Z1962⟩,⟨(R u49 Z2590 49),Z6088,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3767,Z7137,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1328,Z4655,Z1328,Z1328⟩,⟨Z2156,Z5537,Z2156,Z2156⟩,⟨(R u63 Z2807 63),Z6288,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z565,(R Z4092 u103 103),Z7322,Z565⟩,⟨(R u93 Z1498 93),Z5007,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2266 u60 60),(R Z5713 u100 100),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z2987 124),Z6576,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4239,Z7540,(R u80 Z806 80)⟩,⟨Z1765,(R Z5148 u100 100),Z1765,Z1765⟩,⟨(R u109 Z2421 109),Z5839,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3325,Z6757,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,Z6803,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4344,Z7590,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,Z5181,Z1827,Z1827⟩,⟨(R u49 Z2505 49),Z5978,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3647,Z6954,(R u1 Z195 1)⟩,⟨Z1148,Z4548,Z7770,Z1148⟩,⟨Z1999,Z5455,Z1999,Z1999⟩,⟨(R u49 Z2687 49),Z6150,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z465,Z3843,Z7207,Z465⟩,⟨(R u91 Z1394 91),Z4714,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2185,Z5568,Z2185,Z2185⟩,⟨Z2852,Z6418,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z598 80),Z4139,Z7366,(R u80 Z598 80)⟩,⟨(R u93 Z1535 93),Z5042,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2318 109),Z5743,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3088 124),Z6622,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z6836,Z35⟩,⟨(R Z962 u27 27),Z4398,Z7689,(R Z962 u27 27)⟩,⟨(R u45 Z1873 45),Z5231,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2522,Z6014,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z284 72),Z3690,Z7011,(R u72 Z284 72)⟩,⟨Z1200,(R Z4572 u100 100),Z7797,Z1200⟩,⟨(R Z2054 u8 8),Z5475,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2760,Z6206,Z2760,Z2760⟩⟩,⟨⟨Z504,Z3877,Z7248,Z504⟩,⟨Z1425,(R Z4956 u100 100),Z1425,Z1425⟩,⟨Z2212,(R (R Z5609 u100 100) u103 103),Z2212,Z2212⟩,⟨(R (R Z2891 u88 88) u128 128),Z6500,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4171,Z7495,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1644 80),Z5093,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2335 45),(R Z5772 u100 100),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3176,Z6666,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,Z6856,(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4443,Z7709,(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1943,(R Z5270 u100 100),Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z6062,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3737,Z7090,(R Z323 u8 8)⟩,⟨(R u93 Z1286 93),Z4616,Z7823,(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5504,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,Z6256,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z541 91),Z4071,Z7274,(R u91 Z541 91)⟩,⟨(R u93 Z1486 93),Z4980,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,Z5636,Z2241,Z2241⟩,⟨(R Z2970 u60 60),Z6548,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4214 u100 100),Z7525,(R u80 Z712 80)⟩,⟨Z1734,Z5121,Z1734,Z1734⟩,⟨(R u45 Z2383 45),Z5807,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6737,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,Z6875,(R u65 Z116 65)⟩,⟨Z1095,(R Z4524 u103 103),Z7743,Z1095⟩,⟨Z1969,Z5305,Z1969,Z1969⟩,⟨(R u113 Z2604 113),Z6102,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3794,Z7146,(R u72 Z392 72)⟩,⟨Z1335,Z4660,Z1335,Z1335⟩,⟨Z2160,(R (R Z5543 u100 100) u103 103),Z2160,Z2160⟩,⟨(R (R Z2834 u103 103) u127 127),Z6360,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z573,Z4096,Z7344,Z573⟩,⟨(R u29 Z1503 29),(R Z5014 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 Z2274 124),Z5719,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2991,Z6584,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4313,Z7544,(R u80 (R u72 Z812 72) 80)⟩,⟨Z1788,(R Z5153 u100 100),Z1788,Z1788⟩,⟨(R Z2457 u16 16),Z5848,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3333,Z6761,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z6811,(R u65 Z22 65)⟩,⟨Z883,Z4352,Z7598,Z883⟩,⟨Z1831,Z5208,Z1831,Z1831⟩,⟨(R u113 Z2509 113),Z5990,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,Z6985,(R u65 Z233 65)⟩,⟨Z1160,(R (R Z4557 u100 100) u103 103),Z7774,Z1160⟩,⟨Z2031,Z5459,Z2031,Z2031⟩,⟨(R u113 Z2719 113),Z6164,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z475,Z3852,Z7212,Z475⟩,⟨(R u91 Z1401 91),(R Z4911 u100 100),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2189,Z5577,Z2189,Z2189⟩,⟨(R u24 Z2856 24),Z6426,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 Z602 80),Z4148,Z7371,(R u80 Z602 80)⟩,⟨(R u29 Z1556 29),Z5049,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),(R Z5754 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3098 124),Z6634,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z6842,(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z990 20) 24),Z4415,Z7694,(R u24 (R u20 Z990 20) 24)⟩,⟨(R Z1920 u103 103),Z5241,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2527 49),Z6022,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3707,Z7029,(R u72 Z288 72)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z4583 u100 100),Z7801,(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u72 Z2071 72),(R Z5482 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2768,Z6214,Z2768,Z2768⟩⟩,⟨⟨Z508,Z3881,Z7255,Z508⟩,⟨(R u91 Z1440 91),Z4960,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2220,(R Z5615 u100 100),Z2220,Z2220⟩,⟨(R u49 Z2907 49),Z6510,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4182,Z7512,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5097,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2339 45),(R Z5779 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3206 u128 128),Z6678,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z6860,Z88⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4455,Z7718,(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1948,Z5280,Z1948,Z1948⟩,⟨Z2575,Z6070,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z332 72),Z3756,Z7099,(R u72 Z332 72)⟩,⟨(R u93 Z1299 93),(R Z4632 u103 103),Z7835,(R u93 Z1299 93)⟩,⟨Z2138,Z5516,Z2138,Z2138⟩,⟨Z2784,Z6266,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z550 91),(R Z4081 u100 100),Z7309,(R u91 Z550 91)⟩,⟨(R u93 Z1490 93),Z4986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2246,Z5643,Z2246,Z2246⟩,⟨(R u124 Z2975 124),Z6556,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z741,Z4219,Z7531,Z741⟩,⟨Z1755,(R Z5138 u100 100),Z1755,Z1755⟩,⟨(R u45 Z2393 45),(R Z5818 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3284 64),Z6742,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z6906,(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),Z4529,Z7748,(R u24 Z1108 24)⟩,⟨Z1974,(R Z5423 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2614 113),Z6118,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3803,Z7165,Z406⟩,⟨Z1347,Z4676,Z1347,Z1347⟩,⟨Z2166,(R Z5549 u100 100),Z2166,Z2166⟩,⟨(R (R Z2839 u103 103) u127 127),Z6368,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z580,Z4104,Z7353,Z580⟩,⟨(R u29 Z1507 29),(R Z5019 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u124 Z2284 124),(R Z5725 u103 103),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3023 u27 27) u60 60),Z6592,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4320,Z7549,(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5161,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u80 Z2476 80),Z5864,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3352,Z6771,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,Z6815,(R u65 Z26 65)⟩,⟨Z927,Z4364,Z7608,Z927⟩,⟨Z1835,Z5216,Z1835,Z1835⟩,⟨(R u113 Z2513 113),Z5998,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3672,Z6992,Z267⟩,⟨Z1187,(R Z4561 u100 100),Z7779,Z1187⟩,⟨Z2036,(R (R Z5465 u100 100) u103 103),Z2036,Z2036⟩,⟨Z2748,Z6184,Z2748,Z2748⟩⟩,⟨⟨Z489,Z3857,Z7221,Z489⟩,⟨(R u91 Z1407 91),Z4919,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2198,Z5599,Z2198,Z2198⟩,⟨Z2867,Z6434,Z2867,Z2867⟩⟩,⟨⟨Z606,Z4155,Z7384,Z606⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5063 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2326 109),(R Z5759 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3102 124),Z6644,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,Z6846,(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4428,Z7699,(R u24 (R u20 Z994 20) 24)⟩,⟨Z1930,(R Z5258 u100 100),Z1930,Z1930⟩,⟨(R u49 Z2531 49),Z6034,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z3716,Z7054,Z293⟩,⟨(R u24 (R u20 Z1214 20) 24),Z4595,Z7806,(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2083,Z5489,Z2083,Z2083⟩,⟨Z2772,Z6222,Z2772,Z2772⟩⟩,⟨⟨Z512,Z4050,Z7261,Z512⟩,⟨(R u124 (R u91 Z1449 91) 124),Z4966,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2229,Z5623,Z2229,Z2229⟩,⟨(R u113 Z2939 113),Z6520,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z689,Z4195,Z7516,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5107 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2359 109),(R Z5792 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6692,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,Z6865,(R u1 Z92 1)⟩,⟨(R u20 Z1013 20),(R Z4514 u100 100),Z7734,(R u20 Z1013 20)⟩,⟨Z1953,(R Z5288 u103 103),Z1953,Z1953⟩,⟨(R u49 Z2579 49),Z6080,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3761,Z7128,(R Z352 u103 103)⟩,⟨Z1321,Z4649,Z1321,Z1321⟩,⟨Z2150,Z5533,Z2150,Z2150⟩,⟨(R u63 Z2795 63),Z6274,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z556,Z4086,Z7313,Z556⟩,⟨(R u93 Z1494 93),Z5003,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2253,(R (R Z5709 u100 100) u103 103),Z2253,Z2253⟩,⟨(R u124 Z2983 124),Z6564,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z750,Z4230,Z7535,Z750⟩,⟨(R Z1760 u100 100),Z5142,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u45 Z2397 45),(R Z5828 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3320,Z6753,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z6918,(R u65 Z130 65)⟩,⟨Z1139,Z4534,Z7754,Z1139⟩,⟨Z1983,Z5429,Z1983,Z1983⟩,⟨Z2626,Z6130,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z421 1),Z3816,Z7179,(R u1 Z421 1)⟩,⟨Z1353,Z4687,Z1353,Z1353⟩,⟨Z2176,Z5557,Z2176,Z2176⟩,⟨(R u24 Z2844 24),Z6382,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z587 u16 16),Z4114,Z7357,(R Z587 u16 16)⟩,⟨(R u93 Z1527 93),Z5027,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),(R Z5730 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u91 Z3034 91) 124),Z6606,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4330 u100 100),Z7558,(R u80 (R u72 Z821 72) 80)⟩,⟨Z1819,(R Z5168 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2491 49),Z5958,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3372,Z6793,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,Z6799,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4338 u103 103),Z7583,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,Z5176,Z1824,Z1824⟩,⟨(R u49 Z2496 49),Z5968,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3642,Z6951,(R u72 Z172 72)⟩,⟨(R Z1145 u88 88),Z4540,Z7760,(R Z1145 u88 88)⟩,⟨Z1995,Z5439,Z1995,Z1995⟩,⟨(R u124 Z2665 124),Z6140,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z455,Z3824,Z7204,Z455⟩,⟨Z1358,Z4702,Z1358,Z1358⟩,⟨Z2182,(R Z5564 u103 103),Z2182,Z2182⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6412,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨Z593,Z4131,Z7363,Z593⟩,⟨(R u93 Z1532 93),Z5037,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),Z5738,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3082 124),Z6616,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z6833,(R u65 Z31 65)⟩,⟨(R Z933 u84 84),(R Z4392 u103 103),Z7618,(R Z933 u84 84)⟩,⟨Z1841,(R Z5225 u100 100),Z1841,Z1841⟩,⟨(R u113 Z2518 113),Z6008,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3684,Z7004,(R u72 Z275 72)⟩,⟨(R Z1197 u88 88),(R Z4567 u100 100),Z7785,(R Z1197 u88 88)⟩,⟨Z2047,(R Z5471 u100 100),Z2047,Z2047⟩,⟨Z2756,Z6200,Z2756,Z2756⟩⟩,⟨⟨Z501,Z3874,Z7241,Z501⟩,⟨(R u91 Z1412 91),Z4952,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2209,Z5604,Z2209,Z2209⟩,⟨(R (R Z2888 u88 88) u128 128),Z6494,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z611,Z4163,Z7492,Z611⟩,⟨(R u93 Z1593 93),Z5089,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2332 45),(R Z5768 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6660,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z6852,(R u65 Z66 65)⟩,⟨(R u20 Z999 20),Z4436,Z7706,(R u20 Z999 20)⟩,⟨Z1940,Z5264,Z1940,Z1940⟩,⟨(R u113 Z2552 113),Z6052,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3729,Z7087,Z320⟩,⟨(R u29 Z1261 29),Z4604,Z7818,(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),Z5497,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2777,Z6250,Z2777,Z2777⟩⟩,⟨⟨(R Z533 u27 27),Z4064,Z7268,(R Z533 u27 27)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4974,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2238,Z5632,Z2238,Z2238⟩,⟨(R Z2967 u60 60),Z6542,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z696,Z4210,Z7522,Z696⟩,⟨Z1729,Z5116,Z1729,Z1729⟩,⟨(R u109 Z2364 109),Z5800,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6725,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z6871,(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z4520,Z7739,(R u93 Z1077 93)⟩,⟨Z1963,Z5298,Z1963,Z1963⟩,⟨(R u49 Z2591 49),Z6090,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3773,Z7138,(R u72 Z386 72)⟩,⟨Z1330,Z4656,Z1330,Z1330⟩,⟨Z2157,Z5538,Z2157,Z2157⟩,⟨Z2810,Z6350,Z2810,Z2810⟩⟩,⟨⟨Z567,Z4093,Z7324,Z567⟩,⟨(R u93 Z1499 93),Z5008,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2268 u60 60),(R Z5715 u100 100),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z2988 124),Z6578,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4246,Z7541,(R u80 Z807 80)⟩,⟨Z1770,(R (R Z5149 u100 100) u103 103),Z1770,Z1770⟩,⟨(R (R Z2433 u103 103) u127 127),Z5841,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3326,Z6758,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,Z6807,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4348,Z7591,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z5183,Z1828,Z1828⟩,⟨(R u113 Z2506 113),Z5980,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3649,Z6957,(R u1 Z200 1)⟩,⟨(R u24 Z1154 24),(R Z4553 u100 100),Z7771,(R u24 Z1154 24)⟩,⟨Z2001,(R Z5456 u103 103),Z2001,Z2001⟩,⟨(R Z2705 u61 61),Z6152,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z466,Z3847,Z7208,Z466⟩,⟨(R u91 Z1395 91),Z4716,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2186,Z5572,Z2186,Z2186⟩,⟨(R u24 Z2853 24),Z6420,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z599,Z4140,Z7367,Z599⟩,⟨(R u93 Z1536 93),Z5043,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2319 109),Z5745,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3092 124),Z6624,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,Z6839,(R u1 Z36 1)⟩,⟨(R u91 Z979 91),Z4401,Z7690,(R u91 Z979 91)⟩,⟨Z1894,Z5236,Z1894,Z1894⟩,⟨(R u49 Z2523 49),Z6016,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3691,Z7016,(R u72 Z285 72)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z4575 u100 100),Z7798,(R u24 (R u20 Z1202 20) 24)⟩,⟨(R Z2055 u8 8),Z5476,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2762,Z6208,Z2762,Z2762⟩⟩,⟨⟨Z505,Z3878,Z7249,Z505⟩,⟨(R u20 Z1427 20),Z4957,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2214,(R Z5610 u100 100),Z2214,Z2214⟩,⟨(R (R Z2892 u88 88) u128 128),Z6502,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4172,Z7496,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5094 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2336 45),(R Z5774 u100 100),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3183 u61 61),Z6668,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,Z6857,(R u65 Z70 65)⟩,⟨(R u20 Z1003 20),Z4446,Z7713,(R u20 Z1003 20)⟩,⟨Z1945,(R Z5272 u100 100),Z1945,Z1945⟩,⟨(R u113 Z2556 113),Z6064,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3738,Z7091,(R Z324 u8 8)⟩,⟨(R u93 Z1287 93),(R Z4624 u103 103),Z7824,(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5510,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2781,Z6258,Z2781,Z2781⟩⟩,⟨⟨Z542,Z4078,Z7279,Z542⟩,⟨(R u93 Z1487 93),(R Z4981 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2242,Z5638,Z2242,Z2242⟩,⟨Z2971,Z6550,Z2971,Z2971⟩⟩,⟨⟨Z714,(R Z4215 u100 100),Z7526,Z714⟩,⟨Z1735,Z5122,Z1735,Z1735⟩,⟨(R u45 Z2384 45),Z5809,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6738,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z6876,(R u65 Z117 65)⟩,⟨Z1101,Z4526,Z7744,Z1101⟩,⟨Z1971,Z5308,Z1971,Z1971⟩,⟨(R u113 Z2605 113),Z6106,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3795,Z7148,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1341,Z4666,Z1341,Z1341⟩,⟨Z2161,(R Z5544 u100 100),Z2161,Z2161⟩,⟨(R Z2836 u103 103),Z6362,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z574,Z4098,Z7345,Z574⟩,⟨(R u29 Z1504 29),(R Z5015 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2275,Z5720,Z2275,Z2275⟩,⟨Z2992,Z6586,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z813 80),Z4314,Z7546,(R u80 Z813 80)⟩,⟨Z1789,(R Z5155 u100 100),Z1789,Z1789⟩,⟨(R u80 Z2468 80),Z5853,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3335,Z6768,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,Z6812,(R u65 Z23 65)⟩,⟨(R u20 Z894 20),Z4355,Z7599,(R u20 Z894 20)⟩,⟨Z1832,Z5211,Z1832,Z1832⟩,⟨(R u113 Z2510 113),Z5992,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3656,Z6986,Z244⟩,⟨Z1165,(R (R Z4558 u100 100) u103 103),Z7776,Z1165⟩,⟨Z2032,Z5460,Z2032,Z2032⟩,⟨Z2731,Z6170,Z2731,Z2731⟩⟩,⟨⟨Z478,Z3854,Z7217,Z478⟩,⟨(R u91 Z1404 91),Z4915,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2192,Z5579,Z2192,Z2192⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6428,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4150 u100 100),Z7372,(R u80 Z603 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5052,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2323 109),(R Z5755 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6636,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z6843,(R u1 Z40 1)⟩,⟨(R u20 Z991 20),Z4425,Z7695,(R u20 Z991 20)⟩,⟨Z1924,Z5242,Z1924,Z1924⟩,⟨(R u49 Z2528 49),Z6024,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3708,Z7037,(R u72 Z289 72)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z4584 u100 100),Z7803,(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u72 Z2072 72),(R Z5483 u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2769,Z6216,Z2769,Z2769⟩⟩,⟨⟨Z509,Z3882,Z7257,Z509⟩,⟨(R u91 Z1442 91),Z4961,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2222,Z5618,Z2222,Z2222⟩,⟨(R u113 Z2921 113),Z6512,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4183,Z7513,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5098,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2356 109),(R Z5781 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3207 u128 128),Z6682,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,Z6861,(R u1 Z89 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4462,Z7724,(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1949,Z5281,Z1949,Z1949⟩,⟨(R u49 Z2576 49),Z6072,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3758,Z7100,(R u72 Z334 72)⟩,⟨Z1307,(R Z4636 u103 103),Z7844,Z1307⟩,⟨Z2144,Z5517,Z2144,Z2144⟩,⟨Z2785,Z6268,Z2785,Z2785⟩⟩,⟨⟨Z551,(R Z4082 u100 100),Z7310,Z551⟩,⟨(R u93 Z1491 93),Z4987,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2247,Z5645,Z2247,Z2247⟩,⟨(R u124 Z2976 124),Z6558,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4223 u103 103),Z7532,(R Z746 u16 16)⟩,⟨Z1756,Z5139,Z1756,Z1756⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5819 u103 103),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3317,Z6744,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z6907,(R u65 Z127 65)⟩,⟨(R u24 Z1111 24),Z4530,Z7749,(R u24 Z1111 24)⟩,⟨Z1975,Z5425,Z1975,Z1975⟩,⟨(R u113 Z2615 113),Z6120,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3810,Z7174,(R u1 Z408 1)⟩,⟨Z1348,Z4679,Z1348,Z1348⟩,⟨Z2170,(R Z5551 u103 103),Z2170,Z2170⟩,⟨Z2840,Z6370,Z2840,Z2840⟩⟩,⟨⟨Z581,Z4107,Z7354,Z581⟩,⟨(R u29 Z1508 29),Z5023,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2287 124),(R Z5726 u103 103),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3028 124),Z6596,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4326,Z7550,(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5163,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u80 Z2479 80),Z5922,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3353,Z6772,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,Z6829,(R u65 Z27 65)⟩,⟨Z929,Z4378,Z7612,Z929⟩,⟨Z1836,Z5217,Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z6000,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3674,Z6994,(R Z268 u8 8)⟩,⟨Z1191,(R Z4563 u100 100),Z7780,Z1191⟩,⟨Z2038,(R Z5466 u100 100),Z2038,Z2038⟩,⟨Z2749,Z6190,Z2749,Z2749⟩⟩,⟨⟨Z492,Z3861,Z7224,Z492⟩,⟨(R u91 Z1408 91),Z4922,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2199,(R Z5600 u103 103),Z2199,Z2199⟩,⟨Z2869,Z6436,Z2869,Z2869⟩⟩,⟨⟨Z607,Z4156,Z7386,Z607⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5067,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2328 109),(R (R Z5761 u100 100) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6648,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,Z6848,(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R Z4430 u100 100),Z7700,(R u24 (R u20 Z995 20) 24)⟩,⟨Z1931,Z5259,Z1931,Z1931⟩,⟨(R u49 Z2532 49),Z6036,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z3719,Z7082,Z298⟩,⟨(R u24 Z1216 24),Z4596,Z7808,(R u24 Z1216 24)⟩,⟨(R u45 Z2084 45),Z5490,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2773,Z6228,Z2773,Z2773⟩⟩,⟨⟨Z513,Z4051,Z7262,Z513⟩,⟨(R u124 Z1452 124),Z4968,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2232,(R Z5626 u103 103),Z2232,Z2232⟩,⟨Z2942,Z6534,Z2942,Z2942⟩⟩,⟨⟨(R Z692 u16 16),Z4196,Z7517,(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5109,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2360 109),(R Z5794 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u63 Z3228 63),Z6704,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3550,Z6866,(R u1 Z99 1)⟩,⟨Z1042,(R Z4515 u100 100),Z7735,Z1042⟩,⟨Z1956,(R Z5290 u103 103),Z1956,Z1956⟩,⟨(R u49 Z2587 49),Z6082,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3763,Z7129,(R u72 Z380 72)⟩,⟨Z1322,Z4650,Z1322,Z1322⟩,⟨Z2151,(R Z5534 u103 103),Z2151,Z2151⟩,⟨(R u63 Z2796 63),Z6278,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u91 Z557 91),Z4087,Z7314,(R u91 Z557 91)⟩,⟨(R u93 Z1495 93),(R Z5004 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2255,(R Z5710 u100 100),Z2255,Z2255⟩,⟨(R u124 Z2984 124),Z6570,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4231,Z7536,(R u80 Z755 80)⟩,⟨(R Z1761 u100 100),Z5143,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5830 u103 103),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3321,Z6754,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z6946,Z139⟩,⟨Z1140,Z4535,Z7755,Z1140⟩,⟨Z1984,Z5432,Z1984,Z1984⟩,⟨Z2628,Z6132,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3817,Z7180,(R u65 Z434 65)⟩,⟨Z1354,Z4688,Z1354,Z1354⟩,⟨Z2177,(R Z5559 u103 103),Z2177,Z2177⟩,⟨(R u64 Z2845 64),Z6386,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4115,Z7358,(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5031 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2306 45),Z5732,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u91 Z3035 91) 124),Z6608,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R u80 Z822 80),(R Z4332 u100 100),Z7559,(R u80 Z822 80)⟩,⟨Z1820,(R Z5170 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2492 49),Z5960,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,Z6795,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39452 ok39452)
