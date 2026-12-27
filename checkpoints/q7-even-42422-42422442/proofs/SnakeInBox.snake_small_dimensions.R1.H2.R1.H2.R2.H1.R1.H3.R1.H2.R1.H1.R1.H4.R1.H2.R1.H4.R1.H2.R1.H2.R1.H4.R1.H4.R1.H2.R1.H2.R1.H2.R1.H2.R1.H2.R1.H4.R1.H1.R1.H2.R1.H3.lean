import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s29414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 7379562399781945344016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922748) (lf 9298240000213807661152) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584161893) (lf 1153022669609173012) (lf 7584161893) (lf 7584161893))) (node (node (lf 756683911430455428) (lf 783715955024183312) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315234829) (lf 8855301932278463594524) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 1130511269750145062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 8707836070477622345764) (lf 17114718443) (lf 17114718443))) (node (node (lf 139279) (lf 1144008871808360492) (lf 139279) (lf 139279)) (node (lf 64325255864341) (lf 7379508371979579588652) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856315822102) (lf 7231790284410349322248) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1144050110474928310) (lf 9076770969544670511172) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5973155849) (lf 1144052854756982908) (lf 5973155849) (lf 5973155849)) (node (lf 105565532881064) (lf 7084369478396991160372) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510288977) (lf 828739302619283468) (lf 6510288977) (lf 6510288977)) (lf 1157563658807279808))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 8265105194513416765456) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369609413) (lf 1130538755527983112) (lf 15369609413) (lf 15369609413)) (node (lf 7449976939) (lf 7969732112650693017622) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217707533) (lf 1144003925214478352) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810471) (lf 9371909845535072895004) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681615) (lf 1130538758749208632) (lf 16040681615) (lf 16040681615)) (node (lf 7584194641) (lf 7969822193439333613606) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731932296) (lf 918833290969448500) (lf 9731932296) (lf 9731932296)) (node (lf 9002857885867424759956) (lf 9371810775139363586092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 729175) (lf 7969732104954111623176) (lf 729175) (lf 729175)) (node (lf 1024123) (lf 1108015258624950352) (lf 1024123) (lf 1024123))) (node (node (lf 12751913102) (lf 6641584550441164013584) (lf 12751913102) (lf 12751913102)) (node (lf 2056371) (lf 7527136373262611120182) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 6125057700878335901710) (lf 1876131) (lf 1876131)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 7046766601) (lf 6641602571436743295004) (lf 7046766601) (lf 7046766601)) (node (lf 44535120437257) (lf 1130504671069667342) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091627) (lf 7231871364596804927524) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112710479093893) (lf 1008892084880957468) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154452497) (lf 7527055300772736909352) (lf 3154452497) (lf 3154452497)) (node (lf 1728595) (lf 138005084799056) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1153052357631524902) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 900825483422728227) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 7379508373079091216430) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007691) (lf 9076626821371245559816) (lf 1007691) (lf 1007691)) (lf 9445872513900345131196)) (node (node (lf 319523) (lf 7895981161854204739600) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 7896107289032050409536) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 9076626824669780443150) (lf 7852564549) (lf 7852564549)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 7084360458003596869660) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 140754333892628) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007368015970476) (lf 9076626836764408348708) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9731956871) (lf 1144006675268616232) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161132302352) (lf 8855301938875533361192) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 16443449493) (lf 1130538762238869612) (lf 16443449493) (lf 16443449493)) (node (lf 7986896951) (lf 8560262128882793775160) (lf 7986896951) (lf 7986896951))) (node (node (lf 5972877333) (lf 1080973869248479299) (lf 5972877333) (lf 5972877333)) (node (lf 3825655849) (lf 9371810776238875213870) (lf 3825655849) (lf 3825655849)) (node (lf 8389369885) (lf 8707908112678497615880) (lf 8389369885) (lf 8389369885)) (lf 1148555360443678910)) (node (node (lf 125905692598437) (lf 7084360451406527102992) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581247) (lf 9371954901322555981888) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 6125057704176870785044) (lf 7047274535) (lf 7047274535)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 8855301925681393827856) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 1130480481410842632) (lf 614467) (lf 614467)) (node (lf 108807456308923179341512744) (lf 1062930883168305172) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812294115631238) (lf 864780748316999696) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130304812884133) (lf 8265042150715703230492) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 1130533259983028262) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 1153040262869221412) (lf 16040911023) (lf 16040911023))) (node (node (lf 139277) (lf 864786790463569966) (lf 139277) (lf 139277)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577667287) (lf 8707529810309797806088) (lf 16577667287) (lf 16577667287)) (node (lf 7986913337) (lf 9076861041537218084932) (lf 7986913337) (lf 7986913337))) (node (node (lf 221195) (lf 6641530507245635469328) (lf 221195) (lf 221195)) (node (lf 516123) (lf 8265006135112823734324) (lf 516123) (lf 516123)) (node (lf 15101296856) (lf 7969876222341210996748) (lf 15101296856) (lf 15101296856)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 7046766631) (lf 8855446040869469945872) (lf 7046766631) (lf 7046766631)) (node (lf 1761481) (lf 1130494775330652172) (lf 1761481) (lf 1761481)) (node (lf 15906726059) (lf 828744800177422358) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 783715955829489692) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 9372026939125384740892) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418185) (lf 972885279906660420) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 9076626837863919976486) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013707411) (lf 1008905279020490804) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 729161) (lf 1153011673687425032) (lf 729161) (lf 729161)) (node (lf 2089211) (lf 8707908156658962727000) (lf 2089211) (lf 2089211))) (node (node (lf 12751913102) (lf 7527028265980833103888) (lf 12751913102) (lf 12751913102)) (node (lf 4362575925) (lf 9298023804341949300790) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 8560027918612425900046) (lf 1990891) (lf 1990891)) (lf 3375389))) (node (node (node (lf 7231862348606289805445) (lf 3178869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 7527046286976412385308) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 1130531059349127182) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091621) (lf 8707610890496253411364) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7526974222789667537028) (lf 1144003926019784732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583686673) (lf 7084360464600666636328) (lf 7583686673) (lf 7583686673)) (node (lf 14430134419) (lf 1130533263338471512) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 8560172056890246201400) (lf 8389566517) (lf 8389566517))) (node (node (lf 810733704834072708) (lf 963875879145463872) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 7084369475098456277038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 9076680864566774104072) (lf 1810635) (lf 1810635)) (lf 2089087)) (node (node (lf 1368227) (lf 9371720687753653223440) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 9371846814931498893376) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 1062927584633421838) (lf 16443580645) (lf 16443580645)) (lf 3522857))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 8855247889082935050268) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 1130494776941264932) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826572574767) (lf 8707745998485074772004) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222795) (lf 864785697394393132) (lf 11745222795) (lf 11745222795)) (node (lf 7717969971) (lf 8855355982071061905448) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269854691524) (lf 140754334629998) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986798647) (lf 9003083065844430651448) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825393673) (lf 1008918473160097859) (lf 3825393673) (lf 3825393673)) (node (lf 4362543157) (lf 8855337970971087274030) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 9003074032256896827400) (lf 15101304989) (lf 15101304989)) (lf 141304358904033)) (node (node (lf 99517413499013) (lf 8264952072126085890064) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 9298167929425630068808) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 8560027921910960783380) (lf 16040927463) (lf 16040927463)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 8265042144118633463824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940561512800755778) (lf 1130504670667014152) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 132506789388457) (lf 8707908119275567382548) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 918813493921603600) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674276) (lf 7896125283639350624284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629901) (lf 140754334040102) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 9076843009546522525732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957257) (lf 1008901980485607470) (lf 5435957257) (lf 5435957257)) (node (lf 134702322573461) (lf 8855256905078282829868) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134423) (lf 675614716265152520) (lf 14430134423) (lf 14430134423)) (node (lf 7852597337) (lf 1108004263508508752) (lf 7852597337) (lf 7852597337))) (node (node (lf 103914386137229) (lf 7526974222785304559632) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 8265042163909842763828) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 1071933684510752780) (lf 843877) (lf 843877)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 3825541157) (lf 9372026932528314974224) (lf 3825541157) (lf 3825541157)) (node (lf 14430052487) (lf 1130522263121756172) (lf 14430052487) (lf 14430052487)) (node (lf 1941613) (lf 7969876227838769135638) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 819740898585133084) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 7084324435803647606824) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418129) (lf 1130534361507938372) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541484) (lf 1044926379995037734) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 945853788350218387) (lf 1144013272338382900) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93694038668630720082395158) (lf 9298077842039919706156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272265) (lf 8707610875103090622472) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347548) (lf 8781713156148537688168) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4362313745) (lf 9297915697060171284496) (lf 4362313745) (lf 4362313745)) (node (lf 4094074909) (lf 9371864823832450269238) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 1153011674090078222) (lf 1876069) (lf 1876069)) (lf 3490077))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 9297933718055750565916) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101460473106039078920) (lf 1130493676355878932) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104396091565) (lf 1153012775078117412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980976582788) (lf 810740302842593320) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4362444817) (lf 9371756729744811786280) (lf 4362444817) (lf 4362444817)) (node (lf 14564352149) (lf 140754334449752) (lf 14564352149) (lf 14564352149)) (node (lf 16443662517) (lf 1153029269094957112) (lf 16443662517) (lf 16443662517))) (node (node (lf 14429642899) (lf 1080969471201927232) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 8855256906177794457646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 1062924286098538504) (lf 2056395) (lf 2056395)) (lf 14093884496544365527102)) (node (node (lf 29140078370853) (lf 7379481334988652527632) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 9298077853035035983936) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 9002983963562884136974) (lf 15906676933) (lf 15906676933)) (lf 3375413))) (node (node (node (lf 4899282953) (lf 3539327) (lf 4899282953) (lf 4899282953)) (node (lf 15772000427) (lf 7896026204447548293148) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 1130522264732368932) (lf 1925323) (lf 1925323)) (node (lf 16175194347) (lf 972867685371740196) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171591) (lf 918828892922937388) (lf 1171591) (lf 1171591)) (node (lf 12282388627) (lf 7084333445201925619756) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269451923604) (lf 5239505895649074839560) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140204310421687) (lf 972885277557784644) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 466965) (lf 1135024762163740739) (lf 466965) (lf 466965)) (node (lf 532537) (lf 8855355985369596788782) (lf 532537) (lf 532537)) (node (lf 16980353229) (lf 1153056753664835592) (lf 16980353229) (lf 16980353229)) (lf 141304224686273)) (node (node (lf 8412526040113556504708) (lf 7084369458605781860368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 9371909871923351961676) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 6789149498030877360148) (lf 16577847527) (lf 16577847527)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8265060158517142978576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758963909) (lf 1130531058946473992) (lf 13758963909) (lf 13758963909)) (node (lf 1080992019110461608) (lf 6125057705276382412822) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 909820592747806859) (lf 1008885487811190800) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1433647) (lf 9371864809538799108124) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1130531062167699512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211049) (lf 1153055656032239652) (lf 7584211049) (lf 7584211049))) (node (node (lf 79724123619464) (lf 1144009971319988270) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 7896071249239915102252) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 1153003977105915912) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825560) (lf 1108013059601662032) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 120958896808084) (lf 9297861653864642740240) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564851) (lf 8855446060660679245876) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 1153051256375050252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 7895963154052764991516) (lf 57728185999397) (lf 57728185999397)) (node (lf 126458200129670) (lf 1130537656284774412) (lf 126458200129670) (lf 126458200129670)) (node (lf 68727060930605) (lf 1062931982679932950) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293082253) (lf 900805692213452828) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362461229) (lf 8855211866882985787432) (lf 4362461229) (lf 4362461229)) (node (lf 12396716465226405969936) (lf 138003205521488) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577896691) (lf 9076770953051996094502) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931262867980292) (lf 1008906383028650038) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 9371954890327439704108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778323) (lf 828737103596027912) (lf 778323) (lf 778323)) (node (lf 114852565098911132447113276) (lf 9076870070726705397868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 794641) (lf 6715389541134645952528) (lf 794641) (lf 794641)) (node (lf 8389107741) (lf 9298167919530025418806) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 828740402130911246) (lf 7047258149) (lf 7047258149)) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 7895990175650529263644) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490495625) (lf 1130531059751780372) (lf 13490495625) (lf 13490495625)) (node (lf 139104127393965) (lf 8560118002699601379364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1215997189231337478) (lf 918826693899681832) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 7583834153) (lf 8264961092519480180776) (lf 7583834153) (lf 7583834153)) (node (lf 16443482329) (lf 1130538761970434152) (lf 16443482329) (lf 16443482329)) (node (lf 16443547829) (lf 1071957873766563896) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870385950048390) (lf 1144019866924638272) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 7896071250339426730030) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 140746615816200) (lf 8389402717) (lf 8389402717)) (lf 1153061709118619886)) (node (node (lf 88255274414891845003001860) (lf 8855220860888101011472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 9298122889031309770816) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 1153052356020912142) (lf 15369543845) (lf 15369543845)) (lf 3408183))) (node (node (node (lf 110512261111943) (lf 756683904920084496) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 7379562406379015110684) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1130537657895387172) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 1098968476817162276) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898509) (lf 1008900880973979692) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 8855220876281263800364) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315822162) (lf 6789041405042750504968) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1144050111280365782) (lf 1107993268392165444) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5973155861) (lf 1144037461594194016) (lf 5973155861) (lf 5973155861)) (node (lf 106115288719529) (lf 9371909855430677545006) (lf 106115288719529) (lf 106115288719529)) (node (lf 8523620447) (lf 9002749775282748817420) (lf 8523620447) (lf 8523620447)) (lf 1157564759124345024)) (node (node (lf 56628540203047) (lf 8264961079325340647440) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197728441) (lf 8855446079352376918102) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 8707691946493453205524) (lf 16577781927) (lf 16577781927)) (lf 3539273))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 7527136352371890192400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441922744) (lf 9372026976508780085344) (lf 140750441922744) (lf 140750441922744)) (node (lf 7584161865) (lf 882786896194338836) (lf 7584161865) (lf 7584161865))) (node (node (lf 900799099506311300) (lf 783705504496336912) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403915789) (lf 9298023790048298139676) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 137999850012710) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 8781623046772594769956) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957263) (lf 810743601377476654) (lf 5435957263) (lf 5435957263)) (node (lf 64324987297813) (lf 7527082324569524437036) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 666607517010395144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9372058511608756486326) (lf 1153040265016705092) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10330573028832359645192) (lf 6198808649475800924176) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 516157) (lf 7379562419573154644020) (lf 516157) (lf 516157)) (node (lf 12986944728738600517712) (lf 8707691942095406694412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 8855401004873196158992) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758931077) (lf 140754333794312) (lf 13758931077) (lf 13758931077)) (node (lf 109412288176133265261412394) (lf 9076536757075279380502) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 42334217805837) (lf 1143993478645571600) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049777679) (lf 8855446047466539712540) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 140754334187576) (lf 1958031) (lf 1958031)) (node (lf 7584161873) (lf 8560118003799113007142) (lf 7584161873) (lf 7584161873))) (node (node (lf 1204243) (lf 963869287243235380) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 7527172396562072010796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 8560027915313891016712) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 140753326932048) (lf 1040507) (lf 1040507))) (node (node (lf 1228942) (lf 6715371526736136437776) (lf 1228942) (lf 1228942)) (node (lf 2056363) (lf 7896071254737473241142) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 7231862345302922264590) (lf 1925351) (lf 1925351)) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 6715389547731715719196) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 1130511268139532302) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873101) (lf 747687703466000420) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552835717) (lf 1080953531236483100) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583686697) (lf 8264925063722461151272) (lf 7583686697) (lf 7583686697)) (node (lf 1761491) (lf 138005219033168) (lf 1761491) (lf 1761491)) (node (lf 9224480056519836713138) (lf 1153055656166457382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 900825483422752832) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669463) (lf 7527082325669036064814) (lf 135802102669463) (lf 135802102669463)) (node (lf 614427) (lf 1153022668803866632) (lf 614427) (lf 614427)) (lf 9445872513900345000124)) (node (node (lf 352291) (lf 8264916043329066860560) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 8265042170506912530496) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 1153022669206519822) (lf 7852564517) (lf 7852564517)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 7379508363183486566428) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502109321) (lf 1130511268676403222) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298226494919463764140) (lf 1153022670682914852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745239183) (lf 783720904101576748) (lf 11745239183) (lf 11745239183)) (node (lf 11216124835160998084624) (lf 7527172394363048755240) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 16443482309) (lf 140754334613612) (lf 16443482309) (lf 16443482309)) (node (lf 8523800663) (lf 9076770962947600744504) (lf 8523800663) (lf 8523800663))) (node (node (lf 188425) (lf 1135017065582231619) (lf 188425) (lf 188425)) (node (lf 3825655849) (lf 7527172397661583638574) (lf 3825655849) (lf 3825655849)) (node (lf 1843421) (lf 9076842994153359736840) (lf 1843421) (lf 1843421)) (lf 141304359002353)) (node (node (lf 99517145063557) (lf 7379508356586416799760) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 9372081002112122585152) (lf 17114341567) (lf 17114341567)) (node (lf 7986864231) (lf 6789140490831622602772) (lf 7986864231) (lf 7986864231)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 9298023783451228373008) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 1130481580922486792) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 1098959680724140052) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812294115631236) (lf 864770297789153296) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130303739076749) (lf 8855337961075482624028) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 1130534359494672422) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 8707908128071660404772) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 900815593925050414) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593222676) (lf 7379517379178834346028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384919) (lf 9076464691784659927048) (lf 14564384919) (lf 14564384919)) (node (lf 7986815065) (lf 1044953867785797712) (lf 7986815065) (lf 7986815065))) (node (node (lf 1286173) (lf 6715317483540607893520) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 8855301945472603127860) (lf 417835) (lf 417835)) (node (lf 140752589652184) (lf 972854491232206860) (lf 140752589652184) (lf 140752589652184)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 9298167898639304491024) (lf 31338833174537) (lf 31338833174537)) (node (lf 1892553) (lf 1130504670935449612) (lf 1892553) (lf 1892553)) (node (lf 16040943819) (lf 9076626829067826954262) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 783712101566103580) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 9372080982320913285148) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388905489) (lf 1130522266879852612) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363561) (lf 1153022670817132582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 1080962877555081268) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 7896125292435443646508) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 6789149491433807593480) (lf 15101272279) (lf 15101272279)) (node (lf 2056435) (lf 9076861052532334362712) (lf 2056435) (lf 2056435))) (node (node (lf 237585) (lf 7895963147455695224848) (lf 237585) (lf 237585)) (node (lf 4362575901) (lf 9371810780636921724982) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 8781388847497343172622) (lf 1925283) (lf 1925283)) (lf 3391773))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 7895981168451274506268) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 1130533258372415502) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057823949) (lf 8781397866791225835556) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7527046280383705464964) (lf 1144000075715338268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362444841) (lf 7379508369780556333096) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 1130534362850115672) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798452) (lf 8707746009480191049784) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7379517380278345973806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1153029265873731592) (lf 2056413) (lf 2056413)) (lf 14093884496544902529118)) (node (node (lf 1400995) (lf 6641611572038928285712) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 7896125303430559924288) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 1071934784022380558) (lf 15638241477) (lf 15638241477)) (lf 3178801))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 7181033515) (lf 9297969746852769595420) (lf 7181033515) (lf 7181033515)) (node (lf 7181279307) (lf 1130504672546062372) (lf 7181279307) (lf 7181279307)) (node (lf 13503521126143666995246) (lf 9002893903664964468772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171595) (lf 864785690951942188) (lf 1171595) (lf 1171595)) (node (lf 12282405043) (lf 9371864816135868874792) (lf 12282405043) (lf 12282405043)) (node (lf 990910679371776148) (lf 1130538762775740532) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986667575) (lf 1153052358839484472) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972877321) (lf 1135019267223158860) (lf 5972877321) (lf 5972877321)) (node (lf 3825639465) (lf 9298059828740921819182) (lf 3825639465) (lf 3825639465)) (node (lf 1810637) (lf 9076861008551869251592) (lf 1810637) (lf 1810637)) (lf 141304358904001)) (node (node (lf 125906229502117) (lf 8855247882485865283600) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564847) (lf 9371954905720602493000) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8707601874500905631764) (lf 16577798375) (lf 16577798375)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 8855337954478412857360) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 1130511267736879112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474212521) (lf 9003074038853966594068) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624254603) (lf 963859940119330832) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 8265060165114212745244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464516) (lf 1130511270958104632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946257) (lf 1153049058962374692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 663569) (lf 1080959579020197934) (lf 663569) (lf 663569)) (node (lf 103916265447589) (lf 9297978762848117375020) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650839) (lf 8559964864919107715080) (lf 16577650839) (lf 16577650839)) (node (lf 7852597305) (lf 140751984590928) (lf 7852597305) (lf 7852597305))) (node (node (lf 121506572181645) (lf 7895909104260166680592) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548467) (lf 8855355988668131672116) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 1098955282677628940) (lf 827427) (lf 827427)) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 2751766537) (lf 9372080975723843518480) (lf 2751766537) (lf 2751766537)) (node (lf 1892567) (lf 1130531059214909452) (lf 1892567) (lf 1892567)) (node (lf 68726792478797) (lf 8707745990788493377558) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321394720901) (lf 864780749122306076) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 7379472340983537303592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192777) (lf 1130537660042870852) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541480) (lf 1062940778772955174) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220629) (lf 864791194952532022) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 9371864818334892130348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687688) (lf 9002758780282980319240) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347516) (lf 9003074085033454960744) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509797393) (lf 9371702673355143708688) (lf 6509797393) (lf 6509797393)) (node (lf 8389107765) (lf 8265105215404137693238) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 747675608838094862) (lf 7315726437) (lf 7315726437)) (lf 3178789))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 9371720694350722990108) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532535098593320968) (lf 1130494775867523092) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 132507057627309) (lf 7231952429390097743908) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 819747502097350696) (lf 1171471) (lf 1171471)) (node (lf 7583834157) (lf 7084369471799921393704) (lf 7583834157) (lf 7583834157)) (node (lf 16443400389) (lf 1130533264412213352) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 972878680488017976) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 1135012670153392192) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 9371765740242601426990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453719142602) (lf 1071931485487497224) (lf 137453719142602) (lf 137453719142602)) (lf 115457101795695841518534718)) (node (node (lf 88253503491431971867082756) (lf 7527055287578597376016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 9371864829330008408128) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 9076770939857856561166) (lf 15906676901) (lf 15906676901)) (lf 3391797))) (node (node (node (lf 79791760605864921497911300) (lf 702640709056036880) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 8264961085922410414108) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 1130531060825522212) (lf 1663115) (lf 1663115)) (node (lf 132507192090799) (lf 1044925280483409956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433743) (lf 963864889196724268) (lf 1433743) (lf 1433743)) (node (lf 16308953267) (lf 7379481350381815316524) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854576788) (lf 5460866824533992112136) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 140204310323415) (lf 1062957271447371844) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 729109) (lf 1144031961552699459) (lf 729109) (lf 729109)) (node (lf 466985) (lf 9298077843139431333934) (lf 466985) (lf 466985)) (node (lf 14832738461) (lf 639588118269378572) (lf 14832738461) (lf 14832738461)) (lf 141304224555201)) (node (node (lf 1368103) (lf 7379517363785671557136) (lf 1368103) (lf 1368103)) (node (lf 532541) (lf 8855446073854818779212) (lf 532541) (lf 532541)) (node (lf 1958119) (lf 7231952420594004721684) (lf 1958119) (lf 1958119)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 8855355968876922372112) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 1130533257969762312) (lf 112713432342661) (lf 112713432342661)) (node (lf 1049465172316979368) (lf 6789140491931134230550) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 1080953530431176720) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 8265105201110486532124) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472097415308) (lf 1130533261190987832) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211025) (lf 1153056755543883812) (lf 7584211025) (lf 7584211025))) (node (node (lf 79724123619464) (lf 819754099167117364) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322458773) (lf 8265006130714777223212) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 6125057697579801018376) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 140753058463824) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 120958896808076) (lf 9371648630159615164432) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564843) (lf 9298167918430513791028) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 1153056753933271052) (lf 1892581) (lf 1892581)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 8264898035527627112476) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1130538755796418572) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 1107967979624726550) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479126669) (lf 963859940924637212) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154485265) (lf 6715398561528040243240) (lf 3154485265) (lf 3154485265)) (node (lf 12396716473473078755344) (lf 138004279394384) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16443662547) (lf 8707908129171172032550) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 1008906378532118582) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 9372026947921477763116) (lf 101717107957911) (lf 101717107957911)) (node (lf 778315) (lf 7969822176946659196936) (lf 778315) (lf 778315)) (node (lf 141304224719085) (lf 9076897092324469669996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 794689) (lf 7084324422609508073488) (lf 794689) (lf 794689)) (node (lf 12953559221) (lf 9371954895824997842998) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 7969822180245194080270) (lf 7852630117) (lf 7852630117)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 8264925057125391384604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638143177) (lf 1130533258775068692) (lf 15638143177) (lf 15638143177)) (node (lf 9298240007368016167116) (lf 8707691955289546227748) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731956875) (lf 1008898686447255592) (lf 9731956875) (lf 9731956875)) (node (lf 7583637521) (lf 9371765736944066543656) (lf 7583637521) (lf 7583637521)) (node (lf 14832836757) (lf 140754334580840) (lf 14832836757) (lf 14832836757)) (node (lf 1135041812513980596) (lf 1098979471933440056) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 188437) (lf 918844280247222339) (lf 188437) (lf 188437)) (node (lf 3825655861) (lf 8265006131814288850990) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 8560262102494514708488) (lf 6510321693) (lf 6510321693)) (lf 9445881521099734106302)) (node (node (lf 88255274414894044026257412) (lf 9297942718657935556624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 9371909865326282195008) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 6789077440436839301140) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 92918464454789) (lf 756694357259911184) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315234859) (lf 7527136358968959959068) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162573) (lf 1130538757407031332) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114734831) (lf 1107975676206120996) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973577) (lf 1080958479508570156) (lf 1140973577) (lf 1140973577)) (node (lf 64324987412517) (lf 9297942734051098345516) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996333166656897046) (lf 639585919246123016) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1144050111280365750) (lf 140750642348100) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 466953) (lf 1144037459110920259) (lf 466953) (lf 466953)) (node (lf 106115288703145) (lf 8855446057362144362542) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523604055) (lf 6789149493632830849036) (lf 8523604055) (lf 8523604055)) (lf 1157564759124213952)) (node (node (lf 88858040197222780681601030) (lf 8855256889685120040976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624304824) (lf 9298167937122211463254) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892519) (lf 8781478922788425629716) (lf 1892519) (lf 1892519)) (lf 3375437))))) (node (node (node (node (node (lf 286727) (lf 3211601) (lf 286727) (lf 286727)) (node (lf 100617059377319) (lf 7896071233846752313360) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441906360) (lf 9372081019704308629600) (lf 140750441906360) (lf 140750441906360)) (node (lf 7584161833) (lf 8560172037099036901396) (lf 7584161833) (lf 7584161833))) (node (node (lf 7379454313395251101828) (lf 810737552788455440) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 9371810766343270563868) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1130522264866586662) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718439) (lf 9002983975657512042532) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 819750800632234030) (lf 5435957263) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 8264952087519248678956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384979) (lf 7969660047360073564168) (lf 14564384979) (lf 14564384979)) (node (lf 7986913385) (lf 8707908145663846449220) (lf 7986913385) (lf 7986913385))) (node (node (lf 237595) (lf 6346382602065745772560) (lf 237595) (lf 237595)) (node (lf 499739) (lf 7527136372163099492404) (lf 499739) (lf 499739)) (node (lf 141302345474265) (lf 1153022669072302092) (lf 141302345474265) (lf 141302345474265)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 3825541159) (lf 9298122862643030704144) (lf 3825541159) (lf 3825541159)) (node (lf 15369543813) (lf 1130484879725854732) (lf 15369543813) (lf 15369543813)) (node (lf 16040960235) (lf 1153012774138593302) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 756694358065217564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 9298167905236374257692) (lf 96218744414351) (lf 96218744414351)) (node (lf 15973564558) (lf 138001863278660) (lf 15973564558) (lf 15973564558)) (node (lf 13577312605488510992464) (lf 8707691956389057855526) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 963869282075697204) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 8855337969871575646252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 8707601867903835865096) (lf 6510288969) (lf 6510288969)) (node (lf 1007723) (lf 1099009158747635792) (lf 1007723) (lf 1007723))) (node (node (lf 1556630) (lf 7084306408210998558736) (lf 1556630) (lf 1556630)) (node (lf 1126004373065187498) (lf 8265006136212335362102) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990887) (lf 738668409583337486) (lf 1990887) (lf 1990887)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 89464347826474012186542088) (lf 7084324429206577840156) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 48933166948361) (lf 137998239399950) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873069) (lf 7969741127546529169444) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552966797) (lf 1080949679992627228) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362461201) (lf 8855220874082240544808) (lf 4362461201) (lf 4362461201)) (node (lf 1990867) (lf 17181925456) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 882806687403638840) (lf 2007157) (lf 2007157))) (node (node (lf 12147990677) (lf 918839882200670272) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418967) (lf 8264952088618760306734) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 882780299124572168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513899808129212)) (node (node (lf 417827) (lf 8855211853688846254096) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 8855337980866691924032) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 882783597659455502) (lf 6778560549) (lf 6778560549)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 1044936279962452104) (lf 7527082315773431414812) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595131529) (lf 1130531059885998102) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007367613317292) (lf 882795692287361060) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1187983) (lf 810742501865848876) (lf 1187983) (lf 1187983)) (node (lf 1466419) (lf 8855337967672552390696) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 1130537662861443182) (lf 14832672917) (lf 14832672917)) (node (lf 8523800631) (lf 9003074058645175894072) (lf 8523800631) (lf 8523800631))) (node (node (lf 466967) (lf 1144024264971190339) (lf 466967) (lf 466967)) (node (lf 466999) (lf 7896107279136445759534) (lf 466999) (lf 466999)) (node (lf 15101305037) (lf 1153049057083326472) (lf 15101305037) (lf 15101305037)) (lf 141304359002337)) (node (node (lf 125906229469349) (lf 7527082309176361648144) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 8855355999663247949896) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 738671708118220820) (lf 7449927719) (lf 7449927719)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 9371810759746200797200) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1130493675550572552) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 1107966880113098772) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739467) (lf 900799095143686160) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 9298059818845317169180) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793800333) (lf 1130537658029604902) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762366017710) (lf 8781695104366632828964) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 139273) (lf 963865983540813870) (lf 139273) (lf 139273)) (node (lf 101716973740197) (lf 7527091331768779194412) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 1153002877594271752) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815033) (lf 1062968266563715152) (lf 7986815033) (lf 7986815033))) (node (node (lf 1946329101) (lf 7084252365015470014480) (lf 1946329101) (lf 1946329101)) (node (lf 417819) (lf 9298023803242437673012) (lf 417819) (lf 417819)) (node (lf 17181712604) (lf 1044912086343876620) (lf 17181712604) (lf 17181712604)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 9371954874934276915216) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646727) (lf 1130511268005314572) (lf 1646727) (lf 1646727)) (node (lf 16040943787) (lf 1153022669743390742) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 810737553593761820) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 6420241649148895789096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192781) (lf 1130531062973005892) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 882796791798988838) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 1080962874132160564) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 8265060173910305767468) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384969) (lf 7969741112153366380552) (lf 14564384969) (lf 14564384969)) (node (lf 2056427) (lf 1153055659521900632) (lf 2056427) (lf 2056427))) (node (node (lf 532509) (lf 8264898028930557345808) (lf 532509) (lf 532509)) (node (lf 8389140541) (lf 8265042165009354391606) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 9002749776382260445198) (lf 1990819) (lf 1990819)) (lf 3440925))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335497) (lf 8264916049926136627228) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 1130537656418992142) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823917) (lf 9002758795676143108132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7527046286980976582794) (lf 774711505823563816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3020234769) (lf 7896017203845363302440) (lf 3020234769) (lf 3020234769)) (node (lf 14564352197) (lf 1130537661385048152) (lf 14564352197) (lf 14564352197)) (node (lf 16980549875) (lf 8781532985775163473976) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838921751) (lf 1008911876090257472) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 7896026214343152943150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 972852292208951304) (lf 1728715) (lf 1728715)) (lf 14093884496544902529086)) (node (node (lf 1466531) (lf 6715398548333900709904) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 8265060184905422045248) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 1098956382189256718) (lf 15638241445) (lf 15638241445)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 7084369465202851627036) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 1130511269615927332) (lf 1679563) (lf 1679563)) (node (lf 13503584177088541540398) (lf 9076680879959936892964) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 11745222795) (lf 900814494413422636) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 9371909852132142661672) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691476) (lf 140754334679156) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 69826975031351) (lf 1153055657374416952) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5973155863) (lf 1144026463994478659) (lf 5973155863) (lf 5973155863)) (node (lf 466997) (lf 9371846805035894243374) (lf 466997) (lf 466997)) (node (lf 2072797) (lf 1153051256106614792) (lf 2072797) (lf 2072797)) (lf 141304358772929)) (node (node (lf 8412490009117514285188) (lf 9297969740255699828752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 9372026963314640552008) (lf 17114325167) (lf 17114325167)) (node (lf 1908967) (lf 9002749779680795328532) (lf 1908967) (lf 1908967)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9298059812248247402512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 137997836746760) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789159081) (lf 9076861015148939018260) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 963849490866397200) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 8855355975473992138780) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 990904631520952460) (lf 138001057972280) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211053) (lf 9003074047650059616292) (lf 7584211053) (lf 7584211053))) (node (node (lf 79724190736521) (lf 1135002771931029550) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 7379562415175108132908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068054) (lf 8707538817509052563464) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7852466233) (lf 1062977062656868432) (lf 7852466233) (lf 7852466233))) (node (node (lf 103364630315148) (lf 8264843985735028801552) (lf 103364630315148) (lf 103364630315148)) (node (lf 1548459) (lf 9298077846437966217268) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 8707836057283482812428) (lf 876647) (lf 876647)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 7046766629) (lf 7084306414808068325404) (lf 7046766629) (lf 7046766629)) (node (lf 1761415) (lf 1130533258238197772) (lf 1761415) (lf 1761415)) (node (lf 68726792478765) (lf 9002893895968383074326) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95117487743109) (lf 864776894858919964) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 7527046293573482151976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 1130538759554515012) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663525096) (lf 1071947978161913894) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3557007381) (lf 864791188510081078) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 8265105209906579554348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1153012773199069192) (lf 778333) (lf 778333)) (node (lf 14020088513050675216444) (lf 9076861061328427384936) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6510092317) (lf 6420241635954756255760) (lf 6510092317) (lf 6510092317)) (node (lf 4094009373) (lf 8855401025763917086774) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 9076545759876487626766) (lf 7852597349) (lf 7852597349)) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 7084333436405832597532) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270277) (lf 1130504671472320532) (lf 14564270277) (lf 14564270277)) (node (lf 139104127590605) (lf 828752496758816804) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961448974183116652550) (lf 864783498371137576) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7583670289) (lf 7379517376979811090472) (lf 7583670289) (lf 7583670289)) (node (lf 14161584277) (lf 1130534363923857512) (lf 14161584277) (lf 14161584277)) (node (lf 139104664461493) (lf 1044936275599687736) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642887) (lf 1135012667535679552) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 7379562416274619760686) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1098953083654373384) (lf 1810525) (lf 1810525)) (lf 141304358953199)) (node (node (lf 88255274414894044227608610) (lf 7895990169053459496976) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 8265105220901695832128) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 8707908115977032499214) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 92918464454791) (lf 734172510832263184) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772016811) (lf 8855256896282189807644) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1130533259848810532) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 1062939679261327396) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 963864884029186092) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 7527055302971760164908) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 6789032397843495747592) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 1071964470836330564) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3825377289) (lf 1135030262339436640) (lf 3825377289) (lf 3825377289)) (node (lf 106115288719541) (lf 8265105211006091182126) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353181) (lf 9002677717688710758412) (lf 16980353181) (lf 16980353181)) (lf 141303419248833)) (node (node (lf 30239724216359) (lf 7527091316375616405520) (lf 30239724216359) (lf 30239724216359)) (node (lf 532537) (lf 9372026965513663807564) (lf 532537) (lf 532537)) (node (lf 16040911015) (lf 828743700665794580) (lf 16040911015) (lf 16040911015)) (lf 3424585)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 9298077826646756917264) (lf 2751782949) (lf 2751782949)) (node (lf 15369576645) (lf 1130534357481406472) (lf 15369576645) (lf 15369576645)) (node (lf 1080992019110232232) (lf 7231862349700968775702) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 24740957921293) (lf 1134996725959720976) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 8855401011470265925660) (lf 7449468967) (lf 7449468967)) (node (lf 1958091) (lf 1130534360702631992) (lf 1958091) (lf 1958091)) (node (lf 62129722695761) (lf 7231952430489609371686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731948684) (lf 864790095440904244) (lf 9731948684) (lf 9731948684)) (node (lf 6936804533563976614036) (lf 8855301941074556616748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 6789140484234552836104) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338057388088) (lf 1071986461069115472) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 990895282651824268) (lf 6346436645261274316816) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 2056383) (lf 9298239976024551850036) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 6051198666989325418510) (lf 1925349) (lf 1925349)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 3825541129) (lf 9371702679952213475356) (lf 3825541129) (lf 3825541129)) (node (lf 48933703852101) (lf 140754333827084) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792233005) (lf 9076861016248450646038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552868493) (lf 963856087936163868) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583686701) (lf 7084333443002902364200) (lf 7583686701) (lf 7583686701)) (node (lf 12396716473473078722576) (lf 138004547862608) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443662515) (lf 1153049059096592422) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312403) (lf 1080963977066709046) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 9372080991117006307372) (lf 105015777091751) (lf 105015777091751)) (node (lf 778267) (lf 8560117987306438590472) (lf 778267) (lf 778267)) (lf 141304224653501)) (node (node (lf 6510092305) (lf 7379472327789397770256) (lf 6510092305) (lf 6510092305)) (node (lf 12953559213) (lf 9372026953419035902006) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 8560117990604973473806) (lf 7315693637) (lf 7315693637)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468516) (lf 8855220867485170778140) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564270217) (lf 1130534358286712852) (lf 14564270217) (lf 14564270217)) (node (lf 9298240007368016167084) (lf 8781478931584518651940) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956875) (lf 1080956280485314600) (lf 9731956875) (lf 9731956875)) (node (lf 7583834129) (lf 7379562412976084877352) (lf 7583834129) (lf 7583834129)) (node (lf 16443449541) (lf 1130534364192292972) (lf 16443449541) (lf 16443449541)) (node (lf 2023543) (lf 1107986671322398776) (lf 2023543) (lf 2023543))) (node (node (lf 1543675913) (lf 963880277192015939) (lf 1543675913) (lf 1543675913)) (node (lf 4362543159) (lf 8855301942174068244526) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 8707836055084459556872) (lf 8389369933) (lf 8389369933)) (lf 1153061709118619838)) (node (node (lf 99517413531813) (lf 9371729694952907980816) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 8855446067257749012544) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 8707538824106122330132) (lf 7449944167) (lf 7449944167)) (lf 3506487))) (node (node (node (lf 110512261111941) (lf 774708755769425936) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020201997) (lf 7896071240443822080028) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 140754334023716) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735727) (lf 140748494864420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140973577) (lf 1135001675037114412) (lf 1140973577) (lf 1140973577)) (node (lf 31339638464533) (lf 9371729710346070769708) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 8707502788712033533960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050111280234678) (lf 8707836088069808390212) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 729097) (lf 1135039058432458864) (lf 729097) (lf 729097)) (node (lf 105565532897460) (lf 9298167915131978907694) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843297) (lf 747674509326467084) (lf 1843297) (lf 1843297)) (lf 9482770506746634698944)) (node (node (lf 88859811120685952419553314) (lf 9297978747454954586128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151800) (lf 9371954913417183887446) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 9002839851673342902292) (lf 1908841) (lf 1908841)) (lf 3391821))))) (node (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 127005338443943) (lf 8265006115321614434320) (lf 127005338443943) (lf 127005338443943)) (node (lf 565315) (lf 9372081028500401651824) (lf 565315) (lf 565315)) (node (lf 7047028777) (lf 1044916484390387732) (lf 7047028777) (lf 7047028777))) (node (node (lf 900812293645844612) (lf 819744752043212816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739125901) (lf 7896107269240841109532) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1130531060959739942) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 9076770951952484466724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140957193) (lf 864786796906020910) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 8855247897879028072492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 8559955857719852957704) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913369) (lf 9076843027138708570180) (lf 7986913369) (lf 7986913369))) (node (node (lf 221203) (lf 6420169578360718196752) (lf 221203) (lf 221203)) (node (lf 516147) (lf 7896071253637961613364) (lf 516147) (lf 516147)) (node (lf 140752589652184) (lf 882782498147827724) (lf 140752589652184) (lf 140752589652184)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 2751782921) (lf 9371909838938003128336) (lf 2751782921) (lf 2751782921)) (node (lf 1026932878649892996) (lf 1130493675819008012) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906726091) (lf 7231952421693516349462) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720907) (lf 774708756574732316) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 9371954881531346681884) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 972885277557686299) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 9002839861568947552294) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 1008905283517022260) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 9298059827641410191404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794713) (lf 9002749773083725561864) (lf 794713) (lf 794713)) (node (lf 2072827) (lf 1108016358136594512) (lf 2072827) (lf 2072827))) (node (node (lf 1556622) (lf 7379454313390888255504) (lf 1556622) (lf 1556622)) (node (lf 1548349) (lf 8855301946572114755638) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 7969732108252646506510) (lf 1892515) (lf 1892515)) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 7379472334386467536924) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 1130522263255973902) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 8560036937906308562980) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 6346382602072256233604) (lf 1134996726765027356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583834159) (lf 6715425583125804515368) (lf 7583834159) (lf 7583834159)) (node (lf 1728659) (lf 1130531064315183192) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 7969876246530466807864) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147925125) (lf 963875884313002048) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 8855247898978539700270) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 8707745983091911983112) (lf 1810643) (lf 1810643)) (lf 9335178535360133824700)) (node (node (lf 1351843) (lf 9297933711458680799248) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 9298059838636526469184) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 972855590743834638) (lf 15906709733) (lf 15906709733)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 140754333909014) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 7969876235535350530084) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 819749701120606252) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 9298059825442386935848) (lf 3691421747) (lf 3691421747)) (node (lf 16443285653) (lf 1130538762373087342) (lf 16443285653) (lf 16443285653)) (node (lf 7986798679) (lf 9076861034940148318264) (lf 7986798679) (lf 7986798679))) (node (node (lf 729111) (lf 963882476215304259) (lf 729111) (lf 729111)) (node (lf 4362543157) (lf 8265042160611307880494) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 8781713103371979554824) (lf 16980386013) (lf 16980386013)) (lf 141304359002305)) (node (node (lf 125905424130181) (lf 7896017190651223769104) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564855) (lf 8265105225299742343240) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 7969732111551181389844) (lf 7986798631) (lf 7986798631)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 7527172381168909221904) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336097181701) (lf 1130494775062216712) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506789388489) (lf 8707836061681529323540) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 918823943845543952) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 9371846795140289593372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 1130538757541249062) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 9003056033251550101540) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 1008901984982138926) (lf 5435957257) (lf 5435957257)) (node (lf 134702591025331) (lf 8264961094718503436332) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650899) (lf 6789077433839769534472) (lf 16577650899) (lf 16577650899)) (node (lf 7986683961) (lf 1071975465952673872) (lf 7986683961) (lf 7986683961))) (node (node (lf 85837127663780156267462668) (lf 7379400270195359711248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 9371810779537410097204) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17181712600) (lf 1062926485121794060) (lf 17181712600) (lf 17181712600)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 9298239956233342550032) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909065) (lf 137998105182220) (lf 15503909065) (lf 15503909065)) (node (lf 9224444023324234301610) (lf 882787995705966614) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093899) (lf 819744752848519196) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664260774) (lf 6641602578033813061672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 1130533261996294212) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990184) (lf 972868784883367974) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161207443) (lf 1135006073083625524) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 8855355984270085161004) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 8560036922513145774088) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 1153056759033544792) (lf 2072701) (lf 2072701))) (node (node (lf 794653) (lf 8855193839290336739344) (lf 794653) (lf 794653)) (node (lf 4094074925) (lf 9298077847537477845046) (lf 4094074925) (lf 4094074925)) (node (lf 1089999768121016482) (lf 9076536752677232869390) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3473693))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160359) (lf 8855211860285916020764) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 1130538755930636302) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091597) (lf 9076545771971115532324) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7527046286980775231620) (lf 783718705078321192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583670313) (lf 8264952085320225423400) (lf 7583670313) (lf 7583670313)) (node (lf 16443449555) (lf 1130538760896692312) (lf 16443449555) (lf 16443449555)) (node (lf 139104664576181) (lf 9002893914660080746552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159251) (lf 1080969474624847936) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 8264961095818015064110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1044909887320621064) (lf 2056403) (lf 2056403)) (lf 14093884496544902398014)) (node (node (lf 1351717) (lf 7084333429808762830864) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 8855355995265201438784) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 8560262105793049591822) (lf 16443613413) (lf 16443613413)) (lf 3244337))) (node (node (node (lf 4899086345) (lf 3506559) (lf 4899086345) (lf 4899086345)) (node (lf 11611234443) (lf 7379517370382741323804) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 137999715794980) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735787) (lf 1153029267752779812) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745222791) (lf 900814488306475052) (lf 11745222791) (lf 11745222791)) (node (lf 16308936883) (lf 8855446054063609479208) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070428668052) (lf 140754334695542) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140204310421719) (lf 1153056756886061112) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 172041) (lf 1135024764781297750) (lf 172041) (lf 172041)) (node (lf 4362543145) (lf 7896125293534955274286) (lf 4362543145) (lf 4362543145)) (node (lf 1810589) (lf 1153055654153191432) (lf 1810589) (lf 1810589)) (lf 141304224686305)) (node (node (lf 8412526037914533249156) (lf 9371756716550672252944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2089151) (lf 8855401037858544992332) (lf 2089151) (lf 2089151)) (node (lf 15638257831) (lf 1153011674492731412) (lf 15638257831) (lf 15638257831)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 9371846788543219826704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940561512599404548) (lf 1130522262853320712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1080992019110461640) (lf 1153055654958497812) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 9298077833243826683932) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464460) (lf 1130522266074546232) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913489) (lf 9076861023945032040484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79724123619464) (lf 1144009973803499566) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 7527136367765052981292) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 9076473698983914684424) (lf 1777753) (lf 1777753)) (node (lf 7047159865) (lf 1071984262045827152) (lf 7047159865) (lf 7047159865))) (node (node (lf 120956816359564) (lf 8855139796094808195088) (lf 120956816359564) (lf 120956816359564)) (node (lf 2056381) (lf 9371864822732938641460) (lf 2056381) (lf 2056381)) (node (lf 876579) (lf 9076861010750892507148) (lf 876579) (lf 876579)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3391851) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 7379454319987958022172) (lf 31338833158153) (lf 31338833158153)) (node (lf 1892487) (lf 1130534357749841932) (lf 1892487) (lf 1892487)) (node (lf 68727060930637) (lf 9076680872263355498518) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787525) (lf 900809546141335580) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154485289) (lf 8264916056523206393896) (lf 3154485289) (lf 3154485289)) (node (lf 62127843385361) (lf 140754334285892) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986913395) (lf 8560262118987189125158) (lf 7986913395) (lf 7986913395))) (node (node (lf 3556941829) (lf 918834384642531382) (lf 3556941829) (lf 3556941829)) (node (lf 93696104703966975552176150) (lf 8855446056262632734764) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 7231952413996934955016) (lf 761939) (lf 761939)) (node (lf 14020088513050138345532) (lf 1153055660595642472) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 532497) (lf 6641602564839673528336) (lf 532497) (lf 532497)) (node (lf 8389107757) (lf 8855446061760190873654) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 1153012773601722382) (lf 7047258181) (lf 7047258181)) (lf 3227941))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 7379481341585722294300) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012101) (lf 1130511268542185492) (lf 15638012101) (lf 15638012101)) (node (lf 139104127590573) (lf 7969822192339821985828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448974183116652550) (lf 900812295390167080) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362412049) (lf 7896026211044618059816) (lf 4362412049) (lf 4362412049)) (node (lf 14832836805) (lf 1130537662458789992) (lf 14832836805) (lf 14832836805)) (node (lf 16980549813) (lf 1062950674377605176) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429905047) (lf 1144019869408149568) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558581) (lf 7527136368864564609070) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 1107960283043332104) (lf 6510321741) (lf 6510321741)) (lf 141304358887615)) (node (node (lf 88255274378863047984037892) (lf 8264925050528321617936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 8855401031261475225664) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 9076861011850404134926) (lf 16443547813) (lf 16443547813)) (lf 3359031))) (node (node (node (lf 110510650499207) (lf 702640711203520528) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633859947400709554314) (lf 9371765730346996776988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 1130534359360454692) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 1071946878650286116) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 1008900885470511148) (lf 1140973581) (lf 1140973581)) (node (lf 8929043885775664726162) (lf 8264925065921484406828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 630578719991365640) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 1098986069003206724) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5972860937) (lf 1135030259721961539) (lf 5972860937) (lf 5972860937)) (node (lf 101717107974313) (lf 8855401021365870575662) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338135) (lf 738667310071709708) (lf 6510338135) (lf 6510338135)) (lf 1157564759124345056)) (node (node (lf 30239724199943) (lf 7896026197850478526480) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197744825) (lf 9372081008709192351820) (lf 141300197744825) (lf 141300197744825)) (node (lf 2023655) (lf 7969822183543728963604) (lf 2023655) (lf 2023655)) (lf 3457353)))) (node (node (node (node (lf 729663413244969092) (lf 3375457) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 31338833174565) (lf 9371864802941729341456) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495621) (lf 1130537656016338952) (lf 13490495621) (lf 13490495621)) (node (lf 1080992018976014504) (lf 738672807629848598) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42333143965709) (lf 1134986279256612880) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468943) (lf 9298122869240100470812) (lf 7449468943) (lf 7449468943)) (node (lf 1663119) (lf 1130537659237564472) (lf 1663119) (lf 1663119)) (node (lf 7584194665) (lf 828753596270444582) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731948680) (lf 864790088998453300) (lf 9731948680) (lf 9731948680)) (node (lf 9002857885867424759972) (lf 9298023798844391161900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401673) (lf 738665111048454152) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 1099008059235991632) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12819030159) (lf 6420223621556246741008) (lf 12819030159) (lf 12819030159)) (node (lf 1466539) (lf 7379562420672666271798) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 6051207674188580175886) (lf 1990885) (lf 1990885)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (node (lf 7046897705) (lf 6420241642551826022428) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874309) (lf 1130494775464869902) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016382146554406048989228) (lf 6789149506826970382372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95118293049477) (lf 1008895937198424092) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461225) (lf 7379481348182792060968) (lf 4362461225) (lf 4362461225)) (node (lf 101553901350691461164236816) (lf 138004682096720) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16577880275) (lf 9076861025044543668262) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925139) (lf 1135007172595253302) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 7084360467899201519662) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 8707691939896383438856) (lf 680011) (lf 680011)) (lf 9445872513900345131228)) (node (node (lf 303139) (lf 7527046280379342618640) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 7527172407557188288576) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 9002839848374808018958) (lf 7315693605) (lf 7315693605)) (lf 3162407))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 1044928033423917192) (lf 9371729701549977747484) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012041) (lf 1130537656821645332) (lf 15638012041) (lf 15638012041)) (node (lf 8855504637150434525356) (lf 9002839860469435924516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731956871) (lf 1134999476013858856) (lf 9731956871) (lf 9731956871)) (node (lf 11216124825265393434640) (lf 8265006128515753967656) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 14564237461) (lf 1130537662727225452) (lf 14564237461) (lf 14564237461)) (node (lf 8523800691) (lf 140749837041720) (lf 8523800691) (lf 8523800691))) (node (node (lf 3825393685) (lf 1008916278633300040) (lf 3825393685) (lf 3825393685)) (node (lf 4362543159) (lf 9298023799943902789678) (lf 4362543159) (lf 4362543159)) (node (lf 6241755165) (lf 1153040260990173192) (lf 6241755165) (lf 6241755165)) (lf 1153061709118554302)) (node (node (lf 95119098552453) (lf 6715425569931664982032) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 9298167925027583557696) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 1153003977911222292) (lf 7986815079) (lf 7986815079)) (lf 3522871))) (node (node (node (lf 110512261177481) (lf 774698305241579536) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315234853) (lf 8265006121918684200988) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947140) (lf 1130504672680280102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194287) (lf 8560262117887677497380) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361898505) (lf 1144008874291871788) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 7084360466799689891884) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713788950) (lf 6789068426640514777096) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1112522164304265398) (lf 9002983993249698086980) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 729145) (lf 1135039055815114819) (lf 729145) (lf 729145)) (node (lf 105565532897448) (lf 9371954891426951331886) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321745) (lf 7231952416195958210572) (lf 6510321745) (lf 6510321745)) (lf 1157564758318907584)) (node (node (lf 88859811084653856798556166) (lf 9371765723749927010320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 9372026971011221946454) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161895) (lf 9076626827968315326484) (lf 7584161895) (lf 7584161895)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p29414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e543f3881d10861f1483d8e430382179c1978200a0f717b422d84390a1239ec2858e1f039205a472a824f042a187414c868f0cfe39dc31085e30cd541e62f78fc0a0ef01cc0ae80291bca137c73250759f8205ac70f50738d5639f2838c29b03fd41be1f781a4a05b0f9c816506d8b521a32283c5070aa541ae421866a8b2f05f473845958b2e1654834c29d03fd419e20385c1082941960c08e70a0c71c5473c506181ce369282fc6b90baa16ba82ec027004635da82dc81d0f29416602d8086a0af17dc1a8c05f08710d3e1a7839906a1415601a81152049414e2e4861a9f9f06fc7e7505182b2003c072808281ab070414d81ff01aa413e3e1904d90961e7a825c5a52093142c21c504784b2119c044432783c6051c191c32707260c8a7c4c06b1f113e4e1f68f92a08b152c1f4875ca087049c0a450418ac6199629885888cc319942ce8660a07f1dbc2c6503d8bb207c281dc56f032d40e626a8552a06f023c06350358d721b6a819c6b90baa1b6a818c391034d40be075801ea05b0c941be502b87ca0d22814c59b0b3a1a32813c3e1034d20d63f38834a04b023c06550238e521c9c3bd4701811e069a37ec6fd0b4a1c027abcf570aa5408609e9006a03f15942c44f9787be3e5a80ec5630b11406e09381a4a0330ef480bc3e1080140561ca839b0801404e2b485888fcb0e3c3f487e4a0230cd4807c86d0fb7214c3ed500d8be21d5437d500b8ade139c0cc500987c20fea803c56f03314016148829704de03227cac3eb1f29400e1ef868c9b9f06e46e75001839609bc00f4fff9e8205227fec32d04013fee1ef83fa9ff3069c0d183e702b13fde17583a49feb07242fa85ae9fe7209c3c74ff188c6021c044805902391ed603987b51fdf21643c847cf90961f3a7f6c60903fe3fae413882c901320744044fe990ae1f2a7f3c1130212364a7f2c70519853f5e13682ac98bf327c17e8c5e8d7f16bc39586bf0aa50a362e786a90e76196c146848b1fae13742c44fd78e761aa43bb87291fad3f761b28371173d0a362e786a90e76196c1468fda83b706fc7bf81da90a3218438d87898f122142209c40708252b561968ad483af06fc0eb47338e421cca6edc05b010512260b7816302f6376a146cfdd0e520a342e786a90e76196c24484911fc7133c2a947318e421cc27f0c72107661cca7eec28d0d52173c39d865d0cb61cec35487770b0a1de47d283bd0b9e02f41458489050e3f4436d84cf0aa60e747ee83fa9fa31cac7e84fdd861e3d0418c83a50a62022430e8fdd1fc231bc6528c15046a043422389a69fc31a8c0898fdf9426181c4d74fdd98321d5e0b78c58851b1aa42e7873b0cb60a343bb85651fa51aee18783a4851b1d5c39486a90b9e1cec32e865b1fba12242488287051a16242a983a50f021aec1fd830f0db53f762e786a90e76196c7edc56b1f453f6620385b7087e104a7ebc48509163f5626985529fa716243bb4fd18d76154a7e7c2fd0b7200bc0ec4fcd8dae1d0a068c3ef0ebd0336066800d01a13f2e2b5841909293f2639486f70eb93f1e36986cd0b5d3f1639186e30e953f0e1db863d0e6d1d1639483e30eda1d742f883c10ace1d147ddc6250809374e394876d1ba30f8c3af4dcf835606dc53f4dc18ae21d12202c7270e861d1435c85cf0b5d100e0e380390bae0c5c12981ee811710141c884028113022c00580889b7f219c40f47a590a61e926ddc5fd0bf6373c6df8dd31b76144c1a386ff0e261ae46e84dbf8bf61c5c3888dc11b7e144c7dd4fc183920cfc12782169f7f16e40eb475b87d21d6a7dec50908713eee1a38fa69f7317dc7dbc6b906861bfa7dac2f307493aa62b584969d433a843858ea89d731c5c3868eb89f67049c0ac4dcf9f66373c3868dba9f671c3c3858dbc8ec31ca43b04fb18986154a7d7c56b0aa520f6416885710793eb62ec8047084d3eae40e87f09f5321643da4fa78d721bfa3dec12907491e1e3c387bc9f4b15947d1c46d0929086639482190bea17e43b04fa1839208627cfc5690f613e7607982b29f37050c09e801e9f3303cc7cbc26d05653e5607981a69f271ca4345875e9f2307242fd82189f1f0efc2004841878210023d1c8410f4520e642588389f1b1c9c3a24f8b90b21fb27c4c5fb042d202e434880a902720944094f878f12203a7c2c813104a1f727c1c5731f030efc0cd4f7f8fe220743dd4f7d8ae21262062c57301893de62ba8f788eb71ca43ad4f7b8fda216441747198e3e0cb438c4f79879a066a7bbc6c907661cd27bac6250cb93dce3ea885310c13dc613682ae9edf17ac30b461f8b361bea30ec61d0b36187a7b6c78d10c93dae2f886fa908b051c21184f28f171e2c4224f6990ce216a7b3c3bd07f53d6e1d88f5a9ecb03040cd4f63839607341d24f6184da0a527a8cf5114260b445924f5f88de154a7aec727079619643a34f4b8e423d2a7adc7210ac21b2439a4f4d87a23d323d5c85f0f553d660ee83c3051d3d5e09781a48fa7217c3e94f5585d63d4a1d5c3ad07562a327a9c26d07860e927a8c2d305ba26f27a7c1ad036e263a7a6c2e706693d2e2b087349e931ecc413c8570f7d1e163c288270b313d1e093801e9e8b130c276485d90be2172433c86910cd3d0e1fd839306953d061bd8f3f87760fea79ec3c30521031606287b18792066a3c6c78d0f61) (ReplayFast.packedGroup 6 0x39ec2f382010f8221644148593087639cc2f68617048a01a470f815d1bca138426f8e791cca1adc2e084072191091673985972115085e2c9843b1ce617b406b8e1f20ea001402881c11ce616540038065211207ea06bc0690a2610e2003c7c310961e7c00280511ce616540328da501fa4302002ce730bda164c21d8e4300d613cc0e4824f042e0d04003800506aa09143e487e90ff2114c8298e790e0e39ea003c00500e2164a002c0d71a3e13cc73985ed0b2610ec12790531cf201ac0e48217068239ec35b82150532424430e861b20f63994347867f0b8e101c73b8e750bc61884335883f108621643f388290f42166400280070e0e39c482380f5213d035e0358e730bda13cc7e08e1f009e164c21d824f20a639e40e48217068239ec35b82150532428c30e861b20f63994347867f0b8e101c73b8e750bc61884335883f108621643f388290f421664003806f01ae418443c47bf8ad613b2279c7bf1ce2395483187bf1ce239543f68e730b921ae473e84f31c8639cc2f685930876412402f84390a26387c02b861b0c2e1a3c10d8e5520ba41f435590a50f8d1efe739904900be165473d8e55214213cc7218e732092017c2cb8e1f00ae165473d85ed0b2610ec72a85c920a6185c10d815f1ffa37943df879b10ae03d43e590bf21664222839c045084e139483950499a3e4124034908aa09313cc72a8d1f1ce6164c8248e790e1239ec2ca8e71088a399412d90a2a093164c21d8e730bda13cc2e4825b0c3513ce2c9843b1ce617b40358e552092094430d85c91cf242747398593087617b427950499a3e39cc72a806b209143463e1884b0f3e0362864c5991cfa429635586ad214941ce23685528f3b215c3ce481d850216f423e8fbc8fe3164c21d8e730c3a1a3c30d85b10b8e39d4140847d21921fc440e883b0c7e188483950cf9fd20b7a84cc1c12131433601b8086a19709cc15650c98b9639942d88031082d431e0ff87c310961e7c06c80f501ee020c6bbc0351aed431606d801ea1871da42c650c18536036285fc68f07ea0b82859c68f044a03d408a8d7707ea0b84171829d050242cc73b50bd81ce02223f0c8690fc20e3a24dc56b093541de21d80868f2b131c09845939ce6164c0328da500be347c0348e1f00d6390c025907508b607042f6822701fa0a6c83b8795103a1f1483881fb0bce17941948e7b1cee142437e86ff0cf6167c30b50b187c61dac20050a59cee188473a50718382089c838509b8d721be2849c3e1034113ce82984f28f3700dc04145938f3603d42c98d1f1ce6426c12c90930101426e72a80f5212642c40415093806a04246bb479b8b26347c3cd8e72a0d707247c4479b8bda117c21c879b0b2e144c7388e7b20d6395412c9053214941ae2f6845f08721e6c2898e7b0b2e424a3cdc5ed08be41ac12c90a30c3a186c732868f0b62171c2038e75010e008401a8d7708fa10543f887ef103a212c41d879b050218fc0528621011a426a835ce1f02ca39523e3c7c71cee1f9c2f2829d20d5427638a8e7089e739e472a8595213913be277854709e542ee1de828ea173059c73850b7a04e0dfa85ac035010d42ce3538e74a163119c857c17f1ce142b60ac90ab87ce069a850c7091cf142763848e7aa13307fc1708fe99fd21efa849c70f1ce141ce8398e76a12317bc128908f88ca42822c9c10d0b25421e24f8552a0f717b412790a31cca16f48478e74891b0104246506588da12927fec1c11ff94176196832b210e39ea824c1690302387c2cb8e709f7b188431f45978bda116c824448d891e109a243c48d090d16562f5845b1f79164e73985950b2642742c9821b0b6217bc30c861b047a39547e08e1f0b2e39942de907b1ce9165e23090748b2716c42c985910b2e4244738905d20ca39ec2d88597212239c42f6908f212541962c885b10b2e4244738859320ca4176721805120b941962f681c9213216c42cb9065212317b422d9090a1271c3c72a45979cea16f473285bb1cf213742cb45959ce6424c2ca50a990b220a42cc50a78392085a852c7071cf1428e2f684572143172c30d509f81ae4182849c23d1caa424c84ec2271c8542560b78de4a12717bc7e0908b82c6387a83ac16b1ce116567399075212639c42f685951cf6425472a908f1c86070402885e720bb41743ca881d0f8a422c0ff509b9cee128c6d2508f8b8e423a7fec5e71ff942568498e710b2a1fb63878e7a8b2b424c73885ed0b8e4254721805120ba1e443cb879510b21f9c40e87ed10861f1483f8e6508ae185c34786a71cee17942ca829d0cd542562f681c9212a426672a824f212f0d0410b5095a0ca424e2f6845b0b8e424683d8616a11f093c30c907b8d5a39f283ace731cea41ec73890751c860144847905ca117422c14e8e76a11f1e5440e87c50f2221643f6908f08ae41fc732508f8bda01440e0907f1cca172c30b8e7d0d5639dc2f29068a0ff101c83f505d8bda31bc0398177004200a482e8de51cca115c2e584270872423626184e5090f121c2a9508b8946422614d8da4a10f144c70f507d838217b410085e51cee1aac3aa861708521be283ace7520f639c42f6907d20ea395283ed07d1ce94216073811ea107128c08f4fef9fde1fb2840c02920cd41fe0148414a0fb419483dc5ed08b610e428585091c3e39ec02790770f2e)) (q (ReplayFast.packedGroup 6 0x1c2c38885b71b5e36b46d8883f0fda36aa40dc0051b3a097410d843b08ba116440d8e451c821a8c38587111c9e393472885f70d721fb437c8e4b0e92177414f866d107a3faa40dc21b0bc2422c2f0821b0e161c443518fcf104e20b47f586091cda39ac73785b10b6617dc7d386b91cd20ddc40d4fb984ba3674002821b0876117422c8e191bce367c6d3870b0e2236bc7dc8dac9c333864722870b0e22393c7dc8e4c9bcf17846f3908b9c3a399a6f3c5e10e161c446f38e1d8b6e1a8c304882d104e3f3a6f3ce1d1cda3ee47354de3a116379c0bf8de2a11705c40b98e56a11304fc0984f91805a3e423f6c6b90fd941f67bd8410a0f70a6c0ff5079807641d62e584269f7f3efc06c5073820a3f0a838c5eb0c3541a61df8198a0c700c4833506187ce068282ec0930191415e1768130a0a31aac30b504f84a20174042504b8bd6426a824c1c90bea429c00f82f102613a867508e59045238fa823d05309e140f62a684949eef1f8c3f74e619eee398281cc05f10ad36766ce81a2a05b11e42094d9d80b6367400790ac9fdb3dec7f54fc99fd616dc018882f1f8b3e2c20a4d9d80b6215c02d8d9d20b2020c07a8fc91f893f3e02a829b0bc207fa7e2c21b000a10e442f8fcd0bb6166c299857d094a11b42138fc51b52368c7e08feb097a20244194fc58afa086c7e084bd0fc620c47e78feb1f8a391a7f5c5b70c113f3e7e28e409f9b17cc21c4fc980b6020c07a9059000a10e442f85db0b3617cc252846d084e3f247e28da9087e368a7e4ce47087e39027e2c21b1f85367602d843910be176c0418087215a03d410d81271f8a3f0c6d381731b393f1672281731bc13f0e02a829b21a207fa7e0c6a30d363a32730ce610e1639627dfd04f03f53e4623c8fd89f1317442134f778e1e1c5c7484f658d461a847454f5d814e007a7aac77501153d3609390ac9e9715a40cb4eb98d561872750c23f044a391a73ec5f5042939ee2b1858c90d30fbc0d3485f8bf610e242bc5ed0871214e0309050907f178441f432f8b660cba407c5f1101d0a36312828c90973ae475042198392086240ec6951039211e0289070908b06fc7df48378e423f0a415c7271f991d163a28dd2904b15ec7e248238ad6211240cc5731ec91ce6390873883ab06fc0ea41d3837e074a0ecc1bf03b1063e0c2818e8823101c2084417880e105a40bc3571e99080e0e0820283f707040fd41ff838207fa0fec1c103f91d36391874c8ea71c8c3a9474f8e461d3a3a5c7230e951fa63908f768e6b1c8439a47378e421cda3a8c7230ea11f2e22187ca8fbf1fa43ef47a78fd21e9a403c8251045200641288008fff211c3ff47f7908e1fda3fac8530fe91f5642987d48c47217c311478390be1e0a1c7c85f071d1ff642f87fc8a8b21a42a247d790d21f5a3f1c84b100d002642b80088c4720dc3114599905616622a2c8170a891e0e40c8544871f1f8c1c740098f06002273cc52b203939de034904a9ce3071c81e4dc18e4e370272ac2391f9d37463948dd08d871cac3614277839609da3acc7290eb11d76394875c8ebf1ca43af421583920852109c1c9042507c60e381f083df071c0f741ed838e07b2108c1c9042118be396862e8e871c9c3a147418e4e1d0239fc7270e7d0bde0e682f68e8f1c9c3a34e4387723d2a06bc5f701ad3696033907898df0fa47e440d18e5203423f8c06b1f210a5e2b88f5c842f0e7c1cd834a800b085c3f8805b000a31bc14b8e711bca117428585331cf6395421c85630bbe1c1472185f31cf2070473b84cf0aa6127c6d28055054608a48634e55842e1fc473a8e550bf6016c21c850b215d39d612687c6852f1fc400287170e161c4472a8e7b1cf2144c7dc429385260e5414b4e1f8a9212923f8ce1f2172085c0028de51cf61c1473c815b0fe11f2e01887ca907f08a441f4e7388ba017c2f984390a0a127426c85529ccb039c08e4de588ba142482b4d7787320e44816448d8ba2123268fc3e51ea921e602e824d0b2d21663aa86fc865f08fc197446f88de125a421c46d092d1fb62f887ec907f070414e86991fd920d67f5860888c700ec231905890530d041bf45978392165a40dc73b0db5203e83686f88ff3070415181fe882b101c20a4201838208023f8c4e11bc91fb63aa86f8842f347c0be82168f8f07243e340ed81da007a3f3c1c120d1085e68f821721290d1e0e483471f111f2e20385b708291f2627c85938a8a203c429881a842f39c468f82170a16422a10bce710b26395468f800502c6387c034812702b20d0c10b8e7a8f8f0cfc7c447a18126154a3cfc5b70bba1e5e34c86088d6f041c039466b80c2069a2cbc5f9212d164e0bd8d1e89e704340394453906a1e5a197c69f0c11085e38284e11cf100162c9843b09e6001468f805f1ce609648668de52146399420385ed0fe235dc0434007a14613ba002c005044e39cc2f68593087631bc0038e1f00d210e42cb85111ce2111473285cb08a5001e10b8005065e39ec83a82170652001402881c11ce617b42c9843b0b2a142403286ff0dfa36942cf86170cf6001c73b829b0bca07fa10bc5931ce6085c2e58e65088a39c40b18e1f0bc701a42cb45c189a2154a10bce730bda164c21d8c6f042e39c42228e6502d6387c03484390a22114e83981771bc909162729038842f00140e08051042e) (ReplayFast.packedGroup 6 0x3afc2f28f390bc6128c71e8dd700ae0cac14d81fa8647034c23385db0b220d54670805d212209446d88f09219a414c74b80331c2a0c8c6d382fd15961eec7d5841710be129c2958ace9c83034c233859119c21f043e18fa9209a390475f805d212209446d88f09219a3a5c6d38e149c83034c2f28f390bc6128c71e8dd70536041406c4e1b805609f40eb4da780620bf40ec4da380ae0cac100480381a616dc3e5c5b51e12137479d44038bae07ba069cce11e56034c74b803900be368c7208f3508063afc83587cb0bf6085468f88028f97390479a8da301a63a5c01c8f2b0f9607ba201ce8708b2390479a8e1b1b46369c2014e8780be368c0698e971d0300e40434e419b46034c74b85cd08be17b430d4e1b9b46017c0698e97007241da6d1c0d31d2e095c79a8f2b04a6368a6d8c257007201747404d9f87be3d02401c1ed0f97175c6cf40d381a63cac0e787cb100604546cb829304fa36c26f3cfa9105e18226d8c459094636c47908f390d363cd435784491649200e7908e1b1c7a05b46eb87cb1e56160422c805b1006379c79a480381a603d479584490d4612f440188271f9e39026f3cce120f215ac2368fb110ad36c683c856b10851f2e3e58e3d02ce3caa3e5cf0901a63cac0b687cb1b62365c08a8dd71bce05fc7734e198fe61e1c0ec4de79e123cac790843d00b6379c73a8ebe9bcf368479a845f04b2021a6d8c16d0066171413e81d70f763eac20a8e191e551f2e795803702e638520b6c235043a08c479a8ebf1b4a3b9a069cf2b01a6008401d8039006a3c2474b8d9704fa05b43e5821b01111f2e13e8e191d0905b621d845f1d0a08d479a40d382da3cac0698dd70f96086c72547cb80b636c475f8ddb0876116422f8f091e6a3c842db85e10d4618241a3882f1b2e3e2c0478dbb0f963a5c70a81c71e8d36c66d8904f1e423cd425186a308921abc0898a129b6339d4773845f1bcd034e0b68f2b01a6376c22f8f351b62390675f8e751b45387602a829b0bc242626d8c43b1c8105b60b68e1b1c7905b60b68d97006a01646d880809b4f10ec02c845908be3c2479a8f210452369a6d8c16d1b2e3cac7438db11d7e09341288e1c9b6310ec7448e970436116422f8f091e6a36c42f08dba9d0f05b46cb80591cdb00d40414e218bd241426d4c29d1b5105b67958e6d1bae05b47108e871d13094c12b8e1c9d0f042402c809b1d2e0a4c13e89bd1c323c2401d80829d0b17140eb8f7f0829388602c809b010a00ec01c8f091d2e0a4c13e8e19021226f20b6ce6d1bae016404d816d0212116422f8f091e6a3c8424d86a308f2286c4d486af04521f1c75f416d9e56086c21d8e3d1c423afc0b68ee704a6096474b8f35005609f42dc85e1108a3ea441786091d071a8c7904e21849a3882740c5ef0b9a39f6853821503de347c0f64e6f8bb207ba736c0d30345399e1de83fb1cc70e6c14a4e6181b238f272bc5d903d9393e28581a29c97016c0404e4188b2100a711c4df1e1138860b68ee69c3b368c79a4e1b8296068a70cc43d1e41379e38b8f349bc70d541a7832b15ad36ee01985b90c1220bc7c58fa90826075c23a827920a936c679086971b53128c79c4da78bc236a46d38daf822a02026d4c0351b4f365c351834688073c847848f2b080636846eb4da38e2e3b9a6d0c5e11c39100e111822d1d2e3b9c2018d9f8e223cea6cec33f107b03cc3f8481b8bc208bc0ff47ed824e43123e3c2ab1cf919b61f381a48b83053c00f43479fda3e42081c4db0b8101de03b81031b3a117c6d4845d1b4e0d1c0b38d9e868f39d46dd433d87ba0ff2146c5f9042909d62a684a48407168c32d41039b3a040c7208203000a1a8c2db810500ee01746ce843b08ba17ec1a38e571cea093443c8e2120d60854743833d05321c1406c8e851d121e7440184b908ea11dc740828d0b9e1cec159827504da198a1a3c23f0e1a1c4c7438e851d121ae43f686f91d061d242ee829f0cda20f43044103868e01dc02e85fb020601dc6ce845f049a05fc72c4347800a1a8c08280771b3a10ec22c881b0b0212f4401879d00ba17ec10a82990bfa1c5c38580d9068e1f1c43c8e22868f39841a38e1a81b3014c06c481b8d4617f4082843b0436093429384bd0fc620c438b87111cc2394c7318e5f1fd61fb42ee8e5c8407117422f8e7e82073e5410a4077800a367403b8da10876117422f84591b4e36a46d185e104521a8c7f588310fc6044c2c084bc80ef367421d8005020601dc733858108ba117c72386a3097a200c3ce8daf0e161c4470c8e4f1c9a394402987ed01b20a7c72540779b3a117c6ce800500ee11747364077834601dc02d8055000a040c40d8d9d087611646d8858104520a6c85b800506520d0c74885e70e0e080c7478e930f861f8c25e8f65051a3f026d8c14b0a2e00146f38f4d02e637a203bc0050206206c6ce8ea11b6201dc0d185171e9a378a736ce7f0bc208a48394db1935614646d84daf9c8e36bc7224e6b88ee3f62734cf770971399e22e8e449c83117422c8e669b63145c80e89ac9b5f1c5c71f4dad87d20e9242cc5670e7d0cee19d81589037367422f8005103636a47238105053636b42f285e71d1a3a4442c8da900aa086c1948fbe9b5b086c8398e4690b321647494dab8ac613aa40dcd9d1f72206c6d080570876117422c8da71b46))) (q (q (ReplayFast.packedGroup 6 0x35ac06c8ebf00a20a9206cc1810006416c41982a31e72008479a85dd011a3fac3048f090b6216d438b80471e763b9c18b824703dd000e06c8e3d0546043c6cb8f3900423cd42ee808d005635ac001804b00a23afc7908697068e3c2472a850b08aa217a001c2a300050d4e1518f3900423cd42ee808d0c123fac3e542a98056064c6b542a3805635ac01081931e6909162828552821f008479a802b1ad6043c0c9c44d1e41043e0108f35021e3a5c2dc8f390bba02340c9800320b620cc3cb4193805635ac0278051009a38f475f8dd702f6367477340038006023401584f31ad5043e0878e15005605bc6b5410f807e071c0018f3900423cd42ee808d005635ac0c98dd7011e019400f81271c7a013c087807320b620cc79086971fd6182478485b509ce3cea087c10f1e41064e01f8003005635ac0268f3900423cd42ee808d0d320a7c07e80730f26416c3e7883305be3fac30482791e1216d4738831b1e750356151881a800700ac6b58ce10002000c0138029004a3a5c7848e151e42064c08782451bae3ce40108f351e421a5c2ee808d005635ac35780d5135e284c75f8455048e2b3a122c49f0489043e015810f1ad5064e79080211e6a00ac6b580271d2e00a478480251c2a139c79d85b501ea3ce42ee808d0d2e182441887e3097212f423a8fad08aa1604795418180423cd434c8f38804300ac6b5810d005635ac010804f00a238f46d18ebe804300846d88e14804300847908065005635ac67081930302009c01480231d2e3c246cb84571f5a423442b4193805635ac22584411c463caa0c0cf3900423c8434d8065011a00ac6b580730f221e3c3c98f8b104e1f3c3f182a51d7e07240c98d97011e00f40c0801f024e38f20c9c1930086011474b8e831e11064e25c847508f23c242e584628303052c79c808d054a3afc0e480211e421a6c03285ed011e00f40c08fa1042a007c125812b05e2093c0c9834d07220e6c14884b908ea033a0c9cce10326421a152c5e50fcd060601e8f3900423c8434d808d19c20a6416f82e104f20fc40c083f51dce0a941548e72854b064401e808f00ca3d8c00f812902760e94152835306f90606073903680433ce40158d6b1bae0a7c07e81811dce0084413879d108e3afc6d28e60804306047738021005635ac07e804d011a1e3c039802b1ad636c470a8f651e12137c7438f2a9ecb00ac6b584451e56178c3cc4021805635ac0108027004a3a5c70a8e9184aa1734746c31503dd3a1e2258f20908f17944234da985fe3a1a0c0c02b1ad606040b48da89d1317142094e878b860762741c5c5205939ce75f85e503fd39560be8f2a88c300ac0bd8d6a8647172c230861a81a73fcc0ff408d81a60c8c79a802b1ad6089c11e82331d7e3b9c74b8da50086023471e445b8bda116c30d4db1805635ac0ae81771b5338f42f18f2a9b4700ac6b58da50bc62b3e77381811e55200e7e287908f33058c71e446388ae109a191c02b048235aa0b6c5fb0429034e0158d6b01a608cc74b40d98056058c6b540d3805635ac06c8ee701a6089c75f40d9805608f46b540d3843600ac6b582411e6a17346d281ef1c7a0c54046c15d1c2900ae069845d011a086c01580a5806a017c043408d81a600ac02f803506463b9c22e80831e42021c12c8f351d06093475f85e1100604546eb8fcf104e20b4304843f1e12137479d87c3209a1f047d480550536094c74b80f501aa03640018e3d03b2142c1818f4d1c29014e02e80868057014c10d83231dce093475f816d1c7a015c12c8f350bc2094c74b8d97005609f442287b3104e41ec6eb8da903fd014e79080d300a600ec7f840539b2e042c0b68e3d1e12101c016847908c62b3c6eb808d00a6017c0b68e3d1b2e43340438e150072049474b81bf04fa00243cc80a4959f05b471e8059219a056c70a446388ba034a0b6cd9701a62b3c2318f0902da10ec2338f211e6a042c23c8f910d4639a20b6cd9701a62b3c2318f0920b200e474b829302da09f4790847909362ad2567c3231dce086c1298259049a3a5c79a8ebf0b7209f470d87b30f6e209c3e78fcf1bae3c84351810b1b520b7a191c0d3159e3a1c19185e31c790c8e0a58f210646365c0858e55159e0d5412b82511d2e0a4c75f834f04fa0cac4dc43239caa034c5678467006a376c71e83231e12137c7394323959e00d474482571d2e00cc2e28e5501a6119c8278ebf1b620c8c6d187c11f520db40ec4e899caa034c5678467010a416402c81a29cab3954743c0d3159e119c02f85e3219a38f4739c15f1c2939567908acf04ae094474b8ebf1ce6375c08a8d97052609f41fa8e551e12126c23c8b1706ca0db45818b0d07ba3d0272ac0d309be3952739cdb11e420c8c8394db1959e338411882251d2e36c475f4da7806a369a72ac1711c292b3e79a8acf1e4136862098f7b0c112b3e069845d047e034c3898f3b09ba3c24191843f0d460d1c6cb80351fd620c43e78acf1d2e175c6d08ebf00ba092404281ed01ea09e41fa82e29b4308fc06987131e7613747848323087e1a8c1a38d97006a36846eb8e4180b2369e08a8082959f0c8c11f80d30e263cec26e8f09087e1a8c7f5882f1f5239542708e148647034c67083231e6a1c4c2ee8f3b1ce63ce2191c5db01a6119c7908323043608c430d85cd1d2d0c8e0698e410646) (ReplayFast.packedGroup 6 0x42e61e090b89ce315d4874485f80d6217a343c0471ce1081e1f68687040e3dc28abc19b21ee032a8aac1990336023c7cd515382860672815c20520551e762bd879ca2a30fa43ae41a987d603cc0d4514f8ed637428a6c7811f2541860ab9060a29715942c3514987360e44148411981ca0462420c7711081451e07281a686a70f941a9514587de1d728a1c67b01a138f615782b3011e38f2886c5730335122e32c8dc0890b0fbc0d441f1807e0a2c0f84387890a122c2a943398b9e443219bc339070e0cda18dc1290635206e028881aa28315ac89fc46d1f6144f602d8fb297cf14a4293852117cd44ee28486fc9f8b0c0c0ec483580663f120ffc83503fd44e62db8443107d3dfe2e28f7e9c3317140198e18a26f02f432d4f7f80663dfa70cd0670606386289ac0330b8a075a899c65301913dfe2098f7f03ad44c625182ac88b7093c22d512f80a220fa896c5b708251d5631287550d521a32895c03f0ba60a2c0f651298dae0c92893c9b701462792892c03d019d1ed62e280330f6a075a891c22100e53dde7bb8412a24316cc1178608a23f15841dc873682db01ac0b6511d83021f363e682dea2370a6c55650cf853a433c1524193806617140c98f7f0825446617f8aaea22f1a6c25c5115851e19824ecc9d9222626ec15e8a08a2270ae416389c493b326d44ec82d3139d44462e3865f0b46185a887c0a31369046e251811a830308d40c0510d8c4a3fd2885c5a30cc516663c38598a2130cb45635107807600dc275510588263fbc039510390763eac20947cd9f521f327f4c29d0bca014416f8fe903fd4406284834c9bcf08d46f38844905715b41e3882a855317ec03582a8a1ff190c32585aea1fb17442e784e88c5718ac2a950fb8396072415650f98ade025c0478553072e066a87bcf79007a436a87ac15102aa007a105c20b04bd43ce13982b2a1e3192432085ae8d9f1b3c36a85aea1df0f9c0ab81a4a1db0f9c0a981a09fab0f342ba87270c9e11b43a38fd5092543ae1f083ef0efd3fc62d38ff0a1d30f343a1504f8aea413a86dc57521b5439e6928e8b045e392215ac68b05630ad41cd82b09c2b039c33f82b2906f155c70a8836a1cb08141a750e18cfa4382871c6dd069543861f6875ea1bf02ec7bc50dd8ace1d942c650db879a066281fc567207d065e05d8196a173159c85c50d98ab21fa286bc4c9026143561e08f8ca1a7151c28a421180c60842868c5670b19432606b885f0695431e1f1876707fd43161d781d106d60c2a860c473013142fe2e981eca1731dcc7c6506d8b4a41b285bc55d0e6d42ce270858aa15f159c3b9858ca14b0eec1ff50a18dc6427e4288e42a13b1c6c400874ea12f1db42c650518ad216327b6d0511eda063a84ac565218542363ba86bd8ac61af2845c86d10c21e5c29a8736a00f0efc80350798cd21d3283bc3bf07fd41ce3b8808a9f0702ec7c150518c7a157439c504f879a3e32826c55d106d40e62368492a05b0e1c1844ff38cfe039c2524ff1a042007a79cc4731e71191632686450b5d3fb61ea8e918af63a427e0c0e705593efe3648f209f73118c27e4f8586f20fea7bdc2e706b639f27b9c1dd05da0c727b2c5790f2d386e1e58e1a9e7702d479d4f4783ba0c723a8c6690ea13cee054801e9e73037404c420984120d2279acf8506691186230847e9e571d942c54f2185ce39f61d98e7c9c37159c70d4f098bea084a743c3c91d0d3b9e33f82ae9d7f0bc43ca4e1b8ede386a74bc76f0b1d3a46371874e9d0f15a422b4e8390b61fa273ec3090faa218439a4e7383ba0c7a730c0b91ef1395621985ae9c7b018c00f4e238ad236c270dc6511f19385643288070b05375e32980bd052936c63ba858c8f1f0fac3c74da39ee60c226cec86b1b2f21743f44d6b864a0e7c1484ce187f60e6c1484acf87c61db42004847828a0662401c71b10031e2443647e787be10023e5c1330f8f15a4834479d8dda1d3a3ccc14d06691e5e1ec86e50e9d1e3e07181a68d7b14ac2c5450581c60aca279c5ef0425135e3c4886088c7204c43744619002219222fc8610f121c7a22bc0b90335011627480451f1110561ee83751e7d0d4e10282ac854715a40cd41938b8a386a087c45f207100ae0308f468007000c251802a81f7018c3e3402b805635ac0878ebf032603ec110835300863a5a07dc0fb005635ac22b8dd7009a0a8c784802900e61e447c5841508ae00ac6b58dd7009a0a8c784802901f601cc3c78827021e3afc2c8907a88af00ac6b582a31e12110479042a383260a8c26f8f2a86a7064c0878ebf005635ac110822b045e3a5c7738e911e690a8e015817d1ad5064e70a8db103263cd207dc0fb1bad064e0878ebf005635ac11780251bae013407e8fcf0f8a416c0c9807281f700ac07d8d6a821f043c79a84611dce3694151431b8d7a0bda154c5d9008e39f2033c067067e429a151c02b0f3235aa0bbc0430bae0c6c0f7410f855200ac6b58dd7009a090407e8177021e3c220bbc00300d633840bb8f2b08aa217c24e84d71f6105de0158d6b0e223cec27381771c2906062dc8e1a821f00a42db880300e5023613e899c804309dc1d240039e7202340108f35021e365c15180031d2e03662dc85dd0d32379c70d40039e72008479a869901b23cac001905b10660d4a06cc0030f1e209c79c808d0056)) (q (ReplayFast.packedGroup 6 0x2bbe5778f951ef92bbe80c8aeea4bb200438e50a5a356488a577caef07c24974852924f24bd42961bd90a4a4bf06ac533525da49e497c931926701160d5492e8f9524c1499e1bc808aa4cb06ac526526383562a92930c1ab14b549761d992610356293492e924ca4c306ac539525f8356493c55151538ade0f2405f9152a4bb14f442d525b87c206923a9c3d90ea5493631c924ca4b30ea41845257875a1cda92ac47717c940961e6857507d63de487b9157204a43ca925c041204914f61d982a190ce0a8429e8796a4533bbc77692290d7239ba6d1cda32495494e2b78fb08d7f17dc35f525184d20ebc1c7524f877e405a926c6c90e65492e1d98738a4930d641844f759eea189491952479ec615cc40c846d1eae4682245c3cb0915462e1e583a49efb462c7be8b5a8c1b184430652458ba6196a6cbc5351b2d490e1eb8b5aa4830d6419a523f8d8a467a361c3e51ee1132e26586c2a1f70fac07990faa47b077c12f4f9781e63e5a91dc6670e9548e61ac8304a1ab19443b890d4a46f0f747c247538af61d4a150c2e7054148d61d990b6a387071c0e4825c9efb462c1648bdc81631c9c2b8846d0aa60a5c32c84c709a63df406180b10b82470a919c59b0d1948c60a69222a45f0ef420042a18e461b94150522d807e031a915c3df1f0948a635c86fa8def0fa437b522787ba0de41fe52258bda16ba202c56d080943562b690d48c5b0a9c3164f43840a0f847a1522387b21bb4808879ca4431dac870521f8ba6487a0f7c291007e17340f7521f807207ba90ec5cd05250586173886b10da1f4c3ed878906120cd40b0871a9cdf166c36d4047808e39ba040c5c90db5005600780150101486e2b08e7ca4330a541488403807e100a5fec01b002203225ddc03f007a0c725d9cbfd17662eea5fec6e50dd62ff28d8d2132362032a90bc32100860c7a90ac03704b5484e009800b0195484637e8eee893315ac24c854d09e148361b2920ca41f00ec24d520d86e22e926b8c6e31ae1482e29b84fca2cb459458d82d517b9482683582b08b5316a42d186fea40f173c32e48558fbe2152902c1cb03920aba901c4711f611d4e37687528d071a0c34485ae8b83054c2e051718e5645c2577d203156e0b545775203859a0b6c59b52018ad63ec28ffc46d1f9547862ba904f23c2189406851fd8ae2370432391e0a3f711b433d84a48f331bac3cc51f9898613c4276852d0919118e23184f89cab12942388e54a3ef05347dc51f5863a175c19051f380d205628f3c473019519c623684a50ce2479a104c3e7041145661759158a2fb45f48f8cb5b058a0aec58d51ef8ada193c3a342a187ae219c3eb82a10fc1478e1f191e2a3db11b48bf4f3f87c23cfa8f5c5f70df547a61f1876b07f9346e6958d1b047234ba8f3c4a50cee16bc87f85d5092547962a7854b09d5478e3b5919ca37f17a48df51df8aea436c18c874695b32b648ef51e1a28a03442f88404a3bf0dcc56f51dd8dca1c6a8b4d16915be0b045ad507987ae41e28e5c3c3061a472a8edc3c303d246ca8ecc5f50d19475e3af875d0d02456a8eac7711055474e0568098a3a308f412082271d45473e19981a2a30719148c185aea14f019c85381a097671b8c5d94d659a6a08a46b251cd85d60d228e5c285074944ce899828e8cd719ac0d251c98786050405f8194a38f216c433879ca38b00d404051c3866606828e0cc11047e3062306c60d0b5d46fe2f58760a37b17ac37d51bb87b63a428dcc1f506c234aa8dbc05b02b146d63ed8336a36700d414751b1801e05628d7c20f055d46b61f08f408413054c1044f9d84da3e727a9c3eb1ea53e761f58f9ca357052c0d2515f8ade457a8d4c14d0dda0cda56cc36f06ba2b62031c3ef00c5469e1768127063946961d687348def1bdc3b051a38cf61d827cec67f1f39468619981a6a33f15b43a350798dca41e2150c2a10e9918b63168094a32b15b41e39194a33b19ec3af519b8ec63e4a8ccc64f1b81465e1e3864f0ae2465636b8746a32719fc0799064a32307348c0518588fa3b12345c68b230940be396827107490cce078902e85430e2c1508332a31f0bb47a940ed81de03b210cc56b22cd018e10c8063034d46361f48760a3170b1416e8b7aa31306947ab815885df0bbc36151878aba1584549518587da3e628c1c4710c5d4606176801ea2b71bd48ad517f8ad6124a8bdc19922f6066a8bec2c505a22bda8b9c3d322e5429e03190a6a2f700f406551798336066401e9024a2ef0dfc8bac1dd04bd45ce1e88b4ea2e30bbc1d2516f8b3e166c37f516d874a3d8c13885aea2d700640ac516985ae0b1456151678832124a04ac09504ed459616e82d1166d458e18683a4a2c30fbc3b0515f828a06728aec3150525456e37885aea2ab15bc8aa515987ce0e92423c3c5108d44862a68492a16f18dc85b51139cae07b401c8468a1d319c433b85aea18f0f140cc467984da0a42339c6730cf216ba7e2c5e1224138761148e1c868f10fc1a3475187b61d422e1c5c31f8941ee16291129ce70f0c73940d9846a036206ac05101a93a160198e84867704b419d472580aa41ea311c7250c451e761ec879c9d1300cc74447558be21d52840c3c1218d3f3e222908088af0f2422b48478ade211a795c5671e550c6e1148fce83e3174c0f8431186220c6a72bc0471cad) (ReplayFast.packedGroup 6 0x10b62fd85ae84e30dc44d240458b5e09c48c14007800e0114216857d1c9e14ca022c007085a011473f857d204e1dea022d1950dae15b432786a9094a1534022860e885b001c73f857d0859183e2a6854909d910b6813877b232a1b5c2b686a9094a1534214842d0c1e13b422a84f08c1f04fc7fc4581878e1d1a271c39907220c7a269c019001e032a265c1c72531107e2ba8746800f128c003441d87763fea0cfc5590ab62662003c0071e7e211c07980071cfe15f43bd9023078e465436b8d2d0c821ab404a9159083a36b40cf441d842234ac8c2419f864e067a1fbc3c522bd0c3e22680d885db131c176408d8ab6155c4c840079cfe15f40038d2d0ef60fdc1ba81a5061e132c20e864d078603c429681591f660cec00e842b011a107a265c30f0afa39fc0038d2d0ef60fdc0d285e30d5d0c3e2be8e7f000e34b43bd83f7034a0dec1ba83c3108e03ac18786ad0ca6132c26980c9007a123414391e50d7613ba269d26701e608441e1884701e203ac8e8828f073e0e8c0e584e321ea051c02484d30649138e1aa81591f66149c00783251a423e24362858122da49fc6a684471de1132e32683c301e210ac214808d02b23ecc19d801d083f138c192430f81e203ac357908924e20f0c305860f011a0a4c8028291007a0e7c1d18d6b0da2391a046c3c301d6071c0f4830d062e43d4199902f0dfa132a003c57d1cb20eec3b883f706ea0dec0d28007011a0c3c20ec50b0a650c3e0d2884701e214b40ac8fb30676003c24f9037217e3f2c19286d909b21cb4331408d9cb203cc1bd88470d5e422406691d1035e26144c382b71305001e72c837501e60dec10883f70ee20eec07880eb000e1ab420e841f0c96190c04a880106320c5c18783a523ca12348e885271a4230c40468c709003211c07880eb104640dc8c881ed23a20c9409f8333035e21d220fc847019a499c8e885810a4e0014690808d1b151076234841d083e1cb43149180800f39641ba837b07ee211c07880eb06aa39fc35785fd211203348e8929b0a4e001c3628800a53710a49384007834a03c47d98006833f03c407583332302131c0cf82ec9a5b19448ca45818b02348469651c1a38208f41208c98a533072c14852978ba6198a94ad295148a0b1451f529585a20aec52a52938bf643fa935c27f04fa363a696cd2d24d6269a948c5751ef2023c8ab528f8b92173418f528d86f61dea945ca8517a6027c5064a718dca29c2944c7890e394a1e46682d111a920060d7899b1002262a942ccf71aa211f46a25261878e1b3c3a351d182264982695d1d1250a08a411f8d2aa50b474469782251a794a0e2b884928997132c2d75281822604346a6527f9366268c400cf6510021c7a93ec4eb09da1b64213527b838e07241304dad838e36b293cc427002216ba93bd2751112241c15d88e8a4eb49d444082b910f949d616882c511c52eee5dd80ce9cff31bc73f40b7816e007a844c46d214645fa176c2ed211149ce2d085ab0cc5442e2cd910aa4e317b4851861b0b421b64277814724e1138e368864489a7138c2699086a4cf0c549335271827e007a20ec469083210743314fe38b9613a226cc4d91fc549be2868532a30b46144d281b3146946160de81b5130545b64d381b3146d458e2578bbe9d6f45841f780d7034939fe3b58e59908e49b2723c3c322d939161c887609c7f461476b4dad8392096a6b5c3c31ad5348e1cc83910649347617683249a37017c01c808486270c4c8b142438e520bac6d6422d9a4608b468e82230476346a116cd23048608b468d4d1d9a3a08bc71f4d239a46391410f82371a35391675182211a79348e72c8e470456348a696c4b5094e26a2690ce7f1a42088c11d8d2c9a4334841178e449cff39fc6ad82211d6d49b62be81bb1b9e06bc4c652698bba1822287c50f210d497e7c5907e9563497c55852679f5a0c5c277524b8ab2155c5e851fda49613aa8c0cf6323020e92558d26723fa49a4558526795e22af416689cea4bf499c92f510d81764432935c4af15c549a615b82bb13490dbe1b7835d1345497e92f89b50596267a933c2d1058a0b5c55652658a4e1c72292c52500de12d4228526386ca27c28b5c01322d5497e15c82bf1339469e0ee91a6a3fb0b0415b89ba8d0712942a984c50d0541de1f791fc9f4f0f9c8a34c6f81ca21a2340d20b0fd1101680b84051f2a0a9c51489d7058626b2202d0171f4e0a9c63789f913d20d6c92789e9132a3744340868518de27e444b83e30eba41dc51583c1080941de2b082e70d9204d473e4c6f98de28841bc89e907c61d7436e852120ee0db44ca925f210228aa7d3c08b06aa0de480b8fa6a4a31d447b490b6a4371b2490d51658ade115a80bc3e1228d3e9e1538a2d13d228a44fc82e70dca0f641f081a51f2a052c4eb8335201e41e27bec2e724a12bbe2eb86da85ef1ae436d859b1f4d0a9e57783ef034a21a480b924f01a245143948f7d22ca0a9c1e48f63074a0bdc09691c906654786423837c868b0fbc39483cd1ec6478217bc34505ed405e80b8dcea4c304340848cf6a02f2bbc80b83e3245d005600a91b6a4bf1b2484f51fd8e523d8c8fe42f7825a1b0417b5017a4ca0b540d58aa295df2bbc80b81b717c1405e9278aef03562a9a577c1b715de2f741648f9516b52bbe5778e838782405a29ec53d1d05)))) (q (q (q (ReplayFast.packedGroup 6 0x30cc1458cd319761a5408890cea54b16ec2f98cd504f2014408390cf0d3632ea950c17518b14a6e0e385cd24494a6628686f8a44b1cb43959224a5271cb42a8854b0d7e32d2915c7170e2633328dec023004a30928c8c7131981461e3898c1ea30b16ec2ec872d0aa2152c0e386bf0be61c3467386910005460e38292a109ba327a5a9c00104c617b48c14b4d969a1b8c5a95183838e000413185cd0e5a1cac2d75067872e0e7439387291ffb0fec3bc4ca18e561ca48de4c4f989e32ac21f8cb898a7314c650871319d5314e3869186989f110c2248ca484a71c3464940018002212a0bccca30e1a33ba000c0010876094c124839d0742016c06b834b02f2142c4298fcd0d7507f68c881fc82f3094c000843b01ae05e40fe80010876094c06b919102f11c0e66182578e1a32520fed185192d05e612b8249190e094c0fe8179190e3264632832b07420e741a483a3189e128c1578702989f321c64c8c6506560e841ce83490746314a0fec2570492321c1298c99000210ec1d1839d0742035c66c834b065a07f46278c53855a1c0e64c8397073a1c0a627c1fd04ae092464382531932000421d80d719b20cb41d0839d06960e8c1cb84a3055e1c0e1fd83f5169107f612b8249190e05e614e8c4e8003094c124825704360e741d0929b104e000464c8c8718a631940fe8de508ba33641a581791c8d07f6000825704364a6c4138253193209246438c5318ca1cac39481fd18920a6c02a872503f63ff42ed83290e0633620fec2570492094c000929304364a6c4138c99190e1cb42a8854b038e128c66a85e5053a07f4831832d0d7e3362831c54b0a9e4a72629c05706560a940fd8c4fa5323352000c00110970e740d24001843609241299183105e3e2c00085db0bc2314a000c21b2536209c39587290002212c18d82010652313c2fb87038a261c0a627c21b2536209c1528253189e31042518c9c989f086c94d8827054a3ff49538c4e909709241298c7f0436460c4178f8b109647da629c3a1073a0924129884b06961cb4395854b0a9e071c2dd85af1902175c646906318a644f428584e890971cb42a8854b038e17dc35f85bb0ba6175c6408c831912104464640018436095c12482532536460c4178f8b104e1cb42a8872b0a961ca40e38001109617dc28980d70d7e16ec381807f0ba6175c0f08329245632048338c8ca4570c6c0fe8299053a48ac6219067189948ae1cb839d09461abc65f83fb02262762425c24904a648ac951839d07420d2c429884b10a64a949508ca0a54b214c1968717199d4a8e1ce81a6a4570924129929b104e4a8c915831b189e1c3462052a387420e7412482530696086c94d8827254a07f49518c7ea54b09249528c8f053a4a9e2518ce6a54b0e841ce824904a60d2c42992a0a547214c0bf8c84a5431c343858c9690a711742858852a53720b412982490436460c94d529f98b205c464c45bb8e5a1cac0e385d90b5d10462dd847708214a6e12b824904a61cb42a8854b0a9e071c949929b19b21afc6f2929d8bae13a294dc2570492094c64c872d0e560e741d081c70dba0d2c0bc85af0bae1c2466b52998536128c6244179990e0cb41d1839d0be60abc66a829d169610bc22e8b4d198e13dc0bc8c65227a3162949cc8719321cb41d185510e560e742a583a1038e176422c86bf0b5e33641a585f3065a0abc66a829d1695460e39685510a96071c93f85d90d7e460a93fd27f18fe324c2f08feb0d46325293fc72d0aa21cac2a581c724fe1afc2d785f325261c3465a52938f3e1c34673527f8ba6175c93885e10e263232938c32f24cf1c4c66f522b98fe47de3868c8ea307460c8c8c7170e1632828c1d183192e328426e91878e0a327a8c1c713230646163868ccea30713743868cea9eef16dc2da8cb2897f11dc2de8f77097d37061e08dc0810b01741268084a30309fc0eb516d80aa08a414d81fea2bf17542bf5123a24628bc31e8a1aa24718ec31c8a1ca20717a42fa825ea07b15ac81e84f083ff17840ff50c98aca163283bc38106993ebe2368fae83b717140ed4403862e100a825c05b21993d1602c80828d6f008c11386b69e17009c891481d80a2089c039402d88fa00b4881881c9c930c0c6fa41679a76059c6874d3f8a9a152427443fd8776138c1fe422b8456349469f821f1a6108ae785823704563922785ce5b04423a920edc1db082d37063b987428aff158c2958f4489170b9c918429790a246920cfc3c10ee24662046c57f0ab6067c393808d0aaa06ec4c68dc1130a122c14b86590ece1dc481c899b132e106426e898f0a46180c78591412096264c3718f109b83156c046819f037626341e087270a6e14d46e0914113261464864899b0ece41da864c7270c9e265c8a083c1057a261c86482cf130543264c986e32456262c8fb879c9b83067c2ad81bb131a0f042bf8727011a155481c8dc10e8e106426e87670ee245044c7899b132e264c29186e30c063c448258f0aa17f1b8c2804f4386f23d0a844c559230d170e01785c2a05f009c0024e3da40a38f26f1c14b1bc51fb603087eca00b01a48644e4f87b22d22723c50b0c8535360e492929a430edc39a4cf18026002c0674007800e208e072811e9003137419046d19b5a186a07bc0fd01ee041467b46bb8aa21292325c111021633c2321c0690871) (ReplayFast.packedGroup 6 0x165e64586af04522ba22c8c39d03db128c0d34031805a1cb439581c7183230742f985af0bae1f12016c703005a304c23b8c190d26199c3188c5700020e8c1ce8fef0d5e2dc45748621055e470403285970d0e1644610402d8e061a4c333863118ae0954000803900be444c2d986af03da11dc0168be508ba18846d780311862175c3888c388c432ba433383a3073a0acc0b68b71053e30fa0f6c5b300be1a4c33383a3073a07b46d782b3188605b48b68c8083db18c41d18397052a30b423d8281165d00c60e38abb007200040f68279038e152c39685510d7e16cc02f870308ee188441d8fab1f2239ac61d80310e163a04612845d2199444e38186930c6232b423b866718ae09542a5854f0d5e2f9422e929d04aa315c5f2866700020e740e3842d2226321c7b8829d16e107fe117805103fd3fbe14c829d02da303a40ecfef10394646113810700a2034c40e518399be1c147f2800295772aec9494703a53632ec8c1929b19761cb42a8854b038e175c35f86870e05461e3968727252d460e660913b8e0a1c446618fe51971441608a91c4a2031cb439386a70cb530fe6248229187d3f2639687272489182e55d8cb483130004396872b0e4e071c89585d3186616bc305865a830f1cac39485f906821bea004c18703120022746c0431d193a0638281771999318e3828cec82ef00040bb91e498af00042a8854b092a44ac2494ac59b9e20269368a07035a2652195c32b07ea2b4a12ac43b04aa092c40446b7853a2b12125c0010495095612a929b0d6e32b45a9d29b038e17642168c870002395c11392a48d6f0954226844f0d6e2d4c386870523061a1c6604b53838e152c39685510bb21afc66146b78e561ca46558abb0d6e32d255dc70d0e0a324c3438cb28c7f1cb42a8854b038e32c42ec86bf09ba339c3828ce48c431884348863e9013071c12a8c130bb2152c39685510d7e308494d8c19182a112460b84dd0b231c1460f41e5983a303c1d1839d055e08a40f2432f8d3208a402a90ce84ab095421f8447087600041258c1484ab000494d92a7183210ec125c05f1d01079614e8aba80d741ac880885e800300040f2824b00d617ec2dd8255065e4a9c60c432f888e10fc60a4255982632b42268ca480d70794125824700d6071c21685d71976464464a41e7a456327c3888c9680d7071c0f2806b0bae10b2035cb5303ca091c125821b038e164412a85fb085a16ec2d881e700d60cbc34e8609105e3e2c8968c9302d2318a197ccad18ca04440148477009e4412035c06b043644ec1978c991926315434e8fc8865f04443508c57101220cc19792a098af12e423b817518ad44ee093801f073a03ac0d3512d805239aa12ac1e5038e09542ec842c84ab44b42c88b5303ca091c89d85d3193632bc9388255105d44ee0f281c7085b1cb4395842ca25b0794125872d0e56071c66985fb225916465a981e5048e092c396872b038e176c2dd8591227644b4669513b83ca092c1238b530bb616ec0e385910e5a1cac88b912d8ba616ba88bd2671935164635085912133324c6568713196516462c8802908ee104c3f787e3022212e25a9c1e5048e092c000872d0e56071c60c8c110bf616bc2eb91869003137c4004aef88ea445a12acf8b15dd07965a981e504aa3dae7b58c850d0e32347f28705191d3f9639587290d6d3dae39685510a96071c3858c8f0d7e175c7b54f77838e17642a5872d0aa21afc64786870e0a32327b5c71119192dce395872923d520b6394913a862b30542248c1684ab000412a81e5062a1f1660f87c18e22305c39587290e0a308435bc5f70a121be218ac68716a5095618a8827105a1f1482d87c11f1607942f08b5304361cac39386b716e609542dac5d90e5a15442a581c71fca16d466686bf0e1633aa5b9c6871ed52bbe2db8b728d6f0c54413882d0f8a416c0f285e116a6086c0e386871eee17647f280510b6616d45778cdf089a1adc22a848d18713f967f2844d0d4618227f2c72d0aa2152c66086bf1fc93dde5a98687062a209c41687c520b61f047c581e504363dae7bb8f6b089a41fe2238ca49ed717843048f6b0d4632927b5c5e10c120144014912d00e612c441f80fd16852dce223907e862b01440f2821b062a113418dc31b054a2d0e65f84a318892bbe2da8cc0862b2d4c395872704aa079418a8aef1066416c5a18029021a20725a1c0510436079418a82a5063632c42518c4295df3ddc10d8051054a178410083290c121a8c660870515de00a440d82c9103a497c3c84aef8e561ca465a8f6b19611f0e92f882e8d0f1cac3938254862b01440f285e116a6086c15287c3197e1a8c0888687062e0c546728c5d0b6a0094229c60908a62072343c051054a176439685510a96071c34386bf19cd1a1e02882a50e561c9c38286868f8717cc2dd468795de339212ac31715dd07963438b5304aa000460c8c8700a2086c65d811103ca1f0c2518cd48f871c9c39485e5053a0a9434d90990f860fc43f184bd0afa1dec66d41e596a609546438cbb0e5a0e8c395839d0a961c9c0e382ad18921aec14d85f30b7616bc65685d30bae0794669903919ae11dc5b986c916851a1e5a982550002306434392a9995a4a9e2208cba8eaf1a54867468796a6095464380011832086c9528687062a1d5a952c2790b7601442f98cd5254a)) (q (ReplayFast.packedGroup 6 0x1fba574cf6920992b06119821d046a34ba55dc7751cf526be1f08840907f138418e433d87760cf241dce9304523942414c5b7006608d46d0481d9ce2138486d4801877a2b3a3f7c00105211f0600083a3072e0a423dfc65925051e4e07188688f170eb485b47579cfe4672388ce99043a3b0a386c3e9034a4514381c34301151ade3b8924e8c174434730860a8d4b0524278469d879619443a046978ca2455a343d15d1ccd0fde05d83f68c7f09f40c7462186f6022a305c65f209d175e1e6819c867b0dd419e41978ae6065a2e9c77f054d16ee72682271a4d16d630292648b6736fc2c14591877a338225fc3df1fad11a623a841688bb15a42c544538b7e4602215c3bd2161076e01981da881b0fac0d341c585d60f0c7a341c3838607141c744038f161a921a0c59b0b46197a196c05d21990b862dc860885530edc31c85590e6d09561df9154832711e40c9424b8d5e0a4c592422f8c4a48cc32d40478ace3702014c5f720bd00961548001845e009465c80290b7600040238255192a0c5c66087110e0e092a12ac70f0e2e092e66185eb197508fe651871719b508be11780010052011c1cb83a1100108be012822f253632ea117c22f004a00040148cc3008e0c5c3828cc0845f00a42fb85ba840302f408e41e599921c5c64d4189845208fc63f4025804a00a422c824a804b00a40f2802516a500b619f8210804b071c01485d9085a06247bb80290b7617cc3518001008e07940e385d9048204442a5872d0aa21afc0c48317005a176c72b8279081a0954028802500e6416c41985b5219e18fa0f2c0010052011c0c48317183e4a6c3e08c18831300a42dd85d900021cb42a8839d0a960e840e3818918224a6c21686bf0be63064607834b18420cb40f24189805216ec2fd802916a6044401680010bfa4704117912b0bfa044401485bb0bb6000472b82790bb2095439685510a96071c35f85f30d46062410082e1193a11a463f42e1a3ee014438690cf19cd08be00080291cae09e42dd8c9b191217cc8c28051219e3372012c5fd005217640008025040244ac0018c5b0e1a3a3464d4201805217640008023237a3a340c4402d805216ec2ec8001038e18c4016929b0402306434e8c1907460e7421685f3181e1abc60e82af04521ada100c0010052395c31883a3072e0a5400080291cae116468d80bd1f5905de0bc8cda805b18c40bb802c831330cc61d870d185505de01485bb253617cc357402d805200b45a9403180a204441138756805b00b403686310bfa1a7401880290bb2095400085510a96153c7d68ae5092e47042018e8d0f7d00c6014842b0b7500b601484550c6200a42dd80011cae09542a8854b1f5a125c05e929b0be61abc08886a1142500a60e38177085a16c4018929b005a1c0c12a8189195a00a423b841302221a84734418982ee00040b68299006200b43818255031244b43f787cf00521a74120811105c206ec25f4189838e05dc21685d7253642640bb800120d60d04305417780624a6c016870304aa05dc34e85b3031232048b68051188620fc2518cb083131c0c0188255005a4a6c0bb869d225a3e2c4178fc504823dac93f4177995a321c01485bd08ee044440e841280634a6c016870304aa05dc6578cd3005216dc0188c8901f708bc2f081110d46114a018c177038e1cac396818919ba17cc2d785d719be00b465780292536334c3818255000205b407d82990062312c08886a3009a01cc3c987cf05c21c141f880031052445a0c4c1772536334c016870300020e8c1ce86670d2e0624644816d00621abc159811101ce26ba0c4c177195e4a6c66985b7005a0954897417782ee4a6c016870318ae0954000872b038e44ac2e98fc9230e191421685f3031211e46198c37185216dc8974189838e174c94d8abb195905de62b800107460e740e38177195e11742e98667085a00c41578c81053a2b020bbc177253600b462b82550e56071c014820119a6174c7e491870c8a062421685db0be6321c66a8469853a4642100c02d005201b494d870302ee11a462b825500021ca42db8fd90fd63e2c413882f00622bac1008fc90c421a3c9344201806200b42c88c890bc2014410083290dca20b40014591838e10b42eb918282ef315c12a800115c600c694d802d18ae1cac0e38241044e334c6438fc9230e17ec322402da5361c0c62b8001038e00b401881771836304c89585d31f921884604842d0d1e17742c88c0e8c431c0c62b80010e5a1cac0e3912b0ba63f2421685af0d1e176c2f98c3719161646114834688bb1cb439581c7195e32c42e984118be616ba0bbc41118ae1cac0e3817708ba1c443858cdf19d63f248c385f70c89117639685510a96071c6648ccd0ba61c1435f8cce882300e4000839d08ba41640d24031805a1c0c62b825500021cb41d1872b073a152c2a781c719a632b460c912b0ba630cc21685af08f2321c2f98cd5055e0a745b18ac108ba089464c868709d100b601680310822164466a4411873a10440f68cb0882300e400084110b2f017c3104411838e1044831842c88231c0c23b869d0c62315c12a80010e5a1cac0e385970be616bc2eb8411191a20ec3888c849077017c2a5854f08ba1a4e86684f0882308a4208462188ba021a208c5e108ee1a742d98609105e20c47c587e30946104425c81051899) (ReplayFast.packedGroup 6 0x1f3c3f182e3037612f2033c3a3072e00040df828f006a019c65880851902017c04180f5022a0cbc6214085806a0e842a781c9049a0cb402e808520b204c479d406787460e5c000828f006a153c354821503aa17d41268067065a017404280a92091085639687290be61a320eac3a3073a44c20dfc00118da08d4351872d07460e7439481bf1826044c0ea85f30d52128c55c868d049a0ab20eac05f07460e740ea85fb049a0854282808883ab32c40008c6d07460e7464082af053a0cbc4da8ccf1886045461641bf800231b42268027164a21143548fa9196220bc2ee82e0830f00c40bb8001074615441cb854b0e4e1ca41488493046e32946368cad195e1a8c0df85bf04fe08d40ea8b2716522c8c4778ab30c6611ec616841304be304c0c38027196a21142ef86df0b31104e126841283ab07542cd8cad073a313c191ce4703490756656800118da08d4657827f0b7e3294351872b0e4e1ca422d844d189e0c8c6098cb300be1b6c08982f903aa1edc3e782e307e2408c3bc852b1f9a1aba22dccad000231b411a8caf04fe16fc65286a30a96154424983a3072e0a44396872b16462c944768ab308f61abc2d79103185a3fd4209d055190245b46214323989e3f943828cb4846f00c411b854b0aa2124c00083a3072e0a4420983230bbe178422d84f708ee2c8c13f8c7b030e31a227bccc3030e320a22dc43f189e3f94661441380020e8c1cb829100620e746398cbb04fe11dc3508b2f03db07b435743238b7a152c2a8849300020e8c1cb82910d3e0c8c21f8447000a2bac60a8033046a211402f87b30f6e209c41c841308fa30bc82a8035188a021c392824d1905104e5758ab51f7a09345a1872519050c8e34f85bd00020a34002847716460a046138323043609041148c0d18d2017485a4323a0fa1822146c69f0b7a00cc13f8de6846f000465e8c7519a61a8c2e28235087e08dc2ef85e10006061c644423f8b8a08de7f58179906a20ba018c39d006236940d240d38502309a018c1770e5a0e8c1ce8729006217b425186ab055a1a32018c5ed0a96153c2098237082600041d18397073a152c393872904b205e41578291006230746658cbf19ba08fc22586a111da0c8c592403180020a340698c71190a305c0188cc8851b00040028c83197a09fc14e86950519034e000869b01a6303c6068c1b053a09fc146caf911c60c8a069c21b0002112c088828d191231d414e85e500a2034c785428d8d3615442a5845b244a172c308849324aa0a3222dc00111da242c13f829d18d1104e2f1884a86471844912428d800232946408caf182631b4658803184fe00c211fc00118ee09fc66e41798d5a3f4a0bbc00118fa05dc0bc823519b505e60bb8d890436152c2a785ed20a613c42a5854f064613b20bbc177047e3344146817919b617b42f184df0646319c630825902ba308a0bcc23f19a20a340bc8cef09ba318a146c28d184613dc0008c7d196e1714019823f19a23314088859519b6178c633804f00e61ed43c8827f1f16338c2098475047e33440bb85ed0e5a1c9c2e3861708b64404331868f192233a413c90ce8b2b0a346118cc5022213dc0008c7d196e1714019823f19a205e467785df01f61a8c7f58c911066217c82d850b00e6013c633428d89ee32dc0bc8cef051a336c2ef8cc5000231f41ce86a3032630f46dd81a689ef32dc27b8cdb087e331227bccb7051a308c2208cc4851b17b40bb854b0a9e017c12c90cd208d08fe1468cb7047e10f4662423f82f233bc3858cdb0bda145c396872b0a9613dc2d78587047d13de2e4870719d90a360bc828d0bda13dc677428d82f233bc14684f78e16336a146c51702ee1cb439585cb0b5e49e48a5823f21460964662844b184508fe293895e846f428c82984e882f3035c425417782ee328c0bc8ca119de1c243878ced107e33420bccca300021cac1cb87270e520e8466d823f0e2605e46688ced0df6166c27b41778d26217c0bb8cdb047e05e42848cd082ef1a4c0e4842d0bf60a34651800118fa05dc6118237004e0e741d085c90b9633b465b8da90f763eac7e78cd10b2a391c1a64693873a0e841a580d706910a360348ca302ee308c0b48c6682ef017c146817716e6152c2a7883f1b42424412886929b431cac1ce872907420d2c1a485eb253120fe000872b072e1c9c1d0883e96e705dc1468001072e1cac39383a116e620fe41f808096e732846778ca30e1233b227bc83f206905de1468de502ed0a366518cd11b4213dc64881c9085a2dcc12885c7051a187433f86b096e708fc66844f79b5e0e741d081f306922dcc63381f319a2000463e8ca30462153c677851509ee215c12e8de29b5f334465180d71b431c3c6774d95806e376a6c5c59b0df12b561ce83a10dba0d2c56a4d898436000463e8233043a308c1968c90825704ac7ab8391033134be87b90f49a4f144c2424d1b898614ac2744d0f8772028c7b64ce7873e0e5418e4ccf846a09f488e40b78e4e1ca43bc40ab815602da62dc0b31eb912262448cff02b6343a62bc36d06e22b22626cc4d18ae362c23b8d8898af11ec23e8ef0989b3c346ca84791df9312e2bc8750987f0f7c7b84c3b81720a3a2d9c5b31ec930c63b38dd0984b0db438f4be586760e925b1cea1046208d410e8ea296a73e2c7444aeb800209fc00247ef8746))) (q (q (ReplayFast.packedGroup 6 0x3264118872b073a1ca41d080b7195a01ac0858c8719320e741d08cd906964422035c39d0742217c65d843d198e142c035411b800231cc64c8231072e0e8460c826502360c7c66b82ff15964aa405bc00118e6012c557827f04fa02da08dc00104ca30646398c99046232ec0888179134e0604643811b15aa33620c0c8d70aa210b40b685cf1fe6334c3508ae482f3112c2208cc709ba32b208dc72b073a1ca41d0810b81ae17dc1a486fa816f30cc042c48d19a5019e0008235045231a2026c04d089a10fc609404da0fe3052016c315089a113c65c4023805a008c026803b073a451c041404d80be008a018c235043a321a011c02d006205dc0008023009a01cc0338c7304fe334a039c001181a09fc60d406782ee00c40168023009a013c351844d0222019c4118a1280cf0e740f6404f95d632f2026c001009a019c0028c15046a009c027884480cf044c02680010096008c0338c0d046a1a8c039806509461abc55c89c504be17ec05b80e706f23e82039c04d0002012c0118067181a08d40398c0b00020e8c1ce825f055a446c60740738d761cb43958ff50baa1f12033c6a3089a044459289bd21061aba026c067004600046398cbb19a6306435085bf022208cc01381d70f6e1eec3e787e320b60b8c16f83f1009a11d425d857d20450136020804b072e109c2d0804d189201940479155019d01360008c73004e08cc088804d053601cc643844b10be331c295902280cf008c02585510a96125c06980671976334c60c8c330d4211ec0888b2f137e046c35740678046034c2a58551092e012c000806702f208d40428c1b181211ec0858ab511e21754216825e810b1a8c22681110109042e35180d30002042c042844d0f8905e60008c75181a309c23d844d1645034e000817901a631d20bcc27f04fa30d2042c24b023626f2033c001000a305461782350302013e3d98827009e320c0e4842d0baa08da027c0510635008e02580010e5a1cac39385d1091a1974331868f0d52353412f804f0046001460a8c2f197e320c083829d199d008e1d1839d055e019c114802280cf00046078c6919160c3c6144023800217840338085181a31dc613844d053a008c8c840858b7209f40ea8c0880cf2acc556844d053a3072027c00118e632ec60c8c3319aa321c560811104fa3fa2025c00107460e5c147848d0fdd00b601880010e56061c0338c73197632b40168279010a3064220811104661ed4025804d009e01446248c65190e128c19f81c90bf63e8466a864501ce1a6c509408587460e5c000823f051d00b60188067195a32ec0c38177073a1c9c394802d088210f460c8cc700be02140bc86bb064615442a587272216369c24a41798d523dd2042c3a3073a021415986a9037d02161d1839d09460abc12690bc805b00c4000806718e60e74042821b043a08cc6438c190112069c0d2878f005902160188067195a000463985c5006632ec0c381770e5a1cac2a587270a9e02140bc866308ea3a243f9878703b20be436d84e882f3152c2a790fc810b1c9c39480850d1e1a6c66a8f951ee902161ce81a50226000463987270e52085466a808502f211d45a98804842b1aa47ba878f142505e657780858e4e442c7234067830e05dc0008067000a32942e28235042a32fc0bc8001000a08d410a8cbf010a32942238c1500be08bc0c08c2f006a020c08a86ba845f000400285c500661cb439387bb1f5644ec66085cf08d2198a042c6990002001411a8ca500660e8c1cb8279051e21143db8fa90f9e20bc3cf8447182a00d402f80850106320c07a829d05bd08566528001000a1cb439387290d5206fc60a8447045e09e43308f75240e11d414c8cc11d121fac413881b042908be22386a900020014019872d0e4e1ca47bf884508ea1ecc117865b104e0a642e7881b046f330410ac70509ed06fe10a8001074615441cb854b0e4e0aaa033c18702ee00041d18551072e152c3938067037e08dc35482150557125488a421580be0e8c1ce854f006a08546d382ad10be093443c8e750b2e145211bc43f000208dc63b8235047e0aaa11bc001074615441cb839d0a961c9c11b832d043608a4634823f092a0a3c0d2910b067e429a196c5dd0d4600041a38c27047f00d41ce8e41034d08de2ee843f0d4608d411f41bf82ee061c033843f0b6e1a8c00083a30aa20e5c2a58727037e125414786610d5208dc12082ab0bba1e7c1a3882f106a309a155c00118ee064c61b4237855630720dfc1770062061c033843f0e5606fc11b82ab183a0ce43e242ab8002303411a85b702f108de0bb818700ce10fc2db86a300020444120823705561aa463b87c30f3d0aae21f839d228e284a11bc11102ee00c40df843f0d461cb4394832d142608dc8ec82ab023d08de2a88236865b090421f85b70d520cb40bcc1790f3d0cb60e48551073a10b425285cf011e339470c8c5d007a0b8601581a4837f10fc35180010aa2097c0df8c69181e08d40888ae5134e1aa411bc0e5094906fe21f85b70d4600041d1839d04522b9435482af157e0a7463b8c1d006603ea033c6a3000231b42dc806704fa30b40988c81037e304c0eac44d004e03ea0dfc0351902017c04180f5022a310c70e83f1016e1aa435d4131873a217c0d390ef1079019e0008c6d046a1a8c0338c13089a044401388450f6e) (ReplayFast.packedGroup 6 0xf84197422d8392071c93d822c865f0f047b1432d84660874699432b865606ec0d788b2865722fc0d6894a82fb0cac0b9817d02fe33fa195c32b1a7605c4682432b82f605bc6fb4323877a00440e581c7003644cc265431f91120c760d68874863706dc0d588b2862b16ac2d080c50792196c265430f85a20b7447d4301918e18e4453422d845a2342170c0110036386c8cc80ca85bf1c9c1e68f62856724bc31c892a85571dfc7c642a591ca1b2447e428d91ca04d4453428991a21b2446f428589aa421a130c3dd077e3d8a12bc2e72481094e320875f07220e6c7c685490c5d09368ad875a820f1bcc3ac40f781ee192c67d81071ae5092e050809f14a5090e51686e513f108fe89189bf138a18dc4e3423985664814076423784ba2d8c466423580020e8c3f7828f0d5238f2009c013001603220ffc3d507a62ef43c98b5083cf07fc5db81e703762e9a118c0e5034508be1f580e30341087e1f78869066611b47ab421587d606220ffc1e7174e07fc0db89fa83ff079c5d38e8716221e3c15c8b5083fb02143ae41ed877e15a415181d50331079e1f083bf127a07960d3866b22a9076637986ef0b5d075e8db800f1bb5075692d8131204d06fe1f0924683271db41f1875c83130b840d341878ace1d74042875e83031b241b4829682ef0a1414483a482db089c1524131811e00f4015411b834e0e440cd40fb8dae47e48ca40d980b204543cd40b78ace0f340cc82a321ee069c0d2808f005502162f88fbb1f19013e3128410809b106c060849480971bfc12186f8805300ec02f84590872450421340278ede207474b40238046012c0138131005206242fe80010aa20e5c1ce8729074202dc06b8e470a160d2c2f984a510a6098402684df063a13740428ac7009e2b44566844d0dda330a05bc39d07420d2441680b709ba0364661843f1969036606c843f04ad036626e8252816f0e741d08349105a314a014c131009617f4011800104ba00a2016cf4f140206ac53c40298046012c098818911ae0e7433581a5072e152c1fd8add035a06dc51b89a70332066c0938c5a804f012c011872d004e072401681fd0052079a016c02d004e07240258023000202dc6388c97195608e421680d9100a20bc3cf8ccb094632e462386a3020a12e40f384770b9e332206cc00118e200cc64b82390b723ea489a81d90236173c13f8cc8816f012c0118001016e1c5c63540b7804e00b4025802302ee1cb439480b7192608d407d818101b21a3c34c91d9193903666498187032632740b680d91855064e6498001074615441cb854b0d52325464d8291092609fc23b8b2282db08d40b64187846a1cb439491d916d2327414f85dd01b231046dd8c2a830308d41cb839d0a961c9c3948c950d46064c615816d0cfe061a0b6cc9d0d7617746dd40fb8bfa00042a88c1104ca05b464a86a302222b947f989a6816f1c5c025402d8046012c013802d0d8a079a016c1c9005a325c64f8443085a1754649402d8e2e333462781c90e5a1cac2ea85af0bf207f2013c04b016e00b40258023000202dc394872702ee0e5c1ce83a103fa079c07d80271ff903ee273831d2065009e347800103021c5c60b8c71190a16e401380fb197106060fe8001192e31ac6088c7f192616e40ff85e100a244e41468299193a1d540f240b78046000402585fd04ba02dc425904b073a0e5c1fd8189030207541fa81be83ab00041d08397063a0e742a587270a9e2b4c564834b02f202120c0c39700020e84011831d073a0fec02581d503022b220eac35f037f325c2248c94816f0e740118001009617f412e8189016e008c000839707420c745658181830202120c3c3fb0b121df20c0c72b0a961c9c2a786db0baa13aa0bcd03309d5046e64b82ff199901ce039811b160618dc583411b8c7a18e45c94073972a2c2431d8b9c809f30840008c0d18220e741d08c0f0696087c884404b8096008c0bb80010e5a0e8c2a8872b072e152c393811b030202040bc90670d5a0a440df818700e6013c04284df092607540028c9505fe33020eac1d503ae110464982ff1965075e3938ae715661b2413f8cde83ab00046368c75088211dc571404f80020e8c1cb829115962abc027844103aa09fc8518c6c83ab428c65741bf9b5a1832039c1870002304460680732232307a0c3c001030e30441188c0c830f0004119823d18d505e6011854f0e4e1cac0c080810a963f8c0bc4181872e0e849478179a44a169c368411b809605dc011839d072e0fec39387290ef639e4087410b80b6049c73c8158810b00040428c6b18f20c04628408598be0bfc1818c5480d7171c02ec6ad0cb9012e011929f0216046c000806b04ba00dc02e8083009632b464c83f5073a0e5c1fd800118e60e8c2a8854b19764a8c08a8c33051e125413e8479162d012e64c83f5073a0e5c1fd800118e60e8402584e7063e2bfc0bc827f0109042e0008c731932046c03591c304ba017417c82fd021631620bcc3970a96066c821816518c9042e01b8397073a152c0d281272086020c62d819a80d7046c0008c73193208c41ce806b02162b2c17e80b718b1042e085811a816f412c0d2406b823600046398c9904620e5c1ce83a1021602dc17f82fd19ae316482584e718ca32b403583fb190e0d24195410b80be00041cb83a1219a0c7205bc00118e6)) (q (ReplayFast.packedGroup 6 0x204063c0230a961992033c05d0b4216b404087270db616ac1528ced00ce1dd432e88fb19be1a846604067838e01742d085ad01021c9c36d82a518f20724646821d119a23f439488ff19da008c47288f70eee15642bc86150fd2470c42d837910ce1e5c473405d9e8202041cb83fb018e169c2d0861901020dd4033808100ba1ca447f81c903960b3415b88a11f82245a02ec5ad0e52169c37d85a10c3207240e3805d1922087463e405d8e4e16ac2d081c90396071c355805d055e06cc63b8c6918f60a7437289048367072410e8c8f19121b9413f88e680cf0dd403340c7845202040d980c684530dec8e141b380621054033c8d30b5a1ca42d386fb11c21b946778775108e0e9a018c1c9038e019c0188c72818f02041cb840100461c9c39490410eed020619785a10b5a06cc1148081018e3d8c1dd83bf07f21b6c11b822b045a18c435a8e17056604d418088c2845708dc318822b0c720e8c35a822d8b4e168412c861b211e119c277422b9cf608aa063c1cb039a031c1dd83a4818f020411481b3039607341d286310b4216b41fc80c70db60a9411688cd04b21ad211bc011003a0522116c1c9038e1c42063c3f911f616840e485ad038e1b6c1528ec31d321a7c10e8f3704b22332040c229036618c42d385a10022006c1fd83bf010223f411b80c711f618dc4788617045a1862063c3bb11ca23f41df88a7018e08de0e481c7046d031e0e481cb039a022c7aa876b0d5623dc7ad88ff055e216c2bc88e310ce0f6c7b2874f21c6239a040c3fb077e0eec0e485ad038e031c5b18081051a3d5422181d1038e0dac21684111cbd0a360e381c916c6086c2d385a10c3108ae19688c6818f08a40d983bb077e0a3431c80c711ba3d541d340c78c7216b48e1808108b2169c2d08011038e006c1d18617045601fc06344598b5a470c04085fd0c2a3d5422c88ad117e22dc20885230ab234844308789184911662168443892e249a216c011003a05240d783a106da04d46fe428d918e237c8e1828d1eaa0cb60d78974851b18c42d385a10022006c4be863b12d6185c116c07f08ca031c24d422b850209fc6bc4229836608a411683bf077608ac146832c874f12ec46d432d8b4207242d681c70db60cb4466827f1d310a360e481c7054a0a2413f8d29044e3942115c5a1002200742d681c71ffe1b6c11582a5051a09fc6f7428d84fe05bc694422b838e3a641158e16845b08a4200422b84fe0a32114c1b3039607341d2801100360efc11480f5018e4742114c3f9077e0eec31881c90b5a071c1148b630102071c0e4832d16c636b42d385a10022006c30d83470242033c008801d0ad61064249854d0d4908a61fc8dad077e229446f88cd0c7223747aa81af11b506ce7b183bb036610b411483f91b5a11646d6836d0b5616840e481c7045a234402e822a865b0cb42dd4229877e0eec2d585a1002200742d6814904521b6c1d388ad082243243318e1302de35a21d3c3bb04520efc04583a706f2110a234c15924b5110e2d085ad0db600740088149002e496c2bf8158874f0eec2d085a708860e9c30d845b8a62163a1d3c1c915820e9a221c8d111be116c46643a7877616842d686db003a0efc0088149038e0e9c46888df026a1b246f643a7877616842d686db0392071c2dd9017068d08a600e83bf00220eec0a481c9038e11a41d3825f0886249c46d88bf03a204d411444438392071c12f84bb0886125a1d3c08b06aa0efc1dd83a70b4207242d685fd0db612541bc84bd092e12e40d788c7115e156439c852710c23b0c3c48718897b249c1d088bf12ea24e409a856105ce368a24ac5ad0b420eec36d8494892f06bc4564495877e11a41dd84970976125480b8884892b12e424a44bb835e229224ac1c9038e125225cc1af0821125e0e481c7124e0e8446d849583a216ea234c8a7035e23da22dc1350ac21b2468790c911b108a60e481c71bc208a46f4444383a207240e3883a885b3d8c1dd83bf03660e9c21683f9202e1684008801d0b5a071c00d80c710ea221443e844308b63ffc36d8347026a35d413e8dec88b722142d081c90b5a071c43d81d10db60d1c74782291c99110e44285a10b5a071c12c86db10f607441a38e98885b004400d808b085a031c43a8885088621ec1b584588887227488f88650f1a158443e88850b5616842d681c723860174040845b068e110a22dce5b04fa360a216c08b0b561684008801d038e10b422c91c300ba052472d8df9051a09f46c18115204d116604584590b5616840e481c716c6017472d821d1d49116604585ab0b4207240e585ad11a2237c36d86c91d4e3b9432e86a9055e3ba414e88ce885b07240e3842d23862d8c1b688d088873a5417e863e885b022c2d585a10b5a017404085a70b42004400e81c7029205c42168443115a119c0d786171eaa249a221c17f1c1d10b66fc8e1305fe37aa0d9cf63077e10b4008801b01ea031c2d585a10212044c221865d24e61a3c23a91d103661a9c6c68113039204246be85e1038e001407a8011002e020c21d84591052361a0d9c113039204246be81cb055e364414e890f036622a2216c011003603d4063842d088704240898d8e885b16ac2d0865d24e6104e3ba90c888231b2446343d3839607341de83a4874724ac364897c8743249c3648974868f227436488848673) (ReplayFast.packedGroup 6 0x48e542b380020c4a11ac3e923ad07f60ec875c836b0f041f1876703fa30c20c3c1a50fda21a2069c765030d00c6069803101930c6c19c40318062034c0e481cb060203241c883bd07923b9c0da40c98022072c00e81c7051e032405c823508b222040dc8e23121d08d60e581c7051e032405c8235120e06dc44042358396071c14780c9017216842d6821d0ad2066409982350db60acc4a9891d0d920d1a159c1b705650d1e1f58410856716842d686db099618c444e8885068e119420883e5110d08d610e8011003a07341f58f53046a163210ec2b3043a2222232c3f30e6621843ea84668823004400e8f63046a33b2064c4cb0ca6072c0e3828f0022006c0648411045606d2208c011003a104422cc7e707be08d422c4411915206bc48783158eea4062180c03101a60c54232848f08220c0445481ab1101119618a83bd082343ec0da42618d923c7a0dac30f120d00c60e381cb01a606d4152826100620caa18dc3cb08c900c606980311cf506d613081b511120c6c13081b5111200c4828821d8372252a0dac261082200c41598e1b20a20c3a018c2610062104425c82c5057e21ec10e8875036a225c70d830e843b07240088017038e0f2406284cb043a119444786310d5a228444e855d24ae097c42d88670ef6404c04191bb0a5e224a25cc261006210440e481c711120b8416088d508760f24265821d0d5a097c3bd8011002e126e820808288770c6c44444118532126c4a78411111100c601883390646123a19cc1cb039a0c7c24b403180620c8e1c891468063071c0e582a504c2169c0e485ad09960a3c10e84650c621ab401883cf07ce0c3c459895712a624cc37d911f0dca216c433874d053a0a7c0728db4806307240e38f630062069c08a825f061e2352130c1cb038e0ef4265828f0646194432990170976004400d80c904c20ce444e88a1111e221c2ae924f0eea225c7b2886b10ba211c3f488848673044c1f081c907a610043548cbf053a320a130c26107ba10041fd87750d5a0de4018887b0372236a191c3bd099618c425d8339091e0c5419184b9223e216c43381ab113610ec16183dd1f0a21ea21dc89b0876228225ec06b1bb20a6c76044bb8396073439483e307490c8e191889d059225f225cc87506460b24461449b858a0b1c44d44978e4e462a180c1c9187e128c25f42a5879230ea069c05d11d2125c7ca80d311c60c040dd82890ad21624861858d0a2e23fc3b78e7911e61b8c8dd886d0f12211c152871a892f01741fa88e8892b0f8c801448f8b5616840e581c7051e44dc265431f87de0c7c19c848f0efe159c00b801d0efe16241f382310a160562247c391091e0ce4868832a892708ac46743d387a60172247c31f0b561684305443ba0f2221a18fc2e106720c7c19c82e111120b7c44d83eb058e22021f6d1df06f90b861f682df07ce0b8419c848f12960fb416f8493123a10ec43583eb07de241c4ab8c4b129e3f5424a4493908e0fb221dc7d309261b14247843b067224cc17383ed21b604cc24a80c511d20ebc924449587da0f342ba80f5003611948bd449387da0f342ba80f500361d1c21d91ef0d2d10ee1f683390876123e17080f50565119e1ab82e724b1119632884ca845b07240e5822c88b30f7c1e9441185ba1042221d28705ae0b3447442e1836e0b82216c52f0b110b8617087730ede253c1f6842d05bd1046164890686330c641be42e187da39c42b382e121661f1a170c3ed079a03d420882e108770b7c4a7842d85920fac48344119ef20fb21fcc6e31b350d2e37c834a87db0c6c19cc72706710b863b782e0845b0fb411643a789464582197d0d30b0d0c3e0d683f10392072c00b81cd038e0dc418788c907aa0cbc45d8e910a421b8c43687890e361c7436284110bfa0c6c45688750f1e22a415c82bf114e22941e18f591ce6097c1928377022a3ecc0d1432f9cf20cba1d1c52b0b110e863b49142861f0fbc0db830e865f0fc4195432d81ca42b2187d14710e90c060d688a6856706dc0dd8896851b1484375871a851323dc15c890e846f052c27d422d8cfa0aba115c1c903960fac7e042298eca39c210ec72907de3d8a0e8c5750bad06ce0d9830f10fa0b4c44d41b39112253c16a88e881a7034c471890705a6244a069c0d311d20b1c47d40d385720af44a7408184fe1cda035c29f053a36da02ec3e100b9019e266848680bb004400d80810a961544033802300ba034c8b390170195017602e80810e4e07444978729130216842d686db00ce0e5c20081b30eee1a3c114802307f60d542a8854b0a9e16ac939806b1f96123c01884e9051214b41bc896f091624fa0e8c08100ba16842d687270db6019c1cb84010e5206cc3bb868f04521b24498808100ba16842d687270db6019c1cb84010e5206cc3bb868f04521b241fd81d10ab20edc01185510a96153c0e38579045608741168c74845749cc1158fca843b1b241db80230aa2152c10e822d8c7a459c490421d8d921c9c0e487371912216c10e886705121e5c1bc891a845707240e5863124e61aa439b848f055e216c274890310ce14b48dd89228453008c21d87270b5607240e38c79191a09f413f8c3919be49cc0358475091e335c65985e1105107462d085ad0e4e1b6c39485a7038e249c1d0897918f2074446d83790df624e43728cea8367))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc4b644b18b7213dc2d5901f0a2e06b446584b1117916e6295901e8b6f0f542c38e7912cd152e80f90c908da1de408190da89ef16ac230854b12da02ec27b454b9cf211842a58967036e16be05d88948b5b069c33581968b5741042d045a7a37e185a2d0c86909463ada0cbc0db0102065a2a7d04108c2256c80f85170a9e41042d081ad11711686820846112b642544b080c505a623ba2a7c9650962153a2ccc1c90345165e2368565035203cc83286890c8614442cac0230aa5161e28e846288c3118480e421587923e7c0568199017e0852230c4610b0e13dc2308587035a232c743878f12020ae448c44618b32450c23085950b2d16662ca84610ed2165e0d688c488a3101c03784508b2b0edc295851708c241041b883ef108e19ac05b892d12fe1b242ae82970dba3f348b045878a56145c25881ad036e22f444a878f1d0e243415c88f48aff175439f45518c621b1420f454f8a562572230c1ad08c23e5416388aa89ef06dc451446188c23de405b83e721ee436c2b3847509ee153c0538231024e07248f9454fa1ee436c7bc83cd0e4e484c269824922f60a947a684731f6113de23080b707d63a1c16381b7110511862308f95058e2452230c1ad2082101c20486370aba0eb485b846110c61ffc23f84830952026c45c888d0ad213da2a5c521096114be2b483c91f3e14b6098819888c30eb42ae846089630f54231c40b0dc63a442bd846288c3101c20484b10c6e118485b446988d2203427d4523a09a18f443187ff090514560f688ca8a0b1dd4917450388161b8c28144bd88161bb4281449b8c6e447a249c9451116437c45a429184da0e4c17882911ec200fc00d44918ade0204278448f8ca21d8c82744698812102c3c1444380ca215a21dc5670e8d100e16f81a487db15646ce8f6487a70f7481590e5040a0e7c36e923b055d0ede2b490c2869711b42b9822b02560e741cb81a500560662095c12b0aa506fe1df81be84930f3494841fb8806218a0dac29b00aa07ea029c24900a5004600881b483fb00440fe41878022061a098c01102610936008824c809f004402741d98022076210fc011043d02160088084842b004410a418980220622069c01101a5075600881d483cb00440f241ed802207b2199c0111a5d0cae0088c5a81570044055402b802200aa12ac01104a90c7e0089224808b0044022431d80224982187c0110d050b8600886be85bf00442e042a58022473a058c01101610a2600886708477004472a4239802243a211ac011234108b600882348457004419940ed802203b2111c01122b508760089154839b004432241cb802219ca0e4c01121e9071e00890f08367004487f40c980221b3a040c0111f3501760088f3a806300443f6401f80223f1a00ec0110e89006e008801e802f0e440d240118a0a004401882cb059a0adc28a88888023006c008801718de14141158031047615f43bd803112a63e9c1db855912ae169c2d681c70df624cc7b286e510d63a6c42e8080802f00442be85050439004602e85050022252c00b8493112d005e0e581c7054a08ac14440118022005c00e80e5046239e485640119cf2088c02e85050ad216340188279036608b40e480110396005c00e81c7019217f430a86ab0106096c423835506fa0f9c11c927512ae241c4a383db09d5032611181c90022005c0e3849b04bd006e02e850501920b7c1e690db039a0fbc1f383eb0036413c1f6841f0ede1384144850500620b8411dc2b904750b862d385ad0df6255c49985270dca0d94771401b844601740e682df07d60f9c282903f003647848e142898512252a11dc1bb120d006e064801b1ef200440e6864f0196436c28281c9038e1ab43538e710632096c08a84bd120e06ec487422d836608b493b41cd863e0b7a02ec30f039a0b84064805d1112110c19541cd861e088c2d080110396005c00e85ad038e073421d805d04760ef41488bfd09220c741bc837b02921b6c8fc8468863b0c3c0e6843b00ba0ef480441cd844607240e381cd00ba08ec1f083d3077a40643e0848f204e1ab408a825e839b0c3c111832b063a073400b801d1cf2056411841cd8b4e07242d681cd18de0f9c877837706950c764a988b30b42004400e85ad123a1b6c0a4836d0d9204d46fe8fa706f90c3e18781ad0192229c18e822b057222a218ec31d05c20c3a28ac22b120d124e1688030888740fc18f91468447141411188cd11aa110c15c849310f5088e28288d5044603241878e87036e21ea282c05d04f200c2111c8db0446141446a81bd01ca21ea282c8db202e06e443d42238446409c46a423b8396071c85d805c844706ec46d4221a1ce088c75d82211ac1088e11d82231a6102ee05d857309ef039408d449787d6125a277c1e10cf110962128d3e89d71b8c748852124b913a6131803904b9139e2cd842689ab114c13f87cc8997450442f44c5898a3eba114d0db0452138479544bf8ab21b2442887e886370db4364845f0635107e1e6841e8977003c005815880a700e402944b98af642fa0bbc00102ed01362b9804c81f715b407d448b8abe343a0b6c35909150146028816c84a71d8c1294465806e392a05bc2df016d11662b18d1a8823079c53a416186b605821a3c66b231102c61f380b0867345ac8d84045a1d2011218dc3af24990c4e1b287988603) (ReplayFast.packedGroup 6 0xef4335925b07f60cec2828a231e8215440638f528aa326ac2a2c2c313a912c65108545096206bc510454f839a0a422a2c1bb140913ee7b48f6489f30efc56740d38796034a25ec135218912c62c9899288ff0fac7cc41bf87c21c9c0df8249034d0d163b1834488c33e544ea44578eda3e4a217c1450f8d08a6261856d0e4e1cfc7c686d3072207f4315875e802300440d78229085e25340d6801088630394832442fa02e08a400881ab1131094e337825283d307a46b54011802210ba0c8c191028608dc205c065043910261d38484815f02bc060801a880f17242e3841e86130c2486d40118a4e00420c3c3ef030d0d2e2b787b08613130c09e8143046e43e4218801a846f130c2b781a3034e046c0e4839d0f4106f6075834a802308dc2588011085e0c240de43858712068c27d811a8613164c18481bb108e247c87783ed12690c262bc830912ce15bc0dd81b9129222541c28457106e23d21c2c4af0b750c2618481b911290c267c18406837b08dc1c28971085e0044258830912ce1c9c0de81bf129106f60de85ae861315e4391840921b604cc0a28309124910262578895202e101e0dd8948870b12c41c28555070a153c2174385885e16dc21781bb07090e362398080870b12f40998011085e15e439184b108c225141c285b9123e0c261b68308870b12bc291888a8613155c203840b0812160c40f88210a8a1f4c3fe8385071a11fc2a8830888c311d421781b908c112f686d84b0885f12c4114842f0b262532217c229036e22643c789110572459447c4219a28211b43958023043210bc0d94011896208dc11484bd002213e44bb41d183a215d48fc841e8b73051407d81d0802308dc25884bd0022153c2dbc1bb12a9153e0dc854e802312c42db8575002206e480b88a28b6f06ec258846312b1148e2ba80e50346046c87b84fb814e072225ec4bd09f6164c4a444fb92e606dc6378894897b12f427d8523114606f42c989588a471e3c48c901712b2459415c890089f712f427d8c6f0ab2101c204906f10d216dc04d808f0392030405f88910a4621fa2dbd03b07de19ac43484c321f20202292c3e30ed63e3a27dc4bd036e156420384fb0fd221843fa85ad0a4a10a44a145ad87de16aa27dc3ef09f616ae1df81e489f713ec1f7872f0452247c3ab878089f713ec83744c98eba1d8433d8780897b08a44bd8229097a130c264889920de05540a88869065643e413e44c9845216aa25ec7290992450425e44c984521ca42b784c3108e41a42a9892902661b241b68e7d05ce24ec24e86f6827713240a8813b20ad12c6258822903762302258c2290962230227dc513228912f611485590aba25a2249c1a30713037c06d801a84ab037c8764237871208dc0a688b107ce46aa11bc389029a08dc12a81bb029619b449a44698b5a3eba12ac14b2126019412a4389846e12f4205857709f6203442e81b9037616e4234849308c6155c1c4895888d31c9c0df840b0aee13ec7c3886d08d222447bc90db014e020423180df21da16da234cf790136436c1e68575081615dc27d880d0ffa101c2048557090618c43a3900b09c232a465384688b73164c4aa888b22ca23ac82680bb128916de4b6879d126d161e37185868aab0f342aa45ad898e08aa0cbc19710d112f625e81bb1169147e2b68010897b0fc4258c1b9096108de11488c1046e25ec11485930a3e253213ec081207508de1148847125209f449d823712ee11461e6830587ce079213ec57b07b21bb40a684bd06b20b9c79a42378452211c494823702da24ec1f385b70b5a22620cbc0df032d08de1148969046e16dc44c42378aba08a44238929076615ec203840b0812459447c863d046e25341b3904d10b62184431880b08a21f543ff84fb071a120c0ad827d060908de2b78407081610247c0906907c2026c053848301021fec06f880b046e06822dbc2290b2616ae0db894c8b270efc2aac3e103c9153e80b889e8a3f06dc63788988a2b07d419b44f9845225ec231d06f1ef2436c0988868871316dc1c4846288c3124c4aa445188161024391857b0a8908a6230904109f2250c73c89490a3e145445a845112b2211c114891f12aa153c1db89508a9f0db436483b30c060c6c38f88eb109e031442e90b71289145623084f908a2256463781ab111513e622884f90a06232c80b81ab1145140e2b1909689f311440c590510eda1452228c45109f2153c73c925b03da052c45e85031f0e21b47ca91bb115513e62288e7908c241042058943129222d428e857b0dc613e4405884d108e247c2aa83cf016e2554364858786da1c6a2aac4611cf2252482085871285153e73c857b03da22f2228c18508c24104205854f0b5615ec3718451128616e44a2851d0ac213e44aa8f8710da40fc4a887510b2e2422228c5ab0af60614820925b0296164c28185550ac220447c387f710da16f428b90af12c616fc44f8451096e36c44bf45bf8f1e46ec48a45bd8aaa16222d5ce7908c216ac4a445bba02e22522a7c1850abe16e42b1854f0b1116e673c84612082250c4a4851d0b6d164e391840b081215ec2c985028b6f1c8c20584090af61b8c3e4454f8a2e157c0c28e7924b6052c2a785aba02e06ac44a454f8e4615ec23444f78ace1dcc2c544b190ee405c45a446189621182234c40b08d111862d5854f08c2)) (q (ReplayFast.packedGroup 6 0xf2c3288746800f06ec00341ff87a207fa064c76304a60f1c2ad80c90a8e1d0432481c703b20bba003c007085212d424984a714062efc2598bcf02822f4c5e880e520c22e841f681af170a026453d44a7800e10a425a8493094e12b45e38bc5140205040728bc920c22e7c1f6859901322e0a27dc4fb2099124e2d981b9035e124a2d9c007094e12bc2d98429140116ce29184290b3306bc53c455b878e03243a144938e0e280a1e2c3c524d9074604081d082830fbc0728d27234504ee1e386d50e81001e0dd8006813304ec04c80b3014e0e242cc40998276050424981c907120262003d0ef000e156c0d78705078b31bc5424141878a05040ca455b800e16cc2ad855724961c1e2918a7a8b6706bc2d9870581ca1bee8a38231073605440aa832b218209f22d9ca6d0a4e16ca003c007001206e44f88a030a4e155c2d98a0d228627622d9c5790b651bce87b82368dd32cec31b8b3c85ab1ba45ae82d515e11ba616482bb163902660d3839b0132046a199c2dd20f60b4457c400788520ccc003849f0dd1001e003857d20de1dea199c1a3000f001c07583330afa16843bd400782aa1bec2be86f31cfe001c3bd80831b2a00e41e381a7073244a2379c57d0df61c143bd815500121fc437986ab094a387c239926d079a45ea382c67b0e030fbc69387608df715f487581a50afa1e0437d80eb06670ccc93646fb90d21dfa379c37d04ba2ac2027d029009d1bbe5c2863d15fd097612e82630072020a106c26d041908f601c803719ce476a112c2251d56089c6a14225847a0892358c72d2405153e70f84f0848309041138ebc8043008471642f38d661ac42e384290866186a107c2ff1c91083610683a505e6083c2a746e98e4e15b47d846e18b8e487230fc59f0c3d03f66dc80fd1a7116e681085b883bf077c8d946df8986441c02f80828d4b3e8412dc2630d4a096a368c4451d090a560d28151045507be0f782948407166c10146cf8d7e3c5434c8f1c8d7f1a5434f8f16844b089469a468585ce04d492441078d0a041a35dc54722411ad615f89dc8d4f0b1452e46a58b9a185a24bc26d092d1a5e01d8f888d271274122469186e2498a344c4630f011a0e1e481988cfb353c6a986911aa10bd617a90d68ce70dc4339467983ba3cf2339c36506da2e02338c6a922c1192e1b28ad28c6716e43d8454987aa0f6c72744b5896a458a04cc54901310a4e05f81df052516e6056864a881739c420f86510efd03b61f581a7034a054407643318a3e2662183c3ed13150a967b286e506b6200a135c19103310026004826b0792102a135d153046d07de09d91c9054a08ac0aa81c9200216e209bc9cb057e2682004cf9521de18cc93683bd07c206947a083fb02960d540dc821b04f202340d7898710e6262c4c483d70a4e0b9c331899b0856147c4cb89990e421fa436483b3097e216c4308e7d0dd21b843eb87d50f1204dc19883070e3e07dc30088450f6600242fa826b0fc1198e37290111ec918ce93690ef07c206940a58633085606e432ec1af130e260c16189968c670ef40dc83fb06aa06bc4c385e19306262c4cd86e51eca07d43174129849216bc3b98550804305747004019803204a401045c58b5e15d412483e120d243dc2a5d01b0469092606385e10b5e17143198f79207e152c12484d324263fe2319c0c70c6617860db85e08c6716bc2e280c71c36194c319454b8e4e02dc1f7854a8cb70df476e465387d602da2e2c5c5018d0a262368fd10511192e05f801a8b8b06e42e2464597b61b945d1464197fe1b945da463f95ae1b9457646338c662d6416e8b768c670b141648bd68c5f46d4436421f8ae61ca410f462b8dba1322312ca7115411866302836b0e3d16ee5bc86e5169916be2d780c70b7616bc2a880c7035607b454f4615a03e14c409545af818e06dc2d745df8e563ed210ac569042904ae23685650046177c09581991e9602bc07890308023088c8a2400980220022307c011215117d600887848baf0f2428245af8bae16bc2fa460d899a3eba305c6030e3916be06381ab018e1544305877507c248bc52582bb0b5d182e54e80c7059216ba2fcc37f237117d62eb80c70bc306ac53e45df88da040c80f45d79f2a15440f680c716b207b42eb82bb163117761e285048baf07b42b483c9018a06642828bcb02662e8c2ae8365108e3efc5c345c5836e2f522a8c4610aa22f540db80c68b830f241f781e48b7f0f240f245bd87ae095a2ddc1b717b116e623991d28b6f463c68f81588b5f3e5452c455188c2164c06381ab1535106620c85330c1d151629384b186da12fa025d171009511860dc80c7818e281423084b1035a264c05b83eb13aa009c1638a22852f157414b4461944a12c40638a05035a264c230886920de14bc4e0856921860b4c5114461818e28140d68993075a289c1ea8371108e279c364846113ee0b9c37281610f2e14d473e81730301118625880c7140a06b44c983e7034e069429789c108c2031c15c8a048a0b15a41518199007a0b3e1f387010805031e25881ed096242bc4c98a250772158406389c1059e279c09a836d1eb61b2443088650faa1e3431f830a859f27041f084b107763d0420089ab0eea0b3c51140c78962264c1f08505077a288c1fd8355018e279c09a921b05ce27dc1bc89ab1f2a1512063c4b107c2) (ReplayFast.packedGroup 6 0x118c37ac1ad14991bc6231838d835a2a8a0e3c38d0205041e3718803237503263b18107019104ee1298763038e411437a813a8d73038400d46b780ba045a137c26f1e711a7658d80a314fd1a262568e208cbb0d6c29e45f19cf209222efc23101ca01a47e68e1e8b6b39e42da45bd8ad2451c11880e51f4e0e4408d81990166029c09381c9236e208a2dbc3b90af6494219cc4e10b1108de0d18237067116d68b587208b57038436a45778ba61a24153455b888612922abc3791ea913162b184ec897f3c2435944b185d60c92257c0e5023912b61e586570b921d1a242cebf003509de1f7872910d212841a34095a28a025437f424d832a093413b81bb0372280a13bc59304ed0f1637584be849b31bc0f241c78ec6094c2ad859b049904ee3788223038e04ea126c675049907960ca814503ca06ec5e941e5832a1c5c0a2c195000e07941e28485037606bc5e58ba114f605b486d8145170912160ca83c503ca06ec0d7845114f50f160f281950aaa0f12195c3730b6907960ca8007037606bc0dc81e5179629ec5018fa7174205b439f41e583720654003832b078a079480b89f502da211c4f2432b83720654195901714390cae1958195078a06e480b8f950af2274c3a8886b10ba0aa43c189be8657065419581b9202e286a1e2d0170e710cde3ce814d095d0cae0ca832b066e06ec4d78bd2866f0cac13b8847000e06540dd833703721adc5018b850e8a05b45d04337935e2f2a195c1bb032a0cac5fb8195078a0cdc5cb43c5800e06545f8851b04ee12c40dc86eb143e09545d8432b84ee0cac19bc84704ed0cae0ca832b066e164c5c243378a3606e40ca816d066e09543be8bae874b146c3be43378a361df450e432b800e171480b8bca84ef06ec0ca81af0e72405c53d41e5a02e16ba04ac0d10cde43848a283ef0e521ae4360869d074a09dc04a81e484ab095485580db043a09f4040839301660cac16f879484db0534375825681df0f9c1e4826d01dd0b561ae833681730b544ec4031879202e40184331858e293a0cac1bb032908361e1915883cb45ac24241cb829a16f20cac1b9041a15f40ca81e50396118c1e241cb832a079410683ef000e0cc42bb851b095a072c50591a30eae1b7425889e0895b31bc10643c598de2b120f2c593078a146c2bb8007041a07940d790171332261441b84ad23c6265a1e2c007202e031a198cc6f018d07961f7866b20de21a439483c1186242043168be4832b065410685c1035e1d241e24195841a001c0ca81e5108e079421583e30e52405c434906f0cd645ac25d85b702b200ac32e837b098907961de83e303ca10ac1de83e3035e1ca42ab9017018e26244cb85770a3612b4837866b0b060564410812d10ba0e9491a89990ece40520cac415041a0ef41f181e5041a10ac0d78557000e405c0638989132e15dc28d84ad0b06208442e9235066100c68378869097600c40ca446186da2782025c5f100950a461398732841b06ec3ad84610b5607360dc8a0c839726ec504872b141503be07785df0c9a07340e591ae81df09b41f383c91ec21f04056820d074a0ab407782908f070f2418245ab837216ac003875b08c209243c18785908e27823c1c6e30a3605b425889f108a2282a2d5c75b24da11863ad84610b55152e87b854b21b516ae1f085ab0bc306e40d7899a88c3164c23044af8dda3ee223fc0eb05bd11863ad83e108c211fc0d781b9095e12b44208996895f146c2bc85570b0612bc40f447f8eb611fc23081af037226144cc904d10b612be7ca886723761c4223fc5e108fe12b425781af132d11fe2f084610a3615e42ab8583103e219c0d781b9132e312c38885790a36155c2c1881f10ce2094333847e8bc30f844208783095e0ef4230851b07c206bc1fd899906aa3e740d287110dc6052c2588989082a3d042f0478388c2146c1f085790aae160c40f882110ce21743ce81af037221044c58999082a43644c44461800e11822dac6e30b691d6e003875b01ca3e9c8a382310722047c81091b68efb1b8c258475ba02e06bc5428007035e29f43ad87619f2a29523adc51b0eb346ec4368f870462052c25c47459ef2029c86d825501011d067d38a6c8e7f211c5c24739835e06e44c840079f2a001a1e9c37907a51cce1f28ff681cf039c904472d86e6315a179c0e70cfe0bcc158824f0d650bce33f82f28e5712b441b4721823a047c01a80ce8e271b247bd44fb88be1fa2003c4fb000e1c4c2c98711035e06e4004898523c60af44cb4717835e164c54c44fb89f6001c38981af0372164c4c844fb8e2e001c2c984fb000e06bc0dc90170012265c38cc2bd13091c5e00387130b261c460d781b9130d13ee00389af09f517860d781b90bc113ee00390ef0e2206bc0dc90170b26266c4c5898509f62662389d017000d1c46003901700111c3e31e8c068e1701ec12f470786c214522dcc3db0e463df214fc5b9053e0a746d946d580ea047a35fc6370c762c4a0e8c72724a611cc2b686b1086610d400f81d08d0b40a471046638cc6027c0508a3e8cc7443c4c3424b8496266c05189c88b733ad414d8dca86670f6433142d585aa03d4199404fa0da013a2d9c6a10d7d16661e485b88a8f0ec434244c587863dca0dfd017037d100e1f38402896b1cac26244a780b24412249c26d06a50a361b2828c85df))) (q (q (ReplayFast.packedGroup 6 0xc64046400980120f1218cc8690a8a1b741d342ed835e164c4cc41459f06093206fc3f70c49036e37186eb1755034612684b3049a03448868391028a149406f872f0afa18ac2a240d1849a051406f84f50afa03440d781bb05da151453686dd01b5051605d80df202e06bc0dd851b0efa2a1206fc31901bd038e86f824c81bf405c0d781bb01be2a0c5f1816d04aa2ea206fc1af0376093486f8a8502da1d0205dc0bb049903463b5808b01be41bc07180d1228a051433a8fb686330c6412640df81be424c02d811e8a9315245b083d7175515ae05486b8871b1bb41c642778a4209da0dfc749037d0cde2bd83368aa302345a2426f85f20232054c0a904dd153e93580048a33173c36d45158c722fda13ac0a31371013e027827489fb19c48a244b58b5e09240948e8286af0b9c1ab92228967464c04640178296005a241cf95130d092e1258a1e886309fc76b442195d21e5a199c35b05ce0cca20dd01715091066542879d14d90bb628c82ec87ef1b8c3758a76878b265c4c282bd130d0c1e1838998876b1b1415242ed86b60f120cac2ed03290e36317879c87130be41c2cf9501190d8e3748b3285534a3c30d40e78cfe039a120c6e315b5057e1208d64804300840af41459f6605120f1c1e3242a339a10fc6dd213d08661dd837b23d1065651f82d314b902360dd808d0432065480b8b3e832b087c80b8194843f405c10f4195832a2d5a10fc3f7035e295210cc08d043206e44e54219908e1c420bac5a51cdd05161f787290ad608641a3408d811a31bc0a2408d828a405c04681bb171e05d45c58c4b10d621740f28363171a0aa457f80c5043d0d8e04681bb03ca051486f821f835e29820bac1e50366051204ec09f013a2c0a0a2c08d0472051404681bb0372278412683bf1032087a0a2c08d047202340dd8175037227bc0cd814482eb06e44f04021804205d40b48dde83370efc0cd4239835e06e44c4415f9a32350c0af8d0c811b023463782388433153410c432b8dd60d8c28a88550e390aae1bd832084ef053437584fc8473023472c841504720934134c86920de1ca425d8468847309a412642198ad6106427841bf8dc6191205ec6eb13fd02360dd81af011a405c0f2857d04ee07941fb8a850af22a0c2ac852703662a04625886b10de217440382a90b06291425980bd23fe29e2046c1af0472086404681bf0555023610c8239049a15c40cf83e10e4e15e419581b9132e149c625886f100e0234259898f08da069c7ab822b057a106c3df89848657086411c81bf849a03140df4239843215f411c824c843339641c2832b043216bc28d857907c21b8c8dd886d1f0e06940a5850084330864126432b870a15f43bb924f0712002431085af237621b43c481b9132e0cac4c14389849a15f41c4831d0aa10e268dd886b10ba06e44cb899905522612046c583037202320cdc57320d207540cd4385908e0aae0dc899a84ef15c41e380e504ee0aaa0d9c1b308610cc61bd8e56863b45042148022863303948fd42698e52450211cc3c704d106ce33b846d096a08e40d9842122fd036e1f7866b20de053c055886901b60b7c8a291610d52483c09042ed85720cc2144c14f05d909de2b8828923dd0806072820084d31b5c41591ef0efd094e01a9036845f1dec908413b8d921c6c426884f1016217434040e38ed61c3204ac2750a9d011680b8044810b44f41184045808a20ac04a80451a5a31bc3bf4045a02e3e5402280e317123e9c5ad8bdd174a0d6404a83cb06fa31bc3bf8be10dca19a47778eeb0ada0212071c0e3008b02542b682ef0da604ec3288045047217b435740e381c60e3416381ad14b504ee2b686cd05dd03ee05e86590e65038e73080958632038c8cb80e30632475404a8b1b01c606b44238a4c812b038c04a91d506310256117831901c602545f08bcd1f4e2e9490683d90dca04ec04c8a7f076a094c39c813301f612ba129c0e3013229fc2af869d0f521ebc3d688670ffe1e243a7874d0a76199c0728429094a387c5e18471086614a418e871d0c62120421f848282772f845d286e517aa15ec290814d0f3a03264368f870a0102563b1813b078e03440648675012908be117878f0e2d08be42380e2845317d442486ca81c70c644d780e304521bd458d422981c608a45c481ad14cd08a611780e31f4e2e9418c822917c2094c3c78b5a84a71b941ec872314fe04d40c282e706b20ebc13485b90fc21f643d487d1066a1ce42a3814b179a1b140d2839123dd08be07181ad05721e3c52d42298ada1d8c06882770ec6094c8a282290c920762114c7630451038e0718b051f4e2c3c173920d079a15d423190f7167248c481083851669038e7d390db21ee0e2407680e3045e44f408f438987120b2c39f43899ef2029c87b90db079a408404083890da91cfe5ad82b715bd0b2e16582b915851ce653f869d0abe063a38bc1ad14b60ae4526431986321c5c80b8bdc8e6715c44214717a02e1c5a395c1610e9d1c5e7ca831916360af45ad46ff86e61bc630284ea8cab148408342ab8556191e072860b809e4192155c3c7055515fe28e860a8a4715fc81c42238c8e1954111431987e23e9c9068523176e1bc43bf8c030dca0c641c646f18de2148e1f88fa7241a0b4c58786ff0efe2ce437286f5063339c429190db0dfa0c6477746ff85a6) (ReplayFast.packedGroup 6 0xb4c57e45b594ae3a1c57945498f1e41045aa8e7916b231bc5b086031f4e2d242a4836509d515663c786470e1d06562da85590eb6065452284f714a20ecc92d814b0eb2294c1b686c90276292c8778a4307b21b9412b81610e9e365c3ec413b8af61b8c290813a832b1d5c3b0878f03291d863ac8a5307aa1d6c2da85591d2e407c5288a490aba1fa442d88671d22292c0db90ef130a290c3c7865d147d1d6e2ac875b0a2e16d43ac8a531cf214c45258a470af605b41b686e314860f9c0d2814b027629443b9876f148a293c1ea860309d516d61988f950b6a4a544c245b59f2a28fc1988a450ab23e9c0728231058e293c0d985b48eb739ec2ac433194820cc420a8a4286631564520875b0eb2294c525857b204e496c03083d90f3a21b43ed8f870f12158c19483bb04ee0c4c146815909820b94362813f064a0c8419884f08eb739e42ac47598ab2140c5228c6f0eaf06dc4c247458356164c27e470fa082407c2368ea922fe008c03345878a42161a31dc5652071145628a8af90c7a2dc228ac6390c6e2bd21b1c3630e1e18ec28a470f8e1e2fd23a0c23f21721b2c2d2863b0db51cc622f87308e7f1c342fa816d07111ce6173813524711cce4238ac48b9f0dc41b685e10b9e1b34367c8471b9d173e7d387328b67413418e862a8633123c0fa8676859716cc367869b0d463cc20f6c5cf059629a40f68b8b063206dc4f542cb835627ac0d690171715001e00382ca808b001c0224243800e090a2e9c0070ba50a9e00382a68e67001c9064719800e2b6238bc00722d11c4600391728e1b001c4fc46f5800e275a376c00715ed1ba60038b7c8db7001c51446d5800e3002369c00715491b360038a068d97001c50c46b9800e2d3a34ec00714e51a060038bac8cef001c5d24675800e2ee2338c007166919660038a9a8c9f001c5ea4649800e2fe2322c00717f518be0038bde8c57001c5e64625800e2f0a310c00717b9186e0038b048beb001c4f445e1800e2e222e7c007173116e60038b9a8b4b001c4e14583800e2c3a2bec007165915e60038b1a8aef001c59b4573800e2ada2b8c00715bd15660038a4c8aab001c53f4545800e2a9a29ec0071511149e0038a928a4b001c533451b800e265227ec0071475134e00389ac8997001c51544b3800e296a24bc00716e9124e0038b7a891f001c5ad441b800e2fca202c00715450fb60038bb6876b001c5f443af800e2f821d3c00718050e960038c048713001c5164385800e2dfa1b7c00716710d860038bea86b7001c5084335800e2e42199c00716cd0c665c5878f168e06b415c8a6922ca2c1a183c0e905bd08ae0798492837b03a4201411b8ef21f1c3bb40f1800e2f7c08d80f10a562f62078c007060e2f7c27a81bd0bbe03c20dec00717be1e3c5af811b0a2e158c861875917c5046e003901d17bd03c62c680c198de1de2026c1a721f20622006c00717be0c640268f9516be0304006800b22a609f458f80b30576282a060c00717be211c5c6831917b215a4060886902362f8c167816d1751030607880e501d608ac10e827d0792134a026d0130ad211b402680230c1a040c7d18199018211a4818404d88da15a402681bd034640c40348f4d03310c660038e7917bd0c46297906e860f001c8208bde854b0dbc1b089f085430b0c15f8a0884df0e44731424d800e0b9c83784fd02961b7440b9243066909161cd81a68473001c52d8a73154e2a9432e8a6683df132c7d641e590be073624f8244837715a4863405d80ba04820dcc00723e106be0cd8105800e45f207ec0fd020a044467c419b800e281c4e182b913ad065e08981011b99051600389e913ae28ac516853d13f103be35681ee81c7471c39a40d186b60a8205ec0070aed02ee37180bc8163001c5d9408d800e101200bc0071c36123c5f04007837606bc003808d01623e5480b819704de178411c81b90e5e005c87783a50b5d02c60468761000e0234936838914c2065c54280b101a229f487783ed14d902c6003808d071229840cb8a850af215645408d9d0ea102367ca859301760234126831901620e9400340b1832e073200bc989032e0c1c4cd40078372001a004c57505de03bc1888496800f051400480070162002407181450012001c4c6824d01a2149c3278a7d071243bc5308a6d054a0ccc00b923e800f001c0cb819a800f106c00380e3833e0932003d0db02660f3487b80e30af2065c00380ed0b8a079428d80c523de39644dd86c513c21b8c1b683af05db161c426884f10ce1f4c816874e800f0f34071808d070a031c00390ef23de0bb44f8438581c60ed40464009828a0e1400480b19332405c5414009828a0e141d390171f2a0234058898b02da002406340b1932e261c0cb81e501621c621d3c145070a2a044c6878f14aa0e9c15e8a44870b065c0cd8385083702ec50543858aaa0e121e2c16d13f50e160718e5913c20f1406390ef07090f160718e5913c20ed60b6845113e105160dc8197078a05141da83c5832e266c2c98a0c828b2f8c0a28aaa876b065c071841a870b065c2be8a0b13e21dfc73882ed8a4e0ed20cdc19b03c9065e1c28c6f032e0bb4936419788c6065a1d3c0fb0499065e0cb82ed0afa151436e83a6832f06e40d781bb049a0bb4541819714150e9e1f784c886330c742e242ed9f2a147c80b81b905da)) (q (ReplayFast.packedGroup 6 0x21a412685a504020a4c14a40e781a2132c2c9851b013217d409a90ef0e1a0b9c1ac921a81a301140cf819b0ee204ec3b38389078202642fa80e70a360c74365815104de0b9c1ec855f0e4604d41d8818501a241e43d487d110d6063c15e8739071e026c2d281cf04ce0a3a0cfc04501ce20220cdc045013217d4073851b026a0ec41e0808d033e1b2c2af90d50ada16943a180a30d8a063c3d687d50a8e4314386922709a50546877870c81cf0f340738155043a1bca073c0450b261b342318389013217d41d4836703521bd4877819b0e1a102c06886c50fa221348ee817308cd026604c80e702a201141f781b90d9e06b42a5851a82a3039c28f809881cf039c17c81f70b2605447ca867103560aec1984151813207dc80b815101ce1a842d282bd04df3e5437a41f782a2039c04c81b9229a1b3c637826e82a302648f181410e65039e04c80e702a2478c399415181321a2c1f781f702a20e543388f4105821d121cac09902a2039c34583ef0dea04ec7a082c309a505460fb80e71589051e0d586d281cf31bc04cc14702a20c740a3901701ea01ac04c811701ce0bce0d6840481cf16dc0a380e520c2405c07a806b01320bcc073875285e7051c072811d028e16dc80b80f500d6026407280450ea60fac70a867f21e60e7c1ca8bbb251a0bca2dbc147202e03d40358099035a0ae40ca41478e66164c0a38f950ce20f847a085b70e8919c60d584b28c5706ac34e45b78582051a0f4c1ab0a89051e39983e1204e3e5487781a5052a1bd40a5814709963d0442081e8828f164c28d83e1028d07a626982c30275051e1dc870d07123d0426982430e0e1f643ed885d2116051c72182b70c621b140f485a48b670c74365426f8dea0ae42d242018e2e1b3437a82bf09a501ae36680e50df61b3407290610cee045c310804503720ebc3bd85cf0dca01ac0d482f30a263bba035c04501e215540dc83af01ca418433b86e50ef60f6424782010af216cc42d886700d61d32100c04501e215840dc83af01ca418433b848f0cba05442f0406b8fe201aa0dcc1b90d9a045c0a086208373373c63786cd10d20fbc14a8f9522a606e208bc117202e3e5433841179f2a1d6c80b820118de45942db86b704021d6c8b29089202e3e543ab862b0bc2155424d83b3026a21943c6818f228e08c404d80e501520e441cd81c9022e0a3c137807b243d1ade3b18151815203948a38231073605440aa81c923b61ada3b1d0170eb63e541008c6f22ca16de3ab848f0c560ebc32785b70aa907161bb81c48eb73e5480b80450eb51b6e382875883f707ec88f43a598de0e9236ac5210655192e7148d3902d63b4a31fc3710c9517561c084b1878612c2245c567095911e66808d03087e341a120c63f0dd609021ffc3ff037d106e7658ed708f2360a208c5311f590ffe0d680de878b0c94175837e874715c40d684fc85ef175421d41919502064454e4237908e1012064c0c9179e07fc0648bcf0b2606ac54a41ffa02e04ea064c0c9036e04ea064c41b03fe06b407a80c90a562fba0ffc41b202606b454a419181ea032609d8fa702760644637841103fe053411b83f7155214842bd80c91d2108de0a6835d0dd60f3409d84f518de1bf41f8884720420df48f98e2a83230fc40608e7b09ea0fc420280450b9e1e0442382550daa07b4208837d0d920bda09dc6db027628bc1d184f714121df409d8a2f046e0f2c1e28a310db6211c7bc90db0a0a07b40c889fb02da031a11bc6db027628bc1d184f7141208dc1f380b70ef908de11b86db0746407a11bc6db027628bc1d184f714121df42b383cd21ee3de48bc8236878b0e8c36d813b1e5628ba1d1c6db027628bc29590af1412031c0d68997079a211c231850503da0f14518413b8746282439786db0ec60ffc0f683690d921af4063813b13f60df417bc6eb1dde0bdc776413b8ec61b6c35e80c707fe07b41d18a0906d20f9c24581a51462052c09d477d835a265a1ffc3a3108e0ffc4cb476387461cbc3bc848ba0de0e8c43486db0916265c2978f950171122e1d183ff835a28221d1c6db24b6164c0a589970ac20e8c0f6813506da1b241ff876d1e4228c44fd813b21de031a1ffc3a303da1b241b68593132e04d42b083ff1e4227ea1ffc3a303da1b241b68593132e04d41f086db24b643bc0638521214228c40c9834307fe0ef44e2848b0ec50e8e20a89fb0db6158c3be83a3018d1df636d83650d4228c41ec83290ac60eec2c989970772158492d902700c213d4071923109d6056436282e5024e04bc19084ed06f614c47ef4763a192286a3b0c36d02751a8636d83bb159d19c63508579058e1bb21b7c61b06de19c40b685828eb718bc16386e88eb318bc0d686d28eaf0b1c3a9c1ad09651a8615e82d3091d06fe0df80db17b516ee6378752866716ec19986a11d0e06b454747538666156416385ba8d432ca419982bd0ab116ee7d38333202e08c40a58bc90ab219a473c8b9f178216ec3a985170cb721b47c384b88c8f0d740d68a6e8b77177c2c443338b763e5419945bb8b7614f42c982c70c4916ee80b81ad0c4916d63508f268ab3405c2a4cc6f0d1e15642a48c6f0f1e16d40d6864714bd16d62a48371208231bc73c878f1f4e1bf40d685b516ca2dbc52c85bb0952211c32d45b587aa0dc4275860305a616d2323c78f1d0e) (ReplayFast.packedGroup 6 0x41c53c85030a79051e73c853c820f0fc401681071f4e0512083cc6f151e1e3c52b83290c8e0f4439783ab0a7a407473c8517150e041c3ce816d057e0cdc0a684eb0d8a21ac4368a63146e14dc1c682b90bfa21743d281f3148e1cdc8ba81dd0c6201b46b58133030505160a38b9f028a1a043c78b4b035a0ae45378e871615051e80b814593e605145cf8593035629ba0a2c1b713e502ce8af842680fb045c56240438086123c0d684b300fa051426181b701ce21a483790f90dea0724059827c828b125c021848f035a12cc364814504aa06dc37a41458d721c44173828d10aa0c4a03ec07d0087405c021407d80fa12cc0d6848e80fb010c364872f05f2164c24783691f4e1dec1c286b906fa1b9491440438dea06ac2598593036e123a00cc593002100560a2838880232b141f0804300223d9c2d240118086146c00885f5003201f42b087e90d92216c43088670faa1e24045876b071204143cb870d002a051437a810507a6055c2c380c680fb010c00c90730995010e00885f500320f8428d8841099615843f486c910b6218443387d5008616942158389028a09ba021c0430a8e1c32021c379002b12f4269401180320f8403e80432442453c3b582190dea19bc008806309a61c340fa82b70b4a051c0fe80c70a4205341958e250bfa00540af41478c9a07ac36c8d6a80230eec175837523ea0042021c415028e0eec7fd851b00321a3c0048389020a1c343cb886b10ba447c31883b90ac21cd4362887107b2051c391807d0776061402183251ad60b942d2827b0fc9010e1bd851b223e18c41dc85610e6a1b1403e83e100020acc02182730b4a395c82686cb245a12620a3c3890dea051443687db1e7e0d541ba837b0e1a134c0fa91a903ed01f603e8f3e828b46ec0fb407d80fa0e24082813300321a3c28d83750e1a090c00483d90e9e15841dc886b0f5621740c7911f013618c434382810b4901f68f1801880873d4c186841c80333e5437a8043003200c4837814b00fa0dd41bd870d09a6181436a81f680fb3cfc021c51b003200c42fa83b1026a0db402184cb0ac23d6c36488611e421e943ea878920de1c34185814b02ae073c06385210c321c7c0c184d30bfa01b41bc8264808700643b3808c803309bc28d81450e1a10542fa836d026a0ec41c481050e4600c41f0818505320f6c334875110d621b442e87891eb6132c39383c10ada051c87780c70dc6161c2bf86f109d61b141ad84d30bfa1d1c1bc81ff0032010c03e82648033052482182f10f7a0d3413386290eaa0e3c00c82fb02ee39720ffcdfb101e37fa0a3c1450e1a1054046414583ee0e2408283d90dca1d3c43687890fb60ca401884f50dfa13d41c483d90dca0ca439f8365062646a4146814d07761bc427582e503e61b1426985fd06f6098c715913d064101662b48f4b033239b402c903081cf41bc0308868802f13f416084b2801300c40a381450012011456280450d9a005c3628345008a1c341e8835d048601141a2838901ce04162bd81f681cf011484e85210a52031c184835a802f01141e685751ce2107c17791ef0d5240940d74009828a051c0188dcf001207fc082804501ce005c8cd820105a208e41d7420180420dba073c0450e65005e2f082d10c35002600b80e70012436a073c651008a080407386790736152a00bc045036e19dc00b823982da093211bc055104e05020ffc67705a2160a0a2c1470c5e07fc0a2421d80fe208a0ffc147074a19d4010864502da16e44238758828f00c40ff8771028d07fe74181478b26051c80b84ca83ef0084063403183fe00c424981f70f1e04ea018c23704720fb41498621052a008410e823900620bca14ac621057215da149c3a702da0084324424d8042092211bc1ed03fe18840d6823683ff07dc0ff42399f4e08760fb813a812f025c08141f7835606dc20285930c4107a61e0919e810305b433b407980f201f404082df09090766366856f1b9d074612c861c8373008c7d741b38006067e34a85b4833b058c684419b8b3e362a0bcc1752135055633381fa82a3159c0224145836e132a0a0c5e50ff103fe4e781ad130d03462958020813339e4010406b8ac63ec2010c0a103a202842b784c30b2601ac07a8099085216542398435093e1274040906101a21c041be81a10ef600841c88e6d033903e619a86c9076903460508593098615bc03584290b2a11cc358809902ae05541be80810392454c06883ef099207649378179084903462e780f50ef63b7c0688dc301fe03e46a18e6d1b0903460798104814343bc050814102a205148f180a1063a0344844872f01320a6411c4145814201ac20282c902833e5425940e78aa20b142f040a1835601aa04fc09f01420652068c06b01a2039c8778147028203cc0a281519b9e01aa0a2c06b054e1d9c1f081ab0c5619c40f481a5080a0f5c372814b20f2403c12b414181a201ac81388690ba5039e035809903561492068c06b035603442aa89af0da503460db806b81a2039c80b86db01ce1c140a080e7202e01ac08b81ad080a06cc293414181ce405c03580e520c202640688145028206b4382855d1f2a08e20a2c117035a1bec20240e781ce1b340a2813b1f2a0b1c37a41458b6602642fa80e70d9a034426581ad0a360d9c2ae87e910b61f5c7ca90ef0dea051438682b907de)))) (q (q (q (ReplayFast.packedGroup 6 0xdcc30e81f300e234f213dc761139509be3e5819484cf0f6437f42538b963882126ce9107061cd20c8c1ef0275012e025875e82a309340a889a50322273a0a8c15105922af2126cae102a204ea0cdc19b20e100b6222802c848f111c0164245895600b2121c529005908e625b802c84671104016422f887e00b210cc40f00590806225802c83ff147401641fd889e00b20fcc44d005907de224802c83e7181c01641ef8c0600b20e6c6310e8102f62c980bc82871aac342404d828601320dec21b054906be0de840c801b164c006419185820a820a0c11504a5015602a814082cf152408b4027804e01120a2c0f1141504c62ac8116802b00542c04111887a00b2021c0430aa1001e00386ed057e15ca07ec77f0ef61a3c0a2406f8d4e2a02014c06f005900968bb837c8003009407e80010bb217ec0148111023e0042088c00103de158c22a8588804b00040888285004a091c00085d90bf600a40f7845502f9044600081ef08aa009412385d90bf600a4272817c81fb00040f78455004a091c2ec85fb005206bc0c88111026203f2088c191000207bc22a8025048e17642fd80290c9604440b34131826205f20c8c00103de11542ec85fb005206420d7c0010bb217ec01491d0832305fc94041858bda05260e68438813b02740a4416b86e211820a8c2d705b60b045ae40fb80f601d400d40b582d608cc3688e2e810b19cc244401f803e02d4257407f895200b2029c47b1c7d007e072801e809f133c843401f808a0f2c027843b035e007c1229218803f06bc0c2804f01f602a42d5801b02a20f2c08f807f010a00b410d8045087642bc7438e1b01ea1c9c7d381a3034e0df4339812f2292154c0298471003e176c0fb81f903221a8c0f941f99bea10fc6f941f79b7a3f0c7514085808a386c0a884ad010906460f681351cf206420f9c15107963e3476b869f0d2a3b543448ed8835f01141e5804f0dae10ea0c2c04502a20f2c0278339087502162f68616809f01140a8858d030a15ac04280451c36195c07d81510e4e1d9439d84f10a9a013a0c2c08501f605440c2873b031f131c2784147805a215c0a34185a1a20112042c1851f4e0214411418581f6011422c873b1cf5013e187804e81f70f2c02280fb20823e2417b84268303002c007832c802b05442b3801482e702ec06341458e5e0022095c0b1045d04161b9863e80e301c401640818bc2193c04083ae81f314942aa85450d3a0d5c32c40ed883635fc23b8d8081cf1cbc3478451001100563978011002a002434780e7017a373a073c72f0012164c7ca8671058646b43a24015802a43dc20a8ac4802b0f9c0d3847f0349004600a884700210066280853909fd005609580f90996004400a855d018a1b2a00ac12b01f2132c2fa86c90022454c2b780190d9a469442d88670f6216640738389002a0f5474886f501da092207cc12b0032004436685f5075203e438681730712102c12181050d8a05120b9c463002103e609580190d9a17d4008836721de031c07c874907aa102c36281618af61b8c290909c82573e5400c81ae81f3118c1c440a189e21244892402d8256058407c862501422f240b98769178a16ec016417381f20584312858f02c203e40508bc9228a41bc28686250b1a3e4c2ef914316aa28041648bc482af133435d40a182c204ac050802c828b0f64395410786da1484371857b05d902860b080f901422f047d3814507b203d44a086250256041c2dd878f02ae2d5481f8bc7077215847ee814d1d22488c07184eb071a21ac17486c703ea07e442e8609223e20bc418860f0f9e18d4171416182c204ac08381ab202e0d6a0b0d01702c2140c0c741618256041c85781ab142a02842d7925b029605840b9885b10ce1e7420a814482e704ac08381ab215e28542b18db10276447c318849b0e1e283a050c12b1cf20282095c59301f2189409580f902e606042c98bbf178a0e845e48f95207e00345aa855d0b7a280415d8b150bae051432e88471705060607c85930c4905ce2c980f902e603e434782c902ad05ce7ca8b5481f303e40b983a103020fc40b9886901f200b41888f50830331bc0b9c173035a041a0b9c0f903021e3c32981730309060607c85bd030206160c28a16830303e40b9903f036e2744163813a81f307dc0228fa7028a03e4637836082e703e40a283e721de0fc44238255049206940a581b7142a05863b089e281f303e41f8802d01f2211c0f940f981f207f43c781ad020e3a1c0b08b6b05722c9a0b0c3a90dca0d7c1ea86c902c21e5c29a818102e63c8207cc6e506be0ca43a483f10ef606b4083884706fa03e491441fd835a041c4238e870f1e2d0415c8b0083e707dc0f981b713c507de0db835a83e70fc40b685f083d742bc02241cf87260e4483b418f86c2063c08381ad03562f2450b833315762fb20c7c361030a164c50b8bc90f1e3a1c5b682b9165106160db85931791057e1e6850482af2f142dd8a008293262404f8a64813b0274893414788f2051c701844d1c09051e22384411c0d041e29e8107151a051c857802c828f041c546853d0b7640fc5454107820e29e429e81470a062a3a0a3c10714f20f8429e814914c6051c54381570776100420a8f410eea051451b8a8b07b21bc20abc3bb06aa0fea0a4c149151e041c53c925b0296051c3b08a868293) (ReplayFast.packedGroup 6 0x407401840338062086c002863b019202d40f682ff05fa3bdc705803308fa09fc1fa87b71b261f3c01e82e301ea065c0868f451aa903060f680b5802a138c7a08778806700cc89a84311b5209fc78f4051a04e21a4818843b0ef1004e02880c100ae09642e585e300263514701815d1c5d004e02885e30182145c02b85c70c26166c05a801303960574704401380ae01442f180b50b9a09642e581b1000a184c2d8821b08a61eec7d58029082e03cc0098010816b014406085cd00ae09642e581b1000a171c2e4821b1aa235546818d1108a609fc18181250f72076c3d180f3002604e40d5801080a3173402b82590b9606c4002824f0b8e1844309859f0b62086c05a80511aa2114c3dd8fab082e03cc009803100221a546a984a303c9014605a802d1d5e3c3422987b3104e014478784a31b8e06d439283290bce3c448068152816b3bc47798d451d5a114c13f87b3104e014477a84a31b8a1c942f38ef901ae02d2060c4db0b96171c81c86130046178c02b82590b96093c2e386110c2608b407b829f0562047c06081e502aa04ec34a8ef482ab0964309811f03ca004400989d281ef1274081401381e6184c12c8057002611d42e585c70b921c9c203843b0ace122c1c880cd250a00b462685e3045a0682009c5630c2603cc0bf86110366184c30880f302fe061423a824f04b2015c2e685cb0b8e172430886130bfa004c370854f01ee02e411f89c7032a04ec0aa82b08367008c22190870a1e08b4288832f08121de20c2c569004606cc03281850b1106ce2b4858d10d21de20bfc25900ae172c2e486110c260dec0bf86e10b2606ca0f2c029054906ce23a80138026116442b417f88ea17342e585c70b92164c066854f250a00a40e689c704c226da0b2c78306f903ce12c8822818338e40b18d508123090c36484fa80af172c2e385c90c22184c2cd8023012200c406080c9048a04ec02b811108ee08cc07982591aba35b42c2811f0b560612079c031048a04ec23b80f30263116408740f3846604440118d5d1ada096c2c281e5023d015e04886110c26030406482450062008c2e685cb0b8e172410d813104b20944121817f021e015c76380f30e12144c78040578bc614240b28ecb1da23a747298e270b0a09fc02b8693219e3b320b2c1650e1238da0bfcecf02fe059477f85e31c6904c630986110122030406482450276047c30986110b92172c048803108b2110a060c5cb0c22024406080308123172c2e391ed03660244309807f0526009c15e8130852702442e685c70525009e0138b168367405c048414189c63d02048c0910e5e184c03f82390b96171c2e4801102820ab416d85af0ac6425c2e386110b3a166c2cf8a1f0df21b8c00181cd077a13bc34681b285b7116400842ad80fe08e400882ad05b50b160d68990855b3e5416389d28283184c11c80110b9603062e3863a8123184c03f82390b96171c2e480c101220044023863b1439024680b80c0811718442ce859b00f609641288141019e022c04880930eda12943468495055903063098239058a184c03f82390b96171c06082db0c7628742b384ad05bf0b4c4df42db8c76280a060c5c70b9618ec309807f04721724060885920a205140d68a968183184406085c70b920c8c21d42d7878a0e02168ccf308f63422166c2d1059a08cc1178d3c85a33b1469c82471da90b3669b81f91d910b0e78a82331ac10ae611782471aa10abe0ca863d14f5079e0f386bf175e18e458641e38466080477e41b1800a40bc0198d4481db06c432040538836014c076419d833a05bc0ad8d14833b06746ee404b80961d72059c45509be02cc21c41cb9e1a391c71c415382a63c0c78982331abd054e0a98efb0402352a0a9c111005a356207cc3e503c60aba079ce3102ca3b1a03ec3010961010e02186e8808b3e9c562401783961a740a9819501e6005c2aa80450da60eb403e8f9518de451c1188031004212cc2a283910736052c4118dd70cb20afc07c913d211213f40ee80e30d8a348a0e5cfa701e5054e00b85551f2a0ae425940f3958a005e1618525002e147c3698f95096603cc34e86c902a6072a161c01707c63e5425983bb1e8242c427e82c30061005e079869d06ca0f842a280f30d3a005c7a0852505ce00848528658802f405c00b8010856b405c00841cb804219620a9c6eb0396215414640f381e613f40a9854504e601143c790ef0da6105425986590a4a0dac0d442a18ec2056c0834273802203cc00b41a98d92195200bc4fd05b6005c1508f9d0061054e0799017002213f416d8017244200c2079c0210cb20de416684b301e606a41028f431b3e0d4c0a9814f056a0ac436e852504e6006c2a2866709d215ec2fe874b10da14841b69288859b0de480b801107ba3d9c15d8194858b045c008422d80ca0612111c7650aca4544111852304590b061938306854f00440db8ac503b21ec2089c1a502961d82084c10506fe042408982b31b02129c15342b3821a044c69c42a7820236e2152c101022633ea150c195059a13f214cc6c10df10a5654082c914a906c637586e31779037e0df81b101bd094e832825322950a4e8a4914682cf17fc373871c804f009c0db89be804f15f41b8816701920a141db8b3307aa009c4238e7916622c0c59586c902c10a160d6819482cf0fc416381668503)) (q (ReplayFast.packedGroup 6 0x409c92d80610096158c27a80e302b21b14263813f1a3a13b420884f0809b02fc4f2804d07ce0302026c04d143a004405b82c4809b0fc40648249017e279405a8a1f009a27d41f38112819302fc4f290ef018301344fa40bf835a211c4c8404d816a287c00881ad132205b42b480c7098614ac026839104d60a8a026c5690b7e069c02691fd1e9502d60d6801113220e84837813b10d214bc16f40ad8e06496a04ec041024101ce37189b280a70db43648521002201cc501855d0fd221843c4828d00a61c6a039c36d0d9201cc5068161015a1d82039d0950021014e2c386dd13e228343b49150808f0044023804b9cf2031a023c0531376011c4db83bb09ea004403983e30eda374c813862d0095022e2d380130c3901ce4e480730276014c4dd83e1008e26dc7a08415133a099c4dc40738022158c0298db11375014e1428053108e26da029c053138e0044142807300f2057c4dc40538752014a03cc3d104d901ce14283a90fb621b47f689c908c6271c029c04713760da400886c900a601e44e485690a4241bc1d083ef029604ec0d3866b011626e40a7809d109e217485b82c7137e26d40578072813b004438f866503dd022e1e886eb051a215412b4079808e0a144dd40538d92011c4dd836907aa0582023c011008e42bc4e3404786da1484023801100a6272427c8193043e0652029c3b306da148408390a104dd011e00886c50d92011c4e3401d832a004403c824b0116014c00e809c8117065404589b7082a02760d689ba811701e412581950a4200441b681ad0d9226ec041c21f032501e60ca8011035a26ec20a809d24b642bc0a5876100a5016e13a898a80a728744cc80a3138d011602d80528087010c80b808b0021010e7ca8079008a211c05a834500860954008808305761e0c2bc4083808a095404140b5808a095405a4079817e004403c808b8b2606ac139407980f202fc00881b7075d01e605f80111b9e02fc00885d301ce032403c8243108e178405f877b0c5e1b2487782490a661b8c79781791e5901e604588470bc2030405f80d90ef618bc36480e900f235bc01081791ae20922074c0bf0182173c07583e720c209240d4848f040a432a06cc0bf0022039c2e9408b908e02fc00885d301ce02fc2f0862f01161b2401082490ec2057408340c9817e020a060c0bf0022001c6e740bfa02e095402240b5817a0042056c3cf2355027e75c80131c41000e0e6866100050236217801081170ea41d9862e80e703a413e4007800e01cc2c98f95156102061c082cc800f001c2b483230a0a0a8c0cc8823094e042c0d14007810201cc7ca8006810706dc008408180e6164c7ca85710af20adc24740738b260f24039916500220a9c0db80bf015a020c040859310d241bc0ec852c8103008420180808107164c39940739f3e02b405f83c90ad206640c483ef018a164c10a85051d0e042403989a3135226944cf89b3058e04ec70d89b10aba197442389a080e70f24282859302123e7c05680bf0ad206640c483ef042a3a1c041807313e20afc4e640838d6a2832039ce87079214142c98109037a085403985c5029a0e340fa809f139d01ce74383c90a0a164c08481bd1f3e15a40cc8073015a02fc10a81c903460844046808301160dfc69586e50bd63502046c109037a273c04585f881073a1c1e485050b2604240de82150106084c7cf80ad017e15a40cc818907de0e6c1cc8073057e27344ee808b011a0dfc6958225055203ba04fc16d108e04da046c5690b2610b41bf86fd02e63502045c56902c601c4113842d071a1712041c3c90a0a164c743810902a20b6409d4073894e11940d14057835606dc53d40538ac6020c25d852b0dbd00f62b2846e804f08e412280c88027004c0138e7a8027173402b8027002617243088edf0b9e0ff4046403380be1e6a013c0270c261682013c0d90b8e015c013859b0c26004c76b85cb0b923c7c38a81311aa205a40e540278026015c2e685cb0b8e17243088033018218ec05a8391007a1de400a84070916009c8a380cc804f00142a7802700a601cc17f8aff228e0b744db40739dee01cc6c9403d816a171c2e586110b92015c060863b0b9a004c02383bf077a0eec01e808b01e6153c07b81cd013e2cc43648fe681ef022c30885c70b9a004c30980570182172c2e4863b008e02d41dd803d000a00cc73280f6811718442e385cd0026184c02b80c10b96172431d8047016a0eec01e83bd077e001401980cd0116421407bc1430d2a03da05ac5c70b9a004c30880c10b9210ec3bc8ce1016a172c31d8363006616742cd83fb246e125430f81e70dca067a05ac6110b8e17243098057018210ec3bc85cb0c76004c2e6859b016a03cc066808b19e23fec91b86a4816b171c2e4861100ae030421d85cb0c760d8c3bc85cd000a00cc009859d0b360a0c05a83fb007a0f7c24a80f70cd2145457d40f79e4a0bfc76c40f38ef200146c98d8105fe050401e40c18b92171c06040d98b8e172430880c18eee07a43bf407388fa0a0c013403d8ef216440394033802617342e385c90c2200cc06086110062184c00980570b9a172c2e385c9007a001431d8edb1d8a0324107821900a6036469c85e302c638a206cc21b04a2036474f8db902020a6c26a403d8c2200f2019c6130c2217242e385cb0b9a015c0098032807b) (ReplayFast.packedGroup 6 0x39408f84a5023a024c01a800f00d2033c08f805f094a047404980350036021c036807703ba078403e850b05ea08ea03ec43902ea025203bd149034d01b608f811d006a017c25280930036049c118406981ca047c02f84a5023a024c01a801b1bca04f405f811b1c8a0662024c4c7210d003e0078f89004a021408980bf0046391c28580691f9a080c39d8037031e0254075801a801f00940428113001e038c1018e46801f00940428113001e02c4723400f8016021408980bf0046003c01bc50b1e9a1344843400f806e002c0128085022602fc01180770092003c03682cd0a1605c40a3406d8046044c05f8085004a00dc03b80430092003c036848d23a20642024d0db0d061982007c00f00fa0124005800f1c8e142c8f9834106760f9c0bb40498092174426e84cd01a2154c25d8627067e197c12f85d480fb0334143828b1c8e142c8f9820b041a0e0203bc0850bc6044a02ec99b035a283201cc1711a0500de0128085006a00e401b85c71ede065488880130bde0744101873d051e085c0224037806a00dc81d800b004a02140898e470a163f3405885fb1f2a010c07f805d03de04ec0d5806e80db381c0b88ed480bb3ac414e8f16805f2a143b08a60804b021408980bf0046142c03480251f12133400790872159009608980bf010a01a40778e472216142c0a482791cee03a4073868f0296145c011802501ea02a40c0805d20b2006c036821b0246049c097818f210e1b1428c82f9032e0c5c0e2835500ee00bc1ff807d14fa2a7c14b8a9080fb06b484f80f0805f01f400c88150f4e060c01781d30f6e1ee43e787a305c606b409c407d87ee06b406d4025822602fc042806901de391c885850b029217ec06b86a901d21ab4073812900fa00920a4c683027a18ca012c1d7004a01fc12e8d2b048101f62858e470bf6442c03480230d8603fc1f3814f034e08d4843804f09a201f404484e9038a0d540a48161035a014e0a2805313c105864c4899b035226620a4c1b70356298454281a9150501f60a3923d02e20b3403e838081c3260c0d689a4810b08c40424097a076025c13e405d823e03848438149098e01748854085810a068407780e90d5a039c08980bf004606c40d181b300ca071c0b041b181a206c20d9c1a3086605220d8c16120761a0c909910b087105860d181a507220e6c1f386fd01be01fc0448f4503be442c0a440858342039c08984df02c21a5c26e81a503620f9c6918084836335dc0d241a1822602fc01181a1040602c42fb843708661cf402181a3034a421c1f380e3021202fc0d884d101be38ec0ad8e0c8363071c0cc41a1822602fc01181a3029301940a4405780ae012a07fc0ff035606dc52a419fa51606b40db899a832f0f0c11e8087234e006a0cac6ad0162004a0c9c0f30dbd06360878443023d045e3bc811681bf037c0b9418b816a3d7a0c3c5ed002505fe261817e8003098c000826480131854004403d807a0022059c0b3001101460288008808b0114004418584a600220bfcdab001105e6111800882db1314004406b80d6002202cc059001105a6857800882c31044004415f8bba00220aac1bb0011054e2ab800882a310b400440d381a600220a1c4130011050622b8008827f13dc00441378b2e002209ad03f001104c673d80088257116c0044125a192002208bc45d00110456400800882274074004410da2960022085cdb10011042686e8008820f430c00441018d7a002207ed013001103de820800881e7158c00440ef8ede0022074c7690011039e3ba800881c71dcc00440d98eda0022064c58b001103062c48008817f161400440bd8ad2002205bc567001102d62b2800881630d0400f8202815b080479440a3a03e0022048c0090046407c3068fa5022a3f34832407f80fe02446ab822f1ac5024612382331e3101fe7838d4903f23be2031c5310011016e2c680088087009c02d804a80271874009861680430eec19240178d92117c7f0401190ae002c83a40098042010c04886fd016201fc07e80090a662f9c79740098012005c10e8010806321b47c38018802f01fc00383a3000e005c0d6804306fe1c6400380170012004408b80311f2a0c64056806301fa12fc05140639f2a018c4348d2b16c600e408a81871af606346f840ad808600240088f9506321c641bf84f318de028e07e8eaa813b00ec04e4091801231bc008407f856a002600481ab002d00262c98dcf0b9e01fc347804300121cbc367837d004204ac33d916110d2010c010916f0b5215bc24f82e080ff06ac05e801680b701fc013813a809b0134001813b0316016c846801080b700443ba8749009605cc37e8091062a033402d8d9a8123031c2bd801108420c54023404d8022000c09d87750096062c18a90ef015a011c06680a307f2031a001c3b9009642dc42d88670006024441280c68007012c1dc90b710b6219c34787490cce19a40268091018e05cc37e879d00063e5c4e640919cf20042026c66921de0132041c36d01210136063841524b63e540a5827a809702d44fa90ef018e012c4f28011009a280c92d814b215e28742c9899106da1b243b085210106287a05ac04b13ca0d64173804d1406164c4c88135002242bc90d8a1c809700440268a030776012c5678a1e809701345018011082a27d41dd90af143a164c4c885610772))) (q (q (ReplayFast.packedGroup 6 0x3cc0608031002a01a437e805f00c6211c1be8e2b0bc60114000807e8063005409a85af00d214844cd80311fd9019604c8015026a01942d78521029a1bac00c8f8710da1e740348a0c80cb01a4032406b89823eba032c0f7002a04d404c85af029a148403281ab06ca0ca40148019102a3e1c40587a710da21340c181330f3a10645f18155171e1b241464065865202640df405587760aaa024c5f7053100f6007800a806b0cf44f7401f802a0344014824303de00f40c38d5a802b03dc089805f002a04c403d8075017e008c03280fb098e01540248faf013206340358351006a007c036872080cb00540988023022602fc06e847300aa129200ac11f00ca04840118015016a0124055401580e2047c2518113002a03cc02d800f00ed01c604c818c80db3de41e680a71fe101a6074813080cf1b243f484d70b0d017e002811280b3086c05a8051800a0302026c59314d606ac80b89ec808302dc060403f8d920ecc15040338066016201ec0d1032500e603180a2806f018c060402d86a2080c012c05f00da39b47ed402188060b3c01e401d8112017c087885f04b90046008802c800f0bac42f90052399001603185a1000e034401280630052008403e8089003a0014031807d011203cc085861d01ae01fa012c063000e00a4010800500fa02240688025108e0e04396803f03363502012c007036e06ac0318029004201f404480d1146a00741b981f30bc60102003c02501a201f40638063000e00dc0bd816300e202044c18169136201343b081431342064427583d9082a268a01bc0d100fa0084031808901e600e4033801d00d2409c0288061183200da034c06300fa02240688069033601041b9827080d301f403180890bc6358a00ed25b0039019e01c84d100420014031807d011203cc03481a503460e74843403980420014031807d01120344033803900d200760d283e706fe041400e406980c6035c2fe807e8073018c03e808901a200e40ad817100d2066c2f18d1680d3010468940678042018c03e808901a2496c0288057032200e40b8804080af03cc085405180c603cc085861c8083358c69e83430df90096010806300fa022406880f3136601c40f98007133606b4506816914661584085861d004a1bf46b1403980c601f404480d11a0e066c6854021800e01f401080d1018e01040d680390dc62832020c6e3133500e603e802101a2031c03180f30dc605a40638073017602245198561021600960f9828106ea020c4f7402180fa034425a86e300c6034403e802503e606dc0d58021000e018c03e808901e62a14085861d155208e46a74025804a1b8c0d58007147900962e281ab1471008601480c700e201ca002c0630262008c266800500fa0224068802101ce03a426f8423031601a4040840306fe041406f801d8dfa3502002c1310042039c031802300fa137c2668041010201f426684df00c6008c0208051099a03cc0318131004601f401c804b09be0224010802500163eb407384dd000a0b4423d8171210e33d481882d6800b00e403e84cd09be04c403180230082022401080d1004a002c7d680e702521374002802d19ee0e041bf82830962007201cc07d099a137c09880630046010401080e70072091402b404181e640ec34185530082479a028c04100cd00e6031807d01120084098802500163eb407780e709be1374016838106fe211c25880848043018c098802309be133426e807d01120344079861d010e3eb4021800f000a00e40168d4f1aaa340c0c881ab036e0c0c0ad85531a22001c028806109420cec33e8a81004207b201cc61d0052064401c4087899a018c0dc4067899a03cc2a9806720b902160db81ab055e2a0a040c0710052038203ec06301ca047c052811c80ef1abc01a406b80da3f34035800f0d5d01ae0878fcd0d65015602f86931f9900e60b78e06805b00e469c401182de05ec6fa400b8022002c15c82c28023002c02a8011005a35440888d5d017e35b2016c00b00aa004401682331e1a02fc7914055983608cc65e40118182178c11681a2801701f40058055002202d4236806b021a02047d8809f0ab501ae30691ec802301f4008805599a632bc2e5831e802300440058ef303c601f478285e300ed0046005807d00aa01ac00880f31e2a154c10084cd1e5101567d6800b00fa127c24e809910be004478a822104023ca426e84df1d1637547988ebb1e66384402a8f490b8502060568f14801701f46a38d610b96020421380f30016215c06880c08103306c2368faf099a4804221818480fb01f46a380811aba07dc6a84081810e306c2fe860d10be34c460d8fad09be34941108d0901e6137426690871ad2154c67e85c3093a1ecc11b8d6680fb07e403e8071010a021c42f80811f5a137c07984dd099a38240ae81f903fa32f475980051e3e072c84385c30be637243d98f1d104e0352043c50b09be0672042c1f903fa3c32040ccbd0c1901f60fc8ef280ef38cc0b18d4680db017c048406981e61a0c81d84870195013e1ea84ea807f1cb40404015803e02dc08c811f011e005426f84d109c20194050401581a2046408f808f0212007c05b872721b6033c678809d007e10e4251885f0b36168c2fb870b026a013c0f581810cbe01fc00a82cb233e073c076403581ca047c08e805f006a01a427380b280d3) (ReplayFast.packedGroup 6 0x54010800b000e012c09d801300061574033898880270054003800b009a0db427583db1f2a276a007c5930017000400a801704920084009804b027603cc08080d102a2003c36f800b0c6e0514012816b007e43bc1be40178032004c00b8145004b0084415919501ee003a00cc001002a004c003813b02d63e544e783db09d603dc0f74017802a004c01080070096157400b80670f0a263200bc001002a001c2bd80210026012c09d83b924a23e544e7400780020054010804b002e001c01680e31466157409d863701e600c44f786c906da006401287308063017c8d68006805b005400b8007005a05a4519402d8002005400b813b0042012c01689ff0062266c24d88610f1203cc1b280c90256040428b81ef02e61c72018c015002e0084025855d000e401c04681330e2627ba016c12b0002005400b813b0042012c2ae800703de020c01a4017802a000400385ad0a3e03640108017008e08fc33081410002005401080cd009604ec6cc82bd0cc5005e08a8007802a004c5068109000e03dc1214007800200540098145027600840258017131a126c43087890aba18dc07b804303de020c0fd89e10cce001c38e86dd22c1001e00a83550d220fa437b8006802f000400a8013017a008400c804b0276051431b884713c205ac00b8025806e07ba00cc5170181004e00080150276044c06880c700c607bc012800500320b4c16380470072000400a813b05a6011c1638113000a018c00c802d002617ac2f48207231a2732016c001002a04ec16980470062044c03181ef0042010c1b8804b007a003c76a8f15035a18dc0168998807b005400080431e3500c600a80010276044c06880c700c607bc012800500320b4c16380470062005401cc9ff04562772016c3f1108e0592012c371009d006600a83f10032092406880410002005409d802505a6011a012c001002a0fc400c824901a204ec01282c7035a120a012c0010b82045a00cc3f3002a000437580210a420f441b8813b0096006429d853f0a82150c2358277101a2054405885d0fbe21343c5807906260a3438e816705d218040e1822880330054000813b004200641698047004a0534375852106e20fc4025802d0d321a6c38e884d109e06b440587fd10ba1e2c01c4019802a000409d814d0dd614841b8869f0e3a21344058018805b0054000813b00420b4c0238025029a1bac290837107e2012c01682d5035a1f643ee87d70ffa2174409884d0f161c7435180398072120429a920a80730054010809b0696067c4cc803187de034a016c14d0dd614841e8802d06261f744098018805b005400081c100420534375852106e204ec025838b05d20b9c00c880d10162174311884d0f160a3438e81670c0208a2012c14d00c90086051846d016a008439480250a0e41ba012c02107de1ca423680b5000a00b41a3402180c60054000802107e2008c09b8faf0c1a055c7ed860b08d2030c05c40218072028c00080150062009401e81250ef2283418e80c70dc61c9c010866c807b00c401e86f70e5202d434980a2807b028c018803d005b00041f48063011611b40bc87290206183426c903d22fe217c016825f04c60ddc0f8403d802a00c401280591349009602980a300c6005401e831d018e1b8c0028379004600841ee885f069201241a740218002008401281870c8617dc03f4021884613341c38020807f00040f78243030e3b8201ec0a301a2005401e8a3301c60f0409f9227000900f600080150276031c29080f703de00f44cd8561010610544f7403d8002005409d80f703de03144238047063627ba018c015006200fc02989ff06ca409c92d816907c2164c0308a33133600f40638173097645ac0ac8521213e0624096812f0d8a1b240b689ef00aa001201ec03d24b5014e06c8124807f005418e803104d2283201ec429004602d42368507014500c6018925b07c202d423680a3007a03dc011403d8a0e0d1a018c01513e203dc01180b5006244fc124403181ee008c0ff806b066d00be079927c801b03440bf400180ae005404c8069026a16bc0298001005e02f402d800d006203dc423800f0066002c01e87830cda052c3778761164218f45e9403d975600fc5c04031802a04d4029802f0226026403485af000200c45d58305072e00f2018c00d007e03dc0118030807b00f45d54031908e00f45c0402f802a0004018805300ba19b40a581130a2e026403481350b5e017c0d58a83150a00bc1bb84b91f0e21b441291bb0cce295410280f9035d01760d58a6c80a706dc018403d87ce19ac33681a7029e02bc04b4031802a000409a8031007a014c4c580bd0182041c00a89ff01a2211c2d7803f13bd014e00a8001007a015c0d689f0807b005401883e70cd606940d3814f01e6016c06080530f060c14023839701ee025c01980af009618f401e4053802a01a4029805f02a60172029c015026a017c0a990ef07ce06940a585af034e00c403680530a420ddc0af898d0ac212e44068f8710ba21b412691bb0d8a0b044e7406d802a04d487785af07ce06940a580658226145c0324031802a000409a805f13fa054c0a28031133202f406081070a2e28cc1f390ef034a16bc0a580658cb63fb2018c015026a017c00089fd02a606b40a2400180ae01940db801500ca0d7c1948135013216bc0a686eb035a)) (q (ReplayFast.packedGroup 3 0xd541b9836d06ca28d45308a6d078e1b5c17582890412485c00d802105222952000c0130016000401581ef09d60f6c09b8a54800700d400380308003000c000801e802b0054019401d802a0072013c001004e000a01cc015008900de1598002806b000414a8002806300040378002805f00547a2402d8472000a014c029000500ae00a8248804b00546ca40218592000a00cd1d10005005e00081ec802706ac001400f836e000a005c0011501001e16e8002800b00043bc400381ee002c0b48015000203cc04c80c70046002c010813b03de003c0018415204e496c1f0916b09760d1c7a0802b0a9a001401740038002) (q (ReplayFast.packedGroup 2 0xc0be8063002200b400b836d006d001600081d50032000e07b805f0002496c01c8379204e00bc01d8025001a0072000c001000603f403185a080030004001c0131f2a000a000c00101ee009c0148015000e00140984007908e0f34182867306fa34e2000c0f7024a003c0028023002600240058a850002) (ReplayFast.packedGroup 1 0x44c0318001204e008c079908701e600041f080030a9a130c1a3400380021054079800100060de40284003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29414 : (runProg 6 (evenMask 217) (s29414,get4 s29414 0) p29414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h64 h76 h79 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,Z4849,Z960,Z960⟩,⟨(R (R Z1656 u80 80) u88 88),Z5864,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 Z2639 60),(R Z7247 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z188 u76 76),Z3994,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1111 24),Z5144,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1948,Z6412,Z1948,Z1948⟩,⟨(R u103 Z2827 103),Z7547,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4367,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1323,Z5433,Z1323,Z1323⟩,⟨(R Z2214 u35 35),Z6754,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z3050 u124 124),Z7752,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z585 12),Z4730,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5587,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u16 Z2453 16),(R Z6984 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z992,Z4889,Z992,Z992⟩,⟨(R u106 Z1755 106),Z6024,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2682 49),Z7313,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z263,Z4046,Z263,Z263⟩,⟨Z1161,Z5182,Z1161,Z1161⟩,⟨(R u103 Z2019 103),Z6528,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u24 Z2856 24),Z7581,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4434,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1356,Z5463,Z1356,Z1356⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6799,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7810 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4786,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1495 93),Z5654,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z7082,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1008 24),Z5089,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1831,Z6128,Z1831,Z1831⟩,⟨Z2762,Z7491,Z2762,Z2762⟩⟩,⟨⟨Z291,Z4171,Z291,Z291⟩,⟨(R u24 Z1207 24),Z5331,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2083,(R Z6620 u104 104),Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R Z7629 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,Z4513,Z502,Z502⟩,⟨Z1395,Z5511,Z1395,Z1395⟩,⟨(R u45 Z2309 45),Z6837,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3206⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4807,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z5711,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),Z7126,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1039,Z5116,Z1039,Z1039⟩,⟨Z1858,(R Z6232 u64 64),Z1858,Z1858⟩,⟨Z2784,Z7520,Z2784,Z2784⟩⟩,⟨⟨(R u103 Z333 103),Z4310,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1226 24),Z5369,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u106 Z2178 106),Z6684,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3003 60),Z7712,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4575,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1421 12),Z5541,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2339 45),Z6869,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3263 u111 111)⟩,⟨⟨Z922,Z4827,Z922,Z922⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5746,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2579 49),Z7202,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z4855,Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5956,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2651,(R Z7267 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R Z192 u76 76),Z4006,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1139,Z5152,Z1139,Z1139⟩,⟨Z1960,Z6432,Z1960,Z1960⟩,⟨(R u103 Z2832 103),(R Z7551 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4379,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1330,Z5441,Z1330,Z1330⟩,⟨(R u99 Z2223 99),Z6759,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z3056 60),Z7761,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4755,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1475 29),Z5603,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6994,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z996 24),Z4894,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6052,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2714 113),(R Z7345 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,Z4134,Z276,Z276⟩,⟨Z1191,Z5189,Z1191,Z1191⟩,⟨Z2042,Z6543,Z2042,Z2042⟩,⟨Z2868,Z7586,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z440 65),Z4451,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6805 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7818,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4790,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1501 29),Z5661,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z7089,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩⟩,⟨⟨⟨Z87,Z3842,Z87,Z87⟩,⟨Z1018,Z5093,Z1018,Z1018⟩,⟨Z1835,Z6148,Z1835,Z1835⟩,⟨Z2771,Z7496,Z2771,Z2771⟩⟩,⟨⟨Z295,Z4186,Z295,Z295⟩,⟨(R u24 Z1211 24),Z5341,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2122 109),Z6636,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),Z7691,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4531,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1407,Z5521,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6846,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4812,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5716,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),(R Z7147 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3515⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3881,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u29 Z1044 29),Z5123,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u104 104),Z6352,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2796,Z7526,Z2796,Z2796⟩⟩,⟨⟨(R u79 Z340 79),Z4326,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1267 29),Z5386,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2183 106),(R Z6700 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3008 60),Z7727,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u12 Z573 12),Z4603,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 Z1426 60),Z5547,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2359 109),Z6875,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3298⟩,⟨⟨Z926,Z4833,Z926,Z926⟩,⟨(R u93 Z1592 93),Z5781,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),Z7209,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z4863,Z983,Z983⟩,⟨(R Z1733 u42 42),Z5988,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2667,Z7278,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),Z4015,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z5159,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1970,(R Z6448 u64 64),Z1970,Z1970⟩,⟨Z2841,Z7555,Z2841,Z2841⟩⟩,⟨⟨(R u24 Z372 24),Z4403,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1343,Z5450,Z1343,Z1343⟩,⟨(R u99 Z2230 99),(R Z6771 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u60 Z3066 60),(R Z7801 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z714,Z4759,Z714,Z714⟩,⟨(R u93 Z1484 93),Z5612,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),(R Z7012 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1000 24),Z4900,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u99 Z1800 99),Z6076,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2734,Z7355,Z2734,Z2734⟩⟩,⟨⟨Z283,Z4143,Z283,Z283⟩,⟨(R Z1197 u88 88),Z5316,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2046,Z6556,Z2046,Z2046⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7606 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z455 u77 77),Z4466,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1381,Z5479,Z1381,Z1381⟩,⟨(R u106 Z2279 106),Z6813,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3179 u64 64),Z7833,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z791 16),Z4797,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1506 29),Z5679,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,(R Z7094 u64 64),Z2522,Z2522⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z5100,Z1025,Z1025⟩,⟨(R Z1840 u35 35),Z6180,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2775,(R Z7500 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z299,Z4262,Z299,Z299⟩,⟨(R u24 Z1215 24),Z5351,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u106 Z2166 106),(R Z6652 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2982 106),(R Z7696 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4539,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1411,Z5528,Z1411,Z1411⟩,⟨(R u109 Z2325 109),(R Z6858 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z894,Z4816,Z894,Z894⟩,⟨(R u29 Z1554 29),Z5723,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),Z7155,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3886,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1077 93),Z5132,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6376,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2816 103),(R Z7539 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4334,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1292 93),Z5420,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2187 106),Z6713,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3038,(R Z7741 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4687,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5555,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2363 109),(R Z6883 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3305⟩,⟨⟨Z934,Z4838,Z934,Z934⟩,⟨Z1606,Z5806,Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z7216,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z4871,Z988,Z988⟩,⟨(R u106 Z1749 106),Z6008,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2676 u124 124),Z7307,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),Z4031,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1148,Z5164,Z1148,Z1148⟩,⟨Z1975,Z6512,Z1975,Z1975⟩,⟨(R u24 Z2847 24),(R Z7565 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4419,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1349,Z5458,Z1349,Z1349⟩,⟨(R u60 Z2248 60),(R Z6778 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7806 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4766,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),Z5643,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R Z7030 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,Z5082,Z1004,Z1004⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6092,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2749,(R Z7372 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z287,Z4151,Z287,Z287⟩,⟨(R u24 Z1203 24),Z5323,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2053 u39 39),(R Z6604 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2921 113),Z7616,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4494,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1385,Z5502,Z1385,Z1385⟩,⟨(R u45 Z2302 45),(R Z6831 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3183,Z7844,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4801,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u29 Z1510 29),Z5700,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2526 49),(R Z7120 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,Z5109,Z1035,Z1035⟩,⟨(R u99 Z1848 99),Z6212,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2780,Z7516,Z2780,Z2780⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4278,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u24 Z1219 24),Z5358,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u106 Z2174 106),Z6668,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2992 106),(R Z7708 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4551,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1416 12),Z5536,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2332 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3258 u111 111)⟩,⟨⟨Z907,Z4822,Z907,Z907⟩,⟨(R u29 Z1566 29),Z5741,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2558 113),(R Z7169 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3574⟩⟩,⟨⟨⟨Z177,Z3985,Z177,Z177⟩,⟨Z1095,Z5138,Z1095,Z1095⟩,⟨Z1937,Z6392,Z1937,Z1937⟩,⟨Z2820,(R Z7543 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z357,Z4351,Z357,Z357⟩,⟨Z1307,Z5427,Z1307,Z1307⟩,⟨(R Z2210 u35 35),Z6737,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3046 u124 124),(R Z7746 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z581 12),Z4706,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1444,Z5576,Z1444,Z1444⟩,⟨(R u45 Z2385 45),Z6956,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3312 u124 124)⟩,⟨⟨Z954,Z4844,Z954,Z954⟩,⟨Z1645,Z5853,Z1645,Z1645⟩,⟨(R u113 Z2616 113),Z7243,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z962,Z4850,Z962,Z962⟩,⟨(R (R Z1657 u80 80) u88 88),Z5865,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u60 Z2645 60),(R Z7249 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z189 u76 76),Z3995,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,Z5146,Z1114,Z1114⟩,⟨Z1949,(R Z6420 u104 104),Z1949,Z1949⟩,⟨(R u103 Z2829 103),Z7548,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z362 16),Z4370,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1327,Z5434,Z1327,Z1327⟩,⟨(R Z2215 u35 35),(R Z6756 u104 104),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3051,(R Z7753 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z589 12),Z4752,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u29 Z1468 29),Z5598,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2456 u64 64),Z6987,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,Z4890,Z993,Z993⟩,⟨(R u106 Z1756 106),(R Z6028 u64 64),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2705,Z7318,Z2705,Z2705⟩⟩,⟨⟨Z267,Z4047,Z267,Z267⟩,⟨Z1167,Z5183,Z1167,Z1167⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6532 u64 64),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u24 Z2859 24),Z7582,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z406,Z4446,Z406,Z406⟩,⟨Z1357,Z5464,Z1357,Z1357⟩,⟨(R u60 Z2259 60),Z6800,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7811 u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4787,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1497 93),Z5657,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),Z7085,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,Z5090,Z1009,Z1009⟩,⟨Z1832,Z6132,Z1832,Z1832⟩,⟨Z2763,(R Z7493 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z292,Z4174,Z292,Z292⟩,⟨(R u24 Z1208 24),Z5335,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6624 u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2942,(R Z7631 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z503 106),Z4515,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1396,Z5512,Z1396,Z1396⟩,⟨(R u45 Z2310 45),(R Z6838 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3207⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4808,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),Z5712,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),(R Z7127 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u88 88),Z5117,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1859,Z6256,Z1859,Z1859⟩,⟨Z2785,(R Z7521 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u79 Z334 79),Z4314,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1227 24),Z5373,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u106 Z2179 106),(R Z6688 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3005 60),Z7716,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4583,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u60 Z1422 60),Z5542,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6872,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3292⟩,⟨⟨Z923,Z4828,Z923,Z923⟩,⟨(R u93 Z1583 93),Z5752,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2586 49),Z7204,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z4857,Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5960,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,(R Z7269 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R Z193 u76 76),Z4007,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1140,Z5153,Z1140,Z1140⟩,⟨Z1967,Z6436,Z1967,Z1967⟩,⟨(R u103 Z2833 103),Z7552,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u24 Z369 24),Z4382,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1333,Z5444,Z1333,Z1333⟩,⟨(R u99 Z2224 99),Z6762,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z3060 60),(R Z7797 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z671,Z4756,Z671,Z671⟩,⟨(R u29 Z1477 29),Z5604,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7009 u104 104),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,Z4896,Z997,Z997⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6060,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2719 113),Z7351,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z4135,Z277,Z277⟩,⟨Z1193,Z5192,Z1193,Z1193⟩,⟨Z2043,Z6544,Z2043,Z2043⟩,⟨Z2871,(R Z7587 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z4454,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z5475,Z1368,Z1368⟩,⟨(R u106 Z2269 106),Z6807,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7825,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4793,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u29 Z1503 29),Z5662,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2517 113),Z7091,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3452⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1019,Z5096,Z1019,Z1019⟩,⟨Z1836,Z6152,Z1836,Z1836⟩,⟨Z2772,Z7497,Z2772,Z2772⟩⟩,⟨⟨Z296,Z4187,Z296,Z296⟩,⟨(R u24 Z1212 24),Z5342,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),Z6640,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2971 u42 42),Z7692,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨Z1408,Z5522,Z1408,Z1408⟩,⟨(R u109 Z2316 109),(R Z6847 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4813,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5719,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),(R Z7148 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3882,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u29 Z1057 29),Z5125,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1879 45),Z6360,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2810 u39 39),Z7528,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4327,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u93 Z1281 93),Z5389,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2184 106),Z6704,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3009 60),(R Z7729 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z574 12),Z4614,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u60 Z1428 60),Z5549,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6876,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3299⟩,⟨⟨Z927,Z4834,Z927,Z927⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5782,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2603 113),Z7210,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z4864,Z984,Z984⟩,⟨Z1735,Z5992,Z1735,Z1735⟩,⟨Z2670,Z7284,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z227 65),Z4026,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z5160,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1971 u104 104),Z6496,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2843,(R Z7556 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4406,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1344,Z5452,Z1344,Z1344⟩,⟨(R u99 Z2235 99),Z6773,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u60 Z3067 60),(R (R Z7802 u64 64) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z715,Z4762,Z715,Z715⟩,⟨(R u93 Z1485 93),Z5621,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),(R Z7013 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1001 24),Z4903,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6080,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2742,Z7357,Z2742,Z2742⟩⟩,⟨⟨Z284,Z4146,Z284,Z284⟩,⟨(R Z1198 u88 88),Z5317,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2047,Z6560,Z2047,Z2047⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7607 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z4470,Z459,Z459⟩,⟨Z1382,Z5480,Z1382,Z1382⟩,⟨(R (R Z2293 u76 76) u124 124),Z6815,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3180 u64 64),Z7834,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z792 16),Z4798,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1507 29),Z5693,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),(R Z7099 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,Z5101,Z1029,Z1029⟩,⟨(R Z1843 u35 35),Z6184,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2776,Z7512,Z2776,Z2776⟩⟩,⟨⟨Z300,Z4266,Z300,Z300⟩,⟨(R u24 Z1216 24),Z5352,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u106 Z2170 106),Z6656,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2989 106),(R Z7705 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4546,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,Z5531,Z1412,Z1412⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6859 u104 104),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3237⟩,⟨⟨Z904,Z4817,Z904,Z904⟩,⟨(R u29 Z1555 29),Z5724,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z7156,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩⟩,⟨⟨⟨Z164,Z3977,Z164,Z164⟩,⟨(R u93 Z1082 93),Z5133,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6380,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2817,(R Z7540 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4346,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1293 93),Z5421,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2188 106),Z6714,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3042,(R Z7743 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4691,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5557,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2364 109),(R Z6893 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3306⟩,⟨⟨Z936,Z4839,Z936,Z936⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5807,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7238,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z4872,Z989,Z989⟩,⟨Z1751,Z6012,Z1751,Z1751⟩,⟨(R Z2678 u124 124),Z7309,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z247,Z4034,Z247,Z247⟩,⟨(R u24 Z1154 24),Z5178,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1976 u104 104),Z6516,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u24 Z2850 24),(R Z7566 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4422,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1353,Z5459,Z1353,Z1353⟩,⟨(R u12 Z2249 12),Z6793,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7807 u64 64) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4767,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z5645,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R Z7036 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z5083,Z1005,Z1005⟩,⟨Z1818,Z6096,Z1818,Z1818⟩,⟨Z2750,(R Z7375 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z288,Z4166,Z288,Z288⟩,⟨(R u24 Z1204 24),Z5328,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2054 u39 39),(R Z6608 u104 104),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u113 Z2927 113),Z7618,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4495,Z491,Z491⟩,⟨Z1389,Z5505,Z1389,Z1389⟩,⟨(R u45 Z2303 45),Z6832,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3195,Z7846,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4802,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1527 93),Z5701,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),Z7121,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z5110,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u99 Z1852 99),Z6216,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2781,Z7517,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z328 79),Z4294,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1220 24),Z5362,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u106 Z2175 106),(R Z6672 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2994 u124 124),(R Z7709 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4555,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u60 Z1417 60),Z5537,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2333 45),Z6863,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3259⟩,⟨⟨Z908,Z4824,Z908,Z908⟩,⟨(R u29 Z1568 29),Z5742,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,Z7177,Z2575,Z2575⟩,Z3575⟩⟩,⟨⟨⟨Z179,Z3986,Z179,Z179⟩,⟨(R u24 Z1099 24),Z5139,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1940,Z6396,Z1940,Z1940⟩,⟨(R u103 Z2821 103),(R Z7544 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z358 16),Z4354,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1316,Z5429,Z1316,Z1316⟩,⟨(R Z2211 u35 35),(R Z6740 u104 104),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3047 u124 124),(R (R Z7747 u64 64) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4707,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1450,Z5577,Z1450,Z1450⟩,⟨(R u45 Z2394 45),Z6960,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3313 u124 124)⟩,⟨⟨Z957,Z4845,Z957,Z957⟩,⟨(R (R Z1653 u80 80) u88 88),Z5855,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7244,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3690,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z967,Z4853,Z967,Z967⟩,⟨(R (R Z1658 u80 80) u88 88),Z5868,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2646 60),Z7251,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z190,Z3998,Z190,Z190⟩,⟨Z1128,Z5147,Z1128,Z1128⟩,⟨Z1956,Z6424,Z1956,Z1956⟩,⟨(R u103 Z2830 103),Z7549,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u24 Z363 24),Z4374,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1328,Z5438,Z1328,Z1328⟩,⟨(R u99 Z2217 99),Z6757,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3054 60),Z7754,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4753,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),Z5599,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2473,(R Z6991 u64 64),Z2473,Z2473⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z994 24),Z4892,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u106 Z1758 106),Z6036,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2708 113),(R Z7331 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z4126,Z270,Z270⟩,⟨Z1186,Z5185,Z1186,Z1186⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z6540 u104 104),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R Z2861 u64 64),Z7583,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4447,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z5469,Z1358,Z1358⟩,⟨(R u12 Z2260 12),Z6801,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7812 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4788,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5658,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2512 113),(R Z7087 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1013,Z5091,Z1013,Z1013⟩,⟨Z1833,(R Z6140 u104 104),Z1833,Z1833⟩,⟨Z2764,Z7494,Z2764,Z2764⟩⟩,⟨⟨Z293,Z4175,Z293,Z293⟩,⟨(R u24 Z1209 24),Z5336,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2946,(R Z7689 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z504 106),Z4519,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1402,Z5516,Z1402,Z1402⟩,⟨(R u45 Z2312 45),(R Z6840 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3208⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4809,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),Z5713,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),(R Z7129 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3878,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1041 u88 88),Z5118,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1860,Z6272,Z1860,Z1860⟩,⟨Z2786,(R Z7523 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4318,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1254,Z5378,Z1254,Z1254⟩,⟨(R u106 Z2180 106),Z6692,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3006 60),Z7724,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4587,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5545,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2357 109),(R Z6873 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3293⟩,⟨⟨Z924,Z4829,Z924,Z924⟩,⟨(R u93 Z1590 93),Z5757,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),(R Z7207 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z4858,Z979,Z979⟩,⟨Z1712,Z5976,Z1712,Z1712⟩,⟨Z2661,(R Z7270 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z195 1),Z4011,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1141,Z5155,Z1141,Z1141⟩,⟨Z1968,Z6440,Z1968,Z1968⟩,⟨Z2835,Z7553,Z2835,Z2835⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4399,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1335,Z5445,Z1335,Z1335⟩,⟨Z2225,(R Z6763 u64 64),Z2225,Z2225⟩,⟨(R u60 Z3061 60),(R Z7798 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4757,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1478 29),Z5606,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z7010 u104 104),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,Z4897,Z998,Z998⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6064,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2720 113),(R Z7352 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z4138,Z281,Z281⟩,⟨(R Z1195 u88 88),Z5313,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2044,Z6548,Z2044,Z2044⟩,⟨Z2877,(R Z7589 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z446 65),Z4455,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5476,Z1369,Z1369⟩,⟨(R u106 Z2270 106),Z6811,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7831 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4794,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u29 Z1504 29),Z5667,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),Z7092,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,Z5097,Z1023,Z1023⟩,⟨Z1837,Z6160,Z1837,Z1837⟩,⟨Z2773,Z7498,Z2773,Z2773⟩⟩,⟨⟨Z297,Z4254,Z297,Z297⟩,⟨(R u24 Z1213 24),Z5346,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u106 Z2164 106),Z6644,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2978 106),Z7693,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u12 Z522 12),Z4535,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1409,Z5526,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z6856 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4814,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5720,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),(R Z7149 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u93 Z1070 93),Z5127,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6364,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2812 u39 39),Z7529,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),Z4330,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),Z5407,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2185 106),(R Z6708 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3018,(R Z7731 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z575 12),Z4619,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5550,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6877 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3300⟩,⟨⟨Z932,Z4836,Z932,Z932⟩,⟨(R u93 Z1594 93),Z5785,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7212,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z4866,Z985,Z985⟩,⟨(R Z1736 u42 42),(R Z6000 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2673,Z7285,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z4027,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z5161,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6504 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u24 Z2844 24),Z7558,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z380,Z4415,Z380,Z380⟩,⟨Z1347,Z5454,Z1347,Z1347⟩,⟨(R Z2238 u111 111),Z6774,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u60 Z3068 60),(R Z7803 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4763,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1486 93),Z5623,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),Z7017,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1002 24),Z5077,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6084,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2743,Z7359,Z2743,Z2743⟩⟩,⟨⟨Z285,Z4147,Z285,Z285⟩,⟨(R Z1199 u88 88),Z5318,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,Z6564,Z2048,Z2048⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7608 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z471 12),Z4471,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1383,Z5494,Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R Z6817 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u64 64),Z7835,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z793 16),Z4799,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1508 29),Z5694,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),Z7105,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z5104,Z1030,Z1030⟩,⟨(R u99 Z1846 99),Z6192,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2777,(R Z7514 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z321 u15 15),Z4270,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u24 Z1217 24),Z5353,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u106 Z2171 106),Z6660,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2990,(R Z7706 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z556 79),Z4547,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1413,Z5532,Z1413,Z1413⟩,⟨Z2329,(R Z6860 u104 104),Z2329,Z2329⟩,Z3242⟩,⟨⟨Z905,Z4820,Z905,Z905⟩,⟨(R u29 Z1557 29),Z5738,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2556 113),Z7158,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩⟩,⟨⟨⟨Z173,Z3978,Z173,Z173⟩,⟨(R u93 Z1083 93),Z5134,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z6384,Z1924,Z1924⟩,⟨Z2818,(R Z7541 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z353,Z4347,Z353,Z353⟩,⟨(R u93 Z1299 93),Z5422,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z6720,Z2189,Z2189⟩,⟨Z3043,(R Z7744 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z579 12),Z4702,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1440,Z5572,Z1440,Z1440⟩,⟨(R u109 Z2365 109),Z6914,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3310⟩,⟨⟨Z941,Z4840,Z941,Z941⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5813,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2614 113),(R Z7240 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z990 24),Z4874,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u106 Z1752 106),Z6016,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2679 u124 124),Z7310,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z261,Z4042,Z261,Z261⟩,⟨(R u24 Z1155 24),Z5179,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6520,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2852,Z7578,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4426,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1354,Z5460,Z1354,Z1354⟩,⟨(R u60 Z2250 60),Z6795,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7808 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z722 u77 77),Z4784,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1492 93),Z5648,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z7039,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1006 24),Z5087,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1829,(R Z6100 u64 64),Z1829,Z1829⟩,⟨Z2754,Z7390,Z2754,Z2754⟩⟩,⟨⟨Z289,Z4167,Z289,Z289⟩,⟨(R u24 Z1205 24),Z5329,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2055 u39 39),(R Z6612 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2928 113),(R Z7622 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4498,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1391,Z5508,Z1391,Z1391⟩,⟨(R u45 Z2305 45),Z6833,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3199⟩,⟨⟨(R u16 Z797 16),Z4803,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1528 93),Z5704,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z7122,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u88 88),Z5111,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u99 Z1853 99),Z6220,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2782,Z7518,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z330 103),Z4298,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1221 24),Z5363,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u106 Z2176 106),Z6676,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2999,(R Z7710 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z567 12),Z4567,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1419 12),Z5538,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2337 45),Z6864,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3260 u111 111)⟩,⟨⟨Z920,Z4825,Z920,Z920⟩,⟨(R u93 Z1580 93),Z5743,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),Z7183,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3578⟩⟩,⟨⟨⟨Z183,Z3990,Z183,Z183⟩,⟨(R u24 Z1107 24),Z5142,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1943,(R Z6400 u64 64),Z1943,Z1943⟩,⟨Z2822,(R (R Z7545 u64 64) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u24 Z359 24),Z4362,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1321,Z5430,Z1321,Z1321⟩,⟨Z2212,Z6743,Z2212,Z2212⟩,⟨(R Z3048 u124 124),Z7749,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4714,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5579,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2435,(R Z6963 u104 104),Z2435,Z2435⟩,Z3314⟩,⟨⟨Z958,Z4847,Z958,Z958⟩,⟨(R Z1654 u88 88),Z5856,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2628,Z7245,Z2628,Z2628⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,Z4854,Z969,Z969⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5871,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2648 60),(R Z7266 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z191 u76 76),Z4002,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1131,Z5151,Z1131,Z1131⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨Z2831,Z7550,Z2831,Z2831⟩⟩,⟨⟨(R u24 Z365 24),Z4378,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1329,Z5439,Z1329,Z1329⟩,⟨Z2219,Z6758,Z2219,Z2219⟩,⟨(R u60 Z3055 60),Z7757,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4754,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1473 29),Z5602,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z6993 u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z995 24),Z4893,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1761 u97 97),Z6048,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2713 113),Z7343,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z275,Z4130,Z275,Z275⟩,⟨Z1190,Z5186,Z1190,Z1190⟩,⟨Z2041,Z6541,Z2041,Z2041⟩,⟨Z2867,Z7585,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),Z4450,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z5471,Z1359,Z1359⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6803,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7813 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4789,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1500,Z5659,Z1500,Z1500⟩,⟨(R u113 Z2514 113),Z7088,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,Z5092,Z1017,Z1017⟩,⟨Z1834,Z6144,Z1834,Z1834⟩,⟨Z2768,Z7495,Z2768,Z2768⟩⟩,⟨⟨Z294,Z4182,Z294,Z294⟩,⟨(R u24 Z1210 24),Z5340,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6632,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z2957 60),Z7690,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u106 Z505 106),Z4530,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1406,Z5517,Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6843,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3209⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4811,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z5715,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R Z7145 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z5122,Z1042,Z1042⟩,⟨Z1864,(R Z6292 u64 64),Z1864,Z1864⟩,⟨Z2787,Z7524,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z336 103),Z4322,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1255 29),Z5380,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2182 106),Z6696,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3007 60),Z7725,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4599,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u12 Z1425 12),Z5546,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2358 109),Z6874,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3294⟩,⟨⟨Z925,Z4832,Z925,Z925⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5774,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2590 49),Z7208,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z4859,Z980,Z980⟩,⟨Z1725,Z5980,Z1725,Z1725⟩,⟨Z2666,Z7273,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z221 65),Z4014,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),Z5156,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z6444,Z1969,Z1969⟩,⟨Z2840,Z7554,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z371 16),Z4402,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1337,Z5449,Z1337,Z1337⟩,⟨(R u99 Z2229 99),Z6768,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u60 Z3062 60),(R Z7799 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z696,Z4758,Z696,Z696⟩,⟨(R u29 Z1483 29),Z5607,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z7011 u104 104),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z4899,Z999,Z999⟩,⟨(R u99 Z1799 99),(R Z6072 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2731,(R Z7354 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z282,Z4142,Z282,Z282⟩,⟨(R Z1196 u88 88),Z5314,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2045,Z6552,Z2045,Z2045⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7605 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4462,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z5477,Z1380,Z1380⟩,⟨Z2273,Z6812,Z2273,Z2273⟩,⟨Z3158,(R Z7832 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4795,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u29 Z1505 29),Z5678,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7093,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1024,Z5098,Z1024,Z1024⟩,⟨Z1838,Z6164,Z1838,Z1838⟩,⟨Z2774,Z7499,Z2774,Z2774⟩⟩,⟨⟨Z298,Z4258,Z298,Z298⟩,⟨(R u24 Z1214 24),Z5347,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u106 Z2165 106),Z6648,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2979,Z7694,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z550 79),Z4538,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1410,Z5527,Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z6857 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z883,Z4815,Z883,Z883⟩,⟨Z1553,Z5721,Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z7152,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3885,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1076 93),Z5128,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z6372 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2815,(R Z7530 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u79 Z343 79),Z4331,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1287 93),Z5408,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2186 106),(R Z6712 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3037,(R Z7732 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4686,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u12 Z1430 12),Z5553,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6882 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3304⟩,⟨⟨Z933,Z4837,Z933,Z933⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5803,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2605 113),(R Z7214 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z4867,Z986,Z986⟩,⟨(R Z1737 u42 42),Z6004,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2675 u124 124),(R Z7291 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z5163,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1974 u104 104),Z6508,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2846,Z7559,Z2846,Z2846⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4418,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,Z5455,Z1348,Z1348⟩,⟨Z2242,Z6777,Z2242,Z2242⟩,⟨(R u60 Z3072 60),(R Z7804 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4764,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1488 93),Z5624,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2501 49),Z7029,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,Z5078,Z1003,Z1003⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6088,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2748,Z7360,Z2748,Z2748⟩⟩,⟨⟨Z286,Z4150,Z286,Z286⟩,⟨(R u24 Z1202 24),Z5322,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2049,(R Z6568 u64 64),Z2049,Z2049⟩,⟨(R u49 Z2895 49),Z7612,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z473 12),Z4479,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1384,Z5499,Z1384,Z1384⟩,⟨(R u45 Z2298 45),Z6829,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3182 u64 64),(R Z7841 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4800,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u29 Z1509 29),Z5698,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),(R Z7106 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,Z5105,Z1031,Z1031⟩,⟨(R u99 Z1847 99),Z6196,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2778,Z7515,Z2778,Z2778⟩⟩,⟨⟨(R Z323 u39 39),Z4274,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1218 24),Z5357,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u106 Z2173 106),Z6664,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2991 106),(R Z7707 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4550,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,Z5533,Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z6861 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3246⟩,⟨⟨Z906,Z4821,Z906,Z906⟩,⟨(R u29 Z1564 29),Z5739,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),Z7165,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩⟩,⟨⟨⟨Z174,Z3979,Z174,Z174⟩,⟨Z1091,Z5137,Z1091,Z1091⟩,⟨Z1936,Z6388,Z1936,Z1936⟩,⟨(R u103 Z2819 103),(R Z7542 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u24 Z356 24),Z4350,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1304,Z5426,Z1304,Z1304⟩,⟨Z2199,(R Z6723 u104 104),Z2199,Z2199⟩,⟨Z3044,(R Z7745 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z580 12),Z4703,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1441,Z5573,Z1441,Z1441⟩,⟨(R u45 Z2383 45),(R Z6951 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3311 u124 124)⟩,⟨⟨Z953,Z4843,Z953,Z953⟩,⟨Z1639,Z5816,Z1639,Z1639⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7241,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3758,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z991,Z4875,Z991,Z991⟩,⟨(R u106 Z1753 106),Z6020,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2680 u124 124),(R Z7312 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z262,Z4043,Z262,Z262⟩,⟨(R u24 Z1158 24),Z5181,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6524,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u24 Z2853 24),(R Z7580 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4427,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1355,Z5462,Z1355,Z1355⟩,⟨(R u12 Z2251 12),(R Z6798 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7809 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u79 Z767 79),Z4785,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1493 93),Z5653,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z7054,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1007 24),Z5088,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1830,Z6120,Z1830,Z1830⟩,⟨Z2757,Z7490,Z2757,Z2757⟩⟩,⟨⟨Z290,Z4170,Z290,Z290⟩,⟨(R u24 Z1206 24),Z5330,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2056,(R Z6616 u104 104),Z2056,Z2056⟩,⟨(R u113 Z2933 113),Z7625,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4506,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1394,Z5510,Z1394,Z1394⟩,⟨(R u45 Z2306 45),Z6834,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3205⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4804,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5708,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2529 49),Z7125,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3875,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1038 u88 88),Z5114,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u99 Z1854 99),Z6224,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2783,Z7519,Z2783,Z2783⟩⟩,⟨⟨(R u79 Z331 79),Z4306,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1224 24),Z5368,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u106 Z2177 106),Z6680,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3000 60),(R (R Z7711 u64 64) u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4570,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 Z1420 60),Z5540,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2338 45),(R Z6868 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3261 u111 111)⟩,⟨⟨Z921,Z4826,Z921,Z921⟩,⟨(R u93 Z1581 93),Z5745,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),(R Z7187 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3579⟩⟩,⟨⟨⟨Z186,Z3991,Z186,Z186⟩,⟨(R u24 Z1108 24),Z5143,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1945,Z6408,Z1945,Z1945⟩,⟨(R u103 Z2823 103),Z7546,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z360,Z4366,Z360,Z360⟩,⟨Z1322,Z5432,Z1322,Z1322⟩,⟨(R Z2213 u35 35),Z6753,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R Z3049 u124 124),Z7751,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4715,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5580,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u16 Z2450 16),Z6982,(R u16 Z2450 16),(R u16 Z2450 16)⟩,(R Z3315 u124 124)⟩,⟨⟨Z959,Z4848,Z959,Z959⟩,⟨(R Z1655 u80 80),Z5859,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u60 Z2633 60),Z7246,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29414 ok29414)
