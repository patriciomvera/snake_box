import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s23838 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 16107044931) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 117660629778496) (lf 99517413531813) (lf 99517413531813)) (lf 13490512007) (lf 1693418338057388088)) (node (node (lf 92919001391241) (lf 8264961083723387158552) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068316684945203691532) (lf 118757322850326) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 14564237461) (lf 3326245)) (node (node (lf 79724190736521) (lf 9297915704756752678942) (lf 79724190736521) (lf 79724190736521)) (lf 65424767508503) (lf 15101321433) (lf 3391869)) (node (node (lf 7895918115861830975622) (lf 7896071249239915102252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 16040943787) (lf 10603749406))) (node (node (node (lf 2483101701) (lf 9297870661063897497616) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 131956428636256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7047028805) (lf 16913400000)) (node (node (lf 24740957888523) (lf 7084261378811794538524) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049810471) (lf 1622086) (lf 61026049810471) (lf 61026049810471)) (lf 118211661586583) (lf 3391803)) (node (node (lf 29139004465171) (lf 8265006123018195828766) (lf 29139004465171) (lf 29139004465171)) (lf 9076653868811560468630) (lf 7315726437) (lf 1134996725959720976)) (node (node (lf 84122774184073) (lf 8264952088618760306734) (lf 84122774184073) (lf 84122774184073)) (lf 12685058205) (lf 16980484325) (lf 900815593925050414))) (node (node (node (lf 4764803079) (lf 8855301925681393827856) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241189) (lf 7969741112153366380552) (lf 57727112241189) (lf 57727112241189)) (lf 1044953874296258696) (lf 3178761)) (node (node (lf 10537246853) (lf 7895990175650529263644) (lf 10537246853) (lf 10537246853)) (node (lf 12282405043) (lf 129756868477016) (lf 12282405043) (lf 12282405043)) (lf 15101272279) (lf 3293511)) (node (node (lf 10268876933) (lf 9297933724652820332584) (lf 10268876933) (lf 10268876933)) (lf 3825639449) (lf 15369543845) (lf 1008895936929988632)) (node (node (lf 1279072875734867988) (lf 8265006135112823734324) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 12819292319) (lf 1657386792662171752) (lf 12080144436))) (node (node (node (lf 22541666230281) (lf 85772107743256) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 90169483231246) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 7584096329) (lf 3490073)) (node (node (lf 96217938927759) (lf 105563585773596) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740197) (lf 129754720993336) (lf 101716973740197) (lf 101716973740197)) (lf 8389402717) (lf 3514795)) (node (node (lf 84023517546404981246148614) (lf 123156577386536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 864792845495992472) (lf 7584161865) (lf 963859940924637212)) (node (node (lf 122058542669974) (lf 9298059833138968330294) (lf 122058542669974) (lf 122058542669974)) (lf 680003) (lf 16980549861) (lf 1135012667535679552)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 138551351017536) (lf 99517413499013) (lf 99517413499013)) (lf 15503777927) (lf 1711436585662906428)) (node (node (lf 6198790635083801870468) (lf 105563317338136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11068532865973856010252) (lf 91270471270436) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 118761350267028) (lf 3457321)) (node (node (lf 9731948684) (lf 9297933719155262193694) (lf 9731948684) (lf 9731948684)) (lf 93694038668630720082395158) (lf 1925349) (lf 3506557)) (node (node (lf 7896026205551422750854) (lf 105564659515436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8389140541) (lf 13429788193594314408036) (lf 1134999476013858856))) (node (node (node (lf 4630814725) (lf 94567664025616) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 81372987424776) (lf 100616656707719) (lf 100616656707719)) (lf 5973286921) (lf 3162371)) (node (node (lf 86321394720907) (lf 86871887822876) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 1949806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 9076770979996205891734) (lf 3408193)) (node (node (lf 10182836929063844724740) (lf 7896107270340352737310) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 31339772813337) (lf 7315693605) (lf 9664225296)) (node (node (lf 119309428007063) (lf 8265006131814288850990) (lf 119309428007063) (lf 119309428007063)) (lf 16980091037) (lf 9298240007368016167084) (lf 1135002774548742190))) (node (node (node (lf 4765048839) (lf 109960827043856) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 90169349013516) (lf 31338833158153) (lf 31338833158153)) (lf 1605772) (lf 3211535)) (node (node (lf 1171471) (lf 9297969746852769595420) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 7969741127546529169444) (lf 16308953267) (lf 16308953267)) (lf 123709622509721) (lf 3424599)) (node (node (lf 12147990677) (lf 98967321215016) (lf 12147990677) (lf 12147990677)) (lf 3825541145) (lf 7449927751) (lf 10939990040)) (node (node (lf 10537304204) (lf 9298059832039456702516) (lf 10537304204) (lf 10537304204)) (lf 1441187619047702584) (lf 16175177961) (lf 963870381587324982))) (node (node (node (lf 79790579942186610048679940) (lf 8264898033328603856920) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 118756785979406) (lf 11745468587) (lf 11745468587)) (lf 1761491) (lf 3473693)) (node (node (lf 10671480971) (lf 8265105201110486532124) (lf 10671480971) (lf 10671480971)) (node (lf 101716973625493) (lf 7969885260326791331908) (lf 101716973625493) (lf 101716973625493)) (lf 6510338135) (lf 3211625)) (node (node (lf 87421443301511) (lf 7895990184446622285868) (lf 87421443301511) (lf 87421443301511)) (lf 516157) (lf 132506789404873) (lf 10469531676)) (node (node (lf 319523) (lf 9298167919530025418806) (lf 319523) (lf 319523)) (lf 11953940559313576148996) (lf 1135041812513980596) (lf 13423108168)))) (node (node (node (node (lf 1597575) (lf 83572547584016) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 123158724870216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57729259987013) (lf 16980549821)) (node (node (lf 7379454317793767399558) (lf 9298122867041077215256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 127554355527716) (lf 130303739076749) (lf 130303739076749)) (lf 1761367) (lf 3506477)) (node (node (lf 3422724115) (lf 95668115193886) (lf 3422724115) (lf 3422724115)) (lf 101717107957911) (lf 1990887) (lf 756694357259911184)) (node (node (lf 48932092846103) (lf 8265105209906579554348) (lf 48932092846103) (lf 48932092846103)) (lf 4094009373) (lf 139104127639725) (lf 864785690750451747))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 91268592222216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 119310502125705) (lf 3227907)) (node (node (lf 10537246859) (lf 9297915703657241051164) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 118759604551736) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6510288983) (lf 3522881)) (node (node (lf 10268876947) (lf 9298122870339612098590) (lf 10268876947) (lf 10268876947)) (lf 4362543159) (lf 16443580645) (lf 711652308504789016)) (node (node (lf 828746454143238280) (lf 8265105211006091182126) (lf 828746454143238280) (lf 828746454143238280)) (lf 4362592287) (lf 16175194343) (lf 900818892459933748))) (node (node (node (lf 13355786375) (lf 9298239956233342550032) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 107761535320076) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 14966907023) (lf 3490065)) (node (node (lf 9961376916589078724614) (lf 7896026204447548293148) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64324987412501) (lf 8560262117887677497380) (lf 64324987412501) (lf 64324987412501)) (lf 14564270233) (lf 3391835)) (node (node (lf 30238650343447) (lf 9297978760649094119464) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719529) (lf 15638257863) (lf 756694358065217564)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (lf 175926223028280) (lf 16443662515) (lf 12214362166))) (node (node (node (lf 110510650499207) (lf 9297933715856727310360) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772016811) (lf 90169483231246) (lf 15772016811) (lf 15772016811)) (lf 14430134419) (lf 3408159)) (node (node (lf 11745222791) (lf 8855446047466539712540) (lf 11745222791) (lf 11745222791)) (lf 9002857885867424759972) (lf 1843423) (lf 3482023)) (node (node (lf 118207768879239) (lf 8264952087519248678956) (lf 118207768879239) (lf 118207768879239)) (lf 1414164371881738282) (lf 1080992019110461640) (lf 900809546275553310)) (node (node (lf 1368227) (lf 138550679928886) (lf 1368227) (lf 1368227)) (lf 13490495621) (lf 135805928259798) (lf 1135024764781297750)))) (node (node (node (node (lf 1335443) (lf 9297861653864642740240) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 123159664394326) (lf 30239724216359) (lf 30239724216359)) (lf 4899528713) (lf 16980517057)) (node (node (lf 11476770955) (lf 131951596797976) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674252) (lf 118758396592166) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 119311441748167) (lf 3424565)) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (lf 9076653869361651925158) (lf 1925315) (lf 819734300642795536)) (node (node (lf 10330573011789929414664) (lf 9298167914032467279916) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953559213) (lf 132507057823917) (lf 11543085091))) (node (node (node (lf 11074183301) (lf 7084369458605781860368) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 108860778528776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128107668906121) (lf 3449251)) (node (node (lf 95118293082253) (lf 7084324429206577840156) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 127556503011396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510288969) (lf 3293509)) (node (node (lf 86321931657349) (lf 131951999451166) (lf 86321931657349) (lf 86321931657349)) (lf 35737953542169) (lf 15906676933) (lf 819738698689306648)) (node (node (lf 972878684850667656) (lf 131953073193006) (lf 972878684850667656) (lf 972878684850667656)) (lf 12953575607) (lf 16040911023) (lf 1080962877555081268))) (node (node (node (lf 11208417415) (lf 6715317487938654404632) (lf 11208417415) (lf 11208417415)) (node (lf 828755251310133384) (lf 134149814779916) (lf 828755251310133384) (lf 828755251310133384)) (lf 14899789966) (lf 3375385)) (node (node (lf 9731956875) (lf 7379562406379015110684) (lf 9731956875) (lf 9731956875)) (node (lf 93089501971846011145191444) (lf 9076626837863919976486) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 761939) (lf 3375457)) (node (node (lf 47830836371475) (lf 8265105207707556298792) (lf 47830836371475) (lf 47830836371475)) (lf 106115288703129) (lf 16577781959) (lf 819744752848519196)) (node (node (lf 1288081174635470862) (lf 138550545711156) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 106115624304824) (lf 8389566517) (lf 1008911880586788928))) (node (node (node (lf 92918464454789) (lf 7896017195049270280216) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964965) (lf 135249460641806) (lf 59926403964965) (lf 59926403964965)) (lf 16443400389) (lf 3522847)) (node (node (lf 1140973581) (lf 138548935098396) (lf 1140973581) (lf 1140973581)) (lf 9002857885867424645268) (lf 1826975) (lf 3506553)) (node (node (lf 100615985488007) (lf 8264961094718503436332) (lf 100615985488007) (lf 100615985488007)) (lf 1564851) (lf 1080992018976014504) (lf 1134993975838007326)) (node (node (lf 29140078370853) (lf 109964048269376) (lf 29140078370853) (lf 29140078370853)) (lf 1630279) (lf 135805122822326) (lf 15033172035))))) (node (node (node (node (node (lf 1106053) (lf 16107724912) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 9298167925027583557696) (lf 125905692598437) (lf 125905692598437)) (lf 127008023060679) (lf 1693417238545760312)) (node (node (lf 110511187435657) (lf 9297978751853001097240) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532865973856059428) (lf 91269531746326) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 16443449493) (lf 3162407)) (node (node (lf 79724123619464) (lf 92369580261406) (lf 79724123619464) (lf 79724123619464)) (lf 30239992635415) (lf 15101313240) (lf 3416479)) (node (node (lf 7896026205551489900690) (lf 8265006130714777223212) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4362575925) (lf 130857723322538) (lf 13087522846))) (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (lf 4899512329) (lf 16913268928)) (node (node (lf 24740957921293) (lf 7895918118056491204636) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 1769560) (lf 61026049777679) (lf 61026049777679)) (lf 135804116066455) (lf 3506491)) (node (node (lf 29139004497941) (lf 8855301933377975222302) (lf 29139004497941) (lf 29139004497941)) (lf 1515577) (lf 7047258181) (lf 1135014318145765392)) (node (node (lf 101715094462613) (lf 98967723868206) (lf 101715094462613) (lf 101715094462613)) (lf 16980091061) (lf 139104127590573) (lf 963865988708352046))) (node (node (node (lf 1543626759) (lf 9298023783451228373008) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174537) (lf 7969876220142187741192) (lf 31338833174537) (lf 31338833174537)) (lf 1044953874296242312) (lf 3211529)) (node (node (lf 11610988677) (lf 95667980976156) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 130856380121176) (lf 12148170899) (lf 12148170899)) (lf 14564384969) (lf 3342663)) (node (node (lf 12147957909) (lf 8264925063722461151272) (lf 12147957909) (lf 12147957909)) (lf 35737953443865) (lf 7449944167) (lf 1008913529116033048)) (node (node (lf 1279072875734867980) (lf 9298023803242437673012) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 12819226783) (lf 132507192107241) (lf 864791188308672547))) (node (node (node (lf 40133852274697) (lf 8264852997332330070040) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962452104) (lf 1163278) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6510157841) (lf 3375389)) (node (node (lf 10671497359) (lf 7896107269240841109532) (lf 10671497359) (lf 10671497359)) (node (lf 101716973740181) (lf 134152767569976) (lf 101716973740181) (lf 101716973740181)) (lf 6510321693) (lf 3539297)) (node (node (lf 87421443301523) (lf 131952670539816) (lf 87421443301523) (lf 87421443301523)) (lf 833265998702641304) (lf 7584161833) (lf 1008895937198424092)) (node (node (lf 122058542669966) (lf 109963377180726) (lf 122058542669966) (lf 122058542669966)) (lf 1614019) (lf 139104664461493) (lf 12886237248)))) (node (node (node (node (lf 1138823) (lf 6641512492847125954576) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 8855401035659521736776) (lf 125906229502117) (lf 125906229502117)) (lf 8486466154191170060422) (lf 1711436585126035516)) (node (node (lf 7379382255801213173892) (lf 7896107267041817853976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 1343524) (lf 95119232770189) (lf 95119232770189)) (lf 134154915823764) (lf 3375405)) (node (node (lf 9731948680) (lf 94568603549726) (lf 9731948680) (lf 9731948680)) (lf 93696104730989123407855654) (lf 1876163) (lf 3539325)) (node (node (lf 1253401) (lf 7896107278036934131756) (lf 1253401) (lf 1253401)) (lf 4094074925) (lf 16175177963) (lf 11275624488))) (node (node (node (lf 9463472261) (lf 6715398548333900709904) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 7969660047360073564168) (lf 100617059360903) (lf 100617059360903)) (lf 7047028745) (lf 3187075)) (node (node (lf 95117487743115) (lf 6715371533333206204444) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971431) (lf 1998964) (lf 131403384971431) (lf 131403384971431)) (lf 9076798002144061472918) (lf 3440961)) (node (node (lf 10182836931262867980292) (lf 109961766567966) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3825655861) (lf 7852564517) (lf 13087408144)) (node (node (lf 101715094446217) (lf 105564793733166) (lf 101715094446217) (lf 101715094446217)) (lf 1564735) (lf 1957999) (lf 11678277678))) (node (node (node (lf 9597689991) (lf 117657408552976) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 91268860657676) (lf 57728185999397) (lf 57728185999397)) (lf 1933452) (lf 3244303)) (node (node (lf 25840603766799) (lf 98966515908636) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 101166076067876) (lf 1482805) (lf 1482805)) (lf 119311441666201) (lf 3490135)) (node (node (lf 12147925125) (lf 7379517376979811090472) (lf 12147925125) (lf 12147925125)) (lf 106115288719541) (lf 6912794663) (lf 10201096216)) (node (node (lf 12617752724) (lf 109963242962996) (lf 12617752724) (lf 12617752724)) (lf 1441187619047702584) (lf 132507124990184) (lf 1008906383028650038))) (node (node (node (lf 79791760605864921497911300) (lf 92369177608216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 127552879132686) (lf 11611234443) (lf 11611234443)) (lf 1990867) (lf 3490077)) (node (node (lf 11745222795) (lf 8855401011470265925660) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 8560262135479863541828) (lf 134702591025317) (lf 134702591025317)) (lf 6510338079) (lf 3309933)) (node (node (lf 100615985504407) (lf 95669054717996) (lf 100615985504407) (lf 100615985504407)) (lf 499755) (lf 132506789404841) (lf 13087506460)) (node (node (lf 352291) (lf 123157516910646) (lf 352291) (lf 352291)) (lf 11953940559313576148996) (lf 2023543) (lf 13422362691)))) (node (node (node (node (lf 1204363) (lf 5829873768000938803216) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 131954818023496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 40136939708425) (lf 16980484285)) (node (node (lf 7379454317793767399556) (lf 117657945423896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846771849111306380) (lf 135250937036836) (lf 846771849111306380) (lf 846771849111306380)) (lf 48934106488855) (lf 3359023)) (node (node (lf 10134659219) (lf 7896017198347805163550) (lf 10134659219) (lf 10134659219)) (lf 101717107859607) (lf 1892547) (lf 774708755769425936)) (node (node (lf 48929945329673) (lf 8855401020266358947884) (lf 48929945329673) (lf 48929945329673)) (lf 8389107757) (lf 15906726061) (lf 864785697394393132))) (node (node (node (lf 10000375941) (lf 8264952072126085890064) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 1114120) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 128106595147913) (lf 3260675)) (node (node (lf 11610988683) (lf 92369446043676) (lf 11610988683) (lf 11610988683)) (node (lf 1071952929991475342) (lf 127555697705016) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 53332287348761) (lf 3547567)) (node (node (lf 99516339626131) (lf 117658348077086) (lf 99516339626131) (lf 99516339626131)) (lf 31339772715033) (lf 15638241477) (lf 774708756306296856)) (node (node (lf 972861642219094152) (lf 117659421818926) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228309039) (lf 132507192058031) (lf 963869287243235380))) (node (node (node (lf 10134610055) (lf 131951059927056) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 127552744914956) (lf 128104447402149) (lf 128104447402149)) (lf 16040648847) (lf 3178773)) (node (node (lf 9961448974183116652550) (lf 8264961085922410414108) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 101166210285606) (lf 31339638464533) (lf 31339638464533)) (lf 123709622395033) (lf 3490139)) (node (node (lf 47830836387863) (lf 8265006128515753967656) (lf 47830836387863) (lf 47830836387863)) (lf 106115288719513) (lf 15638257831) (lf 774708756574732316)) (node (node (lf 1288063580368977934) (lf 9298167918430513791028) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 175926223011896) (lf 16577880243) (lf 963875879145439267))) (node (node (node (lf 92919001325703) (lf 94568200896536) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633859947400709554314) (lf 91268994875406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16309182611) (lf 3440927)) (node (node (lf 11745353871) (lf 9298167905236374257692) (lf 11745353871) (lf 11745353871)) (lf 9002857885867424759956) (lf 15101321375) (lf 3252619)) (node (node (lf 118209782161559) (lf 9297969755648862617644) (lf 118209782161559) (lf 118209782161559)) (lf 1564861) (lf 1080992019110461608) (lf 963859941058854942)) (node (node (lf 1400995) (lf 7896107289032050409536) (lf 1400995) (lf 1400995)) (lf 13490495621) (lf 135805928259766) (lf 14362632278)))) (node (node (node (node (lf 7158066364012550996100) (lf 85771570872336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 9298239994716249522262) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 57730333745223) (lf 16980385985)) (node (node (lf 11476787339) (lf 138548666662936) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 127554489745446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122610110881991) (lf 3359031)) (node (node (lf 14161207443) (lf 8264961087021922041886) (lf 14161207443) (lf 14161207443)) (lf 9076653869361651925142) (lf 1925283) (lf 864770297587589136)) (node (node (lf 10330573028832560988180) (lf 123156845821996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12953559197) (lf 16980517101) (lf 11544059948))) (node (node (node (lf 13221798021) (lf 8855256889685120040976) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 118756383326216) (lf 1384489) (lf 1384489)) (lf 1044953874296258756) (lf 3482023)) (node (node (lf 10537279629) (lf 7895981168451274506268) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 118760544075846) (lf 1466419) (lf 1466419)) (lf 53332287234073) (lf 3342661)) (node (node (lf 99516339658901) (lf 138549069316126) (lf 99516339658901) (lf 99516339658901)) (lf 4362543157) (lf 15906676901) (lf 819744752580083736)) (node (node (lf 972878684850651272) (lf 138550143057966) (lf 972878684850651272) (lf 972878684850651272)) (lf 12953575599) (lf 1080995317913796782) (lf 1135006073083625524))) (node (node (node (lf 13355901063) (lf 7895909108658213191704) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 81373390077966) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 15973531790) (lf 3408153)) (node (node (lf 87420906365063) (lf 7896071240443822080028) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337380) (lf 8560262118987189125158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1558297154291384394) (lf 3408225)) (node (node (lf 47830836371463) (lf 117659019165736) (lf 47830836371463) (lf 47830836371463)) (lf 101716973658265) (lf 16577781927) (lf 819740898585133084)) (node (node (lf 10551960982613777367054) (lf 8265006136212335362102) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 565315) (lf 16980549875) (lf 1008913531800387648))) (node (node (node (lf 110510650499205) (lf 8264952076524132401176) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964941) (lf 1212436) (lf 59926403964941) (lf 59926403964941)) (lf 14161584277) (lf 3195173)) (node (node (lf 1140973577) (lf 6346436652957855711262) (lf 1140973577) (lf 1140973577)) (lf 1499191) (lf 1843297) (lf 3187075)) (node (node (lf 118208171532423) (lf 9297978762848117375020) (lf 118208171532423) (lf 118208171532423)) (lf 1564843) (lf 7449976939) (lf 1135014319085289502)) (node (node (lf 29140078338053) (lf 8265105220901695832128) (lf 29140078338053) (lf 29140078338053)) (lf 12027736542807803314182) (lf 7986913385) (lf 15033983072))))) (node (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 123158187999296) (lf 99517145063557) (lf 99517145063557)) (lf 15503909063) (lf 2072701)) (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532857727317475340) (lf 101165136543766) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 16443285653) (lf 3309863)) (node (node (lf 79724123619464) (lf 7084324430306089467934) (lf 79724123619464) (lf 79724123619464)) (lf 65424633258023) (lf 106994141370981130044981282) (lf 3441021)) (node (node (lf 7896026202252887867526) (lf 8855301941074556616748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4362575917) (lf 1941613) (lf 810740302842593320))) (node (node (node (lf 2483200005) (lf 92368640737296) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196615) (lf 138554572243056) (lf 96218610196615) (lf 96218610196615)) (lf 57729259970569) (lf 138554573062336)) (node (node (lf 24740957888517) (lf 8264852999531353325596) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142112669538808283150) (lf 1900648) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 9076798002144061571270) (lf 3350935)) (node (node (lf 29138736029701) (lf 9298023791147809767454) (lf 29138736029701) (lf 29138736029701)) (lf 35737953558581) (lf 7047258149) (lf 9663963152)) (node (node (lf 101715094462601) (lf 8264961095818015064110) (lf 101715094462601) (lf 101715094462601)) (lf 12684992669) (lf 15906676909) (lf 1008901984982138926))) (node (node (node (lf 2617368583) (lf 105562780467216) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 8560172030501967134728) (lf 57728185999399) (lf 57728185999399)) (lf 15906414733) (lf 3178765)) (node (node (lf 11611119757) (lf 7379508363183486566428) (lf 11611119757) (lf 11611119757)) (node (lf 16308936883) (lf 134154915053656) (lf 16308936883) (lf 16308936883)) (lf 14564384921) (lf 3359063)) (node (node (lf 99516339626117) (lf 95668786282536) (lf 99516339626117) (lf 99516339626117)) (lf 4362543145) (lf 7986815079) (lf 1134996726496591896)) (node (node (lf 10478164998020038557708) (lf 105565196386356) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 864796144030826654) (lf 16175194349) (lf 864791194952532022))) (node (node (node (lf 40134926016521) (lf 86871619387416) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 101164599672846) (lf 1400875) (lf 1400875)) (lf 7583899665) (lf 3391773)) (node (node (lf 11745239183) (lf 9298059818845317169180) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447589) (lf 135252279214136) (lf 103916265447589) (lf 103916265447589)) (lf 8389369885) (lf 3162467)) (node (node (lf 100615582834835) (lf 138549740404776) (lf 100615582834835) (lf 100615582834835)) (lf 864792845495894168) (lf 7047028777) (lf 1134996726765027356)) (node (node (lf 999903581552427150) (lf 8265105215404137693238) (lf 999903581552427150) (lf 999903581552427150)) (lf 1630403) (lf 16980549813) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 7379382255796850196496) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 9298122893429356281928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1646665) (lf 14020088509751603462204)) (node (node (lf 7379454313395251101828) (lf 109961363914776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 101166076067876) (lf 130303739125925) (lf 130303739125925)) (lf 134154513055892) (lf 3391789)) (node (node (lf 9731932296) (lf 7895990176750040891422) (lf 9731932296) (lf 9731932296)) (lf 93696104730989123407855638) (lf 1876131) (lf 3383707)) (node (node (lf 31337759301653) (lf 9298059827641410191404) (lf 31337759301653) (lf 31337759301653)) (lf 4094074909) (lf 132507057873069) (lf 810742494416699427))) (node (node (node (lf 10000343173) (lf 7895990169053459496976) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 82472499068936) (lf 127005875364007) (lf 127005875364007)) (lf 128106595147973) (lf 3195139)) (node (node (lf 9731940491) (lf 7379454319987958022172) (lf 9731940491) (lf 9731940491)) (node (lf 131403384938639) (lf 2015350) (lf 131403384938639) (lf 131403384938639)) (lf 1777753) (lf 3473729)) (node (node (lf 86321931657363) (lf 8265105202209998159902) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558569) (lf 6778560549) (lf 734172511369134104)) (node (node (lf 119307280490633) (lf 7896107279136445759534) (lf 119307280490633) (lf 119307280490633)) (lf 4362592311) (lf 16175194347) (lf 819754099167117364))) (node (node (node (lf 10134560903) (lf 9298167898639304491024) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 1146892) (lf 57727112224777) (lf 57727112224777)) (lf 15839297676) (lf 3375377)) (node (node (lf 25840603750411) (lf 7084369465202851627036) (lf 25840603750411) (lf 25840603750411)) (node (lf 29140480991253) (lf 127554355527716) (lf 29140480991253) (lf 29140480991253)) (lf 15101272265) (lf 3539287)) (node (node (lf 6641530511650192507012) (lf 8264961092519480180776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974313) (lf 16040927463) (lf 13087473688)) (node (node (lf 12617752716) (lf 8265105214304626065460) (lf 12617752716) (lf 12617752716)) (lf 1441187619047702584) (lf 16577896691) (lf 1008913531129298998))) (node (node (node (lf 84122371432583) (lf 7379472332187444281368) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 134149948997646) (lf 15772000427) (lf 15772000427)) (lf 1728659) (lf 3522845)) (node (node (lf 96217938911367) (lf 9298122869240100470812) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 8560262136579375169606) (lf 134702591025301) (lf 134702591025301)) (lf 6376054815) (lf 3285391)) (node (node (lf 118208171548823) (lf 7084360466799689891884) (lf 118208171548823) (lf 118208171548823)) (lf 516147) (lf 132506789388457) (lf 864780749256523806)) (node (node (lf 417827) (lf 9298239977124063477814) (lf 417827) (lf 417827)) (lf 1459221259480481796) (lf 7986798679) (lf 13423370312)))) (node (node (node (node (lf 1335435) (lf 6715317483540607893520) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 138551887888456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5973286983) (lf 139104597409980)) (node (node (lf 1006739467) (lf 8855446045267516456984) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 1359910) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 103366625961301253300994070) (lf 3457327)) (node (node (lf 12013707411) (lf 8264952079822667284510) (lf 12013707411) (lf 12013707411)) (lf 135802102669463) (lf 1892515) (lf 878296495001272336)) (node (node (lf 48932092846101) (lf 9298122878036193493036) (lf 48932092846101) (lf 48932092846101)) (lf 8389107741) (lf 139104396091621) (lf 963864884028997667))) (node (node (node (lf 11074117765) (lf 9297969740255699828752) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 101164197019656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 128107668906181) (lf 3350935)) (node (node (lf 86321394720901) (lf 6641602571436743295004) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 108864805060676) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 5973401673) (lf 3178821)) (node (node (lf 10537312403) (lf 9298167906335885885470) (lf 10537312403) (lf 10537312403)) (lf 3825655849) (lf 15638241445) (lf 810737553325326360)) (node (node (lf 972878684850667668) (lf 9298167915131978907694) (lf 972878684850667668) (lf 972878684850667668)) (lf 4228309023) (lf 16175194287) (lf 963869282075697204))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 129751768203276) (lf 128104447402121) (lf 128104447402121)) (lf 16040845455) (lf 3277077)) (node (node (lf 87420906365067) (lf 9297978754052024352796) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 127554489745446) (lf 64325255864357) (lf 64325255864357)) (lf 1008925627905540248) (lf 3539291)) (node (node (lf 47832447000599) (lf 105564391079976) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 16040911047) (lf 878296495806578716)) (node (node (lf 1288081172555022350) (lf 123157382692916) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 12953575609) (lf 1108019665060905138) (lf 963875884313002048))) (node (node (node (lf 110511187370119) (lf 8264925054926368129048) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 101164599672846) (lf 1417261) (lf 1417261)) (lf 14564352197) (lf 3473695)) (node (node (lf 6420178585566483398790) (lf 123155772080156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 9002839869819446395028) (lf 1827031) (lf 3424633)) (node (node (lf 100615985488019) (lf 98967589650476) (lf 100615985488019) (lf 100615985488019)) (lf 1548467) (lf 1049465172316979368) (lf 1008895937332641822)) (node (node (lf 1466531) (lf 8265042170506912530496) (lf 1466531) (lf 1466531)) (lf 1876165) (lf 135805928128694) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 6641539514444890226704) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 131955757547606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729259986953) (lf 16175079617)) (node (node (lf 93468018966667) (lf 6346391615862070296604) (lf 93468018966667) (lf 93468018966667)) (node (lf 1062952877763625100) (lf 1507384) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 135804250415303) (lf 3424567)) (node (node (lf 945853788350218387) (lf 100066161770526) (lf 945853788350218387) (lf 945853788350218387)) (lf 9076626847213796245654) (lf 1990819) (lf 864780748316999696)) (node (node (lf 10330573028832560988168) (lf 131952938975276) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16980123837) (lf 139104396091565) (lf 13087637548))) (node (node (node (lf 7231862348606289805445) (lf 9297978747454954586128) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 127552476479496) (lf 31338833174565) (lf 31338833174565)) (lf 972888033719779464) (lf 3514795)) (node (node (lf 11611021453) (lf 9297933718055750565916) (lf 11611021453) (lf 11611021453)) (node (lf 3691421747) (lf 127556637229126) (lf 3691421747) (lf 3691421747)) (lf 6510288921) (lf 3162439)) (node (node (lf 10537345173) (lf 6715389554328785485864) (lf 10537345173) (lf 10537345173)) (lf 31339638497305) (lf 16443547845) (lf 864780748853870616)) (node (node (lf 1286173) (lf 8264961099116549947444) (lf 1286173) (lf 1286173)) (lf 12953575583) (lf 1974385) (lf 12080021539))) (node (node (node (lf 13356032135) (lf 8264843990133075312664) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 82472901722126) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15973728398) (lf 3424537)) (node (node (lf 96216999387271) (lf 8265006121918684200988) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 9076770953051996094502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1827027) (lf 3440993)) (node (node (lf 47832447049751) (lf 8855446054063609479208) (lf 47832447049751) (lf 47832447049751)) (lf 106115288604825) (lf 15503777959) (lf 864780749122306076)) (node (node (lf 104464276177038) (lf 9298023804341949300790) (lf 104464276177038) (lf 104464276177038)) (lf 581699) (lf 139104664576181) (lf 1135012667535654947))) (node (node (node (lf 92919001325701) (lf 9297969744653746339864) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477723173) (lf 101165002326036) (lf 59927477723173) (lf 59927477723173)) (lf 16443400341) (lf 3260709)) (node (node (lf 1140957193) (lf 8264898036627138740254) (lf 1140957193) (lf 1140957193)) (lf 31339772698647) (lf 6510321753) (lf 3219847)) (node (node (lf 118209782210711) (lf 100067101294636) (lf 118209782210711) (lf 118209782210711)) (lf 1466539) (lf 16040960235) (lf 10603487262)) (node (node (lf 88255274414891845003001860) (lf 8855401031261475225664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14430052551) (lf 7852466233) (lf 1135039058432458864))))) (node (node (node (node (node (lf 1335429) (lf 16912449603) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 131954281152576) (lf 125906229469349) (lf 125906229469349)) (lf 14430036103) (lf 1711436585663037500)) (node (node (lf 110512261243017) (lf 8265006119719660945432) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865973856059404) (lf 135249997512726) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 134154915823812) (lf 3326247)) (node (node (lf 79724123619464) (lf 8264916051025648255006) (lf 79724123619464) (lf 79724123619464)) (lf 65424633159703) (lf 1892581) (lf 3473789)) (node (node (lf 7896026205551489900678) (lf 9298023798844391161900) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4362575901) (lf 68727060930605) (lf 1008913530189774888))) (node (node (node (lf 4630683653) (lf 6715389541134645952528) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 78074452492296) (lf 127005338443943) (lf 127005338443943)) (lf 7047159881) (lf 16107962560)) (node (node (lf 9887652990688889487364) (lf 9297870667660967264284) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594852390) (lf 1933420) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 8191327264458147414166) (lf 3375425)) (node (node (lf 29139004465157) (lf 105563719991326) (lf 29139004465157) (lf 29139004465157)) (lf 31339772813353) (lf 7315693637) (lf 10939924496)) (node (node (lf 119307280507017) (lf 100067235512366) (lf 119307280507017) (lf 119307280507017)) (lf 16980091053) (lf 16980484269) (lf 1008913530592428078))) (node (node (node (lf 2617434119) (lf 9298059812248247402512) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 8560262102494514708488) (lf 57727112241161) (lf 57727112241161)) (lf 1933508) (lf 3162383)) (node (node (lf 6346382602072256233604) (lf 8264952078723155656732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 91270471270436) (lf 12282388627) (lf 12282388627)) (lf 123709622509769) (lf 3408215)) (node (node (lf 10537312389) (lf 8264952085320225423400) (lf 10537312389) (lf 10537312389)) (lf 4362543129) (lf 7047274535) (lf 10200834072)) (node (node (lf 103914386137229) (lf 7896107282434980642868) (lf 103914386137229) (lf 103914386137229)) (lf 1581121) (lf 16175194345) (lf 963870386754863158))) (node (node (node (lf 40134926082057) (lf 7379454317788934766616) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154485291) (lf 108861181181966) (lf 3154485291) (lf 3154485291)) (lf 7584096273) (lf 3440925)) (node (node (lf 96217938911371) (lf 109961632350236) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 118760409858116) (lf 103916265447573) (lf 103916265447573)) (lf 1826911) (lf 3178857)) (node (node (lf 118207768879251) (lf 7379481350381815316524) (lf 118207768879251) (lf 118207768879251)) (lf 864792845361676440) (lf 108807456308923179341512744) (lf 10940022812)) (node (node (lf 303139) (lf 117659958689846) (lf 303139) (lf 303139)) (lf 1728707) (lf 16443547829) (lf 963880277192015939)))) (node (node (node (node (lf 1335431) (lf 7895891089861657165840) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 117661166649416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 4899528773) (lf 16980549869)) (node (node (lf 7379454317793297612932) (lf 8265105198911463276568) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 118758262374436) (lf 130303739125901) (lf 130303739125901)) (lf 134154915709076) (lf 3457325)) (node (node (lf 1543675923) (lf 8264925058224903012382) (lf 1543675923) (lf 1543675923)) (lf 101717107957927) (lf 1925351) (lf 711647910458277904)) (node (node (lf 48929945346069) (lf 109962706092076) (lf 48929945346069) (lf 48929945346069)) (lf 8389107765) (lf 16980484331) (lf 810742501865848876))) (node (node (node (lf 11074084997) (lf 9297942718657935556624) (lf 11074084997) (lf 11074084997)) (node (lf 127005338427527) (lf 90169080578056) (lf 127005338427527) (lf 127005338427527)) (lf 128107668906183) (lf 3219847)) (node (node (lf 95118293049483) (lf 8264898035527627112476) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 108863999754296) (lf 855780147877691534) (lf 855780147877691534)) (lf 53332287348809) (lf 3506497)) (node (node (lf 99516071190675) (lf 8855401012569777553438) (lf 99516071190675) (lf 99516071190675)) (lf 35737953558553) (lf 15906709733) (lf 734173610880778264)) (node (node (lf 119309428007049) (lf 109962840309806) (lf 119309428007049) (lf 119309428007049)) (lf 4362592303) (lf 132507192090799) (lf 864790095440904244))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 101164465455116) (lf 57728185999369) (lf 57728185999369)) (lf 15839297676) (lf 3457297)) (node (node (lf 25840603750407) (lf 7379517370382741323804) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987412517) (lf 134151425392676) (lf 64324987412517) (lf 64324987412517)) (lf 15101272217) (lf 3359067)) (node (node (lf 1237015) (lf 8855256902879259574312) (lf 1237015) (lf 1237015)) (lf 101717107974297) (lf 16577798375) (lf 711654507528044572)) (node (node (lf 103364630315148) (lf 9298122882434240004148) (lf 103364630315148) (lf 103364630315148)) (lf 175926223028284) (lf 16443662547) (lf 12215148598))) (node (node (node (lf 92918464454791) (lf 8264916047727113371672) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745452171) (lf 135249460641806) (lf 11745452171) (lf 11745452171)) (lf 16309215443) (lf 3359007)) (node (node (lf 10671480967) (lf 117658213859356) (lf 10671480967) (lf 10671480967)) (lf 6936804533563976614036) (lf 15101321431) (lf 3457393)) (node (node (lf 100615582834823) (lf 7896017206044386557996) (lf 100615582834823) (lf 100615582834823)) (lf 417835) (lf 132506789159081) (lf 864777994370547742)) (node (node (lf 1351843) (lf 131953610063926) (lf 1351843) (lf 1351843)) (lf 1646789) (lf 7986667575) (lf 1008923975214694486)))) (node (node (node (node (lf 1597579) (lf 7084252365015470014480) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 9298167937122211463254) (lf 1368103) (lf 1368103)) (lf 7047028807) (lf 16980517089)) (node (node (lf 9597722763) (lf 123155503644696) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 101166210285606) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 103367511432038939215151126) (lf 3391797)) (node (node (lf 14161191059) (lf 9297969747952281223198) (lf 14161191059) (lf 14161191059)) (lf 7010591510958326464662) (lf 1990891) (lf 810737552788455440)) (node (node (lf 10330428896601853558792) (lf 117659287601196) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12953559221) (lf 16175177957) (lf 1135001672419213347))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 107761266884616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 128106595131529) (lf 3416479)) (node (node (lf 9731940485) (lf 6715389547731715719196) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664227982) (lf 118760409858116) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 5973401625) (lf 3195205)) (node (node (lf 12147925139) (lf 123155906297886) (lf 12147925139) (lf 12147925139)) (lf 3825655833) (lf 16443613413) (lf 810731500307120152)) (node (node (lf 7969822186296669536392) (lf 123156980039726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228243487) (lf 16040943791) (lf 1008905283517022260))) (node (node (node (lf 13355835527) (lf 6641530511643681980440) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 101164465455116) (lf 128105521160329) (lf 128105521160329)) (lf 15973728454) (lf 3162391)) (node (node (lf 96216999387275) (lf 100066027552796) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 135251071254566) (lf 64324987297813) (lf 64324987297813)) (lf 778333) (lf 3318163)) (node (node (lf 30238650327059) (lf 109962437656616) (lf 30238650327059) (lf 30238650327059)) (lf 106115288703145) (lf 16040911015) (lf 810737553593761820)) (node (node (lf 1288081174635470870) (lf 131953475846196) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 12953559225) (lf 2007157) (lf 963875879145463872))) (node (node (node (lf 84122371432581) (lf 95667712540696) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 127552879132686) (lf 24741897609229) (lf 24741897609229)) (lf 14564352149) (lf 3490079)) (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (lf 9002857884217955877012) (lf 14967038111) (lf 3449251)) (node (node (lf 118208171532435) (lf 7084369473998944649260) (lf 118208171532435) (lf 118208171532435)) (lf 1548459) (lf 1080992019110232232) (lf 1080950779504255006)) (node (node (lf 1351717) (lf 9298059838636526469184) (lf 1351717) (lf 1351717)) (lf 1613957) (lf 1112522164304265398) (lf 14362894422)))) (node (node (node (node (lf 1409359877) (lf 7084261372214724771856) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 138552827412566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5973286981) (lf 16913400032)) (node (node (lf 1155085) (lf 6641539521041959993372) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1605700) (lf 1433647) (lf 1433647)) (lf 119311441649815) (lf 3359035)) (node (node (lf 1220629) (lf 7896071241543333707806) (lf 1220629) (lf 1220629)) (lf 9076653869361651826838) (lf 8929278100447367282850) (lf 963849490866397200)) (node (node (lf 10330573028832560971784) (lf 138550008840236) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12685058221) (lf 16175177901) (lf 864786796906020910))) (node (node (node (lf 1543577607) (lf 100065222246416) (lf 1543577607) (lf 1543577607)) (node (lf 22542605918217) (lf 7969732104954111623176) (lf 22542605918217) (lf 22542605918217)) (lf 1044945627757707400) (lf 3547567)) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 7717953587) (lf 127557845188696) (lf 7717953587) (lf 7717953587)) (lf 5973286937) (lf 3211591)) (node (node (lf 99516071190661) (lf 8264916056523206393896) (lf 99516071190661) (lf 99516071190661)) (lf 3825639465) (lf 16443547813) (lf 963853888912908312)) (node (node (lf 1279055281468375052) (lf 100067638165556) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 12819292335) (lf 7584211049) (lf 12080930868))) (node (node (node (lf 1122313) (lf 9297861658262689251352) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 82472901722126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 130856783495310) (lf 3473689)) (node (node (lf 9731956871) (lf 9298023790048298139676) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593222676) (lf 127555697705016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1818834) (lf 3490145)) (node (node (lf 84022336846697872777953286) (lf 9298167911833444024360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 864792845495992488) (lf 1908841) (lf 900809546141335580)) (node (node (lf 122056462221454) (lf 105565330604086) (lf 122056462221454) (lf 122056462221454)) (lf 614467) (lf 16443662517) (lf 1135012670153392192))) (node (node (node (lf 110511187370117) (lf 98966247473176) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403915789) (lf 1228822) (lf 59926403915789) (lf 59926403915789)) (lf 16443449541) (lf 3309861)) (node (node (lf 1224988445433233416) (lf 8855193846986918133790) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 65424767508519) (lf 1585320401457348696) (lf 3375485)) (node (node (lf 6715326495144419672198) (lf 7379562415175108132908) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466222563498) (lf 15906726059) (lf 10940039198)) (node (node (lf 88255274414894044026257412) (lf 9298122889031309770816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15503794375) (lf 1693418338862694456) (lf 16107462768))))))
set_option maxRecDepth 524288 in
private def p23838 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bee26e84588def02a400d46f1959a091456346e18aae08d236fc65500011b5627c81e28da7157420545498aa2102a0b0c18f02c108762a4821c8d670e4c59341ff83ce07fa0fec1e703f90fb61ed83ec844307a4110421b83d2086a33cc6b30cf119b6359866c8d471b8435146d18dc21b7a330c6e10cc11a2637886888c9f1bc432746998dee1a62350c7030d4118ce38186328d9f1c34367469b8e1a1a6a314c6fb0c51136e36a84da8d9f1b3c26d46a38da6136a350c6d109b50dc635183708c671a841b840018c660002318c631000118a6314800089df13042774b65835e2d925d5c1ef17a52d1e0248baa8dcb0eec5a3427383e609ca11ac1f1046908ce0f88232842b07bc10a421383de084a107c1ef041d08460f78210846307c4118440b87ca102a106c1ef041915661ca86e4894715642514b6780ba2d9a5fec37d06f60c625fdc16300350a7606a801a852f0a5c1bb829c97f316d42e54bf7829a004c0634b2381ca042218fc43107ca127418f46a5877e2c8a343c6a50d0d2fd627c845687f72ce41e4421d83d20fec151821c97e703ac00d4b7b80b62dea5f8c47709bd2fbe22884de89470f9402d84a30815191e37d86468d3f1c3434f837097db17342f841ad835a1a16016808a843f0124342821e938707c44e146858d0a1a1a5f5c39905251ad61be82ae87d70ee418b837507b10586013810f07d6058435a86578df6195a173c2e705c60dfa5f3cbbb17792dee2a883e5085e2f9a1fdc54907f508de0f88236885b154421685330ae9068e0d18b7a8daf039408546c18cca19c228bc27106fd087e0f4854b043d0876360851704391a1635286c31755145e36b86848957145c2dd44a9895213742554be981b2042218fc55900a2102a18ec31d06f20c7a379c5310ae9192e379864a97cf127c2054be5800a000c0bf4be3800606025b2c2570872024217cc20502960bd617c837505e9129627a83fd094913be2778502938701745b2496d827a122a0c3c18713860e4c4b6418787120e0c1c289728307061c006818297c32f845f18a9104922aca5f1c24d049e2a325f0ca3d146a092c5174bdf83de00d41064bdd876213ac5c34bdb822605325ecc4cd0a052f5e383868f8de21a3a5eac26705512f4e2a0821488f711ec26f4bd1812e031a5e7c5cd0bd12f362e6853d0bd12f2e1b98bc989e6078a5e3c0e900352f161df83169787044c0c04bc18a0e14242dd4bbf82920bca5dec09701e917e627a84de8beb17d428885f896672ccc26f4135826a072a11cc1f10ab608e25b5c3bb16d52eee27c81e08d3b1bdc34e4bb98bde22125b4c3c316d12ede1dd85ba976b13cc281406b83e609ac00d4041808201aa5d9c3bb07b12ec606f810a975f11ac2ea4bad801e147a5d5c54b07f70f741fd4ba985820dfa5d3c1f10aae147a35ec4f108b1190623a84de80d70f741fd806b0d7a1bec3204ba584d20aba5d1c54d0ae51c061d783ca8c6f1c0431b8ba18db613fa5cfc38707992e762f78b9b8e0a1bd62ff86398c721bd25ccc3890c0d0fa61ed83e8972f2a2c552824115292e56026808a972707c42ab851f002208da5c8c4f10a052e3e2e784de813709a404d80f48d070f043414b87970e13fa5c6c3ef08912e2e1da815103ad2df61d78b7c971317842ed851e970f0f3c5c2c6df0dc21aba317c49701271b2433940918126000c048462d800218bc316465d8dee19725c1c47909bd2e06164837e96ff0b0418c4b7d87120f3a5bdc11303092d7e1f181ef0076006a37ec46909bd1ae636b86b88cf71bf433d46818b9a17da31ac6350d0119be5af866e96f315542ae82b096e32dc43374b7783e208e25bac0f305692dce1d283d296e31c3436c4b6f828e04d400d41418262050400d4b6d8a2e17a25b5c26905692da627c80f303c52d9e0f8855d04711bb62d3898e8cab1bb432a46b78dfa1ada5b2c55d046d1b1638686c496c7199436d468d8e061a325b0cb110db52d7e38686fe8d971b8436546c98c721b225aec39b039919fe35c86d70cfd2d6e1cc8b3e96b30ea40e64b578bb20e3c3044b558ac607e45664b538afa16a22bcc269056115de2bb85070af12d460fc8a8c969f19ac3844b4d813e161459f4b4b80c228ca377c14b07ee123a31dc63b0ddd2c961c88b2496932c4459d4b4787320f6259dc38d16752d161ae83d896870d6458142b986420df415c4b4183e607d41bf4b3f84d20a6259ec3a70b4e185259dc4e50bb2182259cc6a90ccb1c0c332465196360f2a31ec63d0ca12cde1b08a9c966b08041cf82929667046c0f04b3185ba1aa434bc7030d2d2cbe1f384de965b0b845904b2b823e2ca62eb848a964f161c1434b2589ca161c3054b2385822c86134839f06fd2c7e27281c0963b0cec2ec83cb0c0e2c6e58886a896330e8409d81ca962f086454a46e589ca1822358c14303751a0e0b581e08c7f1bec341462b8c7e1ac2282c62b0dca141234ac6f10d291a4e3868692962b044c00d4b1388d2122a588c7030e012c3e1d883cf161b0764585c6a716131c3433746778dc219da583c09f05312c161ab8b03872e0f62580c39f05292bfe06283a503992bf61d78afb870e0f3c05186af15f3070c335c63d0cd52bde1d483d3827a072a1e8c3d306d20f4257ac4e3070e0702579c4eb0762075a578c08703752bbe19783ad07a1) (q (ReplayFast.packedGroup 6 0xf445be83cf068a0cc41a389b7076225844f58897044624dc1608d4c9b0323d4634c3a118d135fe0ae84ed03ad35f61cf81491af703140e74d7989ca33ba6bbc3ef091d35d659284e5169e33ba6b9c34307a135c6103851e9adf0df414d4d6d8b5a16c428f4d6b89ea11726a5c39f0416351e13482949a6716bc2d9851e9a2f151c6994c3b8712345a129c253187533ce2958d46856f01cc15b4c8188d233ca2aec4ed0ab931f61d08c8098db0e346364311873e31f208cc1190621222e25c888a986f0e546a542138a6a084a58ec3bd17911b4e1c48b1c83cb13e40f242918a760a4201dc03b186d017602e86d2975700ec5d54d69877a34026b3c4e3071a12f427f8b631a2935960e581cd012e2dba63dc39509ca199458881c118f615626b1c3a3028617941794d6184462f126afc385079107961e180f303c914e629c8448817302e465a4d5d844e16cc2bc4d5b89d612c40ae849715e613641444d5989d2138c27f4d5782fa2f4a317c62f03ad1b7e04a80230dbd3556276815303ad354e07181049aa313e46a7c0e303c5315e1df8c569a9b05ac1e083169a9713940e14d4988ba2ef402b8456852300d41488214893b12742fa4d4785ae07f26a2c05303112eb61ae8258843b012410e401180222eb26a1c5c30b7535065b0860a9a7f177c2ea4d37806a34da695c52f1a5534f601c848e9a7700cc0824d3982e606d269bc53b0522084269ac037088d34ce29082470acd34c627283950c1534be58583cc989701746254d2d8d1e1ab236fc6df0251150e1f28456804f150c0134d2b8b9215ca694c3e30891349e2a9857296db15442b8464396da16a2034c64300d13496262840a9a4715f45d34d2184120a4a020c41900811bae23f82f68d7313ac1b543ed8dd61ae41f64d1f87620f322aec15303a915062ae805d0a813476111835504c1346e0a1835b036d34662c585970a3d345e27083ca9a2b138c6364d1396b200cc6654d1182ee05ec00d4d0f8b3634361f784469a1711a426184889a1309bc15a45e387c6111a2eec5dd0bc6147a683c3c109ee05f40f04d05878205ac0ee4d0389ee05b40ef4d0189ee05b40f04cff878205e40ee4cfd8b36113267dc4e319dd33e61d4859b0c2a33de5c1844699eb138c6778b6309fd100e2b4840308752dc606081ce86d70764144cb7109fd0a16144836b050933ce2628cd099e313d422f4cef8722028c0e14ced89d6249a675c223056533a6037810a99cf088c12c4ce586ee335a671c3851945338605d8cd899bf02040864cdd8a7e085215bc35504520962159c2b706f60aca66dc09f19b304f40e44cb5874232d266bc0e50b6a0ad266ac59b088d334e111831c99a304f42444ccf8276332a666c0bb16b1332e1d481ca999302ec0e44cc783ee0a0a662c55b0465330e2708b56998311c408e4cbf87762d1265ec40708b132ee1cd83d2997301541184cb79386116a251c4a30da60c6265ac13b039d32ce29d821098f7047c63d451187762d0a255c511095532c6112822b06c532be02c8230995b14ec1074cab84460ac2654c20f194f14fc29d8614994b02ec5ae4ca384ce0a1a650c40908b531ae63586a8993f050c0d84c9d84562f122c6c5990b1a147a64dc0770219326610b8c9898470ee46114c9981ca0aba64bc35107b1325610082ee9927036404e4c9185820bca1e5c3cb191f2c6c3054c8d876a13b40ae85ef03b60c34645c69d0ce532262ab823298bb0e9462e4c878b6a0ac2642c22b01ba0aba641c39509ca16143054c8182760bca63fc20118fa183c14a4c7d84020bc263dc5d705e531e610c830a899313245c84c7782860bca63ac4cf172131ce05e844a98e302f414c4c6f89e61a0a632c3c318c931b609181c098d72c445ab4c698292072a633c3bb056931960708bc898c7154c1194c618a7e083a62fc7050c72180a62ec0b90399316e1dc834b1605316601c820c98af088c1574c558a6a083a629c20f041a141c001823498a300bc1084b1580a62c522c0c58106fd309602a8c248dc301543704c39806a0842615c52d1855084e12982128a83150401d8c38989f0ee45a145818b0209ca24cc49b0932137a626c2c1063530ee02c8c3a9897157411a4c498c5219140534b95834e2e52618c53f04251ba661886e8988f141c1084c45873e2cfa621c143162531060b3811c987f05940354c3d88d217e2378c46d023919fe2a686f087d319fc1f44c3b8aa614d461cc237046a084c3528210986f15041084c35809a06940444c33805e0832618c67b03f930be0288433011910de0188437011930b61d081ca985700a41f44c2989f6189a613c59f0b953096156855716ed0a76089829d17851b8615686e098470d4c1ec428f851e15fc6084c2189fe1a8436d4c1f85820bba60ec55b0469306e24282f0983309c428f4c1789ba117260ac55b17d9304e2c08c11813209ca607c54d0a5e170c2b94c0d8d560f42605c66515e930261bb81cc86230c440c24c0789e22f62407c4bd0962203a602c08f00560422601c137023918c631880d298030e6c0e54bff877a07725e9c3c103b91bc62e385708c971bc456546318c9618c235bc4f303bd14e629c844a85730efc15c452389f2077a013cacd0a46009c37486b707d12c9e27884d4911712c425e888a959b148c2b3470d8aaa102a381c4f108b9) (ReplayFast.packedGroup 6 0xd2c3c3839f06b20c8c511801d16820dfc0358005187a0612035c26b073e01ac688811305ee175c54a8a3314f62a2c11f8869129a22bc4ac8193173a156200ec275059603dc0488089081a001400e8031030a0ff454a8a8b153e2a845a3852d0d7e19ec0ff42a3952a298c1518aa88f9b250c5a58874851703dc114835706b20824044854f073e0dfc14580fd946603f4526454f84520d5c1a5839f06b203dc0fa837d05860b84149854f0f4f2f9c0ee454f8f0e061427b81e3012e153a3c3c7a70f9a2c5c3c3454f8186006a20dc02b01110cde5e381dc849f312c10b8233191233141188cb90aa6016412789b68623250c4d2833515ca17bc67889b0849f093c12180cb123633c419a892d0bde2b92127c94d1c16297c6f1830114f1090e5138de3049e29da11cc09b177a0a6211ac3fd1cc908a6728839f01ee0f644d48243046a08e4114841b1cd60b041888201073e0bbc72883d90fb60b2c683833713f6120c44384b71476018c731441b9ca208d4100839f04720b04177824304520f643ed82cb01ee106c1bf806b025e36040454337858204bc6fa4239846a0804121839f07b226a411c82630aa62ddc02a805903ba30fa11cc39f07b2276c11a8201048626a43ec87db01ee013c11c8887066e24846d480cb02a2297471e817e866f2eec20d8201073e38f472e84f7066e078a20dc201073e00b40158b34866f34440358da68473090c0278239046a09545b3839f07b2276c4d480f700fa021c4fa8e67124236a40658a6714de29ac5328301083629740d38a68846b090c1cf83d913521f6c07b8953153a0cdc160837f0a9e0c6c2ad823500aa33fc61fca63019624822a7ca9d066e0b0402c82350aa62a94125824f151628cc1048c3f1c7d0cde10b82331b3e154c1278aa484870e7c1ec89a90fb21f6c121820104b60cdc4ed82c106320c442a785cd0a6209b428f4337873e0f647368887066e2a72737c02b011539b61cf83d91352090c100825901ee01f40398e671cd724846d48e698196298a733c7d90fb638a2121c39f07b21f6c07b8953162e2a7454a89db04860b0418b8a33009a38fc0b28df49ccb13d422b4a9b8ab6015411a4a89823e0bba124ca9b0492090c5444a9b946208f45174245953609141218a3c95372a6c1278a309cc736044fa4e3f873e013471f80889cc305ac7308d4c9c5313e40f08e2903c5398618d855b046a01540ee4e3f841238fa72fc06313e9397602681849cb739445024e5980560a4a6fac39f06fe37d409f806a9caf08b41584e55877a0f622abc2b5055e155c02782369ca708c465c805903b908e602782389ca30f1c3114e4f85760bda726cbe518692dd61348b749a9716646a54b7587862dd2725c14f03c12cd659a837d05dd392603184bf033d390e6448e429c8f03142254e458df6129a721cb671972116a720c15114fd36ce58f8559023e36ca718c11f1c6138fe01682ee9c7b0b0c08982ee936b26d44f44e3b86fa0bda71cc3890c1138de30a82eb05292dd62da8b749c6b0de41618e33978e078a718c09f037d38be24284469c5b0de46b14e2b813e080414b4d39869e34e2714c163178d389e2cf8296994316e400d8bf3194117062d585c099c734b4671430381960c0a712c34f0582358a711c3451539384e70986269c43028c5264e1f840a0bba70ec20505e9386e1d18e0c9c3317946cc4e178bca2cf270ac42d089d384e6fd8a231c230e8c707c59b1c1b179430a49b592be08644da436f8b3e0dba705c943019623f2704c04b00a606ca6c4cd891441380e27c85b51c05381e1408e0583ee0bd26f9cdf311d1380e079845c9c0307d46dc4dff969e30da136c26d06fd0c0e584869306061a7a6fec99b1af223d25fdc16917f537ee30286229bf3161c13382829bef047c02f81b09beb0e7c1bf82ef041201aa6f9cd7913212f1e0778bc692db1314234896c9be330dc1b7c09f08950c2e272860a85430dbc150830a9bdf0edc0ec4ded9622182a5f9c0f117e537ae1618b209bd313941ca8de10381379e25681b89b8b03b46e24b71828a2dc26f2c0cb076e363a6f1ca6519722a5a6f0cb4f0ab1377e34786689bbb050c1774ddb87de342a6ecc133028a006a2ffc5d70bfd375e59c83ce9bab2c2c1e74dd387620d1c6978d549ba30bd401d848e977f0e845df4dcf868a0d1c4344dcd875e0ec44874dcb82860bd26e4cd1103c130661be83771831371e447815d10c53716073801a9b8704bc00d4dc183c22ccc0c24dbf910227940a9891a9b7b0b142ea4dbb85e20bcc01c82108cc319843574db98586006a181c2a50606074a6dbc39309ca35e45a7860a9b6b34dc17b4db38bae0bda6d8c03505ed36be1588daf056930665a08c1906fd36be02a82369b5b2ce41e841a383460bda6d5ca4d01f2298a6d4c09b177a2cd26d3c09716693696162837e9b470f8c1f2843a9adf35bc17b4da186fe2d04136851e9b3f28cc54a8d9d809e08c2596c269073e2cb41494d9b86de0a9a6ccc3ef09a2123a6cbc2e106fd36560a481ce9b2711ac2434d91875a1942668c4d119a1363e27681d89b1b0ec40ec4d8b874a031414c4d819b0227526c4cd7511e9361e1e0837e9b0b1a3c6714d8384da160a6c0ca23140a34346c086a91b0a360a6c0c585140a0e246c04d8586460f426c0cb110c1613946c04d838712))) (q (ReplayFast.packedGroup 6 0x9c1a5862284fb008430a8aab088a14ac54f842307d207f20c9c59b0895009e0c980270487384431341938daa0d641ab819300be367c4f58961043226da0c9c9610486064a013c027072e188a013c623004e007436a835906ae0c0c52681cd0c9a09f4051885d00c222ba326c3bd01ee28cc0488bbb186a0134002802d0062342c0c24303803a19345ae8786804f009c3114145883600ac00580c6804f027c1818027185a051409983bd16822f9213ec86f00c224fa013c0f7013e0c0c61c86d506ae0ef46628a33004e026644080611299009e00e86d501ee027c1818c3906ae0ef46628a33136e25e4133861f0b7a2d044fa809905c60b8453d8a8b04fa17142e4844515522a9454f8423049a009a13ec01d0daa0b8454582bb154e31fc27b827d0bea1a7c55686630bde37cc50b4099803a03dc1bf8099018e000c019803504620bdc54a85d7136933165dd804d083525e61de8979127e394c58b4c7f965e34d459a4303803a193450283031335193600e86d506b20d5c4db899b112e099c51183930c9a24da61fcce317452dc61d08b70936b26d410c8943115d30e636a83590c4511c623884de97cf0e840a28e1e97cb13e45978e3297470e141e7421796121a4c0e982a5029e085c18b4b9d8ce62e4e32e819a96d72d2c61c82ee860737341c283cf0d4e26dc1338303126d2d2e177853f05e52cd627c8e34965b016c0c2453d88ba16b429e4ad58582361a36acc690da92a6e08f8cca94f32c242ae49e985e20dfc0fb8265050526a60a48bbf05ea0b146b8427b84f618ca4a9c2f10a7636ea48dc6730cba065a326c0cb0fb60c0c4b0864d00c203fa36ac6d511e9243e2cd86148dab1b541d18953136e246c1c880a304ce2b54596890e930704fc70e46d591ea288c27286d5136e2bf448d49218c16221e04f87d98b0a112a36ac953003a0b2c53c87d9140626a44c183950146099c6bc8ad51536243c1b988870192032c36a8920910f19a432780ff1b02221a3ecc9b7072e254c00e8b3513321f641c88267121e0aec56a89e91332099c1d9869e95ab0e44331868b037e2b54140490f87220bc417981f7023e243a59ac9b7072e254c1ca891b0146099c6bc86630cd21a3c14081f705e22cb615d82c113ea1a7a590c26705012c0e12c82630aa62dda487c90f037d2b5608f8e049513112c223803717a129e64a9801d14f2280c4d48983072635e405182670cd21a3c5444a9b85760b0434f83b313b529e61cb89b71caa29e2544c1431c0d29e64a9801d0fb6246c1c8826718ee0b045118dfd126e0c0c3314a7796360f3a443ce5f110d29be5de800317a129ae58d855894d30ef40f149e9858227a2533c3490339297627c845c944f0ef458149538bca254a4fac3b313d5269627c868286070c0c4f549538bae246c47a8a23128737846bc491b803a266a487cddf050123ce1de8b42914b092c56a426b8cda09aa43ac16b058208a454d831a8fb70edc49b47d99332028c479478791ea028c4cd46f5920e028c452453d88ba16c428f8d190a7a111a122c2451566378c1238a348b23091451a8a97048e2aca04dc32f1539007604d801d0b2218be2ce86268c1b1bd435545a389da18ba2c8c01d073e3832188c1f71511093e2dc8237055d08ce0b78c9c83ff373c4a98349110d026e1cf801d01360d5c1ec8357073e0de41bd8c7e8137258400e823303fe0eec134824f0b22168c30c834b1642026c162831117462e4c5cb4311846607fc1dd8269165a0d6407b82b116d6015420d8786849f0e7c71b41ff92c208cc1a58359048608cc188834b06b200741cf81930c1a07fc307809b005a38ec1274243842e090c6cf460d84660c441a58359032607fc104802b052d064e519819300c221d20ffc23306960d6407b8c3501122eec0ff409b873e0b8404d431187aa08ce3728232849f0e7c1048e588487018444b4233873e395449b823318b627aa119c96105f6183410b8b67046632246628cb91b3a154c12180cb06210076728801d049e0eec50247cd8b6a0aca127ce51049e281235fc395163d153e1ff845a849f00741ea861f003a0ee435f8b67077a0dec1cf80f7049e080414a85c90b8a098c2a7845a849f00741dc86bf077a367412746bf803a0dec1cf861f0d7e080414a85c904b51afe00e83b90c1a27aa33dc5830a3d18364b08b17136d153e0258da8803b396c2a7835706b21afc00e826901ee19ec117860d12c21e1e5a588968cf700742a7834b06ae09a433d8dae8c1b0e7c20d860c8d7f00742bc867b8b6a187a306cd210111153e372801c84530b0418b401d9ca208a400e8a05042e0d641ab834b1b3a08c465c80591ca61afc6cf8a631c16032c0308862851b018c25f819c803b007472d428b872a36ca135c70b0c19026e146837e803b08a41a5835706b2007404d81ff83fe09ac4d288751c82243a135c54f0096298c70580cb162e246a0ffc04d00a609aa04dc39f06960d5c1ac80f7051619ec0ff8293013636aa0ffc0f7177a106c0ff86bf9286269443a890f00c20544516467b86b20d5c1a5828b01ee082404487cd0a9f064c434894d1c8223f2145c0f717ca05fc044801301ea09ae3e681ff8326382c531401d803a13e40894193962e2d2c440411383c2014c0f1401d98d20072035c089083600b40e7401d97760a2c2a7822906ae) (q (ReplayFast.packedGroup 6 0x15242a88d110a1a15d2576c38703852ba65748aeb08262bb2746c1f305292ba620e842515d1008651d8abf0856008268bccb9183a313254cc17304511ba62b58b768a4314c429a82f080432afc51d8ac115322a3c2908d1700421ba2745c3b907762d9a744c9451caa240a743c3a30bba18522eac5d50a3d37661d08e0105e60bc40f78dd894f313ac35c84ff076a1b644f38a7911093a1656d8d1e8dd7052c10286eb1d092bc61ad814315e120b6236882c9ce707bc7394e8582963a0e102803c93e712e44f94a0d89722832740c0b7003510b6223842d08ad300e1618c029883138427188b08a7714ec628482d85863102144c4eb05120752415c82b0d7620b273fcaa3154a28cc54a824710cd39f62f382f098770cc461d4e7b8bbe2eba73cc3ef088536861cf8da09c2b38542e54e778cca070a73ac4b90962238a6e1c0331b8539ce0f882589b2f0c8c1e64adb870e0e141c488bc95a3009c5314ac989d60a240eb4a4187622c32172c2e51b2d28fe4bb883919ea2332017c03b005e110a126cad1147e09041268a40947f28fc1238ac895a32b44523823f15b5219e25e84b910cd39c61be837705ed39b628f894d002d39ae11e8a8a9ccf138471c460d8c1a0f42731c3a11b732d046dc837e9cbf2c6c1e84e5d89d61b3a723c59f1c8d29de1c48a771c71396e2b286029cb302ec0e64e55876e1ae21b5c4eb07620daa729c4e9170d340e0718d029ca3038c6824e4d88ba137c23586d49c8b02040854e418782354271fc3b1126d353e0a984b7076e353a71ec3b71aa9371e11685b905650c2e1ca8665162230dc185809f052d36fe25b81531a9f2e746aa42cf859e180a6a2c4f9077a353a5a9cbdf18b2073a2c0c5811b7d2d2e2978b52802f377c00b851e966b2eac10a853b088d1a0671b8d448b032d2c6e3431580260b1c2c041a3862a344459a8681034538ee0d281e0805f00bc0444e378026003407a40178022005c07a4e3584b6096404385709c1b0d6c102807d04b10c361da830c9b3703c41594c7984320cd46cd8c78827304e47064ae182ca2b82719c4f91c95372627b8dc89c430de45b54d7b874a35ea70fccad1c3b2f7c5d5844c9237246c0eb4e1383f22a2a706c0c1039105f60be81e49c170e243054e0789f22e3c6b64e0584ce0e2c3194dfd8b3e362a6fac32905b90a0e3468633059e0a0a6cfc4691b3d37ce1928d2e95e313445784de5874e0dfa6f1c22306aa35325a4c38d169137863608de49bbf005400780f4852f161414b4dcf864a1d0a4edc3a70b4e09f459e49bd93b626f44e049db86760cac4ed4dcd85920c626d9c2bd05b536c611183bf0af1175623985d49b5313946ce4c978772325a6d3c3fd0881367e262848a9b3b0ce41fd8c6c9b1307bc0f8825a9b0f13e426f8b2f167a169c2368479089a030c05983e9066d2d161de8b449b030b1c18d4d7f89ca0ba26b8cc3d1431349e1d689ea9857096c61582609a4313b450c4ce38a7e00d410a4cdd8ade0fbc2688442998b166c54449bd866226f2166c2cd0501327664e8c5685630ac41aa8c9d86fa3582645c5b519d52e4e5c9866696932d243548bf786760f32571c03317ed2b861638d608c872b8c3218ae09873032462b4c2b805e33721f5c16b07d5190e29b8642981f0ec41e74b4d87de22562c2844e8cdf19bc5ab4217876e085a174c2e916751e1e0fb82968e870eb41e6452b872a13943328b110a551aee1da8d7e8c6b17644a1452b986e2d34305441b8cca0702186c15d09da0c3464581d685db14c42f442e98e1219ac636426b89ca0e541358c3684fb0a6414a803518610076690801d049f316c31341fd8bca30e2099c03500660bba04cc5ef1431009e07d8a32803b00746908626803b026400e802716b21e1c5264027804e026430c83bb193a0e8c1658cc506ae093c6658d1316820bb409982e90c2a2aac545852b144211142328a9f005230ac35d863503fa009c07b827d146603ec0308a630e862fca13ec41b0096013c4fa8c0f172d093e00e8cc506ae009c04c8619077632741d182cb01ee00240a28ce30c2a34dc2d0824f14662a2c5a0837d058a225413e86d50562158c6938aa49a6b10f422183ff0ae53486708809899c7179404c4cb5870a0a0a61cc3a312a61852469c2f300720bc2004c0170012031a431c56907fe10fa04cc02716d2026237ac211005e0bba04cca230132384a04dc13b16d632d204ccc5b0c4631a400e809b18720d5c1ac8397004e007407b899b0dea0264519886300d6013c02587cc90c7026451980f711a6051471046f598d20d641ab8961003a03dc67188630dea018452681451465338e44b80f702a2018453f8e4d1465026e64e8cc513d6281404d8896998b009c65bc397176532767098b43004e0eec7094c7f8b6a117258fc4d9092d257613780b10139225644a806112b91b7e1ca8b1f0dbe30da5ddc3fd177530e66c4899a985b00ec2274bbb89ea39125a5c15502a224b252bc11f039d27d665b82b2849f093c0198db0936b0fbc244497984de02724a6c1f303e20ac249fc22b193a014c159430397e60c0a440cae1159609fc52b421185de2d2c108485d844e0aca36ac5b70b72147a326c46909860fbc24343e982f205d400d430385663424115801a849f2f44063800b04de093c68440278daa009c1a582430daa) (ReplayFast.packedGroup 6 0x84601b85b50b8e076c0108d450216316c06484530dc2091410884359d1212b42208866842332946204133875e0eb44d340379c222a240108397138600dc2e48435021a0f641bc8e8b02660984108895308fa2fba21ac0370b9200844e180e50192351430c843503b611040868445194a115c27a888b1b2a2ba4074ca430842291a01bc9c30b9600dc22880e90ade10b2074c0210b9600dc2a889c301be30f420540378042270c06c80df1a8a0e5c0ed844b088e178c22b803709ba13d462d8e010306300c5af80e88a430e4c304443589f600840ed89c3086a150c2b585c904c2036406f80e5072e148462d8b668a87150c21a84fb0ad7166c3114543886a172401089c301b2037c0ed84fb072e14842288bf1072e043471083d88a43289c736443589f610d401085cb1386036406f81db09f60e5c290856b1ce615bc2b684d509ea11a42a1867b08ae2dec601801b02661baa290c3970b962e7c1ec83790a4236ec2418b6a975f0e440e14b9f821a0082583c44707c63a1a51dc391184d270e0858020905b0e246f641db89f6076c13643fb87f6070a22ac12f1059076e1ac86b1072e00841ac83d906f2042c06483ab1a8a186465284ad028613140d882f30416053c2eb81db0533082c27f827b89c2138c47c420b89d613a449941db8db21b6c5848b1103b622a42ac893a804331a401040e998360bba010c27b04160084256845501d213ec56882991c2920ae24084468533186462d8e7b1476208c27f86d9161220445c5883e84f713ec13d8299199e188a14cccbb04f70084262820b0b8a386c27d8623041616d42e28021095a11541cb861906b2316c5838a3b1386206c42a84e3072a208c27f86d90db62c24332829918f620ac61b882905760edc13d4b0781d22b42534c0cb1ca928ee2758822938736bc40d8855072a182c38486d11ab2212a379c3b11aa9127602c8bc28533199461b809f073e0a641be8c7a85c331ec61b837d160d082e10584fb13861bcc170820b004203a427d839706960f5422d8c170b960f9424e8b41187a13541ff8d19058a34fa379c20b09f61bcc4e1c6230b36172a170c20b01d20b841ad834f08b62b444fa8c4b048e2092340c3b1173d0b86105802101d20b8434082608de7082c170826101d20e5c1ec8e8b08b50b8610580e909f61bcc31183a308b6172c568860f0b3a254c16089c305c11bce10580e9196e116c625859115a22092340c4c509a2017422d442f819637ba105c02101d2129c5bd820b193e1a02105c02101d2129c21785510b9213ec1058681804203a4253842f09f635ac26a402181d2008434085c715a22a8c3588e968d0300843588a68804303a40108a3b094e2ebc2da86f306960d5c1ac8c891cfd008601084fb1d1a03a43404e8d86b23a3a379c02109f63a3a105c35906b6188c379820a94771104253c5c708b500be27a84a680430084358802e901b016c205400b8016000c063467b83ea19ea017c02101d216f416584fb14d217142e38e1b0c460e5c1ec8ad1005e20347468a3a805f11047458261005d3a3655f842b1091381e25e84b9111919ee1be82c50cf5008607485bd05963a4c1ac834b06ae2ebc2e285c70b6a3224568802f101a0084407c03b088d00be22083fd080200bc4078020975f3a4c1ac8a6981d2116c340caa315a220341fe880e88ab03a427d86810b8a386c27c84548d0303a452e445594d2188a11cc3910381082e1d18614830b2e141e840e9830a16d42d885ad08aa03a42e2844707ea005c0d1c46b09bd03a6340839f04720ef41ec8239077a03bc07481850b8a1a041cf8d1708aa16c41a581e1088e0fd42f18e0707ee35b4700820b03462eba70ac5c50869345e0f78e8c951313ec3114a27888210fc240847f07c60fcc70082f28d0306142e28c69151108e60c285c509f610d20c2c18509f61a0412686230dca1a042cf823885c31644412405580aa345a11cc68109f60e7c51381850472014c223844b1a920fbc27a82e109aa12040d842e18d620b826cace15135e39544954681830a13ec6348681196e3a42340cc69144e061406484fb14de03f46628b8d0c46316c61e8681193e20346ca4e7b89c2138c40c4e1589c2138c4724d959b2a36be27088549b2b29e44114c27872a261a513c18509f6289c126859f0c46111c1f78e14944f31a46628a270c45162e1d08d94886b386c3114185886a309c0c284fb1d260d641ea834b06ae10d474c85cb18d2165c2c58daf1cdb30f426a4daf971a0fbc2618a6f0012218c2fa8daf1cda0df473d4e999cf230f41704e97901e369c40644359d260d5c1ac84fb0b923a5c223842d086a13d426a4e97888e10b41f784f505c1203625c880c9d2b11b46014e9389f609b2406c4bd1019061627d818506b209b670886228417082c13645d580c60672123ca33154a091c54a449f858a39ea0c2c4fb030a093431183570b3e3a52170c88b154509b61cf80e903de082417082eb1a222f1c13685f50ba9061627c84fb1d260f541a581e11d2e061426a849f08ad061627c81e118d203bc2618185000a2f445c64e979d260d2c079835719723a5c2e48e791cfd3a5e74983571d2b13e421685ca9d2731a427d8e91998a188a747c623049b167470d4021849a008270acc270b3e13e407480ef077a07842a18457160a3a3c0618e149d1f)))) (q (q (ReplayFast.packedGroup 6 0x6a252c6fb0949002604b8033001135060f18373039934ee61682f49a6736b46774d2982460ce46d681be9a4715f42aa851e9a330e246074d118cc61bfc62e4cd589ca076c443865099430fc4060844898bb30dc4438d30962b05940b7876a8013002458a46f980121be2625c0091bb130760048da0983300247004c0b801236e25fdc0091cc52fde0048dc297eb002472643e980120fa25f9c00917f50c0e00483028dab002436a453d801214f24d4c00913512f8e0048d6c866f002419b4bc7801238a25d3c00917e52e960048bc6971300246504b7b801237125b7c00918312d7e0048d64969f0024691458d80121632599c0091a652cbe0048d10828300240a04b13801234622eec0090bb9291e0048b6e80a7002402948a580122e9a404c0091711147e004851e8037002400d480384b215d2027c04f034e02043fdcc1d063608c22d4c52f0b9216a23fbc11716660dcc0e547ed87620e1c271879d9bae070a3c1c339193d11ee23d84488ef707e4142476b801202b474046f7801202d437b4755800a2f8a2e6c5cd1b991d361a283d08e870e1c3a1472b868e0f42391c4e119a91c5660586da8c970e0c19c83cc8bc70e245ee441589ee2e7a004cb7b0012189c0048b5f0c4509ae06482a28013002420a8c5d082a00245fb826a882b1054395424187720902285c34b16fd10565bd87fb082a142a21dc3bb0af1105630c8009174a09aa1f3c3410c0509061a58c4c847b192c120823d11490f962588cf487c70394159400987ca0f8c20a843b0012020c268843c80130f8c004841507ce10ee3ce843b07ca0f8c223858508b603245fa8415046a178c5bd87fb100618646ca84ad0e2a1dec27083931a82291a38ac7f70e9a054c256828909c220222f1cb7b0ff6119c2f18c4b0e55178e69484151a7610ec1f283e30bc61d5421e45e396f61fec21d83e5095a115c11a8bf508b6139c064878309c61daa20ac7ed082a2c4c5a744158bc6186440487150b0a2dec3fd84e10e461c2436887ed082a12b459784e709fd1d56080845a8e47182c69883930ea91c5659784e707c6111c2c28c4b0fda1054256861916f61fec23187150e460e4c27086370c15368e1cd8c228f0713fc36c8b090f061d326cac5c91b451e0e3c1855d0fed356e1e081e084832b4c1208ade9a7f0d4c372443b87c610ec2234b9f81c22e7a21dc5c5087529e61d88ba28a330ebc1e74513817a112221dc80316f610ec23387fa8877144c28c85bb087612b41f283e30e56039422c844909ea13c404f80bb017a1fec3fb879d0ed635641c884e31cee1b6a361c0830215088611086c284d72024135876a87cf0f9c1f18cd0887710ec1f1844901761cac5c887fb0a17119c401443b882a1fb45c885130a160f941f1843d087629e41f18d3b0c3e169c2234d3b87c6002600484489a6f0e6c1ec4d15876233ce1c383ce99ab0e245c34c9f8de62c2c68f4c95875e13a42598b8698ef2e141e64ba587c6167c5d24c4b87c602ec2244c418176162a613c59d1a8d309658d8d1e983702ec0e74c038752073a562c3971589104e2098a3c861b0af419585ef06192fde1f185a7017a11320ddc08303752ce659c81c0958b0b041a582f295630b041a583b9062d203e5628ab105aa2a3a124c249101d2e96062844c96bf0f8c66a4ae787762e9220acae7082a0f8c5af83e515692b9e1f18ae707ca2aea573c40f15cd2e7e1e181e296f70f9c5b5c4f109bd2d7e1f2841f081e2aea135c26b07ca2d7c2078aa096bf0f8c54f4b4f87ca0f8c5a78ab5082e2ae25a7c40f08422af2589c5130a1615c2521ca430d7d2ba6160839f19292a661a78a988c6707ac0f6863295c303242ae426b8fda09ac57084cd0ff52b8613584e515d21b6c5704ae987c619945888895986e34c404f889495c312b42618a47948e13fa53cc0850ae5291e27487f694872d3c6984a3b8bae047c6f44a35813e15fe6ff8d3084d70f8c1f38487088e11242eb8585013e09aa2b3c57d0afe0ad2292c5250acd289e1c9858709c2182a343c3d9073a187a125caa504962a72328c3950ca234c2110c6870441270e0168d3a8e870cc43a1498389e60ef40f049798176113a4a9c59f18e5219e025808a901f2a3454b823f14691cbe6eb8af48df30ef46e446eb82a20ed456446e189822c4a365c39f040235ba360c6bf0d82075a33dc2c1069e31da2c1c399184515ae271881a8a871b2c37c44a38b1e160a23ec5a10bc21852229c38317ed114627484b109fd0fae1a983ea8883050c70c4435870e28ea216c35515c10fee1ad8982853b00946794299871a3452075c0eb12f1014e029829c82c30f6c0b0426d8bde356a122c05b09450086634802084231dcc259872e83b70e1c1fd402189f6008413640378b92386a010c021021a02f412282110b92171c01b835703b6343414c888a848b008401b83570696042c08682110b92171c064809f1a8a18640ed8245053313d42164245853209ec36d8a790cca242c5d788a8842300dc1ab834b0042042c0728cb9019204346a2861903b608442e58453101e2e5c6208434842334dc5cb8c411d1212b473c8866806f00dc01080bd173d00de01b85c51c3600dc2e3821104c2270c27d862318b63092108c0370b6a171c0108211021a042c04f86e10b2231a44aa8965128a22cc61b8b3916f9) (q (ReplayFast.packedGroup 6 0x1e6c13f8a928e8b0cc43e7472d899e2ed214dc39f05351c861b98ddc8e2f13841c4833b184a2d5a388cb6108a116a62f98aac89270584526443989d62e2a1f3ca6b07990f5e27584e3079a076c353809f16120764064810685ff13ac25e82fd89c213fa176c7ef0f661fc427085d91c71097635f811f0dc1060625b8180834307c40f983c30ec905fe05181be82e71d642f7876081eb15c412e408b89c229da03fc08b0f5a1f1419c873a801f068407a817307760ee41de83730a2a003c00c851d03ea07bc2f9877f0f5601fc0bf83591bb901fe0f8807f06ae0d643c5874904320544541407f85da0bf403f8a8485fb0c1c17f8ad285db2b9417f8a86834305cc1dc87ce81eb05cc1de877f02e60eec1dc83bd03e2003c0f780150f7e1e6c3e787ab07ae0f9c3c5872106ba0bb407a8727019629c45398a7505fa297c16981a114b50f9e0f881ef043207e456343d782e60ee43e7874902a2006400783bd02fe29fa176c0810e410a762ec87be82e70a740b981f303ea0f5c1bf41738f360f645b2817284931454286857282e709242d4850d0a3a07bc1c08397073620140b987510f0a13942f48a9f16761dcc3a241738b0e14746c482ed02e61454286800703de005424985710e8a021406341738a3a3624176855f000e07bc00a856f0c3a05cc3ab87630ebe1c5c25c84e10e8a14840638705010218e41f3872c82e71efc00381ef002a1c4413580c70e8a10e405181728e23001c00c814d0e221d223a2ca5904fe2b3a388c12314f509260f981f506fe0e6c3a283d70e2207bc0f882488e230f5c739839b072e0e043a887850f121c44272810d16761dce04f8af90e111d9607082ae8b532d043b281ef03e22e5c28d85a88ecb0e5c286851d0eca1e143c487718bd21764555476587ae146c6c485a98b522a9a3a2c007002a03dc39ec0c701f91c860f881ef17591c5e2ec87648cfb07cc0fa839906fd124e3dc85d90ff910e639085d90e2d10ce2d383a71a2d0c761de829d873a2d02108c2d3042109ae0408e7284bf19945888c5c843b0ec43bf421185aa37a20c0c4ed02a62e72046c38d1b39022e0458329064a1cf2045c735065e1eba023c4e30f6d009607b8007001e00540468025043a175c0238c4b0539011e3df821d0bae022c32680f703de0234012821d02e6097c023808b0bae06020e3c3a916810606043800f003209ac0e381d103020842135c4391b11084628a81f10a3a17c418e41c7800e005406381ef101e2e446bb81c716820f04108417394920b54527408b81ee003c01281f103ea097c003808b1a9a08741358b9502e610cc1df8492886707bc2eb880f01ee377c33e843301961dc43b984af17221dd2219c7a10f4612bc5c887a484d7097c07b8007001e022c0f78025043a07c40fa8d4d01ee2f146ef867d062e0ee40468007002a1e3c21980cb04d61db233eca6505aa2982219c007002a1e7c135c33b15ee031c527425f808e0094739421d804a011c046826b07820efc10e421184221dd210ec0f71bbe0dcc12f8e731b12103411d851b0a2a07c410e425f81ee145428681f103de10cc401825e8867001c007801501160f4c14e421d8ade10cc2dd8a9514c62aa410e8aa084d7023407b8007002a2aac135829d818e2932135c1f1004a07d418c850d000e07cc00781f5002a2fec1bf83a9179d0096023850d0a3a0d3413585e9004a2aaa135c02501ee001c00a808d008e0d5452680c7001e0ea45a083c1077e377c135808b15a109ae07b8ddf000e0054063826b07de183c223426b8752146c28a81f1121e29b42dd826b0f55009607b8007002a02340238351149a031c28d85150bae00941d4890f16820f041df86271bbe16ec381412b970a0f42012c047069a0d543a285d701ee001c00a808d06a2293406381bd064608ec3c787af0f760f4435586af0cba1b44012811f1c921ec41f7812b1546133426187b7185e1eca095c4ad096e121c23487b2804b175c07b8007001e07bc61a87b100c612fc2ea808b145e28a4012829d021e19f432a812a986b0fbc685848f0f6613343db8c2f89c211423c7c5d910091d1639a85d90e891cce3c7873302461d4a023c78b008e2d966f78a9c808f03dc17d80470f152a7e3c285d90f1114b652083d089270c6428a851d0be10236046879a886f2a9c0b0c27f15150236046816101ee001c007808b047f027c5c64161813e03f2046ccdb01461d9a044c16b0be20c82023c1f1152a07bc54581f1172e08ec003800f047e28cc61a8b65011a0224617843714fe2a8c20681ab15422a7c023849314f614b40b04def83e207bc7358a94988717946214ded84462dfa5a7c2b5169e0aba6ecc5a70c3d375e15a894d16f5373627a83fd08b137265c986be9a5f34bc0eb4d8b8b4e362a251c3b11baa10ba138c271094537160a984b31591148e07185229b870eec5824dbb896613fa6d4c39b039a36a40e54db989f2078c0898b5e9b5f12cc6ac4b85970a13fa6d6c4d703b136a64c1800916393686275842e991f0e2464783ce88f311f427c84df08d6117422c8da11a4611e430a4da188ba11646918446805f0ff40174661833e19841e64d95829e35b65848af29acb0e0c6d44b9d87622cae5ce81d695af0d1c1c48c9e8603199458886bf1656182217fc30105fa2b5a03fca8705fe2a0a03ac07f00ea) (ReplayFast.packedGroup 6 0x2edc00b8767054615fc3d440078ece1f8c3c58025002a01fc04480070e6a0e8c01b81a0800f10cc003801903de05cc0a68a7b0e66084421b81db01ea011a108c59b0c26068602f8b4082e70e8c5a08e0f00bd00de0f881ef064600dc12d40f5870e0f34354866503b606fc27181230e81022600a862300ff1f8c003801903de0a6c30b805f15162d0430883a31556053453d82d70f7d0056012878b00fe022414d801519be131a00ac29b086609240038015013e031c13580810646042c3b380c901ea076c1e684d70d4e2c240ec877e811301fc3c581a10eba1e2c0f787df0112027c61b866d0e162cec2ac87bf0bae0d6c6e540898fbe07bc044835b0e4209ac2498db70e3902263ef850d0a3a1dc43d7407f8fc60224012878b0a2a14340f881ef02e6096c1358e350c4607bc03f84330e5e1c4c24982110b9229520b9c76706b60d540b98c3d051905ce1c3835b0646143428e84e3079a1aa4357866516221b4457a8451023e05cc2f48d9f05d905ce03f872709c6076c04f8cde811300943c585150a1a07c428e81ef011238d41aa87e304f217dc556821d02e61f2c3e3838709c612c472942799a02017c311421d8bde1fca044c0250fc61d9c28a851d011217cc556862308661e6c1c381f103de08442cd8a8b152a2a9c1e782790d4e1aa434f8665060a2ebc27187ca842307bc2cd843683eb17bc55641a18866003c03f871d04d60d543e2835b0f5e0af404083230216132406487d5191a1db407ac61701e900960fa802503420eb43e741a1801e1f8a012c00f004a1f8c10e876303421c9a0fac1f50fc60eac33e41f5875610cc40287670a2a143428e81f503de0c2c54586a9183a0f4410887be83e707cc0f78beb001d29960fc82de811314540f8851d03ea0f04680808894c32e2c5858aee8f130e0c3c44a5f817613e40718d4094b702ec2254a5996123442527c5d914ed28ee63583d0945f19746064a2989c2323a4bcc03b1a7925361128d9a905b043c02186288c63010c04a8630901f13745c68e311369200e27085d917362d5a3ffc44707ee2f923fec3a90c291fc61c98e5f0c151fbe4a488b312c2256c43587e985322d8c6d747bb87d207923dcc387170d1ede19d84d2831f0e1c35386a916121994579818f03811ece2cd897886070efc18147b1898a310a3c1c3830f051eb62e18b4a8a170ee428547ab86f62dba3d2c5931b050a0e1c582828f47044c6e047a1876631e23cfc3c11b0d0c0e4a683028f270ebc61f478f8a2a2e223a9c3931bf10a861d982a08e930fdc22445bf89ea31fa2ddc4e112c916a61348dfc89a731dc27f43c5874e169c6384307817a389a167c82d0d510a4e0f981ef017a0a4a124c385070e1d4a07ac4f301ea140a02fc793098e146c28a805f034216ec07187030c4d017e3c9805f0fc503d628a850d03e207bc04084d301e9017e12484c700be1e7c3c5405f87a21aac32e82cf03e22a5412484c70a2a14741e28b91095a1eac1df85a9077e039408587cf0f16017c0408307033a1d221e2c7930c4d0b3e14f81ef151609241d58793098e146c28a85bb078a2aa43ff877f0f1610cc3c7879b0c4e0c8c1a68a7917221efc35486ab095a381431c85bf059d1e7e191878e849307bc0f8823b04922e5a3c9c5150a1a07c40f78793047615cc33e83d504791e4e33e84c707aa1e2c3c7c5150a1a362473980850ae119f633e800e8f130ec46f986ba898f1c9c03fc4c700fe1e1666583a90b3638bc487431d89f233e203fc31d00fe189a3bac387076213ac1e780f91619131e03f831d098e189a3b2c3a7184d131e07b8007002a131c0c9472f800e0054263c433018d0c7618e800f094b0eec33e431d863a1dfc18e87ab01ee377c73443e7870e1cba146c7b70eea1f2c18687ee83a7138c57e407f8c2e1d9403f81c70f0a1e241e183bf07ce0eac1e886a70d562c2432e87490a3a14542f987cf0efe054435d81d30fe6032414687e9098e0ff4252478981ee01fc0e387890782377c28d85150b7607c415187aa8f1301fc3b2878518d20f9c1e38b368f0b2bdc03f47658c361f8a3b1c3af0f551cd61a3833b0e6901fe3b38c750c361d8c0f981ef0f0a1d9400c8007029a00941b0807f149e29f405187328f0b0e8c0fa81ef08962e44224860f09020bda3b9c3871a511d961d382928ec703dc0038015018e1d862d38b3d172211fc223475783520d92390c7570e420e5c3c9473b895e35621f3c34706621cea12ecd1f07ce1aa42eb825c8dc30534370425d8cca097214dc4ef05351d7e26785028eb337846bc4757873e1c823a8c25f0d511d161a68dec8e4307d40f782ef85e228ec177429b8ece1d1428e85150be220143f9829b03e207d40f78323068e0cec18c87490e421efa14dc4e503e607bc3a8879b0eae19945888c371a622d5c04f858505361efa3abc38703e207d432d86a91a3e0f343bf83ab075e31bc18c83210f561d240a78c651afe12dc0ce87270f7e01841a6878a8ea313941c38d330e4e1d443548d1f079a1dfc1d78c650f551d4627281ef0cca2c4435f8c371a6215645ab811f013e09fc2eb87bf05ea0f445c6834f069a1ab43f487490f161a242b2806704a11d1628e85150be21d9c1c381f503de20143f987cf0e8a13941d685ef0e86076c32883e70d52175c2ec86650f7e1afc08f82f7073e))) (q (ReplayFast.packedGroup 6 0x121422644db80320e5427286bf0386043c0118c4887c30834630897887bf09a46c5409396a62a2a00cc093003213dc3fa401989b60062049c0930f01006600c854309c60f841ef84b11841136e61e871c8127024c2a184eb0032138c1f083df100e0e5426d86a30cda1c2407cc9210385024e61e80190a86138c04986cd0a8612f4258873e8127150c275801909c6024c39587d7070e0ec439883cd03b617cc35384b916121f9c0ec80f90e3e020c1eb473186620cec3e48e250f691cae2a184b10032138c366453d89a214f2049c54309d61fd425880930fa21ca61ce8c228e43167c686471d8a8613a43fa42eb85d62c02389c4f901c61172388c09f0325077e1a58cb6803300640ef87f880fb01f42168073001d0b3e167864a83bf077c3b446cf88d237344da800917190dce1b985728bef02c4060800e86e714c429787fc83bf0dcc0ef85f715ee201a2fbc4bd0e950dce0ef8373097a31a427083e107be1cdc2588b570e7e1bfc27b8e5d0e610e062c387f086e7077c65d87e507a60e0409e84e1095a0f841ef837309d60ec42fb86cf029e1a9c6cb81b486e70f4c1b987111a021e02388c4b10fe91c3e1ff80368dfb025c0d98e090056003a27bc4f70df915fe05d819280a713dc02943db890615fa0efcc3d07b5014e07181df1a82344c054805287b70f6c3fa46cd87c20f7c2758c2087b70f6c3b4416f82ca05bc14e43db87b6150c27486cd100d1be61e9813906e606821eec3bd0341024e1f083dd01251b561e180f503b90f6e57b83db0e95129628d83c103ba05d414e84a50a3d146e06d8cfe87b7146c0a983db0e9e05543ad83c11c650f6e28d81530a8613a4366878102aa053c40387d107b62f4a366c3e107be138461043db8752332c1ed80888cf313843888b568b1b163426f45f387c20f7c61043db80ae0f6c1ee8ab509022aea2bfc485156d146e2a187690a360f741f084e9092a1b2436e84ff09c215fc2f9877905461f822f9c5f30fca09761d4825c8be71dbc65286190e1e119c3bb458d88da05022bfc54309d20f741f084950d9a18ac395451b87ba0f8427484950d9a19e428d84e10ed216344038ca50c321ca423388008a8700643fc451f80360722003c3a90782001a23ac0db0e250a8e1cd825d877a001a00cc0190fca09743b482a30c36201a151cb91099e1d2c60387eb09de1fd4272857f0f0218744008d4508ca1ca212ec71d037a301c65d8c690c36097440382a30e961fac3e084b5068215842ec84ed0a3e150c30143d5823e2b1212ec61d1001006627786d517221fd400c84f30f0217cc37c40198e421fd425a80190ed211d44008617100e133c12e8781078207840ba83d509bd146e1f083dd0a351b5636a87f488eb301c5c884f10e5e1c842b085bd07b60f7426f8475088e2ae455a85a116d91cbe2de85d5878e188200cc0190b7a0f1c25fc4f1172218845f88cca803331d400c8347067631a439b40198e961c8439784bf18d213bc3e087f50bb217cc3c084f300321ca430685d50bde053c6ad87d0803313cc72c8cc906e62f2c0a3801903c11cbe4008617100d1c9e031866087ab2e441ea84750b0a28d422445d5945e1752389c0d50036332212ec74b0e261fd430b825d100d024e0ae86bb01261252250c4f103ca03cc38184590b72203425084de8e43301c3f5471d89de1fd2389c4ed0a3e024c37946f9899e1d2a37bcb3b0676397a36ac7d10d8f17d40fa46a19a1a161451a8b8c8a37146c36384948cfb15d430542a38f020a8c3b4461389e62f62308c3ef1a1a005c2d08d9305d917de1f083df09b619e40eb45f389da1bcc25b86730d92147a12ec3950c3a1f941d8834704b9177605880c100a2003a2c6c1d707621f922bfc3e107be13b425b86a10d8e147a2bac5851a1915a62c28b5a820b020c082453d810606da28fc3e107ba054c24a419f80c20cf40cf451d872e2ea20e3ce95038d117e70d85e51b6910261348375058e0a5459f8035001d09c61d4847d1a26137c0d1821104e211b400a817312ba117c204800e87670ecc10c82a48a370f7c1f086a080233664247848b0e1a0fd4235801080eb0fbc2688cd11a1a1124236846b006e02c403a8569088514562c780148a1b176c00d8211129913261c48d911c71131e02b8548894b0a74604809c892713cc12d81e088f31fdc26f44338b3e2d6a1f4c92b02a6283a110c4f108ad01260248221168d001e0038db887ab001c3ff4337800e1eea004c00700110c2e003847880eb001c03a4305800e2c52176c0071a450a8e0038da8853b001c37b429b800e1daa149c0070df10a360038b0684f3001c5fb426b800e2fd212dc00707d109260038bf2843b001c3cf4211800e1b520f9c0070a7907c600389a883df001c5f141c7800e0cda0d0c007178d05ce0038ba68283001c5d240f5800e2dea044c00716bd01fe003858c80bf001c5994053800e2cba023c007028100de0038b12804b001c2ee401b800e291a00cc00700a5005e0038808802b001c28f400f8036001e00385150a1a08ec00785751a563432007c00703e207bc5cb4007800e003c00a862100be071a00ac0150f0a001a00ac00718d2143428e85e9100a0a74555400f95fe003a003c78b0a36145428681f10a3a07bc003800f03e60e64219809f1a2e161433e84a5077a0f5412d85c90526) (q (ReplayFast.packedGroup 6 0x2bfc0d08011073a212c30d81d30eea25644c8801d139a0fa60fc809283a700440d0861b10961c7c3b88762802306840e98617143a212c0e98a01097e12840d087610c9e175427888ef1266265c1c38afb1a2a174426b86a70d522c3c58486650192075c0df84590e06047c2aa85b7002e0fa444984cf00210fa62328bd907d1193e47780a3132d1286500884b0342074c25f876109e223bc4cb81a30ba2193c25082110b4234322e8c0a3070e1dbc4d98ba30f261aa42c286651c3606fc16689d0897f12fc0e945058a0a1b9a0e9c1d3143107ce5c781f283a7189c500873503a606842cd87310895074e39a85d11402189c4258e03136623bc0e989968e6b189c0d0859b088e0684313859b0ffa121466545d18c4e0684500884b15fe23bc3a086a3126514fe59e87650a7e0e9c2cd8b3f006a09a43cd83c3186237946ae85d100be1e9400a4731813e23bc3f68932859b1a341c183af04ce0b3470240bf817e003a377c3a90ddd1cbe08d8b2c8e3b018419e819c85af0b5c30146b3818611320e5c12d03951a0e1c681c28343068450f463587322d121a1c751079d06860d08343099e2e440d0c635078e068231aca190342212c31a85d50e9e28a231acb690c6901f62b6807d1a3918d642581a10c6a26c4341892d003a27341d783890946135c52746838c6a06841a189b1075e212c00e89cd09f21a0c4f283250df23354474463583420d0c42586350f5228a42c2820b0e621c7231ac76f0df218d2337c4b9125118d61c48a29079e161447786a90cca37c221dcb2508672f5c35942138bee2d720d0c1a114020d0c1098cbb077623bc4258b430c69084e30f83430a2209a41cc859f08660a5406185b517f2084c21d41a18686187c50081a114320d0c3978359109619bc4d9472f8686212c3978735121a25a42758cbb118236dc67a8585097234344d647358e6a118c3a58da10ce2265c3328cfa8e971a8449447359976138445d88a307260edc0658da10d7219c425c8b110cfa238a397c9b307322bfc42588ef0e5e19be270893313a219bc6d0472f8b3e0b843388da10e3b118c39a42e18cca0b820d0c84b03421c7439783590c6b265c31a89d08e5f0ef45a18a9d134a279c19589d08e3b32ec47741a1877a0e641ec84f9034238ec06180fc8a87158c19f860288f32a5c6318ab28687287c449884b0f020d0c2a189970baa2e8c35486651af223bc11884f10f0211e41a18543132e17545d186a916221a9c584872f143a31fc2da80c90e3a16147058dad0e951c76110844b01821c723a5c2210da6244c5b8871d8e962fba1a1c78108f21c741a185d515fe0e241e786a904be23ba1a1caff04d203cc62b88ef04be1aa41a183d08e3b1e0457f88ef0e3a0eb44f3464f81e61c0a2eac3b11265150e5b484798f0208c43c585d5136611e43d7899711de099c4258b7d0d4e1a4c27883af0a8635242d582a9019624ca2a1c26716fa1aa41d783890896162c2c28c8f0eda135c251891288f30ebc5be87af0d4e1ab4349864f01de22ec23c8b8d1a1a027c2c2879288f322ec13384f31096238c0d1806308f2032438184590a8607ba23cc4f3055203fc2d5809f0e061da422440ef89e61ddc23c81cb039217dc0778bca8f171e0411885d51c8e1e2c3d4871d11dd17562ea87808f5f1d445be4019803220b2318c0190c611b7e00c86de800300640004629803218a2282c0190a0918b600c862c8f530ec41d7890c8f031e0450082310c3a23bc42586a1143a1194507479f8c8211223cdc3c30b3e0e7c1348d4b188a3694061805f1bd6375a3c5c4f30b3e112c22380c307ea16340d181ef0e051e0650082310eff30043bbc4f117e22e423a5cc1708da05ca174c3a1012d08c611882e90e96380c312474b8e96223c17489fb109600744e68339142e0e244d883af07921aa4332877711d21de62728c6c8eef1d2c50b82e9109626c4118862509f227ec1c4888f075e00744e6833907921aa4723899104ce1db42c2844b088e03041fa84df034616340f78c168edb2c441418b988e97287c118876d0eea380c42584630eee1aa458884e11c1616143a5477796fa26ca3bac84b0ee3119c50e43438686256a3b7c3af13651db61748a0081eb03d44ae476b818a2e323b4c3f70b191d9e1d7808c8ec727943aec5f50133026455642e984621d7450b82a3111e212c47484e5003a0ba44e6475d943e08c442582a311de118c3508a0e8eb7138c47642319432287c4258933046213841d88c8f0e9f1614231874b9a1a283a118c23114011cc61c487308e831dd43f647319366128c50042319432212c118893311261cc450f473f8db60bfa39bc52b0db508c6118884a8e6b34344944231912624cc50f89b304623682399c4bd0dd51cc6275873112b6018439989e702a22e2c19986730cba12f40ce473389c20bfc36d8b1116ae077c4e8473189c212f437582ff13ce1b6c1a88b1116ae32dc4e8423196121b6417f41cd997208c402c8bfe812f07340e580330782124c04b8bc88e5701fc204471f87720d4469b432d84320cb4569444d967a169c5c1844c8ddf163418541418bca0e8c377814106150bbe1cf820105820bba38ec34719a91b361a384d28d47167427c8cf71679136e33284da8be71a9c36c86ff079a0bf42fe8e668a871c34005853889ef169c59e80c51af6) (ReplayFast.packedGroup 6 0x5de1c580b5140a0cec0bb81fd0d510a0e316805283ff13d4238829a80a702d430c899b13aa281402981ff112e27ac19c828311e907f6388888e80a727540ff8053126e07f44f5405380a602620ffc0b50c3211e41f8836703fe266c4b0889713aa217447a447987e200d41b381ff12c2266c5a889d487e302d43e08a05016a225c4db85ff13aa0ce41f889371a0e28643ef88f5024612dc53d8aa30b3620aa1f8c3af07921a9c58486f31ae102d605a8a2087d32f7c619810285bb039427a83f0816b02d46a2880c816b266c16e80b507d2144440643e985ba02d4406835907d238944db896108f227aa1f4c0b505ba20341ac8e2d16090c56086811505350b7605a82dd101a0e7465f89d512c2158c7098c5515490b76406839d05ba32a44ea82f19c26258216ec2dd016a20341ae8081022a043405b8b3516050b7605a8729101909fe56f8c551595085e2d5864e816b266c49b80b513d630f43ae41fd861a35c205ac80d016a085c1dc834b1a6e23d41c882c1073a179470d81fd158a234c2c28223023e04dc4f4851d0d2209bc335800f037e01bc49f809f171a14d210bc80d016a0d2c16083b9073a225c4db82670fb6329447a8391042e1a2c2f28e1b05e216146634217936e2c2410b8d55019228646b58315118102d61f4888711ea225c4ea834102460e440728c3d143234840a98dbf096e0db405a819b09b2196432d865f0d8a199434b863b092a125c0df82dd05b20fe413f85fb0b82116a443c3e911ea225c4db89d502461f6c1a08dbf121228621f4c80d073a1c7c4ea83e912c120364438a048e5f203460d4283875a0e141e482830d510fc66b584df08de084219bc3c3187a1cba0bcc0e309f21174255845881d703846ab84f903ca11740bc817508b20a6c38680eb08920fc419b428382460af4141485d824607e442e8a7c91fb07e447e4887878e189a140ccb5110e0a02397c4f90e5d02662fa809913d51cbe07181dd09be1cbc37d490d88e22302484c4f508e22304474c0d901be003c14d8748918313d46b584590956101c416488f8cca0b340df42838d2e19940df82d905ba09fc13b828290bb3164546482d8536112a0c0c3470301203627a80bb08f50a362d0828c9013099c0bd8d2d19691ad619c8b310c950c8635a8320806b0ea46538034900f0df41628b4e900b0354040813f036101ae0358b16900701b400742e38d2e0b8a316caf711e901a63168068827f04bc09f800e8997132c5dd4801800204a20f6c1eb03da1a7a104c209001d1ffe6c287068c9f03245ea42e38d5205da08ac0df19d102fe3728269077637945ac8d1319960454171864f017d0c061ca83008ff3390443247f785820bda398c269077e1cc23fac4430aa210f23f9c10f0dbd1fc619480b5816a31b23f6c4a509b21baa3f5c5ef1005147e2708e0a825712f41a3812a894b0ed42f785a2816b048c5c940898a36129406a80890a3e006c1ba80b5053a096c37843038b6a0c0a03fc3c1074a09a403f47e789d236ea0cac4e903290a2e160828a8fcb0ebc32547e380c2299a145cb110cca0a2a3e5c26f0f9517fe1c2838312e91666485817b12210bce1be837705e5102631c85fe80ff10245c0859900fe017c72b440984d20f041d28b3f015e08b41bf82af01da1022199c1550665192631686488fc31b1c48e47df96b202a4665851b00351f5e540815502a62472269c37918f5063e1db8dc4831b0e1c27184eb0762063c27f84d3031a2b22199c06106660672102c20504c51f561a0838b14c91f4627d861e8f9f04d418147cd8b6621723e5c3bf17511f2607289f4832b1b34484419181ba0894159418f870e06540c78d1f0cc606446b6419595ea0e1c0c781951a3d1f1e53c88b48f8b00ac04747c181ca322a3dfc39b16ba04d414e47bb87362d7409a829d045603743e647b581ca16d44fa47819ace27623bacd4510211b060a786c08e2b12f44324655897626ba012c0251b7906360c687148b5b16b432a445f8746117a0c7c4e3031d12ae25587748ed30e343b4454b8c0a1e02024c54b009114761dc851c89270f042494735874e1cd23d7cc3d09411d161df87448f530ec4697404f835e013a3d2c3a70b3a18523cdc3af07622442366c4e10d991e2e270838909a51b361c484bd0d991dde271838709a519562d880170b8a1ff2000c655000105ee1d78ba282ef0e1438040399aa2148c1bd817702f60a7404e851e806b085401c803518051dd65e082ec845b09a4116476f89762122170cb1119060b822bec57d0a9a350a367c4f50d9d08b6115822d06fd1db627086ea8e57167c6ec422d859208b4395453584c2096429a867e80d72d9c65c8c8919e10136026806a8ed30af40918df48d9f11c40b944c389722122212c6a90a3102361d6808c883b138427188de88270fdc061844e805f130c23486cf005d104620e84250822104a212cabd084a28e220ecab51572107451b4763899615bc0438da68b270804580432f8b4a164c00a4325865e2214192887e865f0cbc19c89be8e9f1c2c3158d188e970e0c6e7416782e2059a05fc0af017d1cd62ce8b3e8e630b1c6f2462f8c5e1ff2327ccb102e62b9a0b3c167001d17460b3812d036912fe13486e506a2276a250c0110342186c42584a1143111e619a82190ac611e2250c6190ee1074e0d080110c32))))) (q (q (q (ReplayFast.packedGroup 6 0x177c01b844683eb1f7c544405589c2178a022c055008a07d44d58d690463269439441f5808a01540fa8d45135507d602a825d1345015602a8d450669015661e823100aa1ebc4d285f503ea26fa19ac055008a2712118c055008a08c441b82a115fe1ebc43f89c5119618646d7829d13b108c602a823105c320dc150c46713ad08c602a8045054208c430c89c4846320dc43f84fb12ea232c25e823119e90a8602280550546271214ec25f0db506a60aa85ef092d03e61038e7c80ab011407c80551a8a146c68185f5140212c44ef8d03140217bc0718e45035225520b6c4b113e5015607c804511e60152035c5ef107d015627d8627108a015414e87af09c6114436c86db05422554035816d13bd01ae2f7806a85430e7c0de835b05c220ac504406b8d361a4c3d0806b0b56032452e406b8d361a4c19a87a105420eca02ac29d131233ec33286db09c6114400883bd00aa01aa1dec4630ec627e2035c9df00d625520b6c3c11a0a0d3c43a405582da0f04682834f00aa2a6214ec8f31632238207cc04501f209746a28c4111c1097607c83bd053a186412e85239036104e23388f6877b1f7c14e437b83de115a14ec29d0fa108c62748c3d04610cce27c837a853b31a440d846303d313e40d181ef11ce071e22b870f1a1905a65888665072a30dc35f860b013e047c2c28d3a81f303e40b483a31a8a038c27c81e9185105a607c87d1028313e40f7871281f301140e38c3d028213e427180f90bca12846ac86db0cca05a41c88cfb0382211408f83bd158a1e8a0b4c5e5167a2674233882881f3138c61e81410342356436d8665162205a41ca80f882d3138c6ac86db0cca2c4436e865d02d20a742338854853b22645038853133a28941ca8c370d7e1824305809f023e175c2c28ac50d9627bc199896282d305a467d8a2710a505060a081a10966086444d414189f2137c23684ad0281071e0de882b09c630f414e81a108260e540e38d590db6199458880f8882713e44cf859f06f707bc686845d08ae131c2e541c7896612bc0e3859f09f207bc209858d08b90a7627c81bd04ea20340d081690722138c10c8d590db619945888921175d086625984af0d4222320b4c4e910aa226c2598cf4808b011439189a2826712e43bb40458e4604cc022816909c60dea022c723026601142aa41698a46058c0b48219053a232a1bdc387075e086404f879c843335441bd85231aa6324c10c455594be232a022c13309f2038c22c845d0aaa0e1c2b180448e5317d455689a70bde26ca391c3c709f6090c15345b19d2a04dc08d848a83df16c40d181ef006e14d2351c4bd0962216a31dc4b111161a84448456d8102008228dc3c1058234141a7816b1cc2146c40242a7878e2a220f9c385164107a60f9890e830f038c27c856c820b340c07184f90a46058c0b481048223337c616410588b20a6c22e81050e19011627c80e3075e03dc0e8845d0b56061c27183af04ce05ec1f386a70d521a4c088866517aa2bb404a80230089071e350886c830f0f3c35786d110e636bc61e8996808b0a9c15481e900890446088869e8267061c4d18133030e20c2099c1870266071c1e383fb89f60a2e3518626838f071c18e821788ce26e20e3c4f9078e13ec40686268267061c09987af038e35f446141c789620e7c6ac86db0dc618ac3a68743137625144d38201051504ce09988c3163230f44dd887703421384274812a8267138c10b896b13762bec6998943075604cc1a285d702d625141fd81c6842f138c4b58d33068e21da0c3c729030e0f1c10b84fb063a189a10bc3af0f5e13a425886491195061e39488370e52061c3d7863b074a0f4c10b86e30c562df41e8834710f918ee27483af0962192439188c8830f1ca40c3421789d212c417e863b10f9061e1e38187042e13844ec42178a321abc36884630d4e1a4c1d783c708a200444ba89cb1b9a085c11a48879c562bb242ec4b1002120ae27c86a3101b0e8c0c9890f004207cc015c02b17a11ca639487fb878e1f7e27d82428fb71b44228475d987a0042394c75d16321ebc3ed83af09c213a41c487288fb713a41d784b10c9223e23e0c45103411d7663483af0eba13ec61e823109d223e436688608ebb1ebc274838709c60ebc394c4b1170d1bc647c899f19f62152327c46311cd192627187b88c77118c6d789c911922e34686876b013e16143c989728c5b270c5ed427f84ea07e413f45fb817604222e0c30502620a6a13fc27f1596157c6198c530b2115b622c845d0aaa158e63981a3065d15260b28d808a6b0fd422340e9883e03a2214c3750239109e00280030311107e20f84270852291223cc90711fa245203dc07b00e2003a029c0b500a5116e3fd831681a3000c0a64045808a192406843f186f60df41aa8316858f176c3d240b5817a169c2254053816a3844029421980ee09220d4c219066a148c7218ad903522b720fec1b101021bd20bbc5b507c5014e4cd89d5016a18640fe80b500a6166c4de817706be38745a8896082ef166c2da80e5187a253422d8bf91a1a1522029c05315ee23d40bb89b683fb014c72881fc8507035c68441fd83fa02d41c58053140a26dc71f833b077e166c141896103f20f24354868d19ae0994140428381020d54111842d1a3a0964416856d000608520fec177050504c616381310de1) (q (ReplayFast.packedGroup 6 0xfd402f813682ab316c11783ab123a30f4383818302a908be25e8c5b032208bc27584e109fe1b6c375825f11ad08be25e819109c20eac61e820b054a13fa102c8a9104633bc4854191802a08bc0c88c5b0c320c1c61e87068323316c11780150c3223e42718205187a0644259855a83230eac61e81831d2a0b2c055861911f2138c1dd82470b6a06443e44205897a0812123c4eb0dd6235467a883c845f005430c83ab1275089e1da8884844b119c2308846829723341f68976813b1f6c357407183e2224a00ac4fb049e0b2c05583ff00f60eac27d828d03063a54038888b002901ee13780d7015a0272038c07b0216043406e829a802b060c74a837d0c3e17d41cb83bb1b8632dc70d847d093e163c00a822702960b9c137800f01ba0894117810b0a9a091c038895b09aa1272113c1831d2a089c5c684d51545089e70d845f0536037440341918506064414d800f07ee052c03c8e82844b037409b420592f61bac438402584c208941028261001e306460582270a2e1eac2398024851b13ec1ff82cb0156187c14682dc848f2e5c62882468a1303946e6428d8a0e14241464441987a06821ffc3ff09f60df462d8c3d094212cc0f843ff89f6187c70d858f06fa0e5c23e85e507560b2c0558c5b187a12842fa8183093e3a5424e801509aa0fbc10883ff0a9e115c0b984dd088113f63678dcc894b23fc3f688fa893b1f5c0f8413798ce0acc11787aa807711b409b85b100761232240c46b006d11060a5848c807700ec24082f48837106c36d420580f20812219c2b3055e15343d541f1892217d45dc8aac81f31f341d080f9055e0ad42d788a50bce07c21bec2430c4503e61be80f90f550fb61c884e303810f561a68c9c866f03ac19b43ab85962da405543358a4e15ec1f68588832b086443040ab832a316c055431189c2138c42f40ab8156026c1de804518d2219443084e309620edc564828f82ba221213cc6bb02ba2c2436c845109b213f425240ab813606541de80450155094e15d8370815712cc1cb849109f609e40c784e109c60a3c1dc834b015632442f2861f11f235f4129428f851e09e2183c33513e10a3e634818f09c60cd446b427393da119c41e425386960b041cb858b02922dc45df80b1183e1474609828f04e6143c5f682410a16094c2e542a58db6097c454427998b612440c1891d02ab055453f41958136065413c804510ca0a943ef889a854b12c402a427991120656614809b077a011425984e91c2209e41d7819502a6063c6aa818d09b2138433a867316121a5436486a7092a05ec6b985bb18d21d8c2cf82010b260c1c132881908c6032c530821f843e0a920cace1104f20ebc2748c690e261f9c36d86e30cca18ac6b981950b3e1b344808887114d0656708827902f60ebc0ca427984f2063c634841c84f3249427087e70db631a4097c25f114102e627184508157047c1db84e90922063c0a984d91656168c19185eb189a12745bf409b862230f43658397008a026c3d7861907aa0d6405c870f04160f6450f8379075624cc4778c7b0ce21b6c0eb81d909fe053c06484ad037204240da806d015609e204dc311187a1b2c1cb804507aa0d6430c81a11686287c1058379075624cc04d88ef18f619c40eb81d9029e03240fe812f10090f5602286cb187a0c4463484330c321104275870f07aa287a220cc3d18d223ba219c6190e1e228c30c893104160f562ad825f17410c4618887d1016a1eba188c045077a1b2c61e893307aa0d641db84eb0e0e11040d0870f0622264c4758a1b0aaa13fc256856d0972282a188c441034203dc3838359076e13ac18887951176265426d84ad0ada12e44c5431188820684383870f06b20edc27583970866155418884ff095a283404186b08883265c38383b709d61ccc47584e30942155427f84b90882282a399c4610882283a1eac045077a1b2c61e83d512651c1e65281d286230e4413383b7164a1bfc38387090d3e1a3c33582bb0ea60c440e0455b91161a8425e889087ab265c40684e307aa0d2c449873313cd0f561c883b709c613ac44984bd09fe2b2437586db029e279c33283b905820c5c12081c10ab62fb41ea443391da10cc230809f171a238a406c4a1194a23ba402c10b021201b414d480388c2239a2aac6db0cca1b645848391175e070404f8554900300dc22547f380ee200a004c009037110ce1338433144d1fb651389008fb323b461d88d08f4712e446c47a1872a13ac35c8ac909fe2d8c2b147298c66158a05cc0b90f5d1b2e61e8729077a1e7400887df1882287c36588ef0d4212e450746cb876e1b2a3cecc3d14011d8e438818d11791d6e0a184c51a711cbe25c89f68e530ef40228c3d0022247c1d784fb1882228c2718387079e1aa43328b1115da027c12189310fb2182a391c08106291c4e27084e3114d1c3e270875a8d9713ac324805511d91b06350816c89b7138c1db84eb15921ae427f8043019a1b6c58884da8d37015447c44db964a136a326c4f51219178e27a8cbc8bbf12e45d0456d8376020c08f86c10371155608f855481372d0c1bc8359072e15b404d456380861fcc0e0455586b20e5c0eb81d9029e03240d881fd00da01dc1be809d1831146e0118800892f0574252440387521cba1dec9a3076707d461e8c5b0e510cd60a984bd0fd909761f7864d0806) (ReplayFast.packedGroup 6 0x3a141a2894083eb0ec427581570be507b6466827911b5073e0ec81d70086043c09486530c521f0c0ae87d28363055c6b64155802a050c332866d0d521c2c7428e67064605520c8c1d702af2c240ec81ed0ac504ee00a84fb0275035e1ad82c1044610b41198e0d001e035c1378c56829325dc13c89808277144431341378be622f43a1897a81f312e46ed897e803f081c00a801f027604dc0e78c3d03a603e422884e10962052441e807508c6278207cc157076204dc61e81d3002a007c0e7813b06b6081c27586d90db61b8c5848b110c561aec0ec80c90bea127c07c837918fa175c7338a7912f5055e09b8c3d03a6005400f81cf1976081c0ab81b109b213844ee8191092d06c622881d282af04dc61e81d3002a007c0e78cbb0db22c2435d89de826f081c153820704f6081c61e81a108a2055c00f820709d6005436c86db1612199458881b103421aec0fa8137096228fa09bc207026e09720fac35b03e9097600a8207072e1bc429085d70cf6235c67d883e83631b6c3328157040e04dc0d8424f876a277a0d8c469002a131436d8b110cca081c0a186f1165214820abc20702d2055c3e0820702d213ac0ab84ff002a050c25c8ddb131d055e00f801506b6081c27586d91612055c0d081b103eb0b041df8223085a08cc18b8e0d001e053c1378c3903a906c635d897c82af081c00f82cb002a062c0d8899f12fa1b6c33286d9161213ac1da81d703b21e6445f804302ae1b7a09dc01f040e13ac00a81f5039e093c12e828d070a04ec0e9845109c209cc0ae83310f510a36103801f03ea00540e7824f0276074c22884e104c309e44bd425d802a32ec09d81d308a212c4270814913b9093e36c86e30c56093c53c86d9049e00540fa8cbb040e098209dc13b0029093e5848015003e07d40e7813b03a61aec4f78467104d04ee1ad84c5027507d600a801f06b6081c275824f03ea30f40d0825d05820efc1118745062e17ac0a78af30ce612c422886c9163d07d6127820709d607d212ec45109c2138c13c88d483eb007c00a81f5083a2bc427f8c3d02d9093e00a801f06b6081c27581430db21b6c584824f07622bcc0ec814f036a032426283d503421aec146897c849f1b6c588820704ba07d4127428d96221994146827319f62c9441d428d91aa289c4f7425d83ea2622103c5e5002a050c00f835b05f2358c6e582f306f20b14161820704b909b64f78467107d097610881730569073e1ad83a1058210b43e5823317ce003a09dc45502760e845b881cf016217dc0b3825c84c31b6c588824e84bb01cc0db424f940e289c504424785823582069c8ef0996239a050c74109c60ec42758ba307ce1a9c3548b090cca2bcc0ec8baf0086043c05280a10252034c323865283630efc0d842438bfa182211bc3b1072a13ac27f836b15921b6c3328728845f13d422c83fd13f106c61118a98804313ac27f86db072a18cc3d0401f802a007c01083a30362050c70d85e50a760bd473882f7035e0de4161848f0aae00c40b941b185820d3c0d841918962074a010c15f004105a627084e311790086634819100422da411781f50ad613ac27f86db16220b2c00a818b102e210c38d85590f42175c1da8169069e20e2117c0150ad62084409881f06b2062436d8d590881062658881690bae06220c8cc6900422da40c881f58a2200520c8c015028610740fa84eb032213fc36d8b11045e33d429085d71b32118c46c422f89d613fc36d8b11059600540c5879111721e842ac83b50bae28fc1a7816883eb24144508ced19e906c609f86f48323237c67a898683131564290889c804331a4010415f89621102010c021078e30f442e41558bae3742010cadb004215ac5ee8b691045008622084e900421d0434d402196d21c4c27f80210db5007e61e801e807f2b6c3d440218cca081200fc01500420d640088155096200546678359002213a41a78323003e00fc0a48a3e807f13a41d88777007e2054013852c807f1aec33986c904d9007e0a1835900220d3c0c582cb154629ec5198757003e29fc087803f0252194c32b86c702bd055600a802106b22a220a4c3b502ba125c26c8ac8827f0b0411987cb027d008600a86b116d200540aa80210f62050c70d85e503620bd42138cb28043005458c8155004212b45b480150286131426881b1034215dc0a484e90b7613fc36c86db16122c4425286bb12a2253c49e8b251155055600a8e2500421f420a4cbe10b2201640c48237000a311a09bc4e10de1005600a82cb015609a427d81370b3e2c0470b862304d20eec1728cb6826f005416580ab09f6187c1348627167a169c1758cb6802b055409b801509f6052463481910c761a8a0c8c155095a005412e8e0682ab055427d8015029204dc0c882cb18d20c4444d88890e8e21841d887a08323055427d8015029204dc16581f5187a226c270822703222b24147870683eb07d4270889a83eb0d2c160839709d613fc36d8b11113621cc2908c7b0bae2efc430419189d613fc36d8665044e2b2435c80430322055c44d87470dbe21820c8c73911061e8442c4155826e0eac43241498c32090a09bc1f5097a316c0c884e102aa13ac27f86db16221b64584822f002a0b2c05583ab09f6162c0a48c3d0e0e060c6e2855d1d2a0da406485f70c1618242c285d71a1a1354245848f08d6))) (q (ReplayFast.packedGroup 6 0x402184e311ed010e00084e3117e0004271802307622e8c3538b0908c22bcc0a7804281a7134404ac9b50802011a021c0d311ce1e2404183ef09a22e3446b843d08021702011c01f1195000627584ff0dc618ac36d866507622b241b5818b14f2055c021801f0f8e1e3457a8aed0046043c0948095000105a60b4812d115224ac04183ef09a21a8468687f5087a24ec2c78611002e305c2434169825a118449c416386761dda0abc38317b900f601e8c55082104ee1f9848f18c200f2096c12d020a1eba096c6f9025a04ec0ab816308c6052c0c486190cf205a20c4c38d031205a42cd8d0d131d0626350897f1c06097c212896682d305544c64163917e055e096813b08c613a41f281e882ab13e40d181ef038d052e7018044827704144148105025a007c09d8619106e215405289a5107d052614e873a8277007c082812d0ad6206c41b813b028719e442a413b908a13a409d84b108a220fc09b86db02d620c433281310daa2ebc1fb809f19f904b60968105134a09b209dc4e308a21b8c315874b108904de1d78648825f3514470412d85f612443634107882a274207ac139020e058c07a8248820f0f0c36a81e1025a072c26e842881f30d5466940a589620292067c4b11095029619587ea80ef119c411403f80f6201406e803b8536326c007401f807e0294165801f008a01dc01d871301360ef422886db0dc618ac0bd80cf025e2492067c2cb003e011401d88a9059600541ac8397003e026c022807700761c4c22886db1686134c49d40a58596007c022803b121501de165801f008a00ec00a8e25013612443f0403b8596007c04d84b1007500fe58c80148077005458c803f09c6138401d88f8807f005458c82cb003e026c27484ff0dc618ac36d8665077a0edc56481590db21ae406780cd007e00ec00a818b00ee05ec470843502ae08e45d787dd0a3501de1db82cb002a062c45f843502ae07040e187970a3500fe165801f013612c41658015197600ec00f809b092200fc27084e3189e01da01fc2cb002a0d641cb801f077a0edc0a18ac9029e00fc0fe837907b100fe165801f01360ef41db8ac9029e00541cb8cbb007612440c5803f0cf6090460a8ab0807f0edc564815d14d220f401f87190f4100ee165801f01360294258803a814b0b2c00a8b1901f2386c2c28e250bca0e8c00f83bd076e050c04d849109c607b4052826702f60e1440486a70d3e07dc72740a584f222da01dc2cb002a2c6407c8e25003e0ef41db809b09d212440c586b909fe2b2406686d90db61b8c0ae8b090cca18ac01d817b119a052c5d780a5039d00ee00a8b191c4a00ec45b40f9802a13ec30c83591ac60de434340d781ae138c209856a81af0edc564815d04d902760bd8d2d03e500fe1db8ac914d2057440a403b8596007c04d83bd076e138c564815d12f900862588020803f007c00a8b69163222a400a803f020e1d6c06b834f01f2138c58c803b003e2da409b8931013a240209bc1890db604da083c03b003e2da4083891d09c60eb43a183310d5e076c368809f08a2082c5c6866f09fd04de2288932820f11a400a84c501f200ec271801f16d224743a186a9060224ea07cc7fb007500fe10382a70077007c00a8b690a22249a012ccbb1151007e00a801f0076009401f80f9069e1d6c08383850762005458c84eb028617cc5848af3029e14f473a8054820f005406b834f1c4a2c6471188b081f3005458c8025026e03e403b803b0762015425c84b111c615d43ec40f9802a2c6401d8025026e23e40a180550972376c473407791aa09e4476403f802a2c6445f8025804a00ec00f83b1002a2e8c03b86a71b2a3a52012c0f90076005400f8b19004a38941a780d702d1009607c803b070e138c1d882cb002a2c64275818b004a04dc0b48107064608dc742803f095a1a9c0aa8156826f005428887de804b03e401d838709c60ec400f813b09d60b2c00a818b010200941eb8107046e0524121410784c2265207cc03b003e005422a875b01f201de27183b109d62e8c35386a9161219940ec8aed0192027c083807700da01ec00740f98276007c00a84c5007613ac58c83b10f6203e4579814f0f6a020468d40f9870e2c2435381368077005400f8b190a2203e40c882c11c4a0d3c119875b083a06c445c88df11b60e4c22886db1622182430585d70b0a00ec41641b1802a2c6428881911c4a10743ad813b09d606c40eb8015003e0b041a783bf0db6339463d41b1802a14447128a08832303e400f87b50275052637f8709161219ac0c841118cca055a07cc015003e2c64288814306b6020406b80f9119a07b41da84c50f6206dc20e814f1592376c3d140f9802a007c2888b1906b6035c07c813b09d6138c0a48025036204440ebc6c109fd04461c886db0cca2c440e186090c16027c2eb85850222372a0d8c9ff04f22772012c0d701020d6c1d18e1b1ac617142e485950bea0de414180248293138c00a801f0a220d6c04080d709d6050c26284690f6206dc0a78149049e075c18086708293138c4ee83b51592376c39740f9859600540a1818b12ee22e40a483b509c61ec44c380f90041027604e874c82d305a456d83b109d60b2c00a8143031607d427f84ad1ba2175c12e860902aa06c437f425d88a226520fac16915b61b6436d86e3161219943158af303ea) (q (ReplayFast.packedGroup 6 0x258a050ca9105a60b5a034c1f916aa2a442b28a12809f00942bb839d139625241c884e309d612e42b284ff15222afc36d86d1098a19940348baf06a60ee413b8bb317c208f41de804f076e094a012c5771976232c4598cbb16aa23da004c009027602840ad8001197604b4389802503222d5c384866b19f6208a0c8c0a1025a24ea0adc001197604b400f815a827704b4495801f025a000465d800912320284389893b16ae04ec38441658c32000209dc001197604b4389866b0da2059403bc4ff095e1102004c001025a01dc04184d10d860434004835d1206007c03b84d101060004361810d00120d7409d80a1197604b4709815a80ef04b44958077036212e40008cbb025a0284389801f032106c6000811586ba007c66f80b71c8a020418a811501ca2cd406982590dd2098a0c8c9191276240c2ec8b570aca0cfc62f40a18002186403bc12d12720284096807682db30f41054025825a0094000416589ae0812050c12d12720594000835d003e13ec30f8687073a0ee41dd8005800a02820b2c4fb02ca187a09dc20d17be316409d416582ca00041ce815882cb13ec30f801f025a00042bb8919073a32a45aa890282b7227c35089168143020413182590aa62ddc02c80a108fa15c2002c39d08fa0854002872282b3020c268847d07de34d2039c073176504ce19f8e5a8013020c00481ba80e70ddc039409d89d6106c27f408b99861c1434c85d9008622ca03ac8cb0f7a136c4eb407381ca319a034c9d104f226fa021c38b03f2010a01bc4e909621eda000c001006e01a4614884500ea118c4fc4069800201a40398c2900ea118c4c7407380d200dc414406982660ec401b800100d2138453c86af01161b442eb896d08a20042034c133006e00040348c3d09d60ec453c86a716120764579814f070a128c00886bb019213ec233846300e601d43134073942626bc50a89e303262574069816d0bed01a661e8133076200dc00f80690d4e0592034cb09026613ac1d881d9019200dc0088af302b2056c0a786bb003e000409e818b09f620dc42a8725107e059425883a91806034c354809f016217dc0b68831019a1e4c04e82cd0b0a07ec0fc8615088e01a4412847f00e628aa0b6cd1307521e3c11586270b5a243c5f682b882cb114c41b41379046119c49c4133806e0004096882308ce118c49c80751255010e1938db2806f3384000c165000200dc0218137198a30f409986a1141104de02184e3006e000409b812d006e249a0b2c04309c600dc000812d02ca261449184eb187a04dc4fe83e510810596021800108ce138c01b812d124e211409bcc3d01920394023813102da1ae2098c3b71355011e06c80df11d2011c1f784d108da1222050c4d10371010e4708037808600dc275800101920ec40ec8b090d4e33ca021c12d121604b40218037003e04dc41140438002010c27580c90762076458486a701ca04c422980a082630ec40bd8453077900fe01f80d382ca04c2021c037000204b448580e509c604b43cd8ba30d521994576809f171a064201bc0010192007c02184eb0762076458486a714f2114c45a4001806e2624096803719da034c00081b119ea118c117885c8363000401b884481a7238401bc03701a61d04096801f121604de3a084e31a660cec48c40d381a600dc000813707620e1c27183cf0d52199412f8aed0e22215209bc0d3006e000441484e310a629e4354866508c22bb411f884881a704b40008822806f22fc0698037026e13840c4c8f902c7166c0a4cd0d0c9d04de0218001006e13ac1c284a301a60ec45c388c30b7e2172069c413006f206c000c12d006e33b400080d3187a262409b86a11a1e282209bc4e302da13fc36d8665175e027c0c98133941227e40a48a0081a700dc47040ad8382232a050c01f12e900de00080a1036206dc099808307de13445c68d0d10c610f4056803708d6034a099c12d0f3604cc2758163026e055a0b1c1890962058a0c4c01f0312272a099c4eb025a1e6c1de89af067604ca0dbc001036e020c1f784d1171a3434221843d015a170c60b80d2836f000405081b1187a007c45f88c3119623bc0db830d0b36064c46b8447013e17045d5809d056e07060fc88b2836f239c47788f9095e01520d8c12d01421e6c00080430362064661e820b032224ca0d8c08307de13443fa83e7023e343424089b4826f12e409b4191922224ac0c4c4af026d028600080959c8a042c084806d0b821ed2000c095000230f42588a00812b000404a80a1140e138c27584ff13121b6c33284e3175e027c094cb8d08c227e2087c4dd04d5028600088e0812b04b44938001800202542588c3d1439025600080a1012a043c6e68996821f11844c74095895a12bc4c7808307de10f45c68401015a0a6c23680948143000408780a10252138c53c86a90cca2bb404f8461171a05a62588157987a283a094c4b10c9a23ba050c10f000204a40c5829f0142138c1d8801f187a12c44b7833b0972076c11f898a81430e1c27183b109d603dc0508a7907ce1a9c354812702422c24332868d15e60764576863103d6079c1404129800230f425888ee821f0004096810f096230f4497410f800204b40218129021e04b461e84b10ba904a6096890a821f138c5d186a90cca2bb404f8c3d08c22e342588928808704b4454400182d2) (ReplayFast.packedGroup 6 0x840a181608043000c01080370c3220c44618741135500de0108003017200dc30c8d0f000213ac70380cd14d2138c00c40cd800215ac422812b102100de00180210172007c30c80368173008400187af0c32093401bc3b709d600a46d08b090db200dc25187410706232a01bc0b911c100a640d8845006e20da012c029066900861d480030b36243c7178cca8007000c49c84671046000e00183b3004200946d086710cca2c44231801f1426385c6be83ef144a225447b402590a60086001846707660edc0128047003e0b2c06688551afa008440d40cd9c2e007a053cc3d1365000e05382170005029e0018da10ce21a3405389d7019a138c47b846314261dac6868b8d133a161404f838b194503366d086710cca29a42318a13005e2e3450e809f09661a0c44c819111ed029e2338002803323bc231802f11cd000e418883710a6000c42a87af09c21c940c7881100022dcc40d84db095e1a84424400390a6013c1db8003102238f46e287830ce215ac42283a909ee20a4230815b1c0a21241dc82bb1a1a2e341bf858f1821000e000800316e615aa001c0010b4e000c39283b709ee206c1c68d0d0986114435c8ac9013a1b6c06681270032199432280a7038505860b0880a81570e7c1a787cb01560b0460f82330411064e27084e907060ce425987e71af603143c586db023e0db434b8b1105b2182c0fb829683232bfc00041798cf21eba0b4cc3d03a5059633c802189c200820b0c81d106a13840c7415f9756111c148844882b70c3441f414b97be31640e4413f832602040ff413b81ca16fa056c0ad117d04c6098804502761fa4021846102f23434473413b808604c402287e911ed02d66a28c29008704ec09f814b008602d465284b309d2138427f86d91612011c4e280470de6246205ac13b027e12cc274804309c213fc36d804704be232a021c13b027e011c0218ca5138a04ec09f814b008e276448c8dd3016a17fa021c13b027e011c021813b027e011c4e2813b027e052c02388cb02b3063448c414b829604fe33c813b0fd204fc30c8ca511f104fe27d813f199a188a09fc13b0fd223e409d87e9028202d445f838b11c2374c454413b819e04ec65286190622056400a8857027e21f20acc679019e04ec30c889a8277033c00a813b10fd04fe14e84508277033c44480cf022a166c09f80cf026221941d8813a827f0ea43d98c1b090a1ff209dc03710c104ce07085fa8263033c72081f0825b02ec2fd804b0219045633c889a806f0e34271803682230444354410588a62c6c66140df816a23e2067c00112a6033c3e840d784d20f12067c0b5000102ae1a7813e8143041419b409b896e06a2002c4f90009025627c858c81170ec4098408181be178a03bc4eb1a4101a61de89a0800709d400140478316005201ec2cb01550096165809a8047178428640059a261bba000c003187a265c000800509c6000c00f84510db619944ba898f001308fc3414001987a000c4cb8461000a0004001873b0db6267430c825f133d00160018001197622fa001c023001200141c884e30006000400f80250c3234342cb803d023e057c04e403d89a236644da846b0bd100960118009000a138c00184eb005e2e3404f8baf0cca1b6c27f80cf08ce114450e4005800600141c984e10cfa1c2436880230c0a11442204005800232ec47c81650009008e00180470d85001600286050fa100160008cbb11f200140008cbb0a4500160008003003e0e740ac835d0009000e00484eb0006008c012884902d233d2012c0090046000c00f802509d6118c2718837097218dc59d402588c6000c42a816508c6009400480030972000401e839d08c6000465d8cbf184620c406b804f987a212a01ec001073a118c001801f195220dc2bb800900460e4401e812c804b000c11288508047000c0008cbb003e008c3028025118a19e42204025804613843028003001213ac0008cbb003e01dc36d8b1116ae232a011c023000232ec012861911c900960008003197600942318818804b0594011c0011976239c0008cbb08c223da001c00909d6000401184e300060d740408cdf009e3912001c00900460e44271800109d6007c001802500d2387c04586710db613fc2568b3b0bb21c143848de90d3219ac08f8baf013e042406481d503b2053c1b683b5036a0c8c1a982db03f2252a034c023004a000c271801f1c3e022c36d8451187a271a012c0030002009430c8a148007002401184e3004a13ac00f800300d2177c045c3910cca2c445d781610c1501a6004839109c60004275801f008612e404e84ff0db61b743328639175e10dc30c85c9014215944b240438c322762011c001004a045400080251976007c01188ad118a07e419f861911ca19e42ec8cc311c61c14262869907c2010c5468353119d008e25c8001004a01a4011813b1976007c2ec8cc301161c1431c813311560d4c65d809511660cfc13f409581ca025209dc001197623e2011c0011976008a034c0010c320092027c09f01922ebc331866516121b6c0ea84ff029e379a01ec1f90aca2a42001cbdf18b22eac106820f18660f8401e80030a0e3492012c4fb0c3e0094000835d003e0e74002cc9717660012012c7d10002002400f839d0aee32a40128391009e01a44ab812d89c613ac25c809d09fe1b7431c80a10ac2)))) (q (q (ReplayFast.packedGroup 6 0x119c2318a2516d2284c650893909fa074c13c89ef006e12f40018b69127213dc4ce8153171a343404f85850e3e258c3f1877b0d1e197a04ac08b08ce281a045c08b012a32942bf8a08812b211430c88548117000c045809516d2208c0ad8168812b000c422885510a611844248ca1012a13f4425409580062da44118037008e0f7c01a882910a62e34686809f0b0a1c7c4128b550ef60dcc2a6868b0a9e2c24570408b994a02ec5ac8a0880eb2da40014037832200dc03a801510fe03dc08a844080eb01d40c8803709f6118c4468d0d0b36189a03ac0370322011630c8467113100f61a88c9c807309a41df8b8100be0efc1168578806f00e401b80cf002a21fc65280cf0006226c08a888911261c5c20a8864807313ec01b8ca50afe189a01bc1911021008627a8d6b01e20082014c59d0f4a09a46d8827c8013033c3d74003800600dc00480291a8a18642204029801200dc00181410eb9002601c818b005200240a14039807212440048003046221da01cc00900721eba014c037000613e40f780288073033c43b4037800600244dc803900ea002406780368073297c01bc467106100a622e809501821d22010c45708e2101426f85f708de2002004c00901ee000c0228179005100260108037000601140048029078e062c6a28c3d0a961fa440d4021806e000c0228021001100de00182a300060114014838f09c2002452f8c3d108a32540e940298012000c0228029054600dc30c88f90fd204aa01bc003001200dc01482a3008a30f401e8770805300dc0458039005200dc0048003008a1fa40c4408b81ee1d7201cc029006e000c01c846302aa2852014c03701ee00240018045005200f43ae4029806e00a42338a24807b1fa42094039863a000a01bc009000600e401b8d450006011440d87e9009d00e60048003008a00dc010c02102621e743f286a90cca0a6406f40218ad6008201bc00314be2154014c0050005008640d87671089002601080090006011430281150249008600180450012033c0bc40098042000c004889b10c2138c0148889075e00e44398afb102202d409240298042002444d80030c32226423387748013000c02282cb0002033c3d78037078e0ebc1c180290a321aa43328463007a23e450a84e3001100f61e3803987f6000a01bc001000600dc31a8039134a259400181cd162e27c201cc003000213e435983dc806f000400184fb05162822010c0030042064401b803d016a11d401c8892807b0ebc2708811191e16146868463111900de15188888043000c0c880051135000e0018021019e00f448c8865187a24cc02187e9127222a405d8b8d08c224aa010c021077a000c0678877006e26ec270838f0116230c091809d0d421952045c021077a000c0678877006e26ec2758ca5011626ac19c878b097603ec4d7403780060084067803700eb050c0534037819e21dc1de8ca5080626ac3c189b2804300840018075008600dc0ab816584be1cfa0abc0cf024901d60108003019e00f401b84e102ca063c0de80f702ae01d435084bb1395055e1ca84e10532048c336809d0e1612ec33e815682cb033c07b88990e8e136c10c8125987a224a01bc02109c20edc00180cf007a00dc0c7804101bf30f4477404189c2329452d858500820b3c3ce404189c2323c4e2403789c20edc0678861194a296c4448585191d008601084eb0006033c01e803700821e0444d40418006010c27580cf007a04fc0204037819e00f401b84eb019e00f4484804193a2359c449403789c6033c0c7887f11320e3427180cf08a21b6c33281c3013e00da010c021000623e40208043027e23ba020c8f7019e00f4465886101ee037c45f8041121223ba020c4bd06820edc275818f1c7a054c6df84d90ce219cc2d181251c0a197436486390bda0b440ce84950a860102010c0030042010c2bf812b987a287a010c003019e00f4010812a82c330f44e8412b800602ec066cc3d019903ee05d8b8c819b28745c68461141d008605d8021019a275c2308b8d139503360678783113200de5c684611119008605d8ca509d6033c50488891806063c71e81530966047c26c86730cba1b240cc8495171a10644fc4003800600844884003804200dc00188a910461a84231892a80071ebc27480370042000c454893b09c6186449384b10f361ee201bc021032200f448c8037127619e40b4403780420644432803d12321df401b80030b7a0ea430c890f124e1c542eb8aff19962d643cd85990bfe0ce4485811f013e1a9c35586b505c60b7c33087270c1a1e4c3ea86930c720afc29480fb0c062f542a285250af6141201bc8230043008401b80cd025611040a1c3bd11861fa443b412b825600dc066802100061ebc231814309c229a40c7819482873684338866502861bc2095c037019a00842b5803d10aa204440d8837071e048c04e86a10edd033601087af019a04ac3d780210006368458486d908c6000461781438e422852095c7af004204ac1de8679105d04ae01b8021076e1ebc0c5885502ca206a01bc021006e05a4066c3bd0cf226ea01bc03702d102e644d8cc310fd00de57f8001003e008401b8da116121b64000801f017221fc17f89d88173368423186730d92197433a8695019600041db84eb022a12cc0c7815309b2138424a871d133e09e4133821e806f) (q (ReplayFast.packedGroup 6 0x33c0018511000a206c45488e10e9e147c2c281488033000400f8e170032000400a80cf0006144442a893b0e82282200cc001002a002400f8005000623e4454801904f2235a00cc73101550006001801900020114021810700060004022813b003200f402080470002011402181651225011e00080450086033c00c8003027621e2020c0030002011402086190086006409d89ce8083000402280030082010c00c8106808b000400180a1008200f400080cf0032275c43f8919008a011c36d8daf02c1011e01e8019000619945888c37144e34c404f856912e9011661e803d0032000c00089d901ae25d41c8839d019e21fc27184fb13a212cc6d781530dd6027436d8289137e047c33280c9038611f404f8dc708962e34087858f09aa005c2454041807a00040678019138a056443f4001808a00040208019000a000c41b88cb10fe25d467d86650db616d46d7846313a208d44e54045807a011c02086190002006443f804f13b1000602a80410002186401e801913b200840224055807a01040018001003220dc4e2874116ea2462027c7af09660112023c0050032000c41b88cb138a1d045b4891880830064170403d800a006446540258bc2017a00cc019004a12f42588156804b1ebc2588018804312c400440198032000c01084e300820a6433286db09fe139c5cf816c804300f400c8005115204bc012800511f2008446b83ad0209009601e80210032000c01284e300820a6433386650d321aa436d84ff09ce011c3f887690e96053c2eb804f073a2e7c30a820b0b420b72027c1e5124d011e050891c8083006401e80cf0006219405a8415112500960028025000500f627580210032033c002803d0082138c1c6809d09fe048c36d8b110171010643088d70eda23e201ec4eb019e03dc001829f007a138c1c6809d09fe048c09381210db61d1c11386650d722b243188682807b000c06b84eb019e001443088d7117e0af41948439076a05441c586730cee0dc43d4869d04ca238418483bb193100de05e8b5a804300842718019000600f414c86650db613fc61e8036807b00f40ab8018807b006401084e31ab21b6c3328683013e2c8c001403781d6082a010c019000a008447c80df071e1384067800510c2010c3f388f70db62c443058a270b0a31cc45f4021800a037c00c80cf000a218401088e10682186447b839d08fa000c06b88bf0716124402088a902a6118447380e5006e2e3408f80b7033636fc5ed865b06da00f434b80ad05b1010600180cf000a13ec0708c9707d2384c3f74037800a23dc00183bf1b8e043c40183ef1a1a12342b380168043001406f80cf000a218400187830041009605088a8804303ac4544019804a008401b8041003100de01b84e30012356436d86650d06027c000800309f6011c3958b5a808f00dc0048d590dc618ac33c8a090e9627c201bc009000a235c05288f8804300940108041006d011600187af07321cdc6ac4037804a0066002881b11f2001433c80188043008401b40418f5e1fa408a403795120096001804709c60e3401b8041004a0e7402a8095008a048c30c809d009e119c49c80f3061501563d787e91ab22ee444286dd167a0cac2044025808e00dc02084e30116009419280551a6621cc046897c80ab138c408808d107d01062718003000200246ac86db0cca1a0c04f80410b4e2d6a020c00309c6015201bc047071a138c00180750082029c04a80450246186404e803708c6119c509802f143901160228810814f12fc001404189c6022c01280950022341c05387410081029e408818d1045025627487e9102233d4439408b80061ebc3f4881111121d04614853f10c901d60018047000234fc001800109c600246ac86db0cca0156341809f0e6a30a2023c0051036119c0b188f68083219448583391a65009600288e1108a26240128cf4806f212c0be8822804b000c5b48cec8043000c69f8000800b00dc25e80250042000c0998037008e001402089d900aa2462020c021194a001401b804713890096666802180ea001401b80471232000c01b8025000a011c01085a912ea29e43538b090de60302010c005006e011c4e284bd000600940608005006e011c012861913b2138437589bf09d613fc36e865d0042054c3f1871f129100960108005006e011c1504021800a00dc0238836800b000c0028021006e010404583391276138451d40059c060012010c003000a00841d48037000a243c02380030b5200d42cd86050b7a010404a84b308fa176c02f8024812b074c0998932800b022c1e384fb0c4a333461e81d3006e12cc274808b0672001404a8a25030a0bf204ac03701160ce4233885509c2064c1c08828800b010400281368083029c0018021006e029c04a857f01160ec43c180470082287a060c02103a5029e01b80950176022c3c180cc812b00dc045878302d100862da8020804b332c24183db151e2b040128ac2811700dc0c5808b0182000c01b808b012a03c40c580a70cf2022a078c0430276280204ac08b006e062c04a80c1994a19e40534095940e025405d8128814f30f42a5409588ce2112045c003011603dc04a80a70c32118c50a8e030b6a24ec11a81d3018209e44f840c18c32118c50a80030b6a32841cd87ce814f02540458a090b36118c68689f8812b022c07b8003012a) (ReplayFast.packedGroup 6 0x8041cf8061023e05044f18137099219440ed85d70b0a027c6b7406189ca0e1c52181430b0a351c4d7405b809e283c02c888d0092239c00b89f9026624ac279805b139604ac4248773013e028c226898e80b7016c099892b070e0d1c095884907a21aa470d8665037e028c376405b826624ac1c383470246272c1d18e1b0b0a04ac42483d10d4e1aa436286650d1a169c4c780a319de0a1c26b84d904ca026c56a89e2802f01244738a0f00b2223425b804f002e272c091834100b624ac0a98dc90c36285202dc059111a005c4e583410092239c0918a0f096e013c30d898301ba285200bcc5b0239002e00b8b3d001614e4135405998ea013a024c11d00d227e46d18c01023e0a8c495839b05f6283c44680950e3e2124507888d1256054c08f895701220d240308dbf145a0edc5e1805b00b228e40248a30812b325c0018957135e0d246a74069941e01a450a804f0252013c56b892b09e60f040f0811302ea140c2fb81c908ee0252034ca0f009e0ea404b892b014201a444640a1809e0284507412981422232034ca9b0301010e5078a15009e0d1411d83c700d224ac08e8c6f0086025c17483a51396052c1b38b51131d010e08e8a1511ce13941a28a0f00d224ac0278c6f111a35fc4e58043075e26bc63286a5109234cc4c74043868a285450780691256013c637888d096e0e241e686ab0cba010c3f181291091010e02783c1008501a61c4804f0762327c276888d0f5205744f180a111ce2d2403440a1814200120a7c36716a104f6720811c826f0eb44f1411d8bea2ab450785ef13c5007e1df801e823709d42c386428223160c05b410f821e008206ec14f1b91030617d85bd053e103411d856f0446294c5258547043618fc3738525159a29245d58a50817302e40748387016902e61c1838d017102b600a80ad0071021e0438cdc816f30f404640ad8706028c44740ab84460efc64b8377073a321c30f403f9722133427786d7007e014402e870d07c500fe07286bc800700fc00180e509e21b5c5c8831f08b100fe62d8041015604f403a8b3b0e1219ac056803f01bd02b63bc807481571eec088407b80820cfc057407380e60d0419f80cc80e703041a480ea8007000c00080a501ca01cc1a8860500f602ac056815b061e03741a984e5072a0424085809f016e0a6c047846d023a047c0e2866d0e1619f2056c1bd06a20d4c62d831315ce0acc1f485c7172e02b2055c6050c3d01ee03d800380e60d4c1a880e500062e4435e86d7026e1c0a03dc60500f616f430f407b80f63294055407b80e601ec06e87bf00e90376039835318b632c406e815a80f70c4c0bb407380f601ca081c0a50c3a289203dc16102c60efc69b8c5b17660dd41ce839906320c6c11182ad07d201ec08d81030c5a02b40b2816702b2038407889d70b0e2a9c54587ad0495056619e8a8d14fa07e40ac416781d6384c07a416587d2171c1258a8a815b02f405680c11afe0332081c3050a921fcc081411b82120a6c08d8b6a82c70efc642416185562ff20adc3bf0641056609188be82af00641d7801482ab01840574151800200820a4c5a10a29050e59c851882830d34574413d8002029209dc5730fea15da09cc39f0fed04de02884310e1904ce1c38dd282631d440bd412f84aa10ca095c04f025339044f184ef0d8e283a093c3b11baa363a092c1f90081048627886bd0956117208ac641088d039e00c807d0676010203ec01d0041017e1df822302d6378c64e83f10592039c655807d00bd0446000861e821f1cac639405387120f2a000c00100a5041e0008580820b000471f40fb8002349a07ac00110dd03ce000891481e300044b840eb800221ea074c0011381038600089d281bf000444b40d780022662067c001120d03360008868818300044a340bd8002257a05cc00111b902d600088c6815f00044b040ad800222ba055c00111e102a60008934814f000451040a58002288a050ccd9027a034c26780a902de1fcc0d9409d81ce096a04ccb1900a9025627984de811b000404c408b800224da040c00118ea014c3114075800223d2034c3b109ca0e1c34087a902221a9a02ac00503a62bdc02a8069034a06bc0d5896d07a633646408375179a33042ee84a880d300140e9813d098a04e40d981c90162059a02ac00503a604f466c84c50ba206d40b885f6809f0004508404781d2107c215842315d501160008478800b31a4002404389e6392a002cc75000900f62e985b30be1001600089d5197637ec00240398002266a00fc2230561001600280f50002001400f8a05144624dc313899b067638fc01a84ed061a357c4f586a71612363406485b519d60bc200fc001000a0e941348a23126e189c317859d0eca1cd4186827d040602bc01c89ea800b31d4002801f18d201a200fc6f91976001400f8001007a010600089d4807b00f400ec001003900f6667884c803f31a400089c100020e24419800912290016002872d0002001424889a50131001663a8001126e00042768005003e0e3c01084a3136d0086000884e803f31d465d80198002281200ac001136d001657b89bb000a0e0c57b8c750002213449a800989da128a002ccbb00022bdc63a8a028007039436b850901023012000c00316d2000400a80090006007c1cf8019000a14ac36d80211ab1001600c8001002a))) (q (q (ReplayFast.packedGroup 6 0x189c011c01515fe025c0208023007232ec04b80350752384c0158c97019900ae04b80350ffa008c01c8e13015e0d041a8802b1101008e3fe8cbb0776025c5ac8ccb1a6e0d8c05880228057338c1dd82230b9a30ac12c8531025e34dc015400b808e010c00d8811006e2194017888901be002c44d804910e6013c029887f05d20d3443084e512862bf469985d710ee00fc17c809c80a700bc005889b006e219402383c101be13cc444833b0dee17641e888610d522c440f08113173205d42c285f70895013e017888910d60d1402488730016226c023801b102200dc43280df0e9a1aa43328d7910c20ba40a5814f10fd0126017800b1136011c00d881111122bfc43086f710fe012443583450e9a1aa4356866516221a2435f8c370ab2047c04f85d702722e340fb80168017013c00d881101be050c005404780362044027804702862262023c03710ca037c02380ef10c1011e442802f11120cc4023404f81be00dc3098864808f00bc44483870036204401b886501be185c701889b10ee0ebc1e486a90cca35e461b836f10e5010e06f803710ca13cc0f183c109de01c200dc03710ca00bc44480df16d221dc021801b10d6013c029888506ca1adc657832c8087014c06f803710ca13cc017888903c60f0419888848037037c00d88990086011a029c03701c62192023c02f006e219406f8889008e21cc1c28b6910ee1c0402786ab0c722ed4256860109de02d2027c0370ff1006e00d80df006e219430b889b16d221dc0178889008e21cc1c28bb509e6027c05d886109ca01942c281148037037c01b88650c2e226c5b48877005e22241d78109021a035400d887f18822184272807900a62d34027407981be00dc432802f11120d14198886b110a01e4249404f806e219406f86171136042406a801b10fe310443084e501b603240868b6910ee011c4398267005e22241c283af0e02014c35385850d26113c1fb82a9153a023c2d582570b95006e06f803710ca185c44d8b6910ee00bc44483af149e139400d8860808f00dc0c38864806f002443980df006e1d8444d4037805e2224004887301be0e2460786a909e2097c4308d7b018a11ea004c02f0012188401b8877005e2224004889b008e04c4430404781be13bc44984ed005e222401b8877070a128c40880bb17d2006a01bc037112600bc444838501be13c463f80c9024d006e664812d0035010e2af811d099a0fbc0428046807f00bc444832306760d14198887f10d6091c442400b8c2e2262004c00910ee037c278800b1022039422e81a30b7208440a48534801700bc44480df09e2002443b838501ee00dc00881270192002c13888608017037c278845d0b6e16e422c80f7037a2f64005840a806f13bc06f4009805e22241c280371022128c00484d715fa05a4430403781be185c017888901be3334430829f07622e8c354803701920484225809f01a2386c43f4037805e22241c2829f024e040c449402f81be00bc021803f187a00da021c0df005e187444c80a110e500be06f802f0c3a2262017c877008620440278873006e00bc0a1404f8086204406f877f10c2028c059804e8087037c278877f10c2010c281889b0c3a226406188730166027c3cf40c389e2190428940b384ce10ea050c0df014200fc40840a181be1dfc4308d75009f186c44d40379126013c43284ed01be1dfc43083990c36226c05983bb04d2028401b825f019216943388b4f0d762e0444240b391362044432887714b210ba050c0df009e219444983bb04d202842dc8b790441028613483bb01be186c44d83990efe218401b825f065e19c45c082271b1d013e06f861d113235144088b910286133406f403781be186c44d877f10c20e645ad852b013e030c0598671186e19b438585590bae056c01b8865163a260c14980ed014204643724037910a2d6c061803701be1dfc35d84a109e2111c238804f0dc1056e06f861b1136077c2ec887e81f31e1c2ec8341071e295c16f40e9808217640524005800a074a01ec0f701fa29bc568401f803e03e401e8d60816b2ee44494017802e04a412840838546022a032c7ff0c15015605b89a5064606bc0d280b7069e0d4c032808300aa02e40d5815b01d203cc05a83b107921aa433280d31a1a2e344da8d99101e14dc37e85cf0df60bb422e415b816e0d4c00c80b706a601940ad86f70c4e343c052415b80ca020c05b834f00aa01d2032cc3d016e0d4c0328011035e056609e8aa280cb02dc1a98080802f019400b414388ca005a0a0c423002d04fe2108016827b12d400b413b8832005a09bc417002d04ce2078016825710ac00b41298aca005a08ec561002d00a63528028820704fc484402b820200aa04cc0f70131037607b805481a30e0c447400d801a034205ec75517b50286134839907760dfa031c063002d003e03c806f001d026e09d8047808e110c00b406d80da2ec204bc00100f902562de806b0c3235fc081407b987a0cca035c01d008101a6035884a80cf019c00b405f86aa017a030c43f0822005a003c007016d016e00e807a80b307e405e404f872e0eec1348deb196e05cc14a8357055e150435e4017809e13bc00b4049869a0bba021c61b0001005e02c888d141e0124473801713f20d1c099892b00b628540218d7f12ae272c030813d109101862728d33131e) (ReplayFast.packedGroup 6 0x4ec0958abc807b00fc0274013802600f2019c051006600f6737844880770b0402e82450451007e00f801d001200ec01e403f8256011a01ec009003a007c048800d146e00f42bb8048807b0074004801f01220034011ca37003a00140048037027e28f4263802300e207ba01dc00b00ce018c4124039947a04dc51c401f803e00e422c800111d100e6004801d007200b447440398216042402887c4806f01940998141147100d602884990e1900ce0288014800311b400040038aa2000a017c54d000500b62368bee80572fc40e440178036005a000cb6b000100a630e8000804f088400040258c2e0002011c703000100865ec8000803f1404000401d899e000200dc4f1000100662818000802f1d7c000401580022e4400684490026040438687028027000422481010d79003600084f10c8100262668000800f2e44000400589820002001c0530ae1000605b800718b6001403a80410002054401080a51afe006c00383b900020084001835300da0f641ba800901b2034c01d40099c8a0424182845a800b001c002839b0e3e2d4c01f4007800205443114005821e000600080b7001a001c009800901ee044400e8619010e30f40d0815f02b20034003801300120d7454e80050222186400e80751516005407980cf01520b544a14015801a004c004835d0222001400a8ce7007900560098007001a2a2c00482b701ee00140888619003a021c61e81a106ba2a7403a81ad034e29ec00f82d3002a03843ac80f08013003400980b706a60022009c007001a001406f809500e900160068cbb01be31a4003800d0736001407b8013002e1c7c0398c3d094201dc0a981351802047c0a3891b06060edc00a4017800e003404684f5002e101c1bd4017873604d4109401381060036311800d0f0a001a006c00d15a2003400b801d0046001c06f800101ee00ac00c836714f6053400983611c6e16d46d8873c801b005c00e8023000e037c00080f7005600641b38a7b029a004c006836100ea1a140128e370b6a36c4063803901460302012c007002e037c07b802b003a29ec00686851b561c845714023802e037c011802b14f5008e016803301f9006607b80e71539005e00e80b701ee005c07383551539005e05780170003000405b40178032008c06e80b901ee039c0038017006e0f242ce87a50d56175c31c8d0d187a00d40084023803200e406e807501ee008c1af80010172039c00b83c90d52199402a8cef09ae022c013802e804703dc0738e1f00f22a3200bc105000203ea003c0b70c4e001c1a983b90d0e189a003c0070015002602d8a9c800f189c0038c3d011a00040454007800e03dc0e88c3d0942054c00e802b031629fc05e8a7a800f30f40c582a3002e0024003806a801300141cd801d01ee30f4250818b02a61c7c0398c01023e065c32c8b090aba0324568804d14fd001e15180070152007405383410bb200241a8811b15fe033a004c01d014e00243b58142800b008c38f877f01ee30f400281550015008e151877f01ee30f400280178306041c53f400987360a8c0228092800f008c0038b73017d001e00b80f71a260a8c30d8023053e002436780068047186c30c80230c1e0092011c39b0c2a13dc15180f7002e2d645de844500ae012c030857d1cca001a00bc61b0546005c0118e69011500960538d0d0285005e65d861b0546022c00b8a630196186c05f8014802f30f4003c61b011a025c5ae82910752325c01f40018002005c03d40018002001c30f839d192d00064d2800100fa001c012861f073a00a4654803f80f22a2a014c025043a187a012c001000e0a8c03a8021012a002a00bc00100fa001c15180750042005c3958cad004a269430c8a8b010a01ac6bf805901ad0096003861f073a308c00b800100421cac00382a300ea00940518038804b008430f839d149a0514222847d0136002c256806b00560e340df86670cba067c0574017802e1cac01c4017800e0d442c282a3000201d401083c10722028c00b800b02d6077406480250d220a140fb83eb149a0adc11187a6804b19ac31e81bf1bee03fa00bc0070546000403a83910b0a008405180290cd21a3c651800701560052003c0010042009401c8019002e01f4020838301ce0f443548665000e00a603a802b02fd001e0038001003201f402083830c4e039c05280e907a21aa458886070b0a01ea012c001002e008400c807d008200940ab864b0d521a5c14580a5013e1b4c1d28585018a03e2012c001002e01f4020862700fe01d46bf80a50f4a0b1c1d380250051005e00080e70042189c0058019013201d403e83d100821aa435686f70d1202942cd803f013a343402f80af00f2005a01fc0010032008404c807500fa010437b821d014900065b48d4502ae00040448075010200640528d65007e0102040cd450102037a04fc0751aca01aa04ec0ad0081023e029867e80d317d40348aac810b033407581f901e901e601c8125015d00ae015807480e3126c5934065946e04ec55a40538a6614bc223404f946e012609f8a3c808f050455c404380862ae40998abc808704fc09b8ab4807f390403e4037820a029403a8387068500d609e81290c0500be52086808057048c035400995fe005401586190032022c04b80b7004203746658d130072010400487830606004408b85f88057)) (q (ReplayFast.packedGroup 3 0x2b5c00280108027006c1e0811303c205d400c80130bee00aa009c01b0002341c00b800b005e00a442283470782003c40d8d7f004220dc009834d00762aba007c001004a2152000c041005e007c00a8001001d005600f8007002a006c06c803508b9007e00a810b00ae0434016829a802b0054013801f0085005600f8043003e17242278015003e00da00ac101094d00360068042802700e400a83f9002e006c22c804b10ce00c4009403987f200fc1fc8038802b007c00a813b026628da00fc00d000d0056003801f00de0052017c01b003e0062013c02f004d000e01b80030079010600d8020807f023c01340398072) (ReplayFast.packedGroup 2 0x70012006c0008641000a002c00140018002009c00640038002000a005c01d0065000600d8021187a001c00b800b003600040318641001e005c0198022801f006c1bd4001803600040078019000a01a2007c01b0026005c014800f0032000400588451046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23838 : (runProg 6 (evenMask 217) (s23838,get4 s23838 0) p23838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s23838 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4719 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,(R (R Z5742 u63 63) u127 127),Z920,Z920⟩,(R u103 Z1798 103),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z184,Z4997,Z184,Z184⟩,⟨(R Z1116 u24 24),(R (R Z7300 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u106 Z2177 106),Z3496⟩,⟨⟨Z380,Z5206,Z380,Z380⟩,Z1370,(R u128 Z2467 128),Z3874⟩,⟨⟨Z560,Z5458,Z560,Z560⟩,Z1500,(R u113 Z2720 113),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,(R (R Z5865 u63 63) u127 127),Z962,Z962⟩,(R u40 Z1830 40),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z255,Z5062,Z255,Z255⟩,⟨Z1161,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z1161,Z1161⟩,Z2230,Z3591⟩,⟨⟨Z465,Z5263,Z465,Z465⟩,Z1412,(R u49 Z2523 49),Z4042⟩,⟨⟨Z593,Z5516,Z593,Z593⟩,(R u93 Z1532 93),(R u102 Z2777 102),Z4382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4855,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z993,Z6811,Z993,Z993⟩,(R Z1869 u104 104),Z3351⟩,⟨⟨(R u102 Z291 102),Z5109,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1281 93),(R (R Z7469 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u106 Z2269 106),Z3649⟩,⟨⟨(R u106 Z500 106),Z5325,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u60 Z1429 60),(R u113 Z2558 113),Z4102⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5603,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u93 Z1591 93),(R (R Z2862 u24 24) u64 64),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨Z158,(R (R Z4920 u63 63) u127 127),Z158,Z158⟩,⟨(R Z1040 u88 88),(R (R Z7068 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u40 Z2047 40),Z3437⟩,⟨⟨Z334,(R (R Z5147 u63 63) u127 127),Z334,Z334⟩,⟨Z1335,(R (R Z7638 u24 24) u88 88),Z1335,Z1335⟩,(R u45 Z2332 45),Z3763⟩,⟨⟨Z536,(R (R Z5411 u63 63) u127 127),Z536,Z536⟩,(R Z1462 u124 124),(R u60 Z2645 60),Z4166⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5670,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u49 (R u1 Z1679 1) 49),(R u106 Z2989 106),Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4732 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R Z5752 u63 63) u127 127),Z926,Z926⟩,(R u103 Z1810 103),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z188,(R (R Z5011 u63 63) u127 127),Z188,Z188⟩,⟨(R Z1121 u24 24),(R (R Z7398 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R (R u106 Z2184 106) u110 110),Z3512⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5220,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1381,(R u113 Z2507 113),Z3878⟩,⟨⟨Z564,(R (R Z5463 u63 63) u127 127),Z564,Z564⟩,(R u29 Z1504 29),(R Z2755 u38 38),Z4306⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4812 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,(R (R Z6749 u16 16) u80 80),Z970,Z970⟩,(R u40 Z1836 40),Z3317⟩,⟨⟨Z275,(R (R Z5072 u63 63) u127 127),Z275,Z275⟩,⟨(R Z1172 u24 24),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2239,Z3615⟩,⟨⟨(R Z483 u42 42),Z5271,(R Z483 u42 42),(R Z483 u42 42)⟩,Z1416,(R u49 Z2529 49),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z601,Z5537,Z601,Z601⟩,(R u93 Z1536 93),Z2782,Z4414⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4867 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1003,(R (R Z6932 u16 16) u80 80),Z1003,Z1003⟩,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z3384⟩,⟨⟨Z300,Z5125,Z300,Z300⟩,⟨(R u93 Z1293 93),Z7494,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2275,Z3719⟩,⟨⟨(R u106 Z504 106),(R (R Z5351 u63 63) u127 127),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u60 Z1433 60),(R u49 Z2587 49),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z5615,(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,(R (R Z1627 u16 16) u24 24),(R u128 Z2877 128),Z4491⟩⟩,⟨⟨⟨Z162,Z4947,Z162,Z162⟩,⟨(R u93 Z1070 93),(R (R Z7075 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 (R u106 Z2110 106) 109),Z3455⟩,⟨⟨(R u103 Z341 103),Z5178,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1347,Z7734,Z1347,Z1347⟩,(R u45 Z2383 45),Z3794⟩,⟨⟨Z543,Z5425,Z543,Z543⟩,(R u29 Z1468 29),Z2660,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5700,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1735 u38 38),(R Z2994 u124 124),(R (R Z4586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4750 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R (R Z5782 u63 63) u127 127),Z932,Z932⟩,Z1821,(R u128 Z3197 128)⟩,⟨⟨Z192,Z5045,Z192,Z192⟩,⟨Z1140,(R (R Z7405 u16 16) u80 80),Z1140,Z1140⟩,Z2189,Z3533⟩,⟨⟨(R u1 Z414 1),(R (R Z5234 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1389,(R u113 Z2512 113),Z3986⟩,⟨⟨Z575,Z5494,Z575,Z575⟩,(R u29 Z1508 29),Z2769,Z4325⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4825 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,(R (R Z6780 u16 16) u80 80),Z983,Z983⟩,Z1853,Z3321⟩,⟨⟨(R u102 Z282 102),Z5086,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1196 u88 88),(R (R Z7437 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u60 Z2248 60),Z3619⟩,⟨⟨(R u106 Z489 106),Z5301,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u60 Z1420 60),(R u113 Z2550 113),Z4055⟩,⟨⟨(R Z612 u80 80),Z5572,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u29 Z1556 29),(R u103 Z2819 103),Z4430⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4899,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1015 u24 24),(R (R Z6936 u16 16) u80 80),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u103 Z2021 103),Z3397⟩,⟨⟨(R Z322 u39 39),Z5132,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1317,Z7546,Z1317,Z1317⟩,(R u106 Z2283 106),Z3735⟩,⟨⟨Z518,Z5361,Z518,Z518⟩,Z1444,(R u113 Z2604 113),Z4126⟩,⟨⟨Z724,(R (R Z5642 u63 63) u127 127),Z724,Z724⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u113 Z2928 113),(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨Z174,Z4964,Z174,Z174⟩,⟨(R u93 Z1083 93),(R (R Z7083 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2122 109),Z3462⟩,⟨⟨(R u103 Z345 103),Z5183,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1355,(R u109 (R u103 Z2410 103) 109),Z3830⟩,⟨⟨Z547,Z5438,Z547,Z547⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z2675 u124 124),Z4214⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5707 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u102 Z1751 102),(R (R Z3046 u124 124) u127 127),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4766,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R (R Z5856 u63 63) u127 127),Z941,Z941⟩,(R u40 Z1825 40),(R u128 Z3305 128)⟩,⟨⟨(R u65 Z226 65),(R (R Z5053 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),(R (R Z7416 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2217,Z3566⟩,⟨⟨(R u65 Z446 65),(R (R Z5246 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1408,(R u113 Z2516 113),Z4001⟩,⟨⟨(R Z587 u16 16),Z5501,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u93 Z1528 93),Z2773,(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4838,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,(R (R Z6784 u16 16) u80 80),Z988,Z988⟩,Z1864,Z3333⟩,⟨⟨Z287,Z5091,Z287,Z287⟩,⟨Z1200,(R (R Z7447 u16 16) u80 80),Z1200,Z1200⟩,(R u60 Z2259 60),Z3639⟩,⟨⟨Z496,(R (R Z5309 u63 63) u127 127),Z496,Z496⟩,Z1425,(R u113 Z2554 113),Z4073⟩,⟨⟨(R Z616 u80 80),(R (R Z5583 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u93 Z1580 93),(R u103 Z2832 103),Z4454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4909,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),(R (R Z6979 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R u103 (R Z2025 u101 101) 103) u104 104),Z3432⟩,⟨⟨(R u103 Z330 103),Z5138,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1328,Z7586,Z1328,Z1328⟩,(R u45 Z2298 45),Z3758⟩,⟨⟨Z525,Z5403,Z525,Z525⟩,Z1451,(R u113 Z2615 113),Z4142⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5652 u63 63) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R (R Z1653 u80 80) u88 88),(R u60 Z2959 60),Z4534⟩⟩,⟨⟨⟨Z179,Z4985,Z179,Z179⟩,⟨Z1102,(R (R Z7116 u24 24) u88 88),Z1102,Z1102⟩,(R u106 Z2170 106),Z3467⟩,⟨⟨(R u40 Z357 40),(R (R Z5192 u63 63) u127 127),(R u40 Z357 40),(R u40 Z357 40)⟩,Z1359,(R u109 (R u103 Z2423 103) 109),Z3863⟩,⟨⟨Z555,Z5449,Z555,Z555⟩,(R u93 Z1489 93),(R Z2680 u124 124),Z4247⟩,⟨⟨Z894,(R (R Z5716 u63 63) u127 127),Z894,Z894⟩,Z1765,(R (R Z3050 u124 124) u127 127),(R (R Z4707 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4720 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z5745,Z922,Z922⟩,Z1799,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z185,Z5000,Z185,Z185⟩,⟨(R Z1117 u24 24),(R (R Z7320 u24 24) u88 88),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u106 Z2178 106),Z3498⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5207 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1374,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3875⟩,⟨⟨Z561,Z5459,Z561,Z561⟩,(R u29 Z1501 29),(R (R Z2731 u101 101) u125 125),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4783 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,(R (R Z5868 u63 63) u127 127),Z967,Z967⟩,(R u40 Z1831 40),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z261,Z5067,Z261,Z261⟩,⟨Z1167,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z1167,Z1167⟩,Z2235,Z3595⟩,⟨⟨Z471,Z5264,Z471,Z471⟩,Z1413,(R u49 Z2525 49),Z4044⟩,⟨⟨Z594,(R (R Z5520 u63 63) u127 127),Z594,Z594⟩,(R u93 Z1533 93),Z2778,Z4398⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4857,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z997,Z6841,Z997,Z997⟩,(R Z1870 u104 104),Z3352⟩,⟨⟨(R u102 Z292 102),(R (R Z5114 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1286 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 Z2270 106),Z3651⟩,⟨⟨(R u106 Z501 106),Z5335,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1430,(R u49 Z2576 49),Z4104⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5606,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u93 Z1593 93),Z2867,Z4469⟩⟩,⟨⟨⟨Z159,Z4932,Z159,Z159⟩,⟨(R Z1041 u88 88),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u40 Z2048 40),Z3451⟩,⟨⟨(R u103 Z335 103),Z5151,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1336,(R (R Z7640 u24 24) u88 88),Z1336,Z1336⟩,(R u45 Z2333 45),Z3764⟩,⟨⟨Z539,(R (R Z5414 u63 63) u127 127),Z539,Z539⟩,(R Z1463 u124 124),(R u60 Z2646 60),Z4170⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5671 u63 63) u127 127),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u113 (R u65 Z1695 65) 113),Z2990,(R (R Z4550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,Z5775,Z927,Z927⟩,Z1815,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z189,Z5015,Z189,Z189⟩,⟨Z1127,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1127,Z1127⟩,(R (R u106 Z2185 106) u110 110),Z3527⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5221 u63 63) u127 127),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1382,(R u113 Z2509 113),Z3879⟩,⟨⟨Z565,Z5467,Z565,Z565⟩,(R u29 Z1505 29),(R u102 Z2763 102),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4814,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,Z6757,Z979,Z979⟩,(R u40 Z1837 40),Z3318⟩,⟨⟨Z276,Z5076,Z276,Z276⟩,⟨Z1187,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z1187,Z1187⟩,Z2240,Z3616⟩,⟨⟨(R Z484 u42 42),(R (R Z5276 u63 63) u127 127),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u60 Z1417 60),(R u49 Z2531 49),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z605,(R (R Z5541 u63 63) u127 127),Z605,Z605⟩,Z1553,Z2787,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4893 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R (R Z6933 u16 16) u80 80),Z1004,Z1004⟩,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z3385⟩,⟨⟨Z308,(R (R Z5126 u63 63) u127 127),Z308,Z308⟩,⟨Z1307,(R (R Z7501 u24 24) u88 88),Z1307,Z1307⟩,Z2277,Z3722⟩,⟨⟨(R u106 Z505 106),Z5353,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1440,(R u49 Z2591 49),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R (R Z5616 u63 63) u127 127),(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,(R (R Z1628 u24 24) u64 64),(R (R Z2889 u88 88) u104 104),Z4494⟩⟩,⟨⟨⟨Z164,(R (R Z4951 u63 63) u127 127),Z164,Z164⟩,⟨(R u93 Z1076 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 (R u106 Z2115 106) 109),Z3456⟩,⟨⟨(R u103 Z342 103),Z5179,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1348,Z7748,Z1348,Z1348⟩,(R u45 Z2386 45),Z3816⟩,⟨⟨Z544,(R (R Z5430 u63 63) u127 127),Z544,Z544⟩,(R u29 Z1470 29),Z2661,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5701 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1736 u42 42),Z2999,(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4751,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z933,(R (R Z5785 u63 63) u127 127),Z933,Z933⟩,Z1822,(R u128 Z3199 128)⟩,⟨⟨Z193,(R (R Z5046 u63 63) u127 127),Z193,Z193⟩,⟨(R Z1142 u88 88),(R (R Z7409 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2198,Z3536⟩,⟨⟨(R u65 Z434 65),Z5241,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1394,(R u113 Z2513 113),Z3990⟩,⟨⟨Z580,Z5495,Z580,Z580⟩,(R u29 Z1509 29),(R u102 Z2770 102),Z4326⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z984,Z984⟩,Z1854,Z3323⟩,⟨⟨(R u102 Z283 102),(R (R Z5087 u63 63) u127 127),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1197 u88 88),(R (R Z7438 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2249,Z3620⟩,⟨⟨Z491,(R (R Z5302 u63 63) u127 127),Z491,Z491⟩,Z1421,(R u113 Z2551 113),Z4062⟩,⟨⟨(R Z613 u80 80),(R (R Z5576 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u29 Z1564 29),Z2820,Z4446⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4900 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R (R Z6940 u16 16) u80 80),Z1019,Z1019⟩,(R u103 Z2022 103),Z3412⟩,⟨⟨(R Z323 u39 39),Z5133,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1321,(R (R Z7567 u24 24) u88 88),Z1321,Z1321⟩,Z2286,Z3739⟩,⟨⟨Z519,Z5368,Z519,Z519⟩,Z1445,(R u113 Z2605 113),Z4130⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5645,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u113 Z2934 113),Z4529⟩⟩,⟨⟨⟨Z175,(R (R Z4965 u63 63) u127 127),Z175,Z175⟩,⟨Z1091,(R (R Z7095 u24 24) u88 88),Z1091,Z1091⟩,(R u109 Z2128 109),Z3463⟩,⟨⟨(R u103 Z346 103),Z5185,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1356,(R u109 Z2412 109),Z3854⟩,⟨⟨Z548,Z5441,Z548,Z548⟩,(R u93 Z1484 93),(R Z2676 u124 124),Z4230⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5711,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u106 Z1753 106),(R (R Z3047 u124 124) u127 127),(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4767 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,Z5858,Z958,Z958⟩,Z1826,(R u128 Z3306 128)⟩,⟨⟨(R u65 Z232 65),(R (R Z5056 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,(R (R Z7417 u16 16) u80 80),Z1146,Z1146⟩,Z2220,Z3572⟩,⟨⟨(R u65 Z447 65),Z5253,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1409,(R u113 Z2517 113),Z4005⟩,⟨⟨(R Z588 u16 16),(R (R Z5502 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u93 Z1529 93),(R u102 Z2774 102),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4845,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,(R (R Z6786 u16 16) u80 80),Z989,Z989⟩,(R Z1865 u104 104),Z3335⟩,⟨⟨(R u102 Z288 102),Z5096,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1254,(R (R Z7454 u16 16) u80 80),Z1254,Z1254⟩,Z2260,Z3641⟩,⟨⟨Z497,(R (R Z5312 u63 63) u127 127),Z497,Z497⟩,(R u60 Z1426 60),(R u113 Z2555 113),Z4074⟩,⟨⟨(R Z617 u80 80),(R (R Z5586 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1581 93),(R Z2835 u127 127),Z4462⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4915,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),(R (R Z7041 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R u103 (R Z2026 u101 101) 103) u104 104),Z3433⟩,⟨⟨Z331,Z5142,Z331,Z331⟩,⟨Z1329,Z7612,Z1329,Z1329⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3759⟩,⟨⟨Z530,(R (R Z5407 u63 63) u127 127),Z530,Z530⟩,Z1453,(R u113 Z2616 113),Z4143⟩,⟨⟨(R Z750 u13 13),Z5658,(R Z750 u13 13),(R Z750 u13 13)⟩,(R u49 (R u1 Z1669 1) 49),(R u106 Z2978 106),Z4536⟩⟩,⟨⟨⟨Z180,Z4986,Z180,Z180⟩,⟨Z1105,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1105,Z1105⟩,(R u106 Z2171 106),Z3489⟩,⟨⟨(R u40 Z360 40),Z5193,(R u40 Z360 40),(R u40 Z360 40)⟩,Z1360,Z2435,Z3866⟩,⟨⟨Z556,Z5452,Z556,Z556⟩,(R u93 Z1490 93),(R u49 Z2682 49),Z4248⟩,⟨⟨Z900,Z5738,Z900,Z900⟩,(R Z1788 u39 39),(R u60 Z3054 60),(R (R Z4708 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4730 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R (R Z5746 u63 63) u127 127),Z923,Z923⟩,(R u103 Z1808 103),Z3158⟩,⟨⟨Z186,(R (R Z5001 u63 63) u127 127),Z186,Z186⟩,⟨(R Z1118 u24 24),(R (R Z7332 u24 24) u88 88),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u106 Z2182 106),Z3505⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5211,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1375,(R u49 Z2505 49),Z3876⟩,⟨⟨Z562,Z5460,Z562,Z562⟩,(R u29 Z1502 29),Z2734,Z4262⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4798 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z968,(R (R Z5871 u63 63) u127 127),Z968,Z968⟩,Z1834,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z264,Z5068,Z264,Z264⟩,⟨(R Z1169 u24 24),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2236,Z3613⟩,⟨⟨Z473,Z5266,Z473,Z473⟩,Z1414,(R u49 Z2526 49),(R (R Z4045 u63 63) u127 127)⟩,⟨⟨Z599,Z5527,Z599,Z599⟩,(R u93 Z1534 93),(R u102 Z2779 102),Z4402⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4858 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,Z6842,Z998,Z998⟩,(R u102 Z1969 102),Z3372⟩,⟨⟨(R u102 Z293 102),Z5117,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1287 93),(R (R Z7471 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u106 Z2272 106),Z3716⟩,⟨⟨Z502,(R (R Z5339 u63 63) u127 127),Z502,Z502⟩,(R u60 Z1431 60),(R u49 Z2577 49),Z4114⟩,⟨⟨(R Z696 u13 13),(R (R Z5607 u63 63) u127 127),(R Z696 u13 13),(R Z696 u13 13)⟩,(R Z1604 u127 127),(R u128 Z2868 128),Z4470⟩⟩,⟨⟨⟨Z160,(R (R Z4936 u63 63) u127 127),Z160,Z160⟩,⟨Z1042,(R (R Z7071 u16 16) u80 80),Z1042,Z1042⟩,(R u40 Z2049 40),Z3452⟩,⟨⟨(R u103 Z336 103),Z5155,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1344,(R (R Z7641 u24 24) u88 88),Z1344,Z1344⟩,(R u45 Z2339 45),Z3765⟩,⟨⟨Z541,(R (R Z5417 u63 63) u127 127),Z541,Z541⟩,(R Z1464 u124 124),(R u60 Z2648 60),Z4182⟩,⟨⟨(R Z776 u77 77),Z5693,(R Z776 u77 77),(R Z776 u77 77)⟩,(R u113 (R u65 Z1701 65) 113),(R u106 Z2991 106),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z5777,Z930,Z930⟩,Z1818,(R Z3183 u61 61)⟩,⟨⟨Z190,(R (R Z5020 u63 63) u127 127),Z190,Z190⟩,⟨Z1128,(R (R Z7400 u16 16) u80 80),Z1128,Z1128⟩,(R (R u106 Z2187 106) u110 110),Z3528⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5229,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,Z1383,(R u113 Z2510 113),Z3881⟩,⟨⟨Z568,Z5471,Z568,Z568⟩,(R u29 Z1506 29),Z2764,Z4317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4820,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R Z6764 u16 16) u80 80),Z980,Z980⟩,Z1847,Z3319⟩,⟨⟨(R u102 Z277 102),Z5078,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1193,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z1193,Z1193⟩,Z2242,Z3617⟩,⟨⟨Z486,Z5298,Z486,Z486⟩,Z1418,(R u49 Z2532 49),Z4050⟩,⟨⟨Z606,Z5545,Z606,Z606⟩,(R u29 Z1554 29),(R u103 Z2816 103),Z4422⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4896,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1005,Z1005⟩,(R (R u102 (R Z1975 u101 101) 102) u110 110),Z3392⟩,⟨⟨Z314,Z5127,Z314,Z314⟩,⟨Z1315,(R (R Z7506 u24 24) u88 88),Z1315,Z1315⟩,(R u106 Z2279 106),Z3724⟩,⟨⟨Z506,Z5358,Z506,Z506⟩,Z1441,(R u113 Z2602 113),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z5638,(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2921 113),Z4496⟩⟩,⟨⟨⟨Z172,Z4956,Z172,Z172⟩,⟨(R u93 Z1077 93),(R (R Z7079 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R u106 Z2116 106) 109),Z3458⟩,⟨⟨Z343,Z5181,Z343,Z343⟩,⟨Z1349,Z7776,Z1349,Z1349⟩,(R u45 Z2395 45),Z3823⟩,⟨⟨Z545,Z5432,Z545,Z545⟩,(R u29 Z1473 29),Z2667,Z4210⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5703,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z1737 u38 38) u42 42),(R u60 Z3007 60),(R (R Z4588 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,(R (R Z5788 u63 63) u127 127),Z934,Z934⟩,(R u40 Z1823 40),(R (R Z3209 u110 110) u125 125)⟩,⟨⟨(R u1 Z195 1),Z5047,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2211,Z3540⟩,⟨⟨(R u65 Z440 65),Z5242,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1396,(R u113 Z2514 113),Z3992⟩,⟨⟨Z581,Z5497,Z581,Z581⟩,(R u29 Z1510 29),Z2771,Z4345⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4836,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R (R Z6782 u16 16) u80 80),Z985,Z985⟩,Z1858,Z3328⟩,⟨⟨Z284,Z5089,Z284,Z284⟩,⟨(R Z1198 u88 88),(R (R Z7444 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u60 Z2250 60),Z3632⟩,⟨⟨(R u106 Z492 106),Z5305,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u60 Z1422 60),(R u113 Z2552 113),Z4070⟩,⟨⟨(R Z614 u80 80),Z5579,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u29 Z1565 29),(R u103 Z2823 103),Z4447⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4903 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R (R Z6941 u16 16) u80 80),Z1025,Z1025⟩,(R u103 Z2023 103),Z3417⟩,⟨⟨Z328,Z5136,Z328,Z328⟩,⟨Z1322,(R (R Z7572 u24 24) u88 88),Z1322,Z1322⟩,(R Z2293 u124 124),Z3741⟩,⟨⟨Z522,(R (R Z5372 u63 63) u127 127),Z522,Z522⟩,Z1447,(R u113 Z2613 113),Z4132⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5646 u63 63) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u128 Z1639 128),(R Z2942 u125 125),Z4530⟩⟩,⟨⟨⟨Z176,Z4974,Z176,Z176⟩,⟨Z1095,(R (R Z7107 u24 24) u88 88),Z1095,Z1095⟩,(R u106 Z2164 106),Z3464⟩,⟨⟨Z347,(R (R Z5186 u63 63) u127 127),Z347,Z347⟩,Z1357,(R u109 (R u103 Z2419 103) 109),Z3860⟩,⟨⟨Z550,(R (R Z5442 u63 63) u127 127),Z550,Z550⟩,(R u93 Z1485 93),(R Z2678 u124 124),Z4234⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5712,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u106 (R u102 Z1755 102) 106),(R (R Z3048 u124 124) u127 127),(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4771,Z35,Z35⟩,⟨Z959,(R (R Z5859 u63 63) u127 127),Z959,Z959⟩,Z1828,(R u128 Z3310 128)⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z5058,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R Z1147 u88 88),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2223,Z3575⟩,⟨⟨(R Z455 u77 77),(R (R Z5257 u63 63) u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,Z1410,(R u113 Z2519 113),Z4006⟩,⟨⟨(R Z590 u16 16),(R (R Z5505 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u93 Z1530 93),Z2775,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,Z4847,Z87,Z87⟩,⟨Z991,(R (R Z6787 u16 16) u80 80),Z991,Z991⟩,(R Z1866 u104 104),Z3337⟩,⟨⟨(R u102 Z289 102),Z5100,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u29 Z1255 29),(R (R Z7455 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 Z2261 60),Z3642⟩,⟨⟨(R u106 Z498 106),Z5315,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1427,(R u113 Z2556 113),Z4078⟩,⟨⟨Z671,Z5593,Z671,Z671⟩,(R u93 Z1582 93),Z2840,(R (R Z4465 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4916,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),(R (R Z7053 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R u103 (R Z2027 u101 101) 103) u104 104),Z3434⟩,⟨⟨Z332,Z5143,Z332,Z332⟩,⟨Z1330,Z7616,Z1330,Z1330⟩,(R u109 Z2318 109),Z3760⟩,⟨⟨Z531,Z5408,Z531,Z531⟩,Z1456,(R u113 Z2617 113),Z4146⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5661,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u49 (R u1 Z1675 1) 49),Z2979,Z4545⟩⟩,⟨⟨⟨Z181,Z4989,Z181,Z181⟩,⟨Z1113,(R (R Z7191 u16 16) u80 80),Z1113,Z1113⟩,(R u106 Z2172 106),Z3493⟩,⟨⟨(R u40 Z366 40),Z5203,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1368,(R u40 Z2446 40),Z3868⟩,⟨⟨Z557,(R (R Z5453 u63 63) u127 127),Z557,Z557⟩,(R u93 Z1493 93),(R u113 Z2708 113),(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z907,Z5739,Z907,Z907⟩,(R u103 Z1796 103),(R u60 Z3068 60),Z4714⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4731 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R (R Z5749 u63 63) u127 127),Z924,Z924⟩,(R u103 Z1809 103),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z187,Z5007,Z187,Z187⟩,⟨(R Z1119 u24 24),(R (R Z7341 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R (R u106 Z2183 106) u110 110),Z3506⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5217,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1380,(R u113 Z2506 113),Z3877⟩,⟨⟨Z563,Z5462,Z563,Z563⟩,(R u29 Z1503 29),Z2749,Z4296⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4801,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R (R Z6736 u24 24) u88 88),Z969,Z969⟩,(R u40 Z1835 40),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R Z270 u38 38),Z5071,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1170 u24 24),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2237,Z3614⟩,⟨⟨Z476,(R (R Z5267 u63 63) u127 127),Z476,Z476⟩,Z1415,(R u49 Z2528 49),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z600,(R (R Z5531 u63 63) u127 127),Z600,Z600⟩,(R u93 Z1535 93),(R u102 Z2780 102),Z4404⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,Z6863,Z999,Z999⟩,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z3382⟩,⟨⟨Z294,Z5122,Z294,Z294⟩,⟨(R u93 Z1292 93),(R (R Z7489 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2273,Z3718⟩,⟨⟨(R u106 Z503 106),Z5347,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u60 Z1432 60),(R u49 Z2579 49),(R (R Z4117 u63 63) u127 127)⟩,⟨⟨Z714,Z5611,Z714,Z714⟩,Z1606,(R u128 Z2871 128),Z4490⟩⟩,⟨⟨⟨Z161,Z4942,Z161,Z161⟩,⟨(R u29 Z1044 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u40 Z2050 40),Z3454⟩,⟨⟨Z340,(R (R Z5156 u63 63) u127 127),Z340,Z340⟩,⟨Z1345,(R (R Z7645 u24 24) u88 88),Z1345,Z1345⟩,Z2382,Z3793⟩,⟨⟨Z542,Z5421,Z542,Z542⟩,(R Z1465 u124 124),Z2651,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5697 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u113 (R u65 Z1705 65) 113),(R u106 Z2992 106),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,(R (R Z5778 u63 63) u127 127),Z931,Z931⟩,(R u40 Z1819 40),(R u128 Z3195 128)⟩,⟨⟨Z191,Z5042,Z191,Z191⟩,⟨Z1131,(R (R Z7404 u16 16) u80 80),Z1131,Z1131⟩,(R (R u106 Z2188 106) u110 110),Z3531⟩,⟨⟨(R u1 Z408 1),Z5230,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1388,(R u113 Z2511 113),Z3983⟩,⟨⟨Z569,(R (R Z5472 u63 63) u127 127),Z569,Z569⟩,(R u29 Z1507 29),(R u102 Z2768 102),Z4318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z981,(R (R Z6779 u16 16) u80 80),Z981,Z981⟩,Z1852,Z3320⟩,⟨⟨Z281,Z5083,Z281,Z281⟩,⟨(R Z1195 u88 88),(R (R Z7435 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2247,Z3618⟩,⟨⟨Z488,Z5299,Z488,Z488⟩,Z1419,(R u113 Z2549 113),Z4054⟩,⟨⟨Z611,(R (R Z5550 u63 63) u127 127),Z611,Z611⟩,(R u29 Z1555 29),Z2817,Z4426⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4897 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,(R (R Z6935 u16 16) u80 80),Z1009,Z1009⟩,(R (R (R u102 Z1976 102) u104 104) u110 110),Z3395⟩,⟨⟨Z317,Z5128,Z317,Z317⟩,⟨Z1316,(R (R Z7509 u24 24) u88 88),Z1316,Z1316⟩,(R u106 Z2281 106),Z3733⟩,⟨⟨Z512,Z5359,Z512,Z512⟩,Z1442,(R u113 Z2603 113),Z4123⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z5641,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2927 113),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨Z173,Z4961,Z173,Z173⟩,⟨(R u93 Z1082 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2121 109),Z3460⟩,⟨⟨(R u103 Z344 103),(R (R Z5182 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1354,(R u109 Z2409 109),Z3829⟩,⟨⟨Z546,Z5437,Z546,Z546⟩,(R u29 Z1477 29),Z2673,Z4211⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5704 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u106 (R u102 Z1749 102) 106),(R u60 Z3009 60),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,Z5855,Z936,Z936⟩,(R u40 Z1824 40),(R u128 Z3304 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z5050 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),(R (R Z7412 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2212,Z3564⟩,⟨⟨(R u65 Z441 65),Z5245,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1407,(R u113 Z2515 113),Z3998⟩,⟨⟨(R Z586 u16 16),(R (R Z5498 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u93 Z1527 93),(R u102 Z2772 102),Z4361⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4837 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,(R (R Z6783 u16 16) u80 80),Z986,Z986⟩,Z1860,Z3331⟩,⟨⟨(R u102 Z286 102),Z5090,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1199 u88 88),(R (R Z7446 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u60 Z2252 60),Z3633⟩,⟨⟨(R u106 Z495 106),(R (R Z5306 u63 63) u127 127),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u60 Z1423 60),(R u113 Z2553 113),Z4071⟩,⟨⟨Z615,(R (R Z5580 u63 63) u127 127),Z615,Z615⟩,(R u29 Z1567 29),(R u103 Z2829 103),Z4450⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4908,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,(R (R Z6971 u24 24) u88 88),Z1035,Z1035⟩,(R (R u103 (R Z2024 u101 101) 103) u104 104),Z3422⟩,⟨⟨Z329,(R (R Z5137 u63 63) u127 127),Z329,Z329⟩,⟨Z1327,(R (R Z7576 u24 24) u88 88),Z1327,Z1327⟩,(R u45 Z2297 45),Z3756⟩,⟨⟨Z524,(R (R Z5381 u63 63) u127 127),Z524,Z524⟩,Z1450,(R u113 Z2614 113),Z4138⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5649 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u128 Z1645 128),Z2946,Z4531⟩⟩,⟨⟨⟨Z178,(R (R Z4978 u63 63) u127 127),Z178,Z178⟩,⟨Z1101,(R (R Z7112 u24 24) u88 88),Z1101,Z1101⟩,(R u106 Z2166 106),Z3465⟩,⟨⟨Z353,(R (R Z5189 u63 63) u127 127),Z353,Z353⟩,Z1358,(R u109 Z2421 109),Z3861⟩,⟨⟨Z551,Z5443,Z551,Z551⟩,(R u93 Z1486 93),(R Z2679 u124 124),Z4239⟩,⟨⟨Z883,Z5715,Z883,Z883⟩,(R u106 (R u102 Z1756 102) 106),(R Z3049 u124 124),(R (R Z4692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R (R Z5862 u63 63) u127 127),Z960,Z960⟩,(R u40 Z1829 40),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z247,Z5060,Z247,Z247⟩,⟨Z1148,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z1148,Z1148⟩,Z2224,Z3589⟩,⟨⟨Z459,Z5262,Z459,Z459⟩,Z1411,(R u113 Z2521 113),Z4027⟩,⟨⟨(R Z591 u16 16),(R (R Z5508 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u93 Z1531 93),(R u102 Z2776 102),Z4378⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4848 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z992,Z6799,Z992,Z992⟩,(R Z1867 u104 104),Z3339⟩,⟨⟨Z290,(R (R Z5101 u63 63) u127 127),Z290,Z290⟩,⟨(R u29 Z1261 29),(R (R Z7468 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u60 Z2262 60),Z3644⟩,⟨⟨Z499,Z5322,Z499,Z499⟩,(R u60 Z1428 60),(R u113 Z2557 113),Z4099⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5597 u63 63) u127 127),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u93 Z1590 93),(R u40 Z2846 40),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z4919,Z141,Z141⟩,⟨Z1039,(R (R Z7056 u24 24) u88 88),Z1039,Z1039⟩,(R u103 (R Z2029 u101 101) 103),Z3436⟩,⟨⟨(R u103 Z333 103),Z5146,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1333,(R (R Z7637 u24 24) u88 88),Z1333,Z1333⟩,(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125),Z3762⟩,⟨⟨Z533,Z5410,Z533,Z533⟩,(R Z1461 u124 124),Z2628,Z4150⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5662 u63 63) u127 127),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u49 (R u1 Z1678 1) 49),(R u106 Z2982 106),Z4546⟩⟩,⟨⟨⟨Z182,(R (R Z4990 u63 63) u127 127),Z182,Z182⟩,⟨Z1114,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z1114,Z1114⟩,(R u106 Z2176 106),Z3495⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5204,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1369,(R (R Z2458 u16 16) u64 64),Z3873⟩,⟨⟨Z559,Z5454,Z559,Z559⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2714 113),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z908,Z5741,Z908,Z908⟩,(R u103 Z1797 103),(R (R u60 Z3075 60) u64 64),(R (R Z4718 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23838 ok23838)
