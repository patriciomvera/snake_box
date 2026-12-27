import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s37516 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3187075) (lf 7969732108252646506510) (lf 286725)) (node (lf 1071961176664260774) (lf 7084324430306089467934) (lf 1099008063799459948) (lf 1071961176664260774)) (node (lf 52232775720983) (lf 1008911876090347584) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129722499121) (lf 1130512369261789222) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033271307) (lf 918828892922937388) (lf 891813891221798932) (lf 5033271307)) (node (lf 1548443) (lf 1144001175227105310) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 9372081008709192351820) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 1130517868967493702) (lf 1024123) (lf 1024123))) (node (node (lf 253975) (lf 918839888039215168) (lf 747687701318516772) (lf 253975)) (node (lf 97926090784102505085681668) (lf 1144008871808499756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 1071941932593037320) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 8707529810309797806088) (lf 3490073) (lf 3490073))) (node (node (lf 127005338427527) (lf 1144026463994478659) (lf 7969885243834116915238) (lf 127005338427527)) (node (lf 100344827939107644646129676) (lf 9372026949020989390894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 101165472841748) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408201) (lf 8707836055084459556872) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 774708756708950046) (lf 8560172033800502018062) (lf 1335443)) (node (lf 434227) (lf 8264925058224903012382) (lf 8707836088069808390212) (lf 434227)) (node (lf 119311441649815) (lf 9298239982621621616704) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 107762541953072) (lf 7986913395) (lf 7986913395))) (node (node (lf 43433863536647) (lf 1144008871808360492) (lf 8707836061681529323540) (lf 43433863536647)) (node (lf 532541) (lf 8264925065921484406828) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 1080981565829988436) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 1062963871671484496) (lf 2089087) (lf 2089087))) (node (node (lf 153933104447496) (lf 1080969474624847936) (lf 1071946878650023972) (lf 153933104447496)) (node (lf 126458200121538) (lf 7896017207143898185774) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241445) (lf 85221546786828) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 8560027915313891016712) (lf 3309861) (lf 3309861))) (node (node (lf 1333122666856742920) (lf 117653516222499) (lf 129754720993328) (lf 1333122666856742920)) (node (lf 43435743043599) (lf 1080962874132201524) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 1098963531162615828) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375445) (lf 7674512144379207122956) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 918841536971112478) (lf 7674521155976508391444) (lf 11074117765)) (node (lf 101716973625493) (lf 864777995108745246) (lf 8707836089169320017990) (lf 101716973625493)) (node (lf 53332287348809) (lf 123151745450056) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549861) (lf 135250333057072) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171593) (lf 1008913530592428078) (lf 7674593214670058078230) (lf 1171593)) (node (lf 4362592303) (lf 864785691690139692) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 9372081019704308629600) (lf 1843297) (lf 1843297)) (node (lf 8389402689) (lf 1130533264412213352) (lf 8389402689) (lf 8389402689))) (node (node (lf 1288081174635470870) (lf 10939433032) (lf 7674737337554715590692) (lf 1288081174635470870)) (node (lf 57729796874309) (lf 95663149350958) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1130534357749841932) (lf 7986798663) (lf 7986798663)) (node (lf 3391797) (lf 1062924286098276360) (lf 3391797) (lf 3391797))) (node (node (lf 90673421184014633310388236) (lf 1008923970718318659) (lf 1062963868517138480) (lf 90673421184014633310388236)) (node (lf 62128917192777) (lf 963869282075836468) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438094895) (lf 1044920335768289302) (lf 69826438094895) (lf 69826438094895)) (node (lf 3318163) (lf 972854491231944716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 1134993975838007326) (lf 747678905225494548) (lf 11208302727)) (node (lf 1396180759026647062) (lf 918821191039942686) (lf 9003056057440805912656) (lf 1396180759026647062)) (node (lf 12765696389844770111562) (lf 1080976068271784012) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1144050111280365782) (lf 891820486613844036) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 172051) (lf 98961684193332) (lf 7305793441184017317910) (lf 172051)) (node (lf 1441187619047702576) (lf 918828887621337132) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942183) (lf 85221278351368) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 828740405888663560) (lf 3514795) (lf 3514795))) (node (node (lf 1368227) (lf 139651063988296) (lf 9076861023945032040484) (lf 1368227)) (node (lf 15772246155) (lf 1080959575597367342) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 1130512367651176462) (lf 16175145189) (lf 16175145189)) (node (lf 3408193) (lf 9002893888271801679880) (lf 3408193) (lf 3408193))) (node (node (lf 26941189349391) (lf 1135030264486920288) (lf 1044942878038360132) (lf 26941189349391)) (node (lf 14430134419) (lf 105558351347776) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 972867689868099620) (lf 1974385) (lf 1974385)) (node (lf 3195245) (lf 8781587004781436207116) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 747675606690611214) (lf 1106053)) (node (lf 3288719405) (lf 774706002963824670) (lf 8560181070686570725444) (lf 3288719405)) (node (lf 65426781003847) (lf 963875879145603136) (lf 65426781003847) (lf 65426781003847)) (node (lf 7583965233) (lf 1044926383417786406) (lf 7583965233) (lf 7583965233))) (node (node (lf 3020005387) (lf 94568939421740) (lf 7305793440084505690132) (lf 3020005387)) (node (lf 1564827) (lf 9371909846634584522782) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 139646433132622) (lf 794717) (lf 794717)) (node (lf 2089211) (lf 1044943973456347206) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532435) (lf 105558351306816) (lf 7674593222366639472676) (lf 118208171532435)) (node (lf 125358017388738) (lf 9371909854331165917228) (lf 125358017388738) (lf 125358017388738)) (node (lf 7315726437) (lf 1107970729612066824) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 828744803935240200) (lf 3473693) (lf 3473693))) (node (node (lf 126455045701766) (lf 117658683621454) (lf 8781587019075087368230) (lf 126455045701766)) (node (lf 114912724033677) (lf 864790089736650804) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630434348) (lf 891797948303196180) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3391821) (lf 8707908112678497615880) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 783713201077731358) (lf 7969930266636251168782) (lf 872488965)) (node (lf 16308920467) (lf 7084360459103108497438) (lf 8781695121958818873412) (lf 16308920467)) (node (lf 135804653068487) (lf 112155823800392) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 114359611818032) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593105863866925062) (lf 864786796906020910) (lf 6125057705276382412822) (lf 9961593105863866925062)) (node (lf 8389107765) (lf 7084360466799689891884) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 1135030259721961556) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443678910) (lf 1130534362313244752) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 153937533632520) (lf 1135012667535679552) (lf 891813892295540772) (lf 153937533632520)) (node (lf 1035945575395639430) (lf 9371756733043346669614) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 882790748511567884) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 7231871349203642138632) (lf 3391789) (lf 3391789))) (node (node (lf 11611234443) (lf 123156241842260) (lf 936856480001851440) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 918833285667848244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 1130494776001740822) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539285) (lf 6125057699778824273932) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 86867056287774) (lf 8781325800401094754324) (lf 13221798021)) (node (lf 6936804533563976614036) (lf 8855301933377975222302) (lf 8707908146763358076998) (lf 6936804533563976614036)) (node (lf 6510288981) (lf 1008923970718318664) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 108864000450630) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14026907785) (lf 864790088797028387) (lf 891795194289455126) (lf 14026907785)) (node (lf 516127) (lf 8855301941074556616748) (lf 516127) (lf 516127)) (node (lf 6510288977) (lf 698134917183275016) (lf 6510288977) (lf 6510288977)) (node (lf 1729450434148171840) (lf 1130538761970434152) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 12819095703) (lf 117658683621448) (lf 9002902910864219226148) (lf 12819095703)) (node (lf 57729259970569) (lf 1135002771931070510) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 698139315632504846) (lf 15638257863) (lf 15638257863)) (node (lf 3522869) (lf 936849886690279432) (lf 3522869) (lf 3522869))) (node (node (lf 95119232770189) (lf 1135024764781297750) (lf 1071975465952673840) (lf 95119232770189)) (node (lf 12396716473473078755400) (lf 1144013269855010868) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192090799) (lf 1130534358420930582) (lf 132507192090799) (lf 132507192090799)) (node (lf 3490145) (lf 891813890684928012) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355835527) (lf 1144021518340046878) (lf 7969741118750436147220) (lf 13355835527)) (node (lf 12886417588) (lf 9298077834343338311710) (lf 9003083079038570184784) (lf 12886417588)) (node (lf 2056413) (lf 1008918473160163404) (lf 2056413) (lf 2056413)) (node (lf 16577798361) (lf 972885282054144068) (lf 16577798361) (lf 16577798361))) (node (node (lf 5704687637) (lf 1008905283517022260) (lf 7674737329858134196246) (lf 5704687637)) (node (lf 565315) (lf 9298077842039919706156) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 882790748243132424) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 8559928836122088685576) (lf 3195149) (lf 3195149))) (node (node (lf 3557138469) (lf 112155823800387) (lf 1044926379994775590) (lf 3557138469)) (node (lf 44535388921869) (lf 1008901980485746734) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742795) (lf 1130531059349127182) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 8560181037701221892104) (lf 3522881) (lf 3522881))) (node (node (lf 25841409253391) (lf 1135039058432458864) (lf 936857586492899398) (lf 25841409253391)) (node (lf 46734814781461) (lf 1080969471201968192) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946225) (lf 1130533259848810532) (lf 62129856946225) (lf 62129856946225)) (node (lf 3162479) (lf 8781713105571002810380) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 882783596853985294) (lf 1597573)) (node (lf 7583703087) (lf 9297933719155262193694) (lf 9076689904751377694788) (lf 7583703087)) (node (lf 103367511432038939215151126) (lf 1144019866924777536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 1071947981182058534) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887797121270128132100) (lf 963877534184423468) (lf 8781532965983954173972) (lf 9887797121270128132100)) (node (lf 2056371) (lf 9298239963929923944478) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 1144031961552699470) (lf 8389369933) (lf 8389369933)) (node (lf 8389566573) (lf 1071965573368102982) (lf 8389566573) (lf 8389566573))) (node (node (lf 117658348609682) (lf 107215269298240) (lf 8781397866791225835556) (lf 117658348609682)) (node (lf 1026932878448541828) (lf 9298239971626505338924) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693637) (lf 698139315498287116) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 7969669054559328321544) (lf 3408159) (lf 3408159))) (node (node (lf 7046750245) (lf 123151745400899) (lf 8707908129171172032550) (lf 7046750245)) (node (lf 8117504253868195217548) (lf 8855301945472603127860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 972862741596012564) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359055) (lf 8781713103371979554824) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 864780749256523806) (lf 8781623034677966864398) (lf 4630618117)) (node (lf 64324987297813) (lf 810734799982854174) (lf 9076861041537218084932) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 1135019264605519944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 127553751547952) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 918829986596020270) (lf 7305649325995941199894) (lf 11745222791)) (node (lf 12953559221) (lf 810742496564248620) (lf 12953559221) (lf 12953559221)) (node (lf 6375989279) (lf 8855446079352376918102) (lf 6375989279) (lf 6375989279)) (node (lf 8523849841) (lf 1130538760359821392) (lf 8523849841) (lf 8523849841))) (node (node (lf 156134677839884) (lf 1144021520621748288) (lf 1062950678135930916) (lf 156134677839884)) (node (lf 40136939708425) (lf 864786791604420654) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 936833944040112140) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 8707610875103090622472) (lf 3457327) (lf 3457327))) (node (node (lf 1417261) (lf 131948912214083) (lf 1071964470836232240) (lf 1417261)) (node (lf 53331750412365) (lf 9298077846437966217268) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 138001058545686) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3473751) (lf 7969732107153134878732) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4764803079) (lf 1008895937332641822) (lf 828752501322055700) (lf 4764803079)) (node (lf 9002857884217955877012) (lf 86866653675550) (lf 8781713137456840015942) (lf 9002857884217955877012)) (node (lf 15034163414) (lf 1080987063388209224) (lf 15034163414) (lf 15034163414)) (node (lf 13798732086116386390102) (lf 118759605100632) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1543675923) (lf 98960878886964) (lf 1071939182068629526) (lf 1543675923)) (node (lf 8523341855) (lf 94563235069996) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 698139315229851656) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 1130538762775740532) (lf 3219847) (lf 3219847))) (node (node (lf 1581215) (lf 123158389325896) (lf 8781587017975575740452) (lf 1581215)) (node (lf 57730333745161) (lf 7896125293534955274286) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 747682759824424974) (lf 16040911015) (lf 16040911015)) (node (lf 3473719) (lf 1071957875511640072) (lf 3473719) (lf 3473719))) (node (node (lf 846771849111306380) (lf 1144031961552699459) (lf 1099005860212703280) (lf 846771849111306380)) (node (lf 16175079633) (lf 9371909858729212428340) (lf 16175079633) (lf 16175079633)) (node (lf 140203773485231) (lf 1130494776941264932) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195235) (lf 7969876222341210996748) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7305658333200028598407) (lf 810742501865848876) (lf 891794094777827348) (lf 7305658333200028598407)) (node (lf 516147) (lf 1008893184392675358) (lf 9076843038133824847960) (lf 516147)) (node (lf 2056415) (lf 8855401037858544992332) (lf 2056415) (lf 2056415)) (node (lf 16443580601) (lf 1062957274601717828) (lf 16443580601) (lf 16443580601))) (node (node (lf 12080816274) (lf 1080971125033140276) (lf 8560226081394077073430) (lf 12080816274)) (node (lf 1614019) (lf 1008900880974069804) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 936833943771676680) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 6124985639985762959368) (lf 3211535) (lf 3211535))) (node (node (lf 125905692565637) (lf 1008918473160097859) (lf 1044936279760633894) (lf 125905692565637)) (node (lf 59928820162629) (lf 8265105211006091182126) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1130534357884059662) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 9076689871766028861448) (lf 3227973) (lf 3227973))) (node (node (lf 91277957943850287122169894) (lf 1144046255204073539) (lf 1071965575314260038) (lf 91277957943850287122169894)) (node (lf 64327135043605) (lf 918839882737614912) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211025) (lf 1130538757407031332) (lf 7584211025) (lf 7584211025)) (node (lf 3482023) (lf 828743704826249230) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1044936278150021134) (lf 1597575)) (node (lf 62126769446957) (lf 783713201413275678) (lf 8781587035567761784900) (lf 62126769446957)) (node (lf 119311441748167) (lf 9371909865326282195008) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990160) (lf 1107976778201088038) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13758472325) (lf 1080971124496269356) (lf 7969930269934786052116) (lf 13758472325)) (node (lf 9224227824150015983770) (lf 783720897994670124) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 1135039055815114830) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 1130538759688732742) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1543675913) (lf 963877535526600768) (lf 936838887815643172) (lf 1543675913)) (node (lf 98530627489893313900199942) (lf 810743595270570030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 738675560435449868) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 7231862342004387381256) (lf 3522847) (lf 3522847))) (node (node (lf 3288637449) (lf 138549404860494) (lf 108863999754288) (lf 3288637449)) (node (lf 8707854109071898083468) (lf 98961281581108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091621) (lf 1062934734143586324) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178833) (lf 5534689831825006821388) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 86866250981406) (lf 675621311187435540) (lf 10000343173)) (node (lf 11363716799950764670996) (lf 9297969747952281223198) (lf 8781587036667273412678) (lf 11363716799950764670996)) (node (lf 1777753) (lf 131948912164936) (lf 1777753) (lf 1777753)) (node (lf 112434676543674628493180980) (lf 130852286480432) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 783713206178758790) (lf 95663149309998) (lf 9076536757075279380502) (lf 783713206178758790)) (node (lf 16980091061) (lf 9297969755648862617644) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 9372026971011221946454) (lf 15101321375) (lf 15101321375)) (node (lf 8523751489) (lf 1130537661385048152) (lf 8523751489) (lf 8523751489))) (node (node (lf 1279072875734794252) (lf 112163272884296) (lf 7969876235535350530084) (lf 1279072875734794252)) (node (lf 57730333745223) (lf 9298023799943902789678) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 1130531059214909452) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 891787497708060680) (lf 3211569) (lf 3211569))) (node (node (lf 59926672416805) (lf 138551552344148) (lf 1062958370958917680) (lf 59926672416805)) (node (lf 62128917192783) (lf 1008905279020580916) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929871) (lf 1130512368188047382) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391835) (lf 8560036924712169029644) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764917767) (lf 1080950779504255006) (lf 8560027921910960783380) (lf 4764917767)) (node (lf 7986274327) (lf 1080950779504295966) (lf 8781623070961850581072) (lf 7986274327)) (node (lf 1007709) (lf 1144046255204073544) (lf 1007709) (lf 1007709)) (node (lf 17114783959) (lf 130854233006190) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 98966985883700) (lf 936849887629803542) (lf 12013723795)) (node (lf 12819226783) (lf 1080958476085690412) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 738675560167014408) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 8559919828922833928200) (lf 3326211) (lf 3326211))) (node (node (lf 15033958558) (lf 138546787188803) (lf 8707836070477622345764) (lf 15033958558)) (node (lf 5302231115) (lf 9371864819434403758126) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 101165472792590) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 7969876220142187741192) (lf 3391803) (lf 3391803))) (node (node (lf 8707709974640019669132) (lf 1080987068958376032) (lf 1108015258624950320) (lf 8707709974640019669132)) (node (lf 7718215763) (lf 9298239976024551850036) (lf 7718215763) (lf 7718215763)) (node (lf 1080995317913796782) (lf 882795697320525860) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3211625) (lf 8707754992490189996044) (lf 3211625) (lf 3211625)))) (node (node (node (lf 598025) (lf 878307491996762156) (lf 1062930883168043028) (lf 598025)) (node (lf 11585104751533025017898) (lf 963857187447930910) (lf 9076861061328427384936) (lf 11585104751533025017898)) (node (lf 1728667) (lf 9298167931624653324364) (lf 1728667) (lf 1728667)) (node (lf 135256306679992) (lf 1130537660042870852) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1237015) (lf 1144021519816441908) (lf 8781623039076013375510) (lf 1237015)) (node (lf 1613893) (lf 963864884029325356) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1044920334828765192) (lf 1892515) (lf 1892515)) (node (lf 3391763) (lf 7305577260705321746440) (lf 3391763) (lf 3391763))) (node (node (lf 1026919682161262724) (lf 1135019267223158860) (lf 7969876236634862157862) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 8855446057362144362542) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 738675560972320788) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 8781587002582412951560) (lf 3211591) (lf 3211591))) (node (node (lf 96218744414351) (lf 1144052852273938499) (lf 1062963873617641552) (lf 96218744414351)) (node (lf 102762974708232082422267924) (lf 9298077853035035983936) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695761) (lf 882796796832153638) (lf 62129722695761) (lf 62129722695761)) (node (lf 3211639) (lf 828752500919402510) (lf 3211639) (lf 3211639)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 8560027918612425900046) (lf 90119)) (node (lf 1071952929991475342) (lf 774706002158518302) (lf 1108015263054217324) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 1080969471202017344) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 936839992360697894) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624254603) (lf 918841537910636588) (lf 936849887495585812) (lf 13624254603)) (node (lf 2056381) (lf 8265105202209998159902) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 117653516222542) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 972886381565771846) (lf 1040507) (lf 1040507))) (node (node (lf 5838725143) (lf 918839882200670272) (lf 828753601907441700) (lf 5838725143)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1130534357481406472) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 9002677715489687502856) (lf 3375389) (lf 3375389))) (node (node (lf 95668720124038) (lf 1144026468625399884) (lf 8560181054193896308774) (lf 95668720124038)) (node (lf 130305886871749) (lf 9372080992216517935150) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 101165002874900) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457353) (lf 8781623031379431981064) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 774706001822973982) (lf 7674737325460087685134) (lf 1597587)) (node (lf 3557187603) (lf 8855220868584682405918) (lf 8781623064364780814404) (lf 3557187603)) (node (lf 135804250415255) (lf 9372026958916594040896) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852679251) (lf 138001863180336) (lf 7852679251) (lf 7852679251))) (node (node (lf 43433863667727) (lf 1144021519279570988) (lf 8781695095570539806740) (lf 43433863667727)) (node (lf 8389140541) (lf 8855220876281263800364) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 1135024762163740756) (lf 6510338127) (lf 6510338127)) (node (lf 8523800687) (lf 1130533262801600592) (lf 8523800687) (lf 8523800687))) (node (node (lf 1261056275651919880) (lf 1080969471201927232) (lf 1098968476816900132) (lf 1261056275651919880)) (node (lf 117661100425350) (lf 8264952088618760306734) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443613413) (lf 137998104920076) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 8707601867903835865096) (lf 3326245) (lf 3326245))) (node (node (lf 1400875) (lf 117658683621460) (lf 130854232637488) (lf 1400875)) (node (lf 61028197523471) (lf 1135006070465953844) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 1130538756333289492) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391829) (lf 7969660049559096819724) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 86866653634590) (lf 7969669061156398088212) (lf 13221601413)) (node (lf 134702591025317) (lf 864777995511398430) (lf 8781623065464292442182) (lf 134702591025317)) (node (lf 6510288983) (lf 131948912214088) (lf 6510288983) (lf 6510288983)) (node (lf 16980549813) (lf 138005219033136) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026924169) (lf 1135002774548742190) (lf 7969741119849947774998) (lf 14026924169)) (node (lf 4362592287) (lf 864785692092792876) (lf 4362592287) (lf 4362592287)) (node (lf 6510338137) (lf 9372081028500401651824) (lf 6510338137) (lf 6510338137)) (node (lf 7584096321) (lf 1071984265065775208) (lf 7584096321) (lf 7584096321))) (node (node (lf 1288081174635470862) (lf 5637734467) (lf 7969885242734605287460) (lf 1288081174635470862)) (node (lf 44535120437257) (lf 963865983540854830) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1098963530625744908) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 1071931485487235080) (lf 3424565) (lf 3424565))) (node (node (lf 90673421238059478307651596) (lf 1008923977362178134) (lf 1071971067906097200) (lf 90673421238059478307651596)) (node (lf 12396716465226540220488) (lf 1008905279020630068) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 110621361578709332567834670) (lf 1130531059885998102) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3375457) (lf 1044912086343614476) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355786375) (lf 1135014319085289502) (lf 828753600833699860) (lf 13355786375)) (node (lf 1396180759831953430) (lf 7896125284738862252062) (lf 9076843033735778336848) (lf 1396180759831953430)) (node (lf 1827037) (lf 1135019264605536332) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 1130512371275055172) (lf 16577896681) (lf 16577896681))) (node (node (lf 3556941843) (lf 963869287243235380) (lf 7674728322658879438870) (lf 3556941843)) (node (lf 12953575609) (lf 7896125292435443646508) (lf 12953575609) (lf 12953575609)) (node (lf 843811) (lf 137997836484616) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 7231763262812585050120) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 112155421147203) (lf 101166210220070) (lf 1400995)) (node (lf 1053954476615417994) (lf 1135002771931119662) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957033582820) (lf 936833944174329870) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440961) (lf 9076680864566774104072) (lf 3440961) (lf 3440961))) (node (node (lf 26941189316623) (lf 1144037461594194016) (lf 1062957276547874884) (lf 26941189316623)) (node (lf 16309182611) (lf 105558754000960) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 1044925283906158628) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244397) (lf 9076734909961325903884) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 7674593210272011567118) (lf 1138821)) (node (lf 35737416622125) (lf 7895981169550786134046) (lf 8707755023276515573828) (lf 35737416622125)) (node (lf 65426780905495) (lf 1008911876090396736) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1130531060959739942) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5167489035) (lf 94563637682220) (lf 7674728321559367811092) (lf 5167489035)) (node (lf 2056383) (lf 8855446048566051340318) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 1008923970718318670) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 1130531063107223622) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532423) (lf 107215269249088) (lf 7969741127546529169444) (lf 118208171532423)) (node (lf 112163408068740) (lf 8855446056262632734764) (lf 112163408068740) (lf 112163408068740)) (node (lf 7852597349) (lf 1130538755527983112) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 7231799291609604079624) (lf 3490077) (lf 3490077))) (node (node (lf 1035923583015338118) (lf 117653516173379) (lf 8560262118987189125158) (lf 1035923583015338118)) (node (lf 130306960629957) (lf 864790090139303988) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623227781164) (lf 1130512368053829652) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3440973) (lf 8781695088973470040072) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630585349) (lf 810737553727979550) (lf 8560226076996030562318) (lf 4630585349)) (node (lf 1089970077883973778) (lf 810734799177547806) (lf 9003056050843736145988) (lf 1089970077883973778)) (node (lf 135804116066455) (lf 963882476215304264) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 138002668585008) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961593105864873598982) (lf 864786790463569966) (lf 738672805482364950) (lf 9961593105864873598982)) (node (lf 499757) (lf 810742495758942252) (lf 499757) (lf 499757)) (node (lf 8523604055) (lf 1144037459110920276) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443547838) (lf 1098992668690514000) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1302683) (lf 1135014321366990912) (lf 936849888569327652) (lf 1302683)) (node (lf 44535120453701) (lf 864786790799114286) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1130511268005314572) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 7674593206973476683784) (lf 3457325) (lf 3457325))) (node (node (lf 15772000427) (lf 123151745450051) (lf 972885277557686320) (lf 15772000427)) (node (lf 100949364644899552838074382) (lf 7896125296833490157620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167116) (lf 85222217875478) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359063) (lf 738667307924226060) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 963859941058854942) (lf 9002686729286012026900) (lf 1105927)) (node (lf 9002857885867424759972) (lf 9298023791147809767454) (lf 8781695123058330501190) (lf 9002857885867424759972)) (node (lf 5973385289) (lf 1080981565829988424) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 138001998348358) (lf 2023543) (lf 2023543))) (node (node (lf 1712269) (lf 864790095440904244) (lf 972859988790083606) (lf 1712269)) (node (lf 1040447) (lf 9298023798844391161900) (lf 1040447) (lf 1040447)) (node (lf 12986944728738600517712) (lf 1130480481410842632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 1071986464089030764) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 117653516124227) (lf 9076689887159191650340) (lf 14966579351)) (node (lf 57730333810761) (lf 1144009971320029230) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 698140415144149006) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 972878683709308936) (lf 3359031) (lf 3359031))) (node (node (lf 130303739125925) (lf 1135024762163740739) (lf 1098997064119550000) (lf 130303739125925)) (node (lf 132506252353741) (lf 8265105214304626065460) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 1098963531296833558) (lf 140203907735783) (lf 140203907735783)) (node (lf 3514795) (lf 936849886958714892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 783720896249823267) (lf 9076545763175022510100) (lf 11208417415)) (node (lf 499763) (lf 9371864810638310735902) (lf 9076870055333542608976) (lf 499763)) (node (lf 1810587) (lf 1080976068271833164) (lf 1810587) (lf 1810587)) (node (lf 16577798329) (lf 1130522266879852612) (lf 16577798329) (lf 16577798329))) (node (node (lf 5704687637) (lf 1008905279020490804) (lf 7969885235038023893014) (lf 5704687637)) (node (lf 581699) (lf 9371864818334892130348) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1130511267736879112) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 8781289765007005958152) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044026257412) (lf 112163272949836) (lf 1062940778772693030) (lf 88255274414894044026257412)) (node (lf 59928551710789) (lf 1080959575597416494) (lf 59928551710789) (lf 59928551710789)) (node (lf 109412288176133265261412394) (lf 1062934733740933134) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3547567) (lf 8707754990291166740488) (lf 3547567) (lf 3547567))) (node (node (lf 61026049810471) (lf 1135039055815114819) (lf 972886383511928902) (lf 61026049810471)) (node (lf 64327403610181) (lf 1135012667535720512) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 1071946881670430756) (lf 7584211049) (lf 7584211049)) (node (lf 3244399) (lf 9076861010750892507148) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 936826793187737614) (lf 1138823)) (node (lf 62126769446959) (lf 9371720695450234617886) (lf 7969930296323065118788) (lf 62126769446959)) (node (lf 103367511405016791359471638) (lf 8265105220901695832128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587536) (lf 1130534359494672422) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11610988683) (lf 1008900885470511148) (lf 7674737328758622568468) (lf 11610988683)) (node (lf 1400987) (lf 9372026940224896368670) (lf 1400987) (lf 1400987)) (node (lf 761933) (lf 1080987063388209230) (lf 761933) (lf 761933)) (node (lf 114852565098911132447113276) (lf 1130534361642156102) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 117657878806662) (lf 963875879145439267) (lf 101166076002340) (lf 117657878806662)) (node (lf 1630279) (lf 9372026947921477763116) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 666609718919331852) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 8559964864919107715080) (lf 3440927) (lf 3440927))) (node (node (lf 3288653833) (lf 123158389325902) (lf 8781695105466144456742) (lf 3288653833)) (node (lf 8707800064226900869260) (lf 9298023803242437673012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 1130522263658627092) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408207) (lf 9076861008551869251592) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630683653) (lf 864777994370547742) (lf 9076861011850404134926) (lf 4630683653)) (node (lf 11363464594523139899412) (lf 7896017198347805163550) (lf 7969930297422576746566) (lf 11363464594523139899412)) (node (lf 9076770979996205891734) (lf 1144026463994478664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329169461) (lf 138004279394352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745353871) (lf 918841538044854318) (lf 7674584207470803320854) (lf 11745353871)) (node (lf 12953559213) (lf 7896017206044386557996) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 9298167937122211463254) (lf 8523603999) (lf 8523603999)) (node (lf 8523849825) (lf 1130531064315183192) (lf 8523849825) (lf 8523849825))) (node (node (lf 156136825323532) (lf 112155286896675) (lf 1098979475154960420) (lf 156136825323532)) (node (lf 48933703852103) (lf 7896071250339426730030) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 1130517865075179532) (lf 7449944167) (lf 7449944167)) (node (lf 3506479) (lf 8781397851398063046664) (lf 3506479) (lf 3506479))) (node (node (lf 26941055131685) (lf 131954482479188) (lf 936857579513495600) (lf 26941055131685)) (node (lf 62127843434573) (lf 9371864822732938641460) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 882790749182656534) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490135) (lf 8560027917512914272268) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1543626759) (lf 1008893184392585246) (lf 7231862348601457147924) (lf 1543626759)) (node (lf 9002857885867424645268) (lf 86867056328734) (lf 9076861042636729712710) (lf 9002857885867424645268)) (node (lf 778333) (lf 1135030259721961544) (lf 778333) (lf 778333)) (node (lf 17114783987) (lf 127555698122856) (lf 17114783987) (lf 17114783987))) (node (node (lf 10109185075051545919507) (lf 107214463893556) (lf 1107967979624464406) (lf 10109185075051545919507)) (node (lf 12953575599) (lf 94563637723180) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 1130484879457419272) (lf 15101305041) (lf 15101305041)) (node (lf 3227907) (lf 6124949611188743929864) (lf 3227907) (lf 3227907))) (node (node (lf 1843359) (lf 131948912115779) (lf 9002947946860493013028) (lf 1843359)) (node (lf 99135164195684672269221896) (lf 8265060175009817395246) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 1130494775464869902) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 1098979473275912200) (lf 3506487) (lf 3506487))) (node (node (lf 1062952877763674276) (lf 1144031966183538774) (lf 1108013059601662000) (lf 1062952877763674276)) (node (lf 131956429430988) (lf 8855446060660679245876) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203773452463) (lf 90170355744804) (lf 140203773452463) (lf 140203773452463)) (node (lf 3260771) (lf 8560172032700990390284) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1122313) (lf 878300894926897196) (lf 936830091722620948) (lf 1122313)) (node (lf 516139) (lf 1080950779504345118) (lf 8781713147352444665944) (lf 516139)) (node (lf 1826971) (lf 9298122895628379537484) (lf 1826971) (lf 1826971)) (node (lf 16443449529) (lf 1130533261996294212) (lf 16443449529) (lf 16443449529))) (node (node (lf 98966046916740) (lf 1135006073083625524) (lf 8707800033984021921814) (lf 98966046916740)) (node (lf 1630403) (lf 1080958476085739564) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1130517864806744072) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 666607514862911496) (lf 3244303) (lf 3244303))) (node (node (lf 810742502000967812) (lf 1008918479804039244) (lf 1062950678270148646) (lf 810742502000967812)) (node (lf 44535388872717) (lf 8855401021365870575662) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1130538755930636302) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 7969930263337716285448) (lf 3260741) (lf 3260741))) (node (node (lf 91277957880799342247591950) (lf 1144046259834699888) (lf 1098987173078532166) (lf 91277957880799342247591950)) (node (lf 102762974726248130400632900) (lf 7896125303430559924288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210993) (lf 91269867372582) (lf 7584210993) (lf 7584210993)) (node (lf 3195253) (lf 6051207674188580175886) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204363) (lf 3178881) (lf 7305793436785970806798) (lf 1204363)) (node (lf 7583834161) (lf 7527055295275178770462) (lf 9002947964452679057476) (lf 7583834161)) (node (lf 135804250415315) (lf 8855446067257749012544) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124957392) (lf 1130538757541249062) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13758734477) (lf 1135001675037114412) (lf 8560226080294565445652) (lf 13758734477)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1144046255204073550) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054572732) (lf 1130522267685158992) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5972877333) (lf 1008911880586788928) (lf 972867685371478052) (lf 5972877333)) (node (lf 98531217785703672605851654) (lf 7527082325669036064814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 1130493675819008012) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 7305649318299359805448) (lf 3178789) (lf 3178789))) (node (node (lf 7046832165) (lf 138546787237955) (lf 114361557975088) (lf 7046832165)) (node (lf 61028331806791) (lf 98961684234292) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823949) (lf 1130533258775068692) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211601) (lf 6051198665889813790732) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 107212987498526) (lf 828744804740546580) (lf 11074084997)) (node (lf 101716973740197) (lf 9371756724247253647390) (lf 9002947965552190685254) (lf 101716973740197)) (node (lf 53332287348821) (lf 138546787237960) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549875) (lf 138004682096688) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722761) (lf 107214061338670) (lf 747680004737122326) (lf 9597722761)) (node (lf 16980091053) (lf 9371756731943835041836) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 9372081014206750490710) (lf 17114587351) (lf 17114587351)) (node (lf 8523620417) (lf 1108004265991782488) (lf 8523620417) (lf 8523620417))) (node (node (lf 1302559) (lf 10939383880) (lf 8560172045895129923620) (lf 1302559)) (node (lf 48933166964745) (lf 9371810776238875213870) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 1062934733606715404) (lf 7986864231) (lf 7986864231)) (node (lf 3309873) (lf 936823494652854280) (lf 3309873) (lf 3309873))) (node (node (lf 59926672416781) (lf 139648916504660) (lf 1071965570347876400) (lf 59926672416781)) (node (lf 53331750395977) (lf 1080962874132250676) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 936833944711200790) (lf 69826572574799) (lf 69826572574799)) (node (lf 3440987) (lf 101164465389580) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4765048839) (lf 1080971123556745246) (lf 8707601874500905631764) (lf 4765048839)) (node (lf 1396149972701069334) (lf 1134993975838048286) (lf 9002983999846767853648) (lf 1396149972701069334)) (node (lf 778323) (lf 1144052852273938504) (lf 778323) (lf 778323)) (node (lf 16577781975) (lf 138004682702958) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 98961281540148) (lf 972878684648833046) (lf 14161207443)) (node (lf 17114325167) (lf 1135001672419442732) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 1130493675550572552) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 6051171642093026263048) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 138551552344136) (lf 9002983975657512042532) (lf 303139)) (node (lf 99740291179273090748661770) (lf 95663149400110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161865) (lf 882790748645785614) (lf 7584161865) (lf 7584161865)) (node (lf 3506491) (lf 8560172030501967134728) (lf 3506491) (lf 3506491))) (node (node (lf 1062952877763625100) (lf 1135030259721961507) (lf 891820490707484740) (lf 1062952877763625100)) (node (lf 5704933395) (lf 9372026952319524274228) (lf 5704933395) (lf 5704933395)) (node (lf 1144046262788374702) (lf 891802896575283236) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3309929) (lf 7969930265536739541004) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9195012228) (lf 94568939323436) (lf 1071938082557001748) (lf 9195012228)) (node (lf 1564861) (lf 1008893184392724510) (lf 9076870070726705397868) (lf 1564861)) (node (lf 2056395) (lf 9371954907919625748556) (lf 2056395) (lf 2056395)) (node (lf 135256306548920) (lf 1107993270875504708) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 2080563219) (lf 105564055601216) (lf 8781695096670051434518) (lf 2080563219)) (node (lf 46734412161093) (lf 1008900880974118956) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 1130531058946473992) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 7674512142180183867400) (lf 3375385) (lf 3375385))) (node (node (lf 8412526040113556504708) (lf 1135019264605519939) (lf 8560172046994641551398) (lf 8412526040113556504708)) (node (lf 100344827939109294114947140) (lf 9298167915131978907694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 1130493676355878932) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227975) (lf 9002947931467330224136) (lf 3227975) (lf 3227975))) (node (node (lf 131403384971431) (lf 1144052856904466556) (lf 1071971072872398928) (lf 131403384971431)) (node (lf 102762974726246480931749908) (lf 9371864829330008408128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695729) (lf 1130511269750145062) (lf 62129722695729) (lf 62129722695729)) (node (lf 3252619) (lf 7231862345302922264590) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286727) (lf 3375485) (lf 9002749776382260445198) (lf 286727)) (node (lf 1071961176664260750) (lf 7527046288075924013086) (lf 7674737355146901635140) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 1135012667535769664) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584161841) (lf 1130517866820010022) (lf 7584161841) (lf 7584161841))) (node (node (lf 7453250302387237781643) (lf 94568939372588) (lf 972878684514615316) (lf 7453250302387237781643)) (node (lf 1564851) (lf 8855401012569777553438) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 131948912214094) (lf 6510321741) (lf 6510321741)) (node (lf 1007723) (lf 1130522267014070342) (lf 1007723) (lf 1007723))) (node (node (lf 712727) (lf 918841539252813888) (lf 7231871364596804927524) (lf 712727)) (node (lf 97926681115941660810297348) (lf 8855401020266358947884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1098963530357309448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 6124994647185017716744) (lf 3391773) (lf 3391773))) (node (node (lf 126455515504802) (lf 5637783619) (lf 7969930279830390702118) (lf 126455515504802)) (node (lf 130305886871693) (lf 864790089333997620) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630956) (lf 138001058529300) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162443) (lf 9002983960264349253640) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 878296495940796446) (lf 7969885230639977381902) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 9297942726354516951070) (lf 9002983993249698086980) (lf 12148170899)) (node (lf 135804116164807) (lf 9372081002112122585152) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 108862053597232) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961448981879698046982) (lf 810743601377476654) (lf 9076843000750429503508) (lf 9961448981879698046982)) (node (lf 4094074925) (lf 9297942734051098345516) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1144031961552699476) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 1071971070926241872) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 153937533648916) (lf 1080971125838446656) (lf 1107975676205858852) (lf 153937533648916)) (node (lf 126457193447558) (lf 8855247898978539700270) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676933) (lf 101165472776204) (lf 15906676933) (lf 15906676933)) (node (lf 3506473) (lf 747672308155727880) (lf 3506473) (lf 3506473))) (node (node (lf 3154485291) (lf 117653516222531) (lf 135252279214128) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 1144013269854912564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 738675561106538518) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424597) (lf 6051207673089068548108) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 107212987547678) (lf 8559964871516177481748) (lf 11074183301)) (node (lf 134702591025301) (lf 7896071241543333707806) (lf 9002983994349209714758) (lf 134702591025301)) (node (lf 5973401673) (lf 138546787287112) (lf 5973401673) (lf 5973401673)) (node (lf 16443547829) (lf 107764488822852) (lf 16443547829) (lf 16443547829))) (node (node (lf 1712271) (lf 1135002771931029550) (lf 9076545764274534137878) (lf 1712271)) (node (lf 8523358271) (lf 7896071249239915102252) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 85221278965768) (lf 6510338129) (lf 6510338129)) (node (lf 1729451534465237056) (lf 1130534363923857512) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 10551960982613777367054) (lf 13086916680) (lf 8560181053094384680996) (lf 10551960982613777367054)) (node (lf 57730333745221) (lf 1008901980485648430) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 1130537656284774412) (lf 16040927463) (lf 16040927463)) (node (lf 3473717) (lf 882806691161735176) (lf 3473717) (lf 3473717))) (node (node (lf 90673421238057828838834188) (lf 1080981569252753494) (lf 1044953867785797680) (lf 90673421238057828838834188)) (node (lf 12396716473473078771788) (lf 1080962874132299828) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 110620845065368920025317422) (lf 1062934734277804054) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408225) (lf 1062926485121531916) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134610055) (lf 1144003926154002462) (lf 7231871355800711905300) (lf 10134610055)) (node (lf 11437512784544167936022) (lf 8265060166213724373022) (lf 8781713142954398154832) (lf 11437512784544167936022)) (node (lf 1810643) (lf 1144026463994495052) (lf 1810643) (lf 1810643)) (node (lf 16577896665) (lf 936856485035114564) (lf 16577896665) (lf 16577896665))) (node (node (lf 434197) (lf 963869282075697204) (lf 7969876227838769135638) (lf 434197)) (node (lf 12953559225) (lf 8265060173910305767468) (lf 12953559225) (lf 12953559225)) (node (lf 876611) (lf 101165472743432) (lf 876611) (lf 876611)) (node (lf 3383707) (lf 7305550239107557474312) (lf 3383707) (lf 3383707))) (node (node (lf 1466531) (lf 112163272900684) (lf 936839987327270950) (lf 1466531)) (node (lf 1679437) (lf 1144009971320078382) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1130517865209397262) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 7674737322161552801800) (lf 3473729) (lf 3473729))) (node (node (lf 61026184060967) (lf 1144037459110920259) (lf 1098986073566904388) (lf 61026184060967)) (node (lf 1089988771729391762) (lf 963875879145504832) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7584211053) (lf 1130531060825522212) (lf 7584211053) (lf 7584211053)) (node (lf 3309933) (lf 8560262104693537964044) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 7969741115451901263886) (lf 1204357)) (node (lf 62125695688749) (lf 8264916051025648255006) (lf 8781541999571487998020) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 1080969471202066496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107217) (lf 1062940781927301158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5167489029) (lf 107213927120940) (lf 7969876226739257507860) (lf 5167489029)) (node (lf 1466539) (lf 9298167906335885885470) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1080981565829988430) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 1062958374113345606) (lf 2056427) (lf 2056427))) (node (node (lf 86871553228934) (lf 105564055699520) (lf 8560036937906308562980) (lf 86871553228934)) (node (lf 1026932878448541828) (lf 9298167914032467279916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 698136016963354636) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 7305586267904576503816) (lf 3522845) (lf 3522845))) (node (node (lf 3288653861) (lf 117660831105102) (lf 8781623047872106397734) (lf 3288653861)) (node (lf 130305886822541) (lf 7896071253637961613364) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 936833944576983060) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457357) (lf 9003056017858387312648) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 810734798842003486) (lf 8781587005880947834894) (lf 1409392645)) (node (lf 1482805) (lf 7527082316872943042590) (lf 9076843027138708570180) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1008918473160097864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 118757658394672) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671480971) (lf 95662344003630) (lf 828752501456273430) (lf 10671480971)) (node (lf 8389107757) (lf 7527082324569524437036) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1135039055815114836) (lf 6376054815) (lf 6376054815)) (node (lf 1148555359906676926) (lf 1130537660848177232) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1269907) (lf 1144019869408149568) (lf 972878685588357156) (lf 1269907)) (node (lf 48933166964805) (lf 7527136368864564609070) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 891797947766325260) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 7969741112153366380552) (lf 3359023) (lf 3359023))) (node (node (lf 11745452171) (lf 123158389325908) (lf 1044942872669356080) (lf 11745452171)) (node (lf 1712209) (lf 8265060178308352278580) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 137998776008726) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408215) (lf 828752500785184780) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1543577607) (lf 963857187447791646) (lf 6125057704176870785044) (lf 1543577607)) (node (lf 9002857885867424759956) (lf 9371810767442782191646) (lf 9003056051943247773766) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 1135024762163740744) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 114361558589520) (lf 8523800679) (lf 8523800679))) (node (node (lf 1712265) (lf 878307492533633076) (lf 1044917583901753366) (lf 1712265)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 15101321433) (lf 698136016694919176) (lf 15101321433) (lf 15101321433)) (node (lf 3187075) (lf 1130534364192292972) (lf 3187075) (lf 3187075))) (node (node (lf 12819095695) (lf 117660831105096) (lf 7969930278730879074340) (lf 12819095695)) (node (lf 48933703852041) (lf 918829986730311726) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 1130485979371716622) (lf 16577847527) (lf 16577847527)) (node (lf 3408183) (lf 1044936277747367944) (lf 3408183) (lf 3408183))) (node (node (lf 130304812884133) (lf 1135024766928781398) (lf 1062977062656868400) (lf 130304812884133)) (node (lf 15101206733) (lf 8855401024664405458996) (lf 15101206733) (lf 15101206733)) (node (lf 132507192058031) (lf 1130538756467507222) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539297) (lf 972878683977744396) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 101165002260500) (lf 13355901063)) (node (lf 499755) (lf 86867056377886) (lf 8707908156658962727000) (lf 499755)) (node (lf 1827027) (lf 1135019264605585484) (lf 1827027) (lf 1827027)) (node (lf 16577667257) (lf 1044942876092203076) (lf 16577667257) (lf 16577667257))) (node (node (lf 98966046916740) (lf 1008913530995081268) (lf 8560181045397803286550) (lf 98966046916740)) (node (lf 614467) (lf 94563637772332) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 891797947497889800) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 5534689829625983565832) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 963882476215304259) (lf 882806693175001126) (lf 99517413499013)) (node (lf 42336231399437) (lf 1135002771931168814) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 1130533258372415502) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 8781541966586139164680) (lf 3178821) (lf 3178821))) (node (node (lf 61026049777679) (lf 1135039060579942512) (lf 1044943977549987910) (lf 61026049777679)) (node (lf 48933972254741) (lf 1144019866924679232) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 1130534359360454692) (lf 62129856913489) (lf 62129856913489)) (node (lf 3285391) (lf 5534689832924518449166) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 972855590743572494) (lf 1204359)) (node (lf 4362477613) (lf 6641611579735509680158) (lf 8560226106682844512324) (lf 4362477613)) (node (lf 103367511432038939215052822) (lf 8855401031261475225664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507124990184) (lf 1098969578946330662) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13758472331) (lf 1008900880973979692) (lf 7969885233938512265236) (lf 13758472331)) (node (lf 2056363) (lf 9372080983420424912926) (lf 2056363) (lf 2056363)) (node (lf 1024093) (lf 1135030259721961550) (lf 1024093) (lf 1024093)) (node (lf 139104664527037) (lf 1130537660177088582) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117658348609670) (lf 963875884313002048) (lf 882795691481890852) (lf 117658348609670)) (node (lf 47834058006599) (lf 9372080991117006307372) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 1130484879725854732) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 738665108900970504) (lf 3473695) (lf 3473695))) (node (node (lf 7046832167) (lf 131948912164931) (lf 9076861025044543668262) (lf 7046832167)) (node (lf 8707854109071898132620) (lf 9371810779537410097204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 1044920335634071572) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457359) (lf 6051171644292049518604) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630814725) (lf 878307491057238046) (lf 6051207677487115059220) (lf 4630814725)) (node (lf 11363716799950764785700) (lf 8264952079822667284510) (lf 8560226107782356140102) (lf 11363716799950764785700)) (node (lf 9076798002144061472918) (lf 5637783624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101522781798484) (lf 129752774836272) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 96217938911371) (lf 107214061289518) (lf 7969732112650693017622) (lf 96217938911371)) (node (lf 16980123837) (lf 8264952087519248678956) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 9371954913417183887446) (lf 15101321431) (lf 15101321431)) (node (lf 8523849793) (lf 1062968269717995608) (lf 8523849793) (lf 8523849793))) (node (node (lf 156136825651220) (lf 112161125400648) (lf 7305793448880598712356) (lf 156136825651220)) (node (lf 57729796874311) (lf 8265006131814288850990) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 972862741059141644) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 101164196954120) (lf 3522863) (lf 3522863))) (node (node (lf 24741897609229) (lf 138549404860500) (lf 972886377069330480) (lf 24741897609229)) (node (lf 53331750412361) (lf 98961684283444) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 1130511268676403222) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3539287) (lf 8707601870102859120652) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617368583) (lf 1008913529518686238) (lf 7305649324896429572116) (lf 2617368583)) (node (lf 3422871575) (lf 963857187447832606) (lf 8560262142076933308496) (lf 3422871575)) (node (lf 761939) (lf 1144037459110920264) (lf 761939) (lf 761939)) (node (lf 16577880279) (lf 138004280049768) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 918833290969448500) (lf 882806692101259286) (lf 10134659219)) (node (lf 12953575583) (lf 963864884029227052) (lf 12953575583) (lf 12953575583)) (node (lf 15101272273) (lf 698140414741495816) (lf 15101272273) (lf 15101272273)) (node (lf 3293443) (lf 630578717843881992) (lf 3293443) (lf 3293443))) (node (node (lf 15101075615) (lf 131954482479176) (lf 9076734923155465437220) (lf 15101075615)) (node (lf 99135754527527676485877768) (lf 8855355985369596788782) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 85221681004558) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 7305793433487435923464) (lf 3522871) (lf 3522871))) (node (node (lf 1062944631225090188) (lf 1080987066810892384) (lf 1071986461069115440) (lf 1062944631225090188)) (node (lf 1728595) (lf 9298167918430513791028) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374758) (lf 137999715532836) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3309923) (lf 7969885229540465754124) (lf 3309923) (lf 3309923)))) (node (node (node (lf 73735) (lf 864785697394393132) (lf 972858889278455828) (lf 73735)) (node (lf 1007679) (lf 1134993975838097438) (lf 9076861052532334362712) (lf 1007679)) (node (lf 1728715) (lf 9371909871923351961676) (lf 1728715) (lf 1728715)) (node (lf 15638143161) (lf 1071964473856475204) (lf 15638143161) (lf 15638143161))) (node (node (lf 98966046916740) (lf 1144013272338382900) (lf 8560262110191096102934) (lf 98966046916740)) (node (lf 1663171) (lf 1135001672419491884) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 972862740790706184) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 828743704423596040) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682631049378) (lf 1080976068271767619) (lf 7305793449980110340134) (lf 1026919682631049378)) (node (lf 59928820162573) (lf 9298122879135705120814) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 698140415546802196) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 8560226073697495678984) (lf 3293509) (lf 3293509))) (node (node (lf 91277957943850287122169870) (lf 1144052852273938467) (lf 972891881070067792) (lf 91277957943850287122169870)) (node (lf 102762089264516544363790356) (lf 8265060184905422045248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 137999849750566) (lf 62129856716849) (lf 62129856716849)) (node (lf 3277173) (lf 6125057700878335901710) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335435) (lf 3211649) (lf 7674728318260832927758) (lf 1335435)) (node (lf 11216124835161333678124) (lf 783713201815928862) (lf 9076734940747651481668) (lf 11216124835161333678124)) (node (lf 122610110881991) (lf 9298167925027583557696) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506990739664) (lf 12349300784) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 918828891447050372) (lf 1135014320024813612) (lf 8707800032884510294036) (lf 918828891447050372)) (node (lf 4362575925) (lf 783720898397323308) (lf 4362575925) (lf 4362575925)) (node (lf 138553499295948) (lf 1144052852273938510) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548160517701820) (lf 1044949473161969744) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5972877321) (lf 1008911876090257472) (lf 1044925280483147812) (lf 5972877321)) (node (lf 98531217821732469624815622) (lf 810743595673223214) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 747682759690207244) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 7674584199774221926408) (lf 3227941) (lf 3227941))) (node (node (lf 7046733833) (lf 138551552344142) (lf 118759604551728) (lf 7046733833)) (node (lf 44535523106831) (lf 963869282075738164) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823917) (lf 1071941933398343700) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244369) (lf 666609713886167052) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 918823944785068062) (lf 7231799298206673846292) (lf 13221568645)) (node (lf 134702322573477) (lf 864777994706092062) (lf 9076734941847163109446) (lf 134702322573477)) (node (lf 48934106603593) (lf 139646433083464) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662517) (lf 134150821412912) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171597) (lf 1008901984982138926) (lf 828753600967917590) (lf 1171597)) (node (lf 1564735) (lf 864785691287486508) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 9298240000213807661152) (lf 14967038111) (lf 14967038111)) (node (lf 8389533793) (lf 1130538760896692312) (lf 8389533793) (lf 8389533793))) (node (node (lf 1288063580368977934) (lf 5235081283) (lf 8707745998485074772004) (lf 1288063580368977934)) (node (lf 57729259986953) (lf 918829986596061230) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1130533258238197772) (lf 7449927751) (lf 7449927751)) (node (lf 3326257) (lf 972852292208689160) (lf 3326257) (lf 3326257))) (node (node (lf 59926403915789) (lf 139646433132611) (lf 972891874627551280) (lf 59926403915789)) (node (lf 62127843418185) (lf 1135006070466002996) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 1130517865746268182) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473755) (lf 891789696731316236) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597689991) (lf 1134993975837745182) (lf 9002749779680795328532) (lf 9597689991)) (node (lf 1396180759832051750) (lf 1144001175227007006) (lf 9076770976141740277840) (lf 1396180759832051750)) (node (lf 1007711) (lf 112155823816780) (lf 1007711) (lf 1007711)) (node (lf 140204310421719) (lf 135252279517302) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7748434236364146507923) (lf 107214463942708) (lf 1062950677196406806) (lf 7748434236364146507923)) (node (lf 17114325151) (lf 1144008871808401452) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 747682759421771784) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 6124958618387998687240) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 139648916504648) (lf 9076770951952484466724) (lf 319523)) (node (lf 15772262603) (lf 963865983540903982) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 1130511268139532302) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 8707745983091911983112) (lf 3350935) (lf 3350935))) (node (node (lf 1433647) (lf 1135030262339436640) (lf 936856486981271620) (lf 1433647)) (node (lf 5839151123) (lf 9372080995515052818484) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788341934) (lf 891802894427799588) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3506539) (lf 8560226075896518934540) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1006739467) (lf 107213927022636) (lf 1098959680723877908) (lf 1006739467)) (node (lf 1548467) (lf 1080950779504394270) (lf 9076897092324469669996) (lf 1548467)) (node (lf 1663131) (lf 9298239989218691383372) (lf 1663131) (lf 1663131)) (node (lf 135255501242552) (lf 1130538759554515012) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 188435) (lf 105557948653632) (lf 9076843001849941131286) (lf 188435)) (node (lf 55531042086981) (lf 1080958476085788716) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 1062934733338279944) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 7969660047360073564168) (lf 3408153) (lf 3408153))) (node (node (lf 1368103) (lf 1135019269370642508) (lf 8707745999584586399782) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 9371954891426951331886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 747682760227078164) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 9076734907762302648328) (lf 3293511) (lf 3293511))) (node (node (lf 131403384938639) (lf 6420241643651337650206) (lf 1062968271664152664) (lf 131403384938639)) (node (lf 102762974726248130400518164) (lf 105558754050112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194641) (lf 891803996086911014) (lf 7584194641) (lf 7584194641)) (node (lf 3309943) (lf 7305649321597894688782) (lf 3309943) (lf 3309943)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 9076536752677232869390) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 774706002561171486) (lf 7969885260326791331908) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 1144019866924728384) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129454063665) (lf 972868789379727398) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 107213927071788) (lf 1107986673335975956) (lf 1155085)) (node (lf 1564843) (lf 9298122870339612098590) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 138546787287118) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 1044943975603830854) (lf 2072827) (lf 2072827))) (node (node (lf 5838725143) (lf 105564055650368) (lf 7305658340891777351716) (lf 5838725143)) (node (lf 97926681115943859833552900) (lf 9298122878036193493036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1130537656016338952) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 675614714117668872) (lf 3440925) (lf 3440925))) (node (node (lf 1035923583015338118) (lf 13086916686) (lf 8560226090190170095654) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 7527136372163099492404) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 882790749048438804) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375437) (lf 9076770936559321677832) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 783715955963707422) (lf 8560181040999756775438) (lf 1089541)) (node (lf 16308936883) (lf 9371729702649489375262) (lf 8707908145663846449220) (lf 16308936883)) (node (lf 118211661586583) (lf 112155421147208) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 138001997414448) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593097067773902854) (lf 810743594935025710) (lf 9076861015148939018260) (lf 9961593097067773902854)) (node (lf 499765) (lf 9371729710346070769708) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 1080987063388209236) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443678942) (lf 1071971068778758224) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 153937533648904) (lf 1135012670153392192) (lf 882806693040783396) (lf 153937533648904)) (node (lf 1035945575395639430) (lf 9297969756748374245422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 138001058463756) (lf 15906676901) (lf 15906676901)) (node (lf 3375405) (lf 828753600028393480) (lf 3375405) (lf 3375405))) (node (node (lf 11745468587) (lf 117660831105108) (lf 891820483057057840) (lf 11745468587)) (node (lf 100948774286038799349235726) (lf 918833285265195060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 747682760361295894) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490133) (lf 828744804203675660) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 89620801552414) (lf 8707538824106122330132) (lf 13221666949)) (node (lf 134702322458773) (lf 8265006123018195828766) (lf 9076770970644182138950) (lf 134702322458773)) (node (lf 53332287332425) (lf 139646433132616) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461493) (lf 138001864130628) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155209) (lf 1144009973803499566) (lf 101165136478230) (lf 1155209)) (node (lf 516143) (lf 8265006130714777223212) (lf 516143) (lf 516143)) (node (lf 6510321745) (lf 108862054031430) (lf 6510321745) (lf 6510321745)) (node (lf 1729451534465105984) (lf 1130537662458789992) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 10671546511) (lf 117653516124195) (lf 8707755005684329529380) (lf 10671546511)) (node (lf 48933166948361) (lf 1080959575597318190) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 1130538755796418572) (lf 16577798375) (lf 16577798375)) (node (lf 3506485) (lf 891813890416492552) (lf 3506485) (lf 3506485))) (node (node (lf 90673421238059478307602444) (lf 1080981565829988419) (lf 1062968266563715120) (lf 90673421238059478307602444)) (node (lf 12396716473473078771784) (lf 1135006070466052148) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735787) (lf 1071941933532561430) (lf 140203907735787) (lf 140203907735787)) (node (lf 3440993) (lf 882806691430170636) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 1144001175226966046) (lf 7674593213570546450452) (lf 11208351879)) (node (lf 12953526453) (lf 8855355976573503766558) (lf 9076861048134287851600) (lf 12953526453)) (node (lf 1810635) (lf 963882476215369804) (lf 1810635) (lf 1810635)) (node (lf 16577896633) (lf 1130517868833275972) (lf 16577896633) (lf 16577896633))) (node (node (lf 696341) (lf 963877534721294388) (lf 8560172038198548529174) (lf 696341)) (node (lf 106115624304824) (lf 8855355984270085161004) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 138001058430984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 7969633025762309292040) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 112161125466188) (lf 972868784883105830) (lf 1351717)) (node (lf 44535388921925) (lf 963865983540953134) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 1044920335231418382) (lf 7449976939) (lf 7449976939)) (node (lf 3506497) (lf 7969885227341442498568) (lf 3506497) (lf 3506497))) (node (node (lf 61026184060943) (lf 1144037463741677664) (lf 1107993272821661764) (lf 61026184060943)) (node (lf 64327135158341) (lf 1008911876090298432) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946257) (lf 1062939682415673380) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342701) (lf 8707836057283482812428) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 8560036925811680657422) (lf 1335429)) (node (lf 4362477615) (lf 8855211861385427648542) (lf 9002902928456405270596) (lf 4362477615)) (node (lf 103366625961301253300994070) (lf 1135012667535818816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192074449) (lf 1130533259983028262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5167751181) (lf 963864884029186092) (lf 8560172037099036901396) (lf 5167751181)) (node (lf 1466523) (lf 9371954882630858309662) (lf 1466523) (lf 1466523)) (node (lf 761941) (lf 1135024762163740750) (lf 761941) (lf 761941)) (node (lf 2072701) (lf 1130533262130511942) (lf 2072701) (lf 2072701))) (node (node (lf 963857191810515078) (lf 105558753960000) (lf 8707610890496253411364) (lf 963857191810515078)) (node (lf 125357547602052) (lf 9371954890327439704108) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852630117) (lf 1130481581190922252) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 7674521149379438624776) (lf 3359007) (lf 3359007))) (node (node (lf 2617548809) (lf 123156241842254) (lf 9076770953051996094502) (lf 2617548809)) (node (lf 8707854109071898132676) (lf 8265006135112823734324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 1130517865612050452) (lf 132507057873101) (lf 132507057873101)) (node (lf 3539277) (lf 9076842994153359736840) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483134469) (lf 878300893987373086) (lf 8560262105793049591822) (lf 2483134469)) (node (lf 64324987412517) (lf 810734799580200990) (lf 8781713136357328388164) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 1080976068271767624) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 138003205521456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 918829992434565166) (lf 7231862349700968775702) (lf 11745222795)) (node (lf 1024061) (lf 810742496161595436) (lf 1024061) (lf 1024061)) (node (lf 8523604047) (lf 1144046255204073556) (lf 8523604047) (lf 8523604047)) (node (lf 9408965512754617893054) (lf 1107999867945271376) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269899) (lf 1144019866924638272) (lf 1044936279626416164) (lf 1269899)) (node (lf 57729259987013) (lf 864786791201767470) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1130512367516958732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440943) (lf 8560036922513145774088) (lf 3440943) (lf 3440943))) (node (node (lf 15772016811) (lf 131952334995540) (lf 1062957271447273520) (lf 15772016811)) (node (lf 44535523156041) (lf 8855355988668131672116) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 101165472858134) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3424599) (lf 7305649320498383061004) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617319431) (lf 963877533244899358) (lf 738671705970737172) (lf 2617319431)) (node (lf 9002839869819446395028) (lf 918821190503039006) (lf 9076843028238220197958) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 1144031961552699464) (lf 15101272279) (lf 15101272279)) (node (lf 8523800663) (lf 138002669437008) (lf 8523800663) (lf 8523800663))) (node (node (lf 114358739894408) (lf 98966985834548) (lf 1062931982679670806) (lf 114358739894408)) (node (lf 8523341871) (lf 918828887084433452) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 1130481580922486792) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 1099008061853302892) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 123156241842248) (lf 8560226089090658467876) (lf 8191210140077751713934)) (node (lf 57729796874249) (lf 918829987132964910) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 738675560569667598) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 1062950676256882696) (lf 3424567) (lf 3424567))) (node (node (lf 130303739076749) (lf 1144031964036055126) (lf 1071984262045827120) (lf 130303739076749)) (node (lf 16174948557) (lf 9298122882434240004148) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 747687708499165220) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162467) (lf 1062950676525318156) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 878297596391964716) (lf 882786895388868628) (lf 13356032135)) (node (lf 1007677) (lf 963857187447881758) (lf 8781695132953935151192) (lf 1007677)) (node (lf 1827019) (lf 1144026463994544204) (lf 1827019) (lf 1827019)) (node (lf 16443580633) (lf 1130531062973005892) (lf 16443580633) (lf 16443580633))) (node (node (lf 10000416900) (lf 1080962877555081268) (lf 7969930271034297679894) (lf 10000416900)) (node (lf 680003) (lf 963864884029276204) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1130512367248523272) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 6051198663690790535176) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 1008918477656555596) (lf 936849888703545382) (lf 125906229502117)) (node (lf 51132727140421) (lf 1144009971320127534) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726091) (lf 1071941932995690510) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 9002902895471056437256) (lf 3195205) (lf 3195205))) (node (node (lf 91276186993368266130636814) (lf 1144046257687216240) (lf 1062958376059502662) (lf 91276186993368266130636814)) (node (lf 64327403610133) (lf 918839882334961728) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913457) (lf 1107975678689460260) (lf 62129856913457) (lf 62129856913457)) (node (lf 3309935) (lf 6051198666989325418510) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1044913185855242254) (lf 1335431)) (node (lf 7583703085) (lf 7084333437505344225310) (lf 8707800059272789360708) (lf 7583703085)) (node (lf 103367511432038389123694614) (lf 9298122889031309770816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919587536) (lf 1130537658029604902) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11610988677) (lf 1008913530458210348) (lf 8560181044298291658772) (lf 11610988677)) (node (lf 2056347) (lf 7084333445201925619756) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 1144037459110920270) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 1107994370387132486) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 963857191810515078) (lf 963875879145463872) (lf 891802890870849572) (lf 963857191810515078)) (node (lf 98531217821735768226848834) (lf 7084360467899201519662) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 698140415009931276) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 828752500516749320) (lf 3490079) (lf 3490079))) (node (node (lf 7046750217) (lf 131954482479182) (lf 107764488110128) (lf 7046750217)) (node (lf 8707854107422429315212) (lf 918833285130944564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 1130531059751780372) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539279) (lf 8707502790911056789516) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9463472261) (lf 89620801454110) (lf 6124994653782087483412) (lf 9463472261)) (node (lf 11363716799950764785684) (lf 8855247890182446678046) (lf 8707800060372300988486) (lf 11363716799950764785684)) (node (lf 9076798001593970114710) (lf 123151745400904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 138004547862576) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938911367) (lf 95668451049518) (lf 8560027923010472411158) (lf 96217938911367)) (node (lf 12685058221) (lf 8855247897879028072492) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 9298239994716249522262) (lf 17114603743) (lf 17114603743)) (node (lf 8523751521) (lf 1130533263338471512) (lf 8523751521) (lf 8523751521))) (node (node (lf 156136825651212) (lf 112155286896707) (lf 7674728330355460833316) (lf 156136825651212)) (node (lf 44535120453641) (lf 8855301942174068244526) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 1044920335097200652) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 882780298319101960) (lf 3178801) (lf 3178801))) (node (node (lf 26941055082509) (lf 138546787287107) (lf 1044943972181000240) (lf 26941055082509)) (node (lf 62127843434569) (lf 963869282075787316) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 891797948437413910) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 747674507178983436) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764852231) (lf 1080953531370700830) (lf 7969732111551181389844) (lf 4764852231)) (node (lf 7986372647) (lf 1008893184392626206) (lf 8707836094666878156880) (lf 7986372647)) (node (lf 761931) (lf 1135039055815114824) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 129754721378412) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 918833285130903604) (lf 891813891356016662) (lf 14161191059)) (node (lf 17114341567) (lf 1008900880974020652) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 1130485978969063432) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3318163) (lf 7969624018563054534664) (lf 3318163) (lf 3318163))) (node (node (lf 1843393) (lf 138549404860488) (lf 8560262117887677497380) (lf 1843393)) (node (lf 1663051) (lf 9298077843139431333934) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 137998239137806) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 7674728314962298044424) (lf 3359035) (lf 3359035))) (node (node (lf 1062952877763674252) (lf 1080987063388209219) (lf 1099008059235991600) (lf 1062952877763674252)) (node (lf 5839167571) (lf 9371954894725486215220) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 101166076878884) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3178857) (lf 8560181039900245147660) (lf 3178857) (lf 3178857)))) (node (node (node (lf 73733) (lf 864785690951942188) (lf 1044916484390125588) (lf 73733)) (node (lf 417835) (lf 1144001175227056158) (lf 8781713156148537688168) (lf 417835)) (node (lf 2056403) (lf 8855446073854818779212) (lf 2056403) (lf 2056403)) (node (lf 135256306680024) (lf 1130534361507938372) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 12080816260) (lf 1144013269854871604) (lf 8707836062781040951318) (lf 12080816260)) (node (lf 1728707) (lf 1144008871808450604) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1130522262853320712) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 7231790284410349322248) (lf 3326223) (lf 3326223))) (node (node (lf 1026915284114751620) (lf 1080976073842098252) (lf 7674728331454972461094) (lf 1026915284114751620)) (node (lf 51132458639373) (lf 9371909855430677545006) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 675621316220600340) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 8707800026287440527368) (lf 3162439) (lf 3162439))) (node (node (lf 91277957943850287122137102) (lf 1144052854756982908) (lf 1044949475108126800) (lf 91277957943850287122137102)) (node (lf 102762974726248130400632852) (lf 8855355995265201438784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 101166211096614) (lf 7584194665) (lf 7584194665)) (node (lf 3309941) (lf 738668407435853838) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597579) (lf 131954482479139) (lf 7969876223440722624526) (lf 1597579)) (node (lf 1466419) (lf 783713202218582046) (lf 8560262135479863541828) (lf 1466419)) (node (lf 135804250415303) (lf 9371954901322555981888) (lf 135804250415303) (lf 135804250415303)) (node (lf 1990771) (lf 16845832240) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 1144008874291871788) (lf 8560262109091584475156) (lf 1171471)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1008923970718318676) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 1130531063778312272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972860937) (lf 1008913531800387648) (lf 1062939679261065252) (lf 5972860937)) (node (lf 98531217821735768159698950) (lf 810743596075876398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 1130494775330652172) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 7969732104954111623176) (lf 3260709) (lf 3260709))) (node (node (lf 7046832137) (lf 139651063988302) (lf 127555697705008) (lf 7046832137)) (node (lf 61028331806735) (lf 1008905279020531764) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091597) (lf 1130534358286712852) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342673) (lf 828743704692031500) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 918821190502998046) (lf 7305586274501646270484) (lf 10000375941)) (node (lf 103916265447573) (lf 7527136360068471586846) (lf 8560262136579375169606) (lf 103916265447573)) (node (lf 5973401685) (lf 117653516222536) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 138005084799024) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14026924173) (lf 1008901980485607470) (lf 7231871356900223533078) (lf 14026924173)) (node (lf 532543) (lf 7527136367765052981292) (lf 532543) (lf 532543)) (node (lf 17114587295) (lf 9372026976508780085344) (lf 17114587295) (lf 17114587295)) (node (lf 8389533761) (lf 1062977065811017832) (lf 8389533761) (lf 8389533761))) (node (node (lf 1288081172555022350) (lf 13086867528) (lf 9002893903664964468772) (lf 1288081172555022350)) (node (lf 48933703852101) (lf 95662746697774) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 1071941932861472780) (lf 7449927719) (lf 7449927719)) (node (lf 3375413) (lf 1044909887320358920) (lf 3375413) (lf 3375413))) (node (node (lf 90673421238059478307651620) (lf 139651063988308) (lf 1044949469739221040) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 1144013269854961716) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856700463) (lf 1130522263792844822) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539291) (lf 936825693676109836) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134560903) (lf 1134996726899245086) (lf 9076536755975767752724) (lf 10134560903)) (node (lf 1396180759832051734) (lf 918821190637289502) (lf 8707908152260916215888) (lf 1396180759832051734)) (node (lf 680011) (lf 1008918473160114252) (lf 680011) (lf 680011)) (node (lf 140204310323415) (lf 891820488761327684) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1220629) (lf 98966985932852) (lf 1071957876451164182) (lf 1220629)) (node (lf 1581121) (lf 918828887218683948) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 1130494775062216712) (lf 827427) (lf 827427)) (node (lf 3482023) (lf 639585917098639368) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 139646433034307) (lf 9076843009546522525732) (lf 1351843)) (node (lf 13758980235) (lf 1008901980485697582) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 891797947900542990) (lf 16175145191) (lf 16175145191)) (node (lf 3375425) (lf 8781532959386884407304) (lf 3375425) (lf 3375425))) (node (node (lf 26941189349415) (lf 1135030259721961539) (lf 972885284000301124) (lf 26941189349415)) (node (lf 16309215443) (lf 918839882200711232) (lf 16309215443) (lf 16309215443)) (node (lf 1144045712696983726) (lf 1130512369127571492) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3178861) (lf 8707800028486463782924) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2885787659) (lf 918828887084204067) (lf 882806691967041556) (lf 2885787659)) (node (lf 1548459) (lf 1134993975838146590) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 9372026965513663807564) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 134155989614776) (lf 936857584546742342) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5838659603) (lf 107215269199936) (lf 9076861016248450646038) (lf 5838659603)) (node (lf 97926681115943860034904130) (lf 1135001672419541036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 1130533257969762312) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 8559955857719852957704) (lf 3424537) (lf 3424537))) (node (node (lf 385063) (lf 1144026466477916236) (lf 7674737338654227218470) (lf 385063)) (node (lf 100344827939109294114947084) (lf 9298239972726016966702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 85222083657748) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 8560262102494514708488) (lf 3342663) (lf 3342663))) (node (node (lf 855780147877691534) (lf 6641602572536254922782) (lf 1098997068683182168) (lf 855780147877691534)) (node (lf 1761367) (lf 963875879145553984) (lf 1761367) (lf 1761367)) (node (lf 7584194609) (lf 891803993939427366) (lf 7584194609) (lf 7584194609)) (node (lf 3449251) (lf 7674584203072756809742) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p37516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e5e01e939580c201ea9c9c0c11e394e460b0855503094b4e0b092d28ff3154c3fc47a390121e8a99bc2e90a1a4cda9b0d29d05c1453e175914e8c4f189c23f80db07c93c7678e9118860b0ba4182418b80d605840c54f1d9e3a067c192514f880a0c723d7c4610f5e1ffc3dd476f82a60442214c06f25890c9688c9361229e1dbc2a482f303260c9478e4425885210929b0d14f0ede1524179936122110c960318324a71f1524179936180de0c923b7d14f271e1dbc78e805f00c24d829c0d3750ac51dbe8a0876f229e0cec9c0914c8fc3200c3f0538fa2821dbc8a7912b0cea453419d832d1e3a44de89b938d807a01ea9c5c51507e218da377c8010ddd1fae3fd87eaa71306ec288837926d94c5628f9314a70b051c087475790261d5c13c5361a21242cc9c2912a8edf1dbc8a7912b26c2017c03090b322124e16335825922a91b3e068802d0d9d4d868a7876f1e3a4e149b05387856e09429c2cf1d00d642cc9c0811d22994e0e1d1937926c54e0633a912aa6ff146c2b6860b0b5d4d8e29e83a306351dbe8a792e926c63c748a79141225619d43358671229a45548a9934d2212016c9a2877910061dbc03d8027007a10d489b537d85660742997c03900f51b3e2a1805b02ba0bac03e81e3265e1b64367875d10061dfc378831d020e0292187c2f1061d4dee18d937981524dde379877aa6eb13ac2ec537388ea11bc216537184fe07fa9b4c2f126d14dbe2118110a6db159c2c3536b89ee13e4012536980860e341864425884a11fa9b3c6530a094d960289344a6c7453c9a693608fa3200c3e884e68eeb00ac1f584350c6a1b5e36b8774a6c344240c99118a6bf006c04e535d8ada16ba9adc1e50b894d66174802b06094d5e2b685d8a6ab182c96d531585e24c529a9c7050e214d460d78298a69f00ac21a534d8a964bb29a5c7c509954d26178851f061d4d1e01f930ca68b0bac2a0840306394d0e28f80cf05e2010c18745dd801200642ee5341a57a1de299dc77d2676157299fc46f071d175e27d85d6a67b13ec2ef533b8f821f6a21ac2e90a2a0fac1824433886611b421a533980de4b5299bc3ed06094cd617885dca6671504205831ca663017c03d532f80a601f4003532d8d56177a379c7fb0de54cae006800902194ca6004810e86430bcc190425380d20c92127c25304fa093a3fcc41f0641045627386510fa2200c3fc4111822a005408845b582be01040b945b18b6a13ac2d846ad850609ec356472b8fe21caa993c0d5021d4c9627484eb0bad062e2aa818aa6470b4c964431185e2125c1885321902a1d3e3ff874e8fe7200c3f947f582c606a4012471f8a860c6e175831a8c73145c0b586390e3e1fb63f687f4a63f05842a88504830f15440308186a63b1ddc3cc531b869e0cd46775319834e07fa3d2c7ff0f494c5e178803d061d18a6282868b0c5211fa98ac047061d4ade0ad92b702d50c0e1748302862f0bac18b477790021dda989c46b08fa0e42313c68b0c4d4c46174850d06820c0a987c5d9034e0a62313c62708fd4c3606a80eea61712fc16e86aca6130b240808140a60f0b3405181428d3b1a2416b84b70d56153415a84990d3a15b407b5305896e4c0e34482d70d594c0620892ff8dba1c4a97ed2fd183e306c3588c1ca5fb4bf465f86b519794bf635c86bf19814bee24d869c81ef1a1c34d869d0c4a148c28240f181e2003407b52f982be00ec295824302f14bde023830a8da3001c36886cea5eb15cc1b1432980da0ca237fc6890ca61aac236862e88571ffc37f432985e610ac2a98328a5e70b6c35752f18a3e0c22977c5210ac54bb60b081888e470bcc39145c38d46170a193c2f30a920c9a357c6890d5d0c8e17983228fef0bc40af804900491fa640087e88daf1b5c3fb4d6f9ae235bc23f52eb8a5a012418644218f821dd2191c42106454ba62a492e48e47108419346db8db61c8a042c12f01094b9e1798322a5cb0bcc19252e38aae080296ac2f325a94b8625384b115e14b2e16982e68e1f4b2c38743a7874e4b7e36f8714a5bb1a2435652db8ada175296cc6bd14954b5e344818b0aa2155435752d58aae0c92969c55503114b460b0818aa59f036408652cd81aa0432965c8130f854b260d38204a58f0bcc19452c585e6155c19452c382c2155c0c552c18ee21bae3fd86ea8f23204c3c847e38ff61f8a3a4c49707211b8e3718748a57f1a1c34e52bd90061dba95dc7e30ff61dc295cc7c30f57204c3d547958e0a1f1236fc6df0f291ca640487288f671f2c3d946dd8dba1eba3a9c7b30f961d4a95bc7750f821c8295ac49b072d4ace15992a0a5631d0c3ff87068d531a2435452af8ede200c3ec52ad8ada16b2955c7430ffe202a954c1a704014a9e27a84fb0ba94a9627484eb0ba94a8e0b1816505314a860d381d6a53f0afc3e7529d8ec21c164048704a5370adc0e852998ec21d064048740a52f0bd417b847ea52b0f5c208529384764a3a948c2f30a9e01b4192528f834e0adc14c528d892a04d2372c6e50f5610423e7c22104bd1776294830e8bb7176c27985dc8ed31b8c3b447358dc61cd2366c6cd0f9e139a398c7f10e611cb6409872c900f2024403528b8ebe4a26409870ea50f205c38bc7cb0e2d20464098810a50b0adc0e946e18dc21c2a941c489054204d2940c35d071d49fe2bb829308fd) (ReplayFast.packedGroup 6 0x138c20280ff0da200b409440fb80fa015c1ce82eb01f6040c4a383190ef21dec36886f30f3a00c4054910504224c143e940ab83124e8c29c879f073a400406380aaa16f14541825001a73a1dec3798057073a42ac0f180a900fa031c7d2479fa7461ffc9db90b10f3e44a278ec0fb01492026082810114a91ffe9d08539274606249dc80c70ffe0e749cf47ffa16e014c9cf80ab221a3ea4880853700fa181c18d877b0de61e7405380a90786040c104836527120dd46258ad5007a443c2ce830c8157040405547cba236101c89245398a721f2c0c487ff0cea14e47fc47ff9e3a4f5440445398a7201849a6853900c24b140c4938d0fe114e63e585390cea440c0c487cb277214e49d180c70ffe40049e78189073a0bac98a93770cd245329bbc15d00a6078c7d6905100fa03440168007800e02a28a6c2592249400633a91288def1bdc054481386ca0dcc3e991348fff19d485647d3807a147c1864539a7721f2c9d181892752014c3ff8539229a031c3e98813273e01f40f18195073a02a4379877b063e102c336915e8a7314e42a191448fff441c19a910c8fa73ecc19a8fae8f9706243e987cb0ffe40049db83331ff91f4e9cb87d28f9706249d193af27721f2c9d68053018e4f349da807d0cd61e7c199839d221645742a181e30816452e0549377063d1e7e335910704b2452a37bc3c50dee1e7a9d7c189275e1f4c9eac03d00c601ea9e9c40b22b94f4685a8403217142de85490b7032a42aa9e7d1290656449a9e6d11b0666445a9e5c10716b94f2623684d6a78f44bc881819522254f1626c8302800f1bcc00353c3806214dc3fd93410639442601887fb0a6e44229e0cfa5216e42c48578537073a015c01891090ff54efe202840722954c463ce87708fa71f4c0318327262244e41a09156a77b1c6423053bb80c24bb29dcc06325cd4ede0318326a76b3ebc1998fb0a76712fc0a753b1896e135a9d7d129066644b29d6d0b5066642c29d5c35f0109377e6ed8ddf08fd4ea685b833521614e9e37886f3257a1dec9d2c30309b20c6a9d1d331001a017c08953a1a0063fd40ca8ff68157015c9ce877b0de6029c055807d03c63eaa9cfd145220e065488b53899f520dcc8825333a24e0dcc7d647f18fe245141a09134a6230d2c19f913aa60b0d941e1480190021c7a96bc537063549fe2a792c6a29b44bc19a91289e3b400c19a8ffc9027445c19a911c9013400c1a08ffa900714dc303831b10034c741e347ffa0020d2c80147fb86e64c423f8c335065644ea3eec54525b51f2e3e59143066a455a3eac55125a11f4e3e99143065644e23e9c33f066644d23e5c34b06664512313d2970c4d1f260358f1c8f8301749724775868e1dd231cc15b0c711efe0b092d68f7b1a3493f432585e20c923ddc5e927111ee617593328d3b1a7498246938d021a4a0b5c15b02d50bfe17482fe86030ba4180430785d20c1a18ec2eb06391a9634186a486330bac18c431f85d60c7a3b5c34522991d563b587548e331dac38c470d8ed61c323d3c7cb0f911d763e587a68e031f2c38046d98eba1b6239ec75d0e791bde3ae86f68dab1f0436a477d8f821df237ac7c10de91bb63e086ec8f1b1fc43c647838fe21e0a3a1c7ff0e851b4e40486d284f3202413c40d39012034a3c4c8090f111be640986f88e97204c3a5479d8ff61e72374c8030dd10d6e400835a8d972004365456b8fba15aa273c7d509cd1ede3e984e688c31efc23047858f7611823acc7bd08c11be63db84608da71ee4230435b8f0a0d6a13cc75904f1034e37c80d2800f1b4c00346cb8d96001a36ac6d5000d1b6636c8006a73b150c02d839d06354e6e2a78320a6c7015c9b1536586764d92129c2f304a5061e0b081868e3f016c38f46ad896e1ab297ac2f525e94bee34392faa60f12c498352f785e24bda191c06d06454bc617892f08e4701b439153938a964bba06ec12d01b918be345862e8d4f1a2435346ab8d121aaa0c2c16103090d8e17a836282f7057c0bd417982be05e20bac15f02e905de0af8176830705840c1430b85e20c2a2bbc68d0aed1a6e343869a8d331a1c34c46978d0e1a5a115c16504550f9617b83e482e7057c0b9414f8256053a34fc6870d3d0c36178830c86130bc4184536980d64b4a985c06b26994bae344930aa28301bc9614fff85e24baa1c4c05700b63fd2192c3890619062619291410312015c7ff4f1d82c204440598182864b3c7419253378dde1db27ffd3931ffd076e26d85c4815b02b401241d583aa09fc0ed51558bc615728a9c55325c93c762ab8f1d22a3018c972514d80664cda89bc0632257153c97251198ada16aa884d34106351d6e29293688e171c2c13c87cb0eb542ce2f7855c8ffb0184969465186be0e5226ec061265d06260c48325a2120c940ca911883130c948a085371e3a018496991552166453419c8403268a1df43e087db0ffa3c7403092d322aa058419281890aa245442f586a30aba137432850b39e3a01848a0832521660cbc89b50b3a256450478e806125a645540b083250a6e0bac9cd90b326661df43e087db031215448a99150a7373c740308161064a14dc1758183031215448a8939b07fe0c743be87c10fb6454e33991530a1617ac2ae539b83ba044409d80b31ffe4d8c1d1877b0de602aa979c4bb25e54e662a6856d0a09)) (q (ReplayFast.packedGroup 6 0xaec9f9c4990d354fc61ac837aa7df1d3c38953ed89324f729f5c55103094fa62e782db04024f9e03382048f53063c8b446e38f521b8c11c53e58e1a1ea29f1c4b1014605129f0c1d10a4e05e2405c49510154f7e1ac83a8a71b13b49c653dd8b424afa9edc5a327b3026c0eb53d7a5be0ea29e9c55306411d4e3a9841490170884154863301d608dc3a387430dc2202c09c8693010e15e40eb53d18962041c18a83a702894f3e0728134a5574aac11b53cd851a074a9e1c28703a54f062bc837aa77f0c5420a53b584421d5a9d7c2a50916023c075813886ab0c541aa53ad816608129d4d2a50f2f15142b147358e6a1e5a9d3c6fd02414e963c68708a74300ec03d47b38f66205a9cfc52b02e94e761b1847e8dfb1c1437e539783a206ac2d5538d89f616aa9c4d2b104714de60228172a6ef023c2c18fcea68314840ba533780da4b9a999c521264f00ec0bb531d85ba12fc3555311896e1aaa982c06922554b163078562a16f0fc485b47d580ce1f52960c2db0d551076296841ca2130114884527d8a3e158a93dc00902f149e601f80f4a4eb01ac9764247808a14ac1238178a4cf1eb4206525380860c2a918c08325e9480e02080ce81ab03548ecc24101e51076024830e8833107420c847e864b14b4192519589aa11428b0c04726690c960218324a21b0dfc3c68758a213148487fc24102f1429e03692e89fd70d742bb4f938a92158a3cfc06925d101563cf8feb24f2002402a8f9323b2064c9a69194a067152c0c24feb80aa3e4c0cf91d88f3f01547c9879f22c206648ec479f80aa3e4c901879f232a064c8ec479fa3b201547c9819f24f21484985817921fe090408c90a680ab031c88691d90f3e480c02a803d00f601848ca81950cea49e202ad1d91fd6442487f923105d200c41b980c1206601f4029926700c60184929919506560e7402a5267a21243fc7f591d9265e01ec853803b01a245840ad81b70d961b9c0485109a3b24cc401d910922c1457e1ff831e8f0b1e943c2515d8a5605e289fc463086144a627492e48f3f47643cf9129227e49e28adc2b7254144fe0ca9339232944a61cc879f818e44fc3cf916100763fac8948179056e456a894d27524a644a493c83390a6e1e7c8b0803b0a5a14ac918927d006210d43b68777200e4cc487f515ba27e4a84894927923b245340ca9194a29b01840c15129a27e494c3cf9161007649d48ec852102f20adc8a791950a86016c894832d066648c49338fff018603241e783cd20663fac950856303c601f42a2927b074602a45af86f308821dec18f5129a25244343cf91610076148492980c72299453e030934ca29b0e7402b91d91fd601f47f7927b0a8a158c2f08ffb061e48c289fd2530f3e458401d927523b2030406680c72066499c7f5805706660e7489f9279229314840bb513f8a6e181c18d8ffb0ef648c43ce93051ffd44a606090328f3f47643cf910921fd1e7e063879e90070e74401479f819a1e7c0b391d91fd607540db926727aa03e493a9253086610141998ad48f3f48c401a851924ea476406080cd018e40cc9338feb067e06dc1b9807d0f3d44360669266a213066c0c6927926164652882c40506660c72858c52d02f142be14381d6a0bb14b40bb5055807605ca1ccc06325d10e4e1c98467073102b606a80ad264d1f560fe87d4a0a74f4420293d2a00f01648a750058c761412800c13b02b13ff630483c29ff700c41b98ff387861e6c3cc92bd0eee4e927f7c05726c6079c9bc4fb3835e14127d4c7d90ab93e9699d831a9f2b13cc2d54947a77e42c2409d2af0ab91ffe98880fa8ff7144403e803103761e7e04892c1060501560f1805500fa00c41b980a90de21bbc37487990122085c1e14725827614e6260815889c7126434b43198a1217e499d41a18a1217e42ae40ab892e0e3a053c189274614e40538061258a02ac7f98ffd00b201ec013803d006e00e47fd8f951fde0dcc0d0900309c619bc80287fd0a2a0fc4803830726821ee20d0c0592786102c96990068157029c03092c50a724e8c0c480ab0a9601ec9688027007a00dc01c81dd03420c641ce90552252046c33a9142863306249d18539014e018496280ab00f6009c01e80370a964b440ee81a100720c64271866f0cea014c0ee8189224e3eb49999051226601f41f880a9266e0c02271c72509c61ff4338879f20ae45748ad840b07e230fa3cfc405023630fc1f5905c89c7414408d912c8633014c89a8faf20aa44a403e88130ce202a48a486f107e2145495e8306834342c48578fa5073a015c03e8373274e02a2055c0a700c24b1429c93a3031202ac029807b004e00f401b803903420e7418c84e30ffa1e7c3fd8fb32276457c1b987b90c124c741e147fb8a6e181c18d87770fae19cc2ae850b0a1a44fa3cfc7250f3e455c08d90588f3f14dc303831b0ef21dec95e879d078e143407d830508923ec2392d053023644e2271d12f1f5a44248934319a23a44548848faa8343014c8a291351f5e415417480fb06e601f4068876d0ee21bbc36586eb128e024408180a50412445a07dc0310ff502ae03092c500f600f401b93c0814f4e8c3ff80a71fe63fd47fc866b04b2401a053c7ff0ab214e49d1807303121e7c175839d00ae02ac8549101018e3ea403e81a10e4a1c0407d80a70de21bcc3bd831b0632) (q (ReplayFast.packedGroup 6 0xde43cf8e5e8103152c04093391cbd02060dd812b140a17a428887bb0fca1f9c37684210e7a0c1c04092e5198d5206736837915ce031430b47df8fbe39b428887bb06f20cc4a3dc7e508420c0a3efc53d05d606ec2b3854b28f6375c72285210a221eec1bc85050fbe21fc30f86cca8f7152c147847926164b4ca3d852128ff1414a3ed44f0c5d51ee239831308f210dc6ec8da51bde0de42058ae2a8f3003c008828f08f201246f1947b1bad0fa614982891d960804235847308fa11e43de8825001e0044147947907d20be4a37819b19f23394a3dc54b0a3e4b4c28294738ce218ba1f4d479199206ec66282810526075c41282891d960814a3985e9004e11f4235812b072e33a428887bb06f21f943f38a050dda108439e83070103123c04f81dd0122087456f808105860a8425881430e221c1436983e9026951e614982891d9651de0608204a8eb0fc41188ab0a8e70304680546fa8de012401e8cd8a8df33a401d8dd8a8bf04b40958119021a3692765cecb28be51bca384d79808e35e2a38ccd928b6067c968854b1bc551bea2f8ecb28b606640cd92d10a9633e2a36c0c51999517e765945f1a32066c0c68d3728ca3472a2fc46b08fa209401e839705020a4c0eb8ecb28da514401e946f1bb20de454d81e528be373aa37c03d03360634a3783791cda51946fc546f831a144c01c85e90ace009c2c387e70db6517c0b580e51af951b66f5819b031a51b2765c82500763b2c6808193033e51b67088ec328cb152c9684ecb88d611f4097812d0fee0e5c412803b05020a4c0eb8ecb1992064c68e92d10a96518e0cf8d369d9704bc09581bb1d960de454d945f017251a2a2fca9b08e60a2496885550d5e2bac2e08ade9d9733a40c98df925a2152c442c19f1cd92096140829303ae51244124881818a0812412c88505020a4c0eb812d051204bca32946328a2220441282050402058401282f128be0bc469d8de71ce20dcc75080c310df066467e4825a8a204b4097886f104a3b2c0f28e0d02c2009427b92d0904b21bc097812b017204b4097946902c200941788824a8a351aca288d3aa8c7519444282810526075c23e812d051211ac097839705e200940b0820128ce51a4437946b28c634eaa35c1b70376379aa34d46903ce078c708546988fa11cc23584791aa207946b75467825e04ac05c5465910a0a0414981d708fa04b4144846b025e04ac71a8d211c72374ca3381bd072e0bc40128161040237cc43781ed01723552442c2810526075c23e812d08d604bc4428e351a4251946e99467072a0e5c178802502c237cc27c84f103224b1471854679ba606f4096812f11020de471082f1004a13c4186546585020a4c0eb9448a8c734746868d1903c606e44375449825a04bca2454619a3a06340ca8d19229234daa2ac18d03112216a2a82810526075c096812f110a06e40dd94491a31514e1958938a89305dc0af84ef00492216140829303ae514ca2a944908d611f41cb88851102517e062945c910304b4097888111060092a2ed45d06ea0dc4694545d9a620de47324885852604b4144812f025607fc4378825004a2214410945d11012096095888711062094a2ec0a31ab60de4686545ba8b606340cc8cdca8b7373c0c98cd8a8af515c0cd81951b9d515e6f1818d1c115126140829303ae04bc09682f1004a13c4a29847d08d60c341ca944909f213c40cd818d258a3822a24c12f025a1fdc6e780c5025e04b417880250fee0a24a248d4f03c621baa2ac2810526075ca29812d025e3834a2a802502be515aa2ac2810526075ca298e0d28aa515e0c68de6a8ab13bc0bb545388fa04b4235812f02c2009417884ef072e514c69d945502ee379aa2ac2f11ce213bc2a881b711060dcc7509455258a3afaa2ac2f31d1a0bc4738832f10f9514e235847d05e20e5ca2981b91106515ca2a9459833634daa2ac46b08fa0bc41cb81b91106515c694837128aa34c2a2bc1b905e20de41ba8e65033639b4a2ac60f0bfe2262a29c4ef05e2514c0dd888306f205dc6ec545382ee3462437c12d025e21bc4368024a8a306e468c413f820604fa12bc6a504ae07c2a27c24302e9513604781368b1f163c2cd8504a8970ec4242808f026e4e94a1f47638e9e1d8aa24c16302c207faa23c489279d5116084810b0049510e252868309121b4aa20c2f105ea0e3aa1fc485280950f62cc858d0a0918fe31f86470a091ec625084a51831071e36f87b08383071c13681c0a87748547ba833124694d76306935ca873465c8ce83471e6950de19583431e8d50d61f38380a8670f5c21f83f6a8570a7c105942aa8631e941fe436788be0d9c1fa542f85b6081e32c84bb0d55080e1038287040550b6104942b834a070aa14c59f071d509e1eb86f8a84b173ca0f54238c961aaaa10c4b7283f0b6c96e541d89324afaa0dc633046d506615a92bea82f05a411952cd88ca10c20a2c4b305a2193c0a2473580ce060a1d4c52702ed07d60fa87350751175e27a85d6a50f01ac9664145820e1a949438144a82b503c0fa54138a4e05d2a08c2790e9a096aa07c7170e6550360bf81eea81708dc3ab873ea813069410681c2a80f09dc0d98234a80b0d641bf54038c861a6aa00c59d0b2214129f6c2bb27d94ffe04b809300494ff62378394a7f7069c05c53f987224fde292830ea7eb) (ReplayFast.packedGroup 6 0x38b62b6931e811306746e9402f805e38c4690812b011238b4712853726d6338401e803b1c42374c1978191019a37cc71487fd01f64cac720876d1b561ddc02c840b06394dae0ce8dd3008a35fc095932b023236aa716c02f1c6238b49b58ce09c5b02240178e310076374c0c88e2ca6d7065c716d2d51be536460b681d09a87067470e90ff1ba50226044802f1c620334670835b032e4bb46f94d35825a03ba662c525070e0c32044c02f1c6204b40978089004a057c0b087e59ba606446f940899c5200bc7188d2108fa11ac1788e2107220d041b98938805f348423e812d08d604bc044802f004a0bc41798e211c4a1f94714839106e6514a499c4210b551f96044835b0fbf21bc04047218c22158a289ce2d05e638941788e2108e611e4338866b1c7a390421683eb0806269a210c66f0d3500be390851301120d6c040851b005e0ccc2b186111c5100be690815f1ba600bc04480810a3610843b68e1d061e388421a86711c7910860b08df300b6150c096812b0eee401c18e8dab07fe045a1adc12d025e4daa044c0811a420224710842119c20d6c71683470fca1f7a437c611104b146c2b147e58c22146c2b18293051215142a585491c7237cc1008e25009e519c6aa807d03da4e0a3efc0891c421084670835b1c5a0d1c6908e2926260dcc3ef47758a2a1dd23efce291c5a11cc23584d7099230b23e0c6a318651ef610080b88843020404484210e430d6c716471d89e616ca210ce21007235fc69083ed084238a49898373067e30a2210c4390a3611cc23c86110ac615242a38e251c8210b41968403187d0d6e33a8e1c8113012401e8dd319c2063c1ad4081904a02040448e21007a33840248dd3033a063c718835ba69a37ca044c0811a4238d441282810526075c23e846b05f214441bc839706b606f46e9803b008a33846bf80891c5a0d1c1f68c28811301146bf808902ea14ac71e83f101ca2ea2044c03b19c20114140828f01120d2471886750e3a0932044c0451afe00ec67082e9004e0c0c3b6893300ea02243f2435b88d611f417c83970102348471a8379104a0a0414981d706b601142108e1c8e3b0d1c3378e2c88431084295944e884335fc3ef8e3c86b711ac23e82f9072e02046908e3506f2144441282810526075c1ad842119c1144e9748e2488430de403c8ace86b7374c01380391afe03940b587210842039c1834081904a0a0414981d708fa11ac0408d3b06b60e5c738851319fa00eca28871d1d1a1ef46b580c31d420dcc1958ace8f7b03347468ea106560e74568471da2560204412851319fa00ec6f38293051206340cd8e0d1d7e152c96887c104091bb60668ea08a2702042898569833e3afa289c193269a38321adc049007a21bc6f34081904a0a0414981d701021bb41ad851308d600f401c847d072e34d40dd856906f22b840738d910f7a44ac6c44569807a06ec73480cd28ba2b3c2258ae08a270a0414981d7104a02043768d350a260de4a378ce90ad2066c67c456986ca4bc2289c6ed01022094140829303ae34d41ad8569225633b467a81bb004e1ef4a378ce9008e3344289871d0dd651b443fc07d01211ef623e846b05f20cb41cb8ace8ad333d40dd82810526075c23e847308d60e54678837509ae1324572435b85020a4c0eb882501021bb469a81bb08fa11ac3de835b072a33c41ba80cf0ad233a4567930519da0cd49788cf88ad306ec1ba8acf260a0cac676435b8dda0a0414981d7104a02043de8cc5087234d40dd802708fa11ac09583ad1a860be4174851106f20e5c43f8a0509aa03145728ccd094e1224265807d0f86024437386eb22561dc4676830728ea1b2c1ed86f90ad20e841ad4d4385020a4c0eb882501021bb43de8d35004e51bc674815b008e3344289912b19da0baca3a80c5199a01f46a1547580ae51b2765c19b19ca19d467c45138a2606ec0b5819b0462339467c86711a09350e66887e50e351ef669a847d08d600f41cb87bd28de033401e80391b0e06eca2e819b1a8639b23dec46b08fa00f41cb8039007606ec1bc8ecb06f211ac23e839705020a3c8958acf1b120cbc6ca866f04a219d43de4ecb81ce2b826a1c03b007219bc140828f04a22ab40758ae09a6b11f42358cc9007a00ec01c839728a234640cd8d371a863b2ca2e866f1a2234a469a83ed15c13b2e6888d290c1e4ba4696866f1a6a17fc19683ed1885350e6888d191a520a041478d4304a251d2376c6ed0102067c69b854503264bb468e4da1825e04ac05c81fd0ff7064c68e46ed8102209437687fb1b42067c6b3946703fa38560c98e089b43067c5748e6d0092331e0cc8de295d30cc439e47fba256067c74347e581c21b2a3dec46b08fa0e5c140869f0f7a2ab45748ae10c6603ac6d047bd86f23912376c6ed00e6516c0dd882505020a4c0eb847d025a11ac09787f7008a14841cb87bd289e064c6fc8d7d1c2a0de43efc3f115c11ef60c98df68ddb1bb4040473d86f21fea376c54525d90fa6147847925a651f2040c825001e0044140829303ae11f4239828908d60a3c23c87bd1d9608041f48199033e1cf40408deb1d861bb472c473d851e11e468c8d371a4a1bb6290854b25a651fa040c46b08fa209423984790f7a0a4c1448ecb04020fa40cc819f28f20e5c2f48205004e003c008828103ae06ec3ef94810102)))) (q (q (ReplayFast.packedGroup 6 0x1ba404847bd8a8a182c0af860912ee4b8c67241db99da0cac018812f025634042fa839b0a7a3fbc6ed8ccd0f361e6405c92bd0fd207740ed83028ed700bc0148cc90fbe33b421a83e91c2a0204149828108e611e40b381b703a2516c67281610a964c2c9698cd5086e3424205889125c62bbc1cd8d0089b31ef40674029805e1f7c23e812d08e611ac23c812f00520cdc1a18e5f0fee0c060cc8dde805300bc1f48081086a1f7c70a812d025e00a469680510326066468e8d190fee4e4c7418d290bc2182c7f9804f873634fa026c39d1b423432014c02f0332013401783e9086a1f7c70a847d052604b4140847308d611e4097802903a2377ca2d816126164b4c6d284371bde102c4488ae328be00946bc9312805300bc1f484350fbe38540148193269a37f2014c3e9025e04b43fb804d005200bc21a87df1c2a013c3bc877b257a1ba43ce887f03263ff41cd84d90602039c3b58e7a89b339d426c8d5a9cf7520c6be87d51a91013e1f4804d005e10d43ef8e15009e020226cc7d51bf1013e01484d9009d39666c381191b6513668848051025e04b43fb81931cb24c2c96984d91b661ee473d4e59825a04ac6be8119023e369c703936f021e38641ff8541200d1366028930b09b20e6c9c9860b2586520a26cc6091fe5013e028812f025a1fdc0148e45032637dc027879b09b21dc4375887f1ab21f5472c8ddb8bea0e6c1e144d9825e04b43fb8e4502560c0c26c90070ed60ffc6c0810f023236ba027d2bd0dd20c0c43f84d91ab20c6c3ea839b1cb1013601783e9086a1f7c70a8ddb00a2013c0268dfd261636da6edc02f036e0fa421a87df1c2a064ca278dfd1bb6392498591091b6e04646c4544f805e085c0c981b707d210d43ef8e15010204b4097947107861e643bb831b0a6214f4a2782f10fee373c6f594811bad51c60178193036e04b4097839b073a513c3fb8dcf1bd651c40fe8d4ea89f00bc0db81b1086a0fa43ef8e15010211f4235839126fe513ca41cdeb1cb244246ce544f81ce30a270ac47d025a11ac097812b1a6e33e474e8e87066e3854a4181b71bc6057c3fb8391127200940228d950232513aa41cd3719f23a747438e15066e11f4096846b025e06646f1815f0fee0e445678939004a01140b68d9501ca2e5a70ac12d025e0dcc70a8e6c8fbf4ce43ef548182c24b8e28d828f08f215b428286710cd618ba961c1191b8d3b0e31d869a910306dc56747dfa5d210d444043e99d8610d43ef8cf9005e0fa4149828925c608140c992c31c113b0e21a87df1d863a1a8ecc12d008a4762a27d32b1b813b0e21a87df19f20fa47618d37005e513c73683311fde03146b3544f805e04b40978e158fee331a440ccf91c2a00ba3efc3e9005e020414982810a36184444081d10fbe158c680812f025a1fdc14982890a9615242a3835b19ba080402281e5289e19d4672544f99a234246768ce908e611e467a842d07da100c5b347dfa89e00bc06283e90fbe152c2a4819328ff34747088dfd1fde3542a27c12f025a0a04149888103a21fdc04086110a36513c7c98e68a89f0a04149888103a20204308812f025a1fdc28d86750ac6152472483311c8924ce28d828108d6158c27989329d0700a40158d2891030fa414982891102513c741802f28ca064ca2d934104ce37daa27d44f02560f340ac547d8332375aa27c0810c22146ca2785aea8cf17cc5a34e838102146c3088e830b5a513e27985629d070a042358ce50ce21a6a1f4c0810ada1834a27946707d139a6741833b066239a2741ce5f068e3a0aa33c51b0b5a15141408473051211ac2ea869b0cc61aaa1f4c081289e10d401783e919f118fe31f869a87d315b40c981991c12378c72981610aa2149ca2483e900221412a27c435005e513ca33947d0aa23852a3ec19325da3822a3cc60d26ad51b62a285d4a8cf1514040860d05020a4c0e885270ac5513e21a80810c1a0a0414981d10a4e1e5c67c443581020a4c0968281025e10d4a27946728da1fdc0e8936aa8db44aca3a8349067a51b2a3acced065e33a2a33d44f086a51d4678833528ce33b2a3ac435289e0d3c19e94671cfd513e017819f289e514c017544f886a00bc149812d051204bc3fb944f19d20cbc67692e3040a06549618cdca5c70a4c144812f025602e49718252886b00bc0cf8434a8db44ac72f536b8a4a4daaa33d305019d14d627d85b2886b10d4017829308e60a2467a946d1a0251d41798535018a333410292dd03ce2d2c35187f91a1114d629a946d0ab2186a29ad46d1a0200bc2f7946719d210d467a8cc928f214d46785479818a34041498289199a08140f38b46a8eb00bca368d0128ce33246768fef199a03146768d0119d2332423e846b19e20e441b9839b184d3fbe03e83a31fdd51be02b937aa8db02042b68cc928ce33a421a8cf5005e14d4678860d08e60a240ca8cdd0aa24b4c35585d48a6b181428680fb257a1f642ae85310a6a14dc6848ced083e4b1aa33c02f025a04bca334435805e04b40978435289e33a4a33c7f728a7066c66c544f833e00ba9b5c38726b910d621a802ea00f014418e4435833e10d23b5c12d008a03ba21ac50d199200c40cd819519b23374803876b086a33441238d04a00f4b4c6848535087211cc23c876d257a1ddc3ec855d0bde34042a8927519aa10c480392c719d9) (ReplayFast.packedGroup 6 0x27c144820507d2137c189863f09aa0f4a31fcce90c1a183c67e8cf928ea1cf226fcce900523384664831300e201ac66a83e900961bd4175807d001211f42358365079e0e5c39c86e910fe1b9c36584df02b60c0c31f8cd88dd306c437447398eda1dc436586eb02b6024466c81b107511bd600480d11a6a334231fd39328ea33e21f4c09f019d038604f80cf030233d426a802900e201ac66a8cc900fa012c095815905be038405486f30ef60fa4680853d143a040c18f43e98052012c664807d01521bd439d807119c215441f4935719c23324149828103ae33f40dd8a9c81c3060467a84d50256056416f802900e201ac66a82eb199201f4670804b05260a041d18d010aa218fc668876b0c1a0fa40eb8cfd0e7206ec43580e08ed733246708293050204ac9ab81d719fa06ec08089fc8c7f002469a43e98bc2183410e81bb19f901c60c08cf50626332403e809f19c200a40258293051204ac66e81ff00e2033c1f483a31a0218fc2ed876b0221038601680e10da11ef63e184ca8ed711cc14484230d5518fe30784d9832a33e21f4c1e30a8602a437981110ef6457a0c0c09f019e00a426c8cdd00d63354202843908e611e4189842f199233841498281025606040ee81e71a020fa40eb8cfd0376282c0518aee87d31544a3c41818052136466e806b19aa10e42398479062610bc1f48181080a33246708293050204ac0eb8cfd0376040450541818526027c1448205005201ac6648ce10012060431f86e9836e0ea466c463fa6d633a41968cd5080a10e42398479062610bc56a41818526027c14482050c1a15b4014818100d633542028cc90096005c0048019050211ac0d881d10a4e05e4374863f0b551ba61b2838719d200c4196887f0dce1bac3bb8771278a0c721f4c02900d63354202843908e611e4189842f07d234041d18b5c87d310e42398479062600a4035842f19aa10145ae8cd5080a10e42398479062610bc1f48b4289b3027c670802900120a4c140828902fa078c0ff945b032a33e467291490a4244240eb817919a2090c68283ef019e18445b5821b04ce2cc21f4c439062633246708293050211cc23c8339062a33e430785450bb64d5c0eb8cfd03762a7c1e1c65908590d6e2f78954805300bc0668028805f013401781db8aa24bb2027c39d127d00be3de8029009a0584017812d025e013c74e81db05e6009401d819b0311076e3de804f1d3a3a94014804d02c20fa47328d31005e39fc1978fef03b5013e014804d05260a24027803b06b61daa027c02f005201343de83c302c20fa4149828103a24b5423e846b0722013c56f84d906e61ffa26cce6d03363762027c04f09b20dcc567832b06823a1a26cce5f073639d21e1c1b109b20f0c37444d9807651221e1c16107d213641e183411a6e06dc6f143c382c21f7c96a83c28fbf0fa426c87df0fff516468c47df836e0dcc6f18deb0ffe376a3dec029009a0a4c144854b0ed751dc96846e99a6206dc0c444d98dd234a2001c37300050f0e23e847308d611e469681b71bbd0e266b381e31c110136017804d0786515c23e847308d611e4974838887d304b409782f1007a00921c4cdfd031a377a026c3c3005e013468e818d1a310136144829307d207fc23e84d905020f0c0e8804d005200bc040846b0f7a1f7c1c8876b06e622046e783891a9e150c1ce807d03c64dea3efc289052607fc3de812d025e00f4012887b127606dc1ce8d4e8f7b0cac3b5879b807a4fda3b5cdd91ab637e40db839d03c62a7226cc3e909b11ba60db8dd889b30a0414983c303a2020423e846b05e20e44026802f051207fc26c86e928d24dfca2b43c3809a00a4017808108fa0a4c096828908d604bc0af87f700760e441ad802507860fa40ff84d90dd251a49ab85e10c161dac7048d511bf20cd41ce80571ff51dae0f181951acd1ba645988b506e60e746ad44d99a3a343421ac39d03c622d21f4c0c100510f0e1798029005e34b472f837301820bcc6fe8293051207fc6af81e311650c060af803b004901367018029005e04b4097804d032a063474e81891c9a057c3fb803b22124be40128e651b1a3aac1f888bb03c6076e0608d62809b0a4c14480c103fd00a61498289025e04ac1f4804d09b20fa40148cf10fbe00bc21a8e150332062472691092616363408c8dba809b0fa40148cf1010200bc21a87df1c2a182c0c981991c064e4c0c4402983b600a4017843507d21f7c70a808107860c0437483731a5a013402746e99cbe0e6c1ce8e751ab615b430585450bb207f40c98df8860300a40ed83c3005e0fa41b284350fbe3854040847d052604b4140847308d611e409787f703a24dfc180839b033237aa027c04f1a590f0e0ed87df078600bc1f484351c2a064c0cc8d1d1a323494884930b1a22046468b43c383b600a4017843507d21f7c70a83730786064c0cc8df91bb23914884930b1cb10f0e0ed802f00521f7c149812d050204bc3fb81d1025e04b43fb847d08e611ac23c8301066e023c56841db80520d94017843507d21f7c70a8081052604b41408473051204bc0958cc919da0dcc67487f703a233649bf81b71a020e6c06792dd01722bdc10086a325a63422014c081005e10d41f487df1c2a11f4096846b025e00a4664876b19b21fdc1c88ce90f7a076a001c32b00620f0c7fd879b0006)) (q (ReplayFast.packedGroup 6 0x19c429d86a31c4a10dc71e862f05d6102c31085170ac9144e2a5816125c619d42894565822a274c2b285048ad3516c6f98dd3031e33821f4cdaf023a3942180c6d72715013629381cf02ed00be026805f005d013602680391a6901362b4851b009a0fa4066807b00ba018403180c7262e0c046c08e4d1ab237dc7248d251c8a0cac3678dae8ad315a40268e528ad301342b48e1d032a37da2b4c061005d13660f683a308fb4f2c50e404d85260a24026802f00120174030806300be07fc6d38dab1a9636dc0ca818d03c637046d284df22124be46e393f71aea372c1d18db3086b0fc45ad43ef874651ba026c04d07d3002401b8028871303bc128402f819a031c017404d809a033403d80f9052611cc144847900ba018403181ff0712137c3358437014e0fbc0c694691c0635446fe8e19110a0fa21f7c47301f211e421b8289052607fc7148d551c4a37cc71c8e41110a07b41f4c40b16b90e26a2b87e51c610136066852702f205dc9fb804c843b15342ec404d839e090497c852702be0134180802900c6018402e821c860311f42358391005201740318e291aaa34847108e25073a1f7a10ec289052607fc014804b100208742608388843b099c39d404d88fa11ac1c884790052018c030805d009600640d880f908e60a3c26f866b086e18bc1f485e1009a164416f81570a0a1144298830107de51a410e87370eee09647578e97220a3aea1f7c47d08d60e44014805d00c638a46aa8d211c42389444287de87d311cc235893304ce1daa180ce07023635f20c0c3cf0ac502061808e35010201840358cfd1b8a067c0cc8ebf1bce1ce472b40819c6a38340c080810dd90c060408ea1025f032c0144081825e02040638d3a825f33f40978de7033238d2097c0811a760c047068e35025e02ec0c0c19319f904be0408d3b025e010409681811c6a057c01282f31d1a0c047068293051235ac0ff843483030fbc74683e9060238340c08d6b1c6a0a4c144809f073a078c0ff8b3e87df018c67e830109b238321f4c0811a7601041f483ef19fa0d3c1a1834d1d7e39c475a93150bba1484140828f0cea09340bc43ef87d2020469d804100c63a3419a832b1d7e39c48a4809b0fa50fa60408d3b0082057c096812f0fee15a40124301825a04bc1f483ef19fa018418087f70ad30bcc738832b1d190fbe1f4812d025e0cdc1a18e8d1ce201bc3fb43e9810234ec02083e900ce0184037806b1ad63a341ce8e350ad214840bc8e571b8a3a3423984792212090c33a8d991d9e3ad4217840507de320a39cd109023236622b4c56919f90fa60408d3b0082057c096812f004a0bcc7468181009e35aa0c0c081017a34ea040c087010235ac1f4818119fa13660c98e3487d338340338028830302046b5808703010c06096812f0601020604383e919fa13641ce8e8d00c6020226cc7391c1a027c1d6847d08d6021c1ca829305020a240eb8e3503fe078c26c8b4c8fbf0dcc1958c268e730fa467e808700c202021f4c09f075a021c03980ce809b013423e846b0e720e542f0829305020a2401481d70012012c067873b00c2018c26081ff07d234846aa8e291c6a38943ef8375073a1f4c613832b1c410fa623e846b072a0fa47508d311ac6380c0dd81e315360634a2e905d03110fa6a3083e91ad63834746807d03c60e7437b84d9811e2a721f4c37503762afc1078a9a809b01340588028809b1ce414982810302075c026418180ba0202026c04d0faa1ce4014807100120fa4690818128a24524a3143e980e200a400487fb07d251ac8a484d887d338d40de83e88ff701c40148009030237cc0c783e99ba6452437a418180e20fa426c404d8e720a4c1408aef009a075c30b800900ba01a48a4807119921fec45a81811c691fee3fd8d20916b0dd445a9451037a374a45ac47d0c2e0a0414981d708d60e541f48adf116a38e2664c2810526075c0268009030238a2577c12f02562ba603380b895a3157495780fa91770a2496e48b59c520e6c71248b39c72064c70847398e7204ac1e88158912321ac442c39f073a3a42440c76105c121ae23e847308d611e46b18d6f0736357a39cc47308d61dac39c88038cea186a39cc5e105260a24306860b0052012c39c80cf0e76018403184c103fe1f7ca2b91d910020e261c48dfd032a3a1a400cd67032a35421c4c8011d3a0e741c44801832a1ffc7014389871236540738b5a8fff0cd440147df9c6235547148df31c4a0e7419a88008ed7135c39dc12b02b11ce6014860b00ba019c03886f58dea37cc0cf8e088deb064c0cb8e308dd32d2c5f6820f02fe37ca31fc6730d3513660148009032606640cf8de31c1234dc75f905d00ce01bc4428d6715d23a1a1f4c0710052002423e829308e60a242358479033206048a4806700de033c6a78ddf0c1e37ac10281e707462a72038c4d9005201c4666806700ca339433583e889bf005c00c854525c513660148071199a019c66e84d919c10fa666a8cdd04b23422038cce1005201c4676806f19ba1364670802900e233b4037806d0526339466a8009050206040e88675221233d408d8cd083034524a2d40e186da1be2038c07119c203840f38d0103ba4faa070c3e9030233d466484df19d200c407044df99c200a40048293050233140eb905d1d963362070cce11992060467a80e10526) (q (ReplayFast.packedGroup 6 0xae4a014e9d89364bec2c986ae9d2f05fc8304e918d722de2746c71312e710ac092496f92de25cc0124e87849214ac1264e83961a1ad45874e7f834a39b270cc4ad087e386273dc24b0a4e358a090c7130856048273ac03901dd070e6ca81c29ce312f40a74e6d8b7e350a407c70d101d399616b82e69cbf0b341678a8e9cbb172c3544e598e121cac0e047fb895a1fea37ec6fd025139462478e509c8b039c60547a99c8a44743d48f3e9c8b39140cb819d2201395e21581289ca7123c1508e5181ce04d2726c05d00c207fa11ec28d047a074a357c687263a4bac25f854d0d5d39269e182e684771a1c15b823b03a611ac121869e9c8b3c540c88f249c830c347ff804303a138f627b84fd0ba938e6008802301dd191e15b86470b4e1a6271ac5a10c2938c60cf819322e1384670887129c530abc9464e258abe19f2710c3df0caa18f46b34e1987ae1fea70ac32f1ec938462158126901f203c3494e0d851a0742704d3211b9d381e2df8c969c071a447a94dfd855e4e9c9464df98e961c0a6f9c17f1e4d37be9f593910d5137ae10281ff0aa24eea6f3d1c9238a178c8e34de38e961bea6a7c2db1a9d378616c928e9a0316746804ddf887e4a526edc10104bd376625993089ba74e448a0818300d610ca6e7c1050c9e0982033c4bf05ba019a6e5c28d04a1162e15c8dc48b1316843e944db8b16136c2c44dc78a9a19826a7c5d30ba2353a6bac5a303a91b3e97585c70d9d1abe94b80f680cf019c6ba86ae9b8b167c97d4dc182fe2dea6ddc1651aa136de0d382db0b9e1bb469d8555255136ce1bc91dc9b5f118c9fe4dab850a09226d3c68d03560a626d2c2b702de19141254da1820e12b4170928b028107ae13b81eb04b908960968225251d02de0f7827704c902d605b80b49b3350ac6cac72b0e11360604f838a9aff188418041d9856e16740b781d88b0f4aec2c34d7d89624c223dfc56d03a5019e0c587bf00ce0e2a6bcc4e926e935d63ea87bf00d6053a69bc28d04fe0a4c69b4d6b851a09fc12540b5816a00926b3c2270c5d0c061808ccc9ac7092c126804502ed356644988970a0927564ea89d90a09352e6a58d590a09357e2bf8ae49ab7089c31e86fe9ab31afc4ea4d558cb24bca6a8c2250049353e15b928f2546089c2824d4b8d7e27626a1d307059a505269fc5cf0c3534ee1008d31040934de9518fb3053134d602091489a63019c9764d2d844e0a62682cd0504a134a614c92a30356141211dc2b7047534960b781d48037006c0894d21834e0adc025929303a1347613b81f09a334c7410e92ea9a2f05b40ea423b83a608ec14c4d0d8b6e1abe25f82dd0d5d34262e985048fbf1c643ef4d05851a0762680c2b702de33f60d381d28b9317242e6850499f30b249e8456586563fea22bc3510ac90d9e22b836699e30aaca254ce5854a501a3f2c4a10fc9145e299851691230eb44484ce1876250fa09fc4ad027d337615393ce8d0b01949c2456b8d0a15aa66cc2ab15351f4e15c87d28e770abc39d4cd58a9249f2668c347269d333601990b6999314840bc47f985e61fe23dcc0590f71331e1d185e90a7a079c2b385c4969b012482e4aef856a507256fc2d726064e643554a9b89265132499c49326c2513245acfff0eb60742459c48d01ce0abc09a4885892e0f2c26b48018b9e4baa3fdd30102811fde256810302811f9621d92948fbf0d6424584608fa7190c34c476b856e4f34125473b892a04da39cc28704f61cde2d181d68deb16a497d46ed85b6173c35446e989621aac35382bd0b6e4f5c0a146d78cae4d9a367c2dd097e4bac35585cb26cd0e2e16e93b284c70e0c1c5847e84c3098c1388260807f00fc9af92788acb1434409934e8a2f14248aa41818a960602289cff72012063c76f44df80124b92203c3a31cfd0fa61d185f316c10a3e05e80288113043421840718a1a0c0a025c081005f012c01780710a4e01340148009051e05e412086f500d602240cf8d9502323702044c04b005e1bd4038804d005201ac1f4407180e202247184071833e331a017c04b005e01c46708cf9009a514a1f4c04b1b5638c40ce8dd30a4e013401480091a8604646bf428f9ca6067c70e404b880e0134017807109be0a3c025866907d1137e335828f880e0134014802f00e20a3c72081931cba386426f854b0d9d012e0178407009a01c4014806b00da019428b84df00f222cc014804b0a26064c6908d5503da01f49c18e248a2751fc6f9428f88e60a2414785450d5e101c28d804d005200240bc802f00e2152c28b854511660a4c14482010a9219d413393f71cd21a8c374428f880e013401480092292146c0bc801902be0a3c23c85650486144a367c2930512019c10281848acb146c203804d005200240bc8019005e01c40af829305120a3c23c851700ce0614102856d0a0a18f431745179bee064c70e45138c5e14142c88824809b01040264407805e15a42a58513261600bc6728cd508e60a2423584790cea19ac2188cf51a121aac20388250c22182c67884d71a0213243518cb48a2700bc2b4854b08e611e42898dd328fa4c2c6d286750cd610c46f08def080e20946f0847308d618440c484d7069a1324624451383323874289851705260a249c893e725a5145e14484730a264b7471c930b1b56056c2a581610a360a3c23c8e41271e) (ReplayFast.packedGroup 6 0x54560cd818d230d544ea6194c6aa2352ac3e154a9888611342248c3ea31b536ca5e91619eb20d047bf501584964584124500da31a403481881e5202946368c694a922cd543e1558136a9cf0aaca73550d81320c3aa85c9a7129a10ec4a255098026002404e49a78882111c4d355079e76063c8b25505a2da064c7a25503894a129c2508a88aa0314a418654ff85861fdaa7ec06d258d53ee2ab8504a9f34da421654f79e8a0cbc7a354f5a35a0cc48db54f3a3c20cc48f6452f8c8a14ba682cd05061514be0b7852ea9e3536ca6ecf5929ba3dfaa68d4d11efe065479654ef9e7e3cdc1978f38a9db0aac09a469f85721a7aa75c28504f6092a06bc0d701dd53a60c681991e5553860af94e0a963065c6fa4e1fa962387aa73c2af159553961a49212a963339c0cf8e549c6338c4a5854e3854204daa6dd4db243e0cc491f54e182c6074aa6fd4db1eb253761978f66a9b70cf41a49206a9b3149c2d954d7889230a27efc1b9036e3f7aa6acfff06124bdc294824ea9a71474290824aa9a3064c0cf918aa99f121c2418c0ea99b11242218c089a0b0124682423d856e08f2a65c485090625aaa64c2ab042a24caa63d11b22ce063c79e4e319c62531c0ca8f26a98f38c47a654c581de3fda29ac4ed0a69530ea618f2d031a3c7aa61c1990326442aa60c099004952fe27884ff0b654c9e29393268e3b13a438e4d29856e34a26d9cdb323f152f69199255067a3dcaa5dc20f0f5152e62928308a94f0a1413d8250a947528ca5354b78e1e0502897d12f296e06440ce8f26a96f3c5c0cb9102a25f44bc8b8818f1e9952d6a5a94b70322067479654b79e3e065c88554b5a2ae3dfc0c7918a9a0b0adc02180471a0952ce146827f04a152c68b18f35032e467aa57d2c709ea0f92a56c487090a2fe2a55d289261135469518d51053146360f381e3231952a60f691c8a94f285c1048a009f833f040de911aa94b0afc12e54a3841e08544fe54a1a1963cf408c9074a93f467479a811f20d95276250840c8037004c00d549ba6ce52669a9935ea91b0b34a464e9d85ba3a7272cc08f0b02396466c549784f61aaa54dc08f0b022a6aa4ac17f21753fee16687f683e308240f8462b825618ac0a74d1d9bb21c5439885bd042205fc68e8ffa83e306940f8549382d2085c8275491969a504c2da8392a7cf11ac9f3804aa8e3088407293211ff6063ca38534f81d64d3c9b3532184420a9c0728dd9264208ca7fdc2d102023feaa47c6310d353fee7fd8dd8a91b4a243a58757027a07a412d545984425162a45c169171d376e1648ddaa55b146c956462b8c560a62a44c2dd290f081c08954858bee3dda80cc2bf26f53c0e31980eb1e053fe60bc801509da08aa770cff92032067477054838b4e190434c4e9d82561a249518e9c8c5703643155481978610fc5e5462b8c5608aaa3fc22125330b2494c53b382024ecaa3ec6310d2d4b3e03592ce9d9f0b2c76754798c624c4aa3bc16916154e7e9cf94130d3151d600a80f2a8e30b2c2598101024304840a0546f84424c4aa35c29d046d45560749154a8af18c421c946aa5574aaca2b546b8c9619daa34c65507be10b2a31cf3d1e7e0ce479c54618caa196ca00545f83be096aa2ec2fb23b918a62a98628a8b703a4a194ddb8e261d3c6ed5459834a0a9413c4ddb8442376aa2bc2a90d254cf627a933ca2ab1c44394c741046d08be3948279045e06fa6afd1550afa357a8aad15516153b0e15d8ec2a8a70aec14c545183d21d5aa27c1d10ada513629385aaa6270a9c98993668d5f0b74344812b25461abc95f544ba6a63372357c5950d5d512604381d0a87f0a9c39f87470eae1b8422c8cdca6eb337416382210e154ac615380e5269e3372316c2a726ce4ac49ba43e18c5a0f84115542b8b424c0434c43e387c618ba767c4ab1d9d07ae0f586a4a83b15e43188692846b088411a46f585761bd2a0dd29d26cd402680489dca62703ac98954158b762d7aa04c59f0d2d501e35c8c7aa79f126c9e753ef895a32d29f3c57928314f4615a869aa79f16949e6c6410d2d401624d92fb0d36164c2d29004a797152428253c58d722f5a6cacb351d222df254dd4091b2a2a6a9e1c2210e162a6a9d9c2c90e964a2412d813d02fa027c0ff497392e61c1a0d9c1b30ead1c063808746a74f0b0c17053858a4e4e129ccc1a725424e3e0e9938b808233229c2c03b02f107de0728dfc83e707dc13981f2a70714840ea537b8ec64a7a9bac0eb28354dbe2a58d308ec71d8c1705367854e123c0758134a6bf0b243fb53518cae158a858c04921614d3e383874304654a6608384ad04be4fbc0a0423585c24a6411a53218e861c4a989d2b1046d203e24a82af101e1cea980c1d703a64bce020915ca5c74d4c66c52d5853e06fa684c5d11a114b0e79d86031e7d4aee00480eea55f4c347fb5295849a0114125529389660b440a0528d93ce27642dd8992a4fb1c343da5279807a0e4a8eccff7007609228afcd070d2233fa8aac58318ed441615f82e0a16f04140808a82a0bb05f407c825aa013246c35a89e29ffb247c35a89e69ff74fbc12d4ff784923a1c0bb4ff390aa37644f34fb3a54a05da76fc5270b593b3e32786a49d971a349a84ebf9e6a04648634ebb89e616b275aceab00d607fa757c2b1259534b63458d2c9d5708140ed81fe9d43))))) (q (q (q (ReplayFast.packedGroup 6 0x4b2a899c2c3053a0884170948d0ebd44c607389731ca1449e1e785a30c3139fe0518e7e9a9f1a246a7505b85721264a014fb585ae1aaa72cc1011c073a349844ad38a324ada3ddc24325e51ebe15b928f1b4e17623b5c05f265d10063d78416817f0de4018947b0f7500fe331866b0a36147c05f866923fa00fc8ff834708020cb42a3876b22a247ba3b5c691073247ca200ce031e9d097618a8c04817f449c200803f04ba2b4c28f851b0a4219ac331866920b6085c1088acb16721dac0ea81a72732026c13d8bf9077a02fc06485ff23f102fe7da8e59017e44b699c81fea24f00fc12e851f0cd619a410d905ba872465c8ce832d073246627dad1f523ba0d1c7a44f53877a517272cce591ea6477c1988f4a9ea7472c6af4e59a3d6476c1a38f4682d700d40b54401807e0974569851f0a361584290866b0cc619a43e99447279e1a5c24c8401043639647a986c3224e2eb417d8581235d3d4e7a986c317853d4e0b491310b021b0c6344e599cb21b0c57d4e599cb21b0c5724e5985f60ef41e991dc880310045618ac7157e111c17d91de8803085c2008b8b17e205a472c4401880216045c38bf502d20f041e981888803100417d8b8717ea05a422391588803488489e8447291500fe12e8ad30a3614842008f5317d61f4ca2393cf170a2f8c55e8bdf01d605a4047858120b600fc7da4f538cd2198c33585210a36147c12e84011ea61b0c89694470d2e12646208ad7224f05a4893512d843644b435c8c5aa25b0afc14e864b0cb23134082937a9ea71ae43618c2d225a086c7a9512d9746138c5cf4f538cb21f4c6298f531899449e899912707d644b27a9c2bf05420b843af928929fe054c52d4c2d98b61f4c5d2440184ba2b4c290866b0cc6100435f8b850c961af43588be717da19645f2822102a64a6451e4401849e037c35f86b117da19645f284010d7a054c5f34401947a0b2408384ad2a510dae35a8c5884bb3d4c331866b0a36147c33485210ac22b4ca3b8c2d23fe47f412e864b17d2310ca9f86b518a254f48fe82bf07ae1234151824f01be0fac900836b2a5e30ba1b5c6810b060dac1bc8ad902723694381821f0e961be4200825ea3cb1d841f6c21505c109761f6856104ba55145d043ed8ac20974aa18ba084bb19a4331866b0a42158428d851f15a651dc616864b05523d4c5f491fd188618cc8f2913307da1ad462c953d0cb20afc11082370e7e1d2c94f825d080a063c8f993b728353d4e331866b0a3e3d4caa2c6690cc619ac28d85210ac2147c5699477185a47f42a3869123c60cb41a391ef22a23d3aaa1c51f0cd6198c7a9d1e50cd2198c335851b0a42158428f8ad328ee30b48fe832d068e198c335854723e645447a951ffa3ca1a448f151fda3fe47f2a3bc7d3288e4f3c34b849928ee306c5fb8b9115922fa460682fb02d2111c89c5477a8ee2e846218ad9185e03ac0b4808f20a200fc7d6553b8d762f6aa3bc2bf2a865514a9d9477088e2f12aa2d133224e0fac57e94c918d5550e8ef912d2a8605a457e82fb15cd550e5e282fb175d51dea3b8bd2aa7705a4a3b844715f930b628f851b0ac219ac3348c2ca8373d141f58f529f9b506c1704c2d98ae01e46168f4b23be47f47e6953b18f93f361b8837923ea03247e64c2d889632b2569c51f0a361584290866b0cc619a45698c2caa833cdc1968f389abf3d141968f46985b54ac7248c2d18ae2b6c10b9531174605a48894c2d985a55046af80cd02ae3924a95953b2a62550c1e091bd0bfe495aaa1cb0d17aa31e40b483bd03115506a9581571f4711342258ca8985b54ac656952b02ae32f42238c2d1abf01e47a54c2daa56055c65e84472a5639245889531018e54ec5ec80f118fa03a40478fa295a719a4331866b0a42158428d851f15a630b46af9540aa7f10ec359953c9abf47fc724954302ae357c223953eaa8747fca97844908963142aa0cc2d15a6147c28d85610a4219ac331866923fe392486e8c432a5e1134653553f985e160c56c553d98b2196462551cb868e0cec8ed50dd95fa160c6354c2d95a6147c28d85610a4219ac33490dd185a055c06680c723fa478c8fc8fcf09920dcc63b51739e9e44c40c79172a1bb54ec616cf4f234206648984ad38a3e146c290866b239630b456990dd1e9e54ee06680c707252b4e61691cb0a3e146c29086690afe54e4a97953b15ae1124569553b889a112c57d4c2d8a361584290866b185a055c35e8e491abd4ade95b8306985b472c28f851b0a4219ac86e8f4f019a055c06386bd185a18248fc4c2da3823f148d78373067e30b286ed131031e45cc9b4811d21b9472e3318669239654ea8ffc69123fd54ee28d866b0cd247f28e5c5ff0d22472a95dc015257539261598e48aa73026c0ea55379f021a447c25535826654ce3ca84caaa630ac4a7582e6aa5f0f34a96c497267e135aa95c2b50d31170e29d85c2aa5338a49a98140aa4f33749a987f6aa4b0ad46e2552385b61aa2a90c1690311547e2a483209fd7164c7f5551d81464f5a736c0a31cd9546e1538134a9eb53d41a4833d234d49ee0c2818309d249eaa73c17302ea002427492ec8fff015c3ff54838542539aa23c2bb29050f8e1539446845308a41f140ad8526012c2bc828103ad019603280ac92670aac4995519889a11245f15517a9a2471479e819722cd) (ReplayFast.packedGroup 6 0x14342f0854107e215743eb877719a60bfe80383ff2329000623b850d0bc211c426c86730a820bac0378001008a0bfc6838cd3060b204c66642ff8ee64d62000c06f09d2149c93a80011a0e065c70b40018a1a18842ae87d9257a1fcc9bd830505fe18d40008cfe88ef0a4423884d90ce615040378ec719f611dc3b9c76d0eee401c1ff83d108a111de0378ccd2806365a238c4710c9611dc189843723291cde99d87b881ab107c2f082911d6611a406a862999ee067c717446988d20a4472a44699c8e107c2f08541052201bc286855d0fae1ddc70f87b909b236c206ac03b1cd614342a0806f25f23ae42ae87d90fae4af43bb93cb0f72364c06a8dbe883f11a4148841f1d663b1471982911cde18a476082910bfe01bc3438e550ce6315c3488ec68c5301bc3468687009a149c2d58edf1a720d940d880310e6e0c0c3b886290dd6382c43f87d51ad11cde28a8ec70ce63952314ce3300de1db43bb87b90326370c26c8cfa883f11a42a0806f0d1a1a1c3148e770a1a1cdc766804d0a4e16ac6a08e3b06ca00c4302841e8e6f14342a0806f0bee15743eb87770f72372426c8d03033e38ea390cd6d1ce6015c2868fa48c531504037868d0d12176c2ea85510c521f5c3908dfb0a1a15743028df48e430a541458195032e338c06181fe8c5301bc3bb87b90c5206540cb8ce309b236b2314cda909b2337c0cf8df489b300ec9984045808a43fa234c46900de1a2435185eb18b111ee01d939488d30a4403786890d4638cc2f98c58883f204c1814291818a0a421f7c3ef0b7e170462c43ef987a16f461c42918196148414b828b052a081403782911a46350468781e707462cfa148c521052e0a2c14a8205052201bc346847b0d160a0c238846908ee057c20f81d722920044004850528ca14c41f78e3b1ade39dc39e8ecc883f148414b806f0c221c849c9853107de38ec0c98e1287df107c6fa8d5700fa07b41f7441f9fde064c6a94291819a0a443088ce30a4201bc14a828b0d0e1a2414b93931a06337c10081e516962d1c3588b4885230c941488cfe864b4ccc14a8283083d0a4667585110522341c67585210d1a1a2c343815f064a342c2a386690a0a33dc8af83eb13710c966838ceb0a4201bc310832519a60114664822d0d12457c61682970d46340a192cd07199a0fc43b987ed22be18d2148c67119cd037634686870c2216aa037c32505223ffc314806f23fe037433a84d919cd18a619282911ffe01bc06e852123fe19a4947868d0d161a1c344815f19de398c1a18e81052e3a4c35186290a961414337872113f63a543488e8e8c530c941488fff00de33bc90081931c4d13661988e46852f1514962429181ba0c94037841d23fe19a4238847708fa135422884370cea0a449a3829685230374192806f083a47fc14186750cde0a44126938b052d11f623d8469072201341c74297852e4e4c9008e4b19ce0cc40c98e22852f11ec2348297169a0e443088396852f0a54141873681bb0a5c192806f1cf233ec745833701ba3a7a14bc06f064a4c6c23e833d065e0a5c675447d80de0c9498d8cef1d020d2406e8e62883f03240eb4325a74201bc066805f00c211f419291fd083e38046dc8e8b0cd2096474c441fa74201bc066847d23fa017c030805d00321a34345815f0c521484282855f083d11f606693a100de2d348e58fff05160a5402e806103fe017c141868927b6176c20f8e811ac238047138e93073e136220fc28b052a07fc34485db083e11f46d48dad1b7a35346e4839d09b317d40f18b6088fb11c4145829503fe1a242ed814f08ee11f47198d571bea38ec2a3843709b111f634485db08fa38146a98e13073a17d40f38b6088fb11c434485db0516053c23e8d651ae217d40f2839b16c111f634485db08e211dc0f18a1d1d8a3aa42a3839d086e11f250ec1e308e211dc1d18a1d16c2040c2fa8e4f16ba3a7c3358436883f0cd420f46299cde0cac74f4325864a18a4742832b1d3518a619f832d1d010c967318e67066639aa037c06f28ba0c920b9c295050605cc0bc852703ad01be03792f30c5239bc979815f0a5a15eca0d462980de067c0cb8629267237ea314c15f0a5a15ec6fa432582be01bc675852d0af6337c979912919f50a5e67980dd864a2d32037c2f30d1a11ec14b847108d2057ca3d834900de15ec31480dd00da018c66b8cdf04b2342a06ed47b0692057c037857b06820374a45ccdf2253065467140dd82be0bcc2bd829508f60a4423b803b02ee4cc499780dd004a4ffc04280c3083f38ac0ca8e0480df51ec1a28349225201b4037806319ae337c67b8259083e342aa3dd2f3287251de67d945d80c64e82979c15f0a424bcaa1cd3392837382c0c98e32883f1a2c3448553083d15ee346868b05e653ea000c57b00021f42a01c04501a94f2e1978ccca6f714341a49358864b012414a828306493316346829505161a242a7930503fe177a192c325198a075a979c68d0d160bcc9e552b786f20c0a20fc41f0cc14a3e6858e99066239f2900ccdf1c020cc46fd51ffa3fe33dc74283311cd547fe8ff8ceb0676398a8ffc32d068e33ba8fed1fd066a0d0473151fd9d020cbc73351f398a230e41d88c2ea3df381402d8e80a3971a34345815f05e214b42824e799d1639bc1988cfa8a1714342858e789f6306e47d8519984ce)) (q (ReplayFast.packedGroup 6 0x33cc97c8e4e80bb000c00084710002000c037847d0a4201741828ea91c5601346998fef1aca4dbc00180011d5a11f4290805d060a3aa4715805100de0a541458e050402079472791091b1e0fc45a0405d8a42000c0288001062601bc34682950d160a2c0af8ea3062e3aa429e856700ba14142a3854b1d6238148f783191a6638ac10081e5032633cc72780bb25f244246b28ead1b1e0e8c21a431982ba144417582ff0eda1ddc36693450c423a6c3378eac80bb000c0008ea30022452414a828300b90c5e00180011d46148434682950d160a0c0af85450a0a00448a4805d83ae393c001805100021a1c88487bb1b1e3ab41f8804f8d2226e2001c051000211f4037868d0d16057c001805d0a421514282801122920c1414a828303ae013c1b88938809f38dc02787d51c1e064c05d8cfe809f013c6b643058d1a1a1c30585aa80bb0144182837106e60174760804d1a7101760018051060a0dcc346868b0d0e1a242b2805d009a149c69184771a1e4c7c3ff839d062d01760018051060a0dcc2b2853706e20c642f0806f00ba0e743904319800211f41488ec10aca0f22182c00108fa01bc18c8291060a3b0426c8e32860b000423e83190522000c037829505061a241e48565010e075c182803b1f650c161e3830487931a3414a828b0d1217542ed855103fd0c66001805100de17841e48469009a34e422b85651a1d017629b806f1ada01746ab8551033e333c3fe92751ae6353418c87b88acb1f5423b85651bea067c05d8cde8acb065c0ca80bb19c511de69181951a3d115e2868537267611da1e4c0010c3a01442f081a10062000c03785270bf238cc1e48d690faa382a1e4c051000211f403786870d12064c67d8e5525f2011422b8ec71b2e0c0c1f8877118de31b43ce86b30791068602b839d0ac901766b48d57032a354a001c051000211f4037868d0d0e057c00185ed0bc20174766804d0a4e16cc6a0837303423b142fcc5370a1a2b420d0c68b1272157ca00405d80060144037851106e20174681802b06064af43ec81a11c76064c72d8e1322124c2c6cf81191b91068676285370341017602883710af217b4001800108fa185c037829505064ccc613839d00ba35c22f6c0030002014423e806f05223b341b88e3b09b3180461743c78bf230ba02ec0bb03ad000e000847d00a201741cd800300de0c6c1488ec10bda30e2148c68d0d0e5132001c00108fa014402e839b00de1a34345868702be17841e385270b66000c49f9400800701441cd804d000211f434686870a4e16cc0d8800300de13641b98d23033e06546938ccb1a3e011497c803b0aaa0a446a281791a8e142e1168d7e89b30e6c000847d00de309a001c0031a710f1e000847d00a2184c02ec39b00de1a34345815f0a421364290839b0d1a1a1c2a5855f0b560c6c14a828b0402017218dc3710bce318202ece0f1c6e17d40f28b6080a3000423e806f0d1a1a2c343868902be399c02e8e6f0a42014473985ab0c1639dc1cd893f0a0a151c3148e7c80a3017473780011cce1a3434480510bc2179ca368e7680a3000473386351cee0e6c31a8e770a7a00041e38e6708fa01bc613850b06ea1fbc695877d063601443034635878e15e402e8e6f0a421a3414a868b0506057c2a28505002205dc0eb87d51bf6388c0c98607817633aa285c05d1cde1484037815f1c46142c29885450a9639dc6fd856726b5142e346868b09b324fc28243c780ba39bc29080011cce01bc0af8d5d073a13643bd83c71c451366346868b0e3e4d8c6fd8e77127e4c7a1e3c39d0d1a1a2c34386890f3a1fac1e38cc71cee15142828317933a1acc4cf405d8002399c037853700ba357423b877d0fb6388c037819f0c0e391c67592f90a16157202ec4d90a6e0004733806f1c46067c0ca86071c8e33ac6fd805d25f24b4c2858e7d0aba1f5c3bb83170f720ffc3e48db48c531a8c61e44d98002399c1cd839d1cee35743ea8dfb032a388a23bc057073a4b5a238c6711c9d11a6000861c88af143428a8ec685ff00c495b429186e20dcc6cd804d1a2900060008291019a0bfc67d8457048e047c6cb445785220bfc73780cd19f600047638cd10eda1ddc9b2811d1d92370c9b4941a85ff033417f8ceb033e388a17fc291019a1a2c3438e1f05fe107e29582430c910bfe1488001019a14dc70f850d00de1a2c17f8527008a107c6838ce319a60fac0ca8ccd128a337c95e8e2d0fb242cc681441f8d0e1a240cf8e3f07d6115c62286b1188d0bfe00080cd00de0bfc683819f1c7d0bfe17f830599fe067c71b42ff8d0e0fac3488c448003033400082911c3d035695c84ca8003000406a867305fe19b476842ff81aa19cc000829100de0bfc7648e7d0a6e142c20f855d0fb24af49e58da328060c1220fc6051c850c166e680cd1a160c1408c8da2860b090407842ff8cda035600082911d663af429b80d50cce3ae47358eb30a1a01bc17f8d93199a4af43ec855d0c0a38ba17fceb300de1a1c02285271d6e17dc3488c5681ab3acc3148e6b00de00ec97c8eb901aa364c997824128e903562f0850d06090006234841f0bc21504148806f01aa19cc0008e6f0a1615743eb87770f7236d426c82ff19d50006339854100de11c426c84770a1a0004a0186351a0e1fcc3eb87770ee51fce2f0806f0ab91dce2a082fe8c6b) (q (ReplayFast.packedGroup 6 0x278423b82410a2e184430795371f06198c3518f868abb0bcc1788f55068a3da4308860f1ed63db434886a31ede198c7b845338a66157417986b308ee09042268f670a2e183c7c180c5133e0e8c773455d8aba0b5c22684770482145c308860f2a6e198c354455d85e61acc3608931064a24642208f670a6f0c54485453388ee090422683cf048211dc28b86111f020bc47ac897d06f2032c76b446985664b2a120c24108d100d601a8ad28a2f0bcc17894dc8a170c544c9447d88fa1adc35989ec88fb27cc35e89fa88ef11dc17882f309de13dc28b447788ee115c17882f323fe13f427b82f505ee0cb423e85330a16126c21e847f097614342ea8447251a3db2285c2f30a1611dc19683451ed2198c22b8445089a13f427b84ef05e6140417b89d51386278421686b10976279a299c24108ae0f4a298c6b71261142e17882f309ee13bc2858517a9be158c7bf450d936626b435b89be8a170bcc23b832d1ede11dc1f584570a1510f64d389c3087a26b2285c44d1359142603e914a88ef0bc427784f71eb20bcc7aa83390ac63d6a192c4bb0649115e17882f323fe115c1208477065a0cec67483c889c33d5426cc3451ed111f617982f11cd233b223bc45704820bc417991ff08ee33b41e4447788ae090417882f323fe39a41e4445785e20bcc8ff8457079211a2238c997133e1ae448543c985ea0bdc1e4446985e60bc42348f591ece0cac7b9446985e60bc423483370686481a234c2f305e2484c198923288af0bcc1788e6919e910d624b94408793134c267847e8483090417982f10791107e1a48e1487930f1c7aa83331ead0f1e19f832d1ec909061a3824087870ac48cc432585e60bdc1e1431b8f1a0dea18cc7070f4a0fd218bc4a309422632183c30712ca0efc4cb430787620ee44bb430589a20c0e34484b7252d0bfe984883a852354148cb424185e60bc41a6833b2409060625b888482e70fc418340fb819a031c06ecfdb031206dc8de40bf89d213cc2d740bba9ea53ba038c3bf0772309a037c3bb07820ed4630405d931e214405188bc80a34afc24c8158809f12649e84001883a0002002c005169900ae1ce839b1ae1001604d8ffe80070eb430e400180024ce4002800125e601c4a0d40018002000c74581730009000e00280011cc600ac00183ad08fa01bc0af8521009e3a3c288837106061dc43f1805d036202ec0288e928177179c9b6405d8002398c001804f1d1e0dc4002802b00de1444181876d0a420ba4346868b02be4d048a480110a0a090474a82431c95001600183ad08fa000403782950506057c002852125e6398c6779333009e3a3c0eb837100a23a4c61380bb00c90146346868b0a8a24e4282404f80024bcc731852100060eb423e806f0d1a1a2c344815f009a0c146978e9306e624e428285470f823a62002c001009e33bc0008e8b1c4e0bfc000806f0006398c74580051d1e389c0288d2f075a11f402e8e930c2e02ec18d8065873e358202ec00100063a2c00283ad0faa18741e440518a1a02fc39e82ff1d261f546b040058002398c2868003075a11f4037804d052200146978e270bc206c4018837301f61dc495e86eb0fb221fc6b082ff0faa3a4c299855c809f517467d93392915000e0008051000615e402e804f00ca033467d4065a5e60c94677404f80ba0144001800100de1a34345868702be01947318e8b05d2144429080dd221206046c58e95199a0fc43b68241009e1412120c5310a8a151c2a58e931d3238042b3862102ba1b3206ec0011c95019602e92f32871017602e805101ba090406680651a05090600080cd19dd03760008173267201c60cf94b080bb014402e8071019a03720c0c68b0d0e107a06ecce3267252c2038c0011c4d0176028805d28ba014402e819f032a4ce466f405d8002000c03785091cc602fc697819f019233ba001c00100de01747318e8f0a4e389c06e8e8b030233bc01d8179045a01c474985ef1c964be41208e950006362a038c18119de4c9c0d8804d1a5e00c406e8e8b1c4e01bc306829106ca01c43b886eb10fe35843ea82ff832a38020c0c0dd1d1605ce0cf8e2681bb149c06e86111c4e01bc14a828b03020a5c7008e9304020794a33405d82be4bcc02e8ec10a4e15ec7198e0b032651da032d3391989017699c805d1bea065c0668ce280bb06540cf80cd19bd01460008e8100a24ce4702405180023a049798e9f032a38aa002c68d0d0e5362001c50d199a0c0495e84e11f510006037800100a2000c02e8e9f0a6e143418b8ead00ca3a8c00281731a6616d472782411b1e4f2c95e87d91c5617ec2ae4173800211f4028800300ba3a7c18b8ead00ca0014751853700de05cc9bc82411c9d05ce28682ff257a1f641bc8ead0d0e363c1f88ae118da15fc2ae406580de01342938e2b033e06546798e4f1c0a00ec3fe804502e63ac42858d8e800b06c402880010006017474f850d00de3a8c18c8ea90ace178c0028d3306f2161c17f400580060004751805d1d3e0c6475485e30ace014418b8ead0a1a14dc175806f02be01047158617033e06546798e050ffa3ac431085170fb21f5c95e87d10eee3334002881f063a1ee49b18d8f07fe36f40328d648633000c0008ea300a2017474f850d0a6e01bc715819f032a17ec6798e050ffa154475892750e6e36f218bce2b033e) (ReplayFast.packedGroup 6 0x1eca8594b498db54cc9b345378a6e2462569c689252e0a2414086ab0cca1a6a29bc53711fd23b617982f111da50ec197893f867a3d5a476c2f305e2481420f9234862f0c5c4768ad3048231b44a882a1127d2b4e4768ad2998b0b7c0ac494d9ca2039c37e493faa1612244a6893f128a24e425083b109961f14382813726ce1cdc2c488d298db0904360895a985b0c541d24c27a9fe27323f3c2db0fcd2cfe15088978892132c3ca8e50864b128c4d64317862e13041928897048223b42284a1d85ba081a44bc3cf09fa13bc47f89391cca0acc15a80cb10fa16cc9bb895a864b0c5c26084f709de008c00c8011112e090419288ff2a160334133811301ea05e497694c32941225e3368451263a225a18bca1d05ae081c18b84c1167e099c228801109de05e427b801925da01eca8594c323792cfe50e82d7040e0c5c26084512a1647d2568c6630c39287618b890b143a20d416e8207123223fc18a82dd040e246417980230032522408290e8943b1a2c50e813b1216128c18b8439112e246456884ca95a713042284ad18f864a249af4a1d890e121449589511209279e387930693c3121c242897c908b128c253884493b303a472c49ad89961e541f1470f8e1e132a4c6c2cd2a4d0c5e4d689d913c20b5c1038317131a110c0728e5902a221124f0c4a3076a0f8c381928902a20bfa4d6c9ad13b3242c1da88fe9387041489849ad934e23741da88d2934f0ac44b7c2d712ed25964b78965076a24e24c9c2b112ed263e0b48221256125de13382e692df0eec1d8893e923f0394092468d8d1a2412460d30706b2028c1d893d68e4336ac17345018576168434c43eb85764f720bdc72102f6247c15080110046007c00c83eb0a0225444b78493026a1c1c21588c1135925ae0b48215222525461e78473893611ca1fbd36727ca0fda460c72112a2213e2258079025114061f5817b123e213c4f082a30e4238a43828ffd0ec20b8427e84f709de140410a820f1ab236dc46048ed840e0b7444b47738ee653cc7a6489785e6008c00c82f709761964086843690ab53fc0818e8c909f0b0416282c31182279c4008854903f082c409c1a50fc7028c6a147c1876650121f5c02300221f0407783ea8f831f043ec817b123e276435f89e10046006400882f1003e3a844d6849b12de0f4c7a989508f8327640bd891f0d72279c0bd8721004600640ac82dd2912081c81d810513850fae28084ef09ee13f44ea817b123e086c39083eb20ee156c4a843eb8e420bc483786710cea41f483a83eb135905ee39084fd09ee13bc0118019002214043e087e3118205ec4ea80ed25a2084474b417b8f82008c00880ed0f8223b4110817a8fe71684a0c417b8fc623043e088ed054e1c8427b8019002205ec11992d102fe41840cc807b1de105ee3f188c10f8223b427780110e8e1b840bc817b058e068ca1f417b82f60acc3e088ed054e1c840e981d10b42021c4f08495027105ee3f187c109de00440bd8897118223b427b801925a21fbe0b4820902fe44023f5d4ab0e051f9e2e782048fc71f043ec87e313ce264c16988ed0e420bcc0118019040e270c0898151020a12a442a82211cb240fc20192988fc71f04476815128e221523efc1012a511f6e2d08cfc8fb3008c00880ec8f83099c1588023002203bc3e087d78eee0a1417347c18e422784714870325121f023e8c2d7040d1f26080903a8f8339940a88ff28f774c740ac47b98032004403d479d89620f5c3ef94fe8efb126c75047778c860ae41264773a9ee0cf41a491da8ee30bd417885a901364ad239ed29d02691cde49c808f10f91c8607389ac8e3f039c4b546eb8b0633c236dc0e72a691b361f881328d1b0ec4485468b848223fa239c2f505e250a2097c473025e135a1e4c2410792055c47f43c984821a2c00c812f09a60f24181868712c21ad44ad468b848224fc345895504821a344b082c50d6a256c24c905b09ae234c4a284b50972253441d848f2a4d1a3612084b7110a135c49c848109320d644ad89450d020c944a684a907ae1be438188b28d17090435f86b912b62584324c499276118d631a89770b06226231ac57d0afe220a314c19b031a462a303c4b5085d17e68dc9117037a3ef22f6c6b31255161e16993188483004400c807b048115ee8db8345234d159625a84d68abb03048144533920a0bec4884531a36a471419791aa88ef06dc7f3424185e6090427b853108ee006497685330662064c8c0453385e2064c8bc453188ee090417982f10a2f46ac19891b48a17142c49286bb13e5142e361853089c30404082884e88ef09041a3833b05e20bcc21e8019234e064c9a69174887b536c19d8351068e4822120c50b0d1e11dc2f0824109de008c00882f1087a3d6428b86110c1e1f4c7c08f3d1f0605e407a85110ace3c7c77e81b90b0a1f9c36d816b04623d2c3388f84887b0bcc17884e1087a19c46af44e185e60bc42708457865a0ce47ad443d88ae142c21e847704820bcc17882f70c221a5c231842d0cd6357a285c4770482115c17985330aba279c19289c30aca142c7b3456593860bcc17885650c1e264c18a84e08acb270c179802300320bc49758855022e041c786832d1e15157622b853313c20bc423b82410aca157419683391eb618443078f5d1ebe1a443518f610cc63d8a2b2c4570a66)))) (q (q (ReplayFast.packedGroup 6 0x18d420382410872132c3e2870508e61acc366463582ae05ec1ad850d062e184c1e78489075a1c7c26587c50e0a1e2431a887d110e220c4d6835910e622343e982fb27811c7e0ab868b02f518d61558cd90e3e04d2286c15702f613840ab850d02ae05ec244835b075a184c34584cb0f8a1c1472882ab11321adc451447d8556394221ac4e108f9108616887f685ff4f1c17f819b031a45c21c7c2d70d510d6e21a835b12aa055c0bd86b719d90d6e1ad843502ae05ec270838f093611f21c7c35b086a1cdc31a824109fa13bc17a82f1071e16b415a84208c6b18d4476473786b610d406382f505e20e444f683928c6b055c0bd83b50782265a21ac35b02ae05ec04084ef004600640089525086a090430d866f0cea05dc03d953100f203b47a483b5130e267478188dc8c27129444e443582ae05ec18b835b2a4a256a1adc15702f6259404084f709de0d6c21a86190ac510d60ab817b06b613f427785af0b6610d412084390912004415a81770cde19d4a9882e705aa211429b44358022007c04e83170102258439b8fe10d463f8c3358fca86b713f4277835b086a16ba1adc61301020bcc178923724ca485c92f832f086a0d6c8e046138c6a02042bc8613106a1ee447646358af2020430c857902ae05ec31a952b0cde33bc1208cd6906b21f449c858112a9131e0de81b7238111ce4c18cd9114510d6040861a880f256c0bd4065866a0d3c7aa402b80ca00ac75483a31ac9019604082f31d260194740430581020bcc448886b080e3a92055c18929d2541a040c4c701020c14055817b079610d42d184732906125c2bc804b060623341e48835125626e44318e510e064a242278c26906b0bc417a84970722021c1e4873b0e064a2441a893110d253fc22789d2906b0f2435a883505a21fdc2278918905f06640c6819b1e5d0c1618284c78156341a182c305120a131c48583af11fd131e055817b01020f441e482f305e2113c2634305815605ec1e48305119a20bc22788f90d061ad4431897d137227343ce899c91f3260c4e989bf10d227ec4cf86810f3921e61e484d1017a21e2466c0ab02a605ea43cc01900524a5c1418295108300040e8482f815605ec1e484cd09a2020400c8011003e1a1c9f69297013a00a2182c081015605ec25b83d107920c14144804b0d5615e4334861c8db7440c88981931e2d0bfe8b18191233d0bde1eb80e706ce1be2055c2ff05ee129405580810d7614cc0a882f7094a0bfc24486b30db6218c34587d7aa22132a36dc08101560bdc25282ff0d7614cc24482b51c721a2c29b82670fad1a2e21c82410892251229bc4cb0f861f14944870507c64c24417453389120c5c2f689050d1610e44d68911119a1b6c2c4808f10f1131e26385372409131e29988fe85ff0bdc35d80ab05e6008c00c82f10d1a0bfc71c871f12720544420810d020240f4195903e85ff0bdc05586bb0d1a0eec2638e3905fd131e0a8883a85ff0eec17b84c7094a008c00c82f102762514073810d05fe0404388903d0e0a0dcc09947d984ce190ca9842f785ee02ac0408317130633ac663861d062e00640088961048219bc3ec89fb00f601e467447d99306004400f87d30a02027447c87d9137e228c0478cfc99d7020418b80ab13060bdc305831719d533f60758fa099f747dc8ee832f23d133de8df91a9065e46ca675c019002225841dd807b11d9331e1d8899e913b128c4cf42f7810218341d6831705ee17b424487d3113a090421c8325094a1aec4d688cc864b267c19288f893c3112436d489d91fe1aec4b042f781020c5c27e84f70bbe2274040860d2832118c15a952b0c1e13dc27782f30032004417b92cb0fa6199c33992ed02f210b4663489d81020c5c4ad8241087218341d680ab09fa13dc2ef8cfd0d9a1acc4cf89830dd6228a366c9e112fa27ec44e84a52a663362055c081079e020418b84730156006400882f112b6090421c8ceb13f61294244807b00f223b42658f570c1619bc3e283931ef61c144dc80870d9933ae040831708e6256c12080ab0032004403d807911da182c3378ce99eee1a447bd495b92b61acc4b04ad3894a26b22f6c5ed13f61b0449845ed8d7617b2055c081062e02ac3598961076a267a055c3ad08e6256c1da899c81032b4c67b8e3d19d6004417a82f1003e33a467d8081013a0f340554cfb893233ec14092be95a733ac71e8cf709fa13bc2d689ed09c22b4c25b817a99cf055c66949ed89fa13bc67385ae872f128c26540818d1212dc26884fd09de16b417a82f1252e0e5c04086358c6a27b444e858112f9341e0ab817a9a07032c0e84cfd834e0acc06581d699f712641814cf79c7a334c71e8ceb09fa13dc2ec81a705b633dc05e81ff096e006496986aa99ef12dc34480190052134494b4a9b85562a6a67ac4a5094e21a2679c58119e133be1e4817b048233b6270896099d70f24674c17b09c238f2673c49b0b59335e35b895499a705ec270c4e105ba081c18b84e105ba12fc27e84f700460064089814f25d602cc2ec4cd181ca3962666cccd2611333e24489ac999b1c44665c70507c523c6150913089c314e416b899305ae0c5c0118019040e043c00880ed09ee4bb427048e7854e44c2270c4e1108a122466588f1105e239c46e930908860ee43874ccb81ca08849589039031a40da663c0190022) (q (ReplayFast.packedGroup 6 0x594010800f121603b40728d850532058483182a70442005c0ef81eb03d2043481d8101020a09644328919109507a615e816120c6360c16c82dd029a231c7f881e903c609e444041eb83d60b5416e892c83d7005c010810d2076040443282d71061077e0728021001e242c0768163122205946c28299057a0584831815f20a2360c153822103be07ac492862d1c521c0c94487571bb2211c0b0893120c507ae010800f121603b40728d8302be41440b0906302c624440b28d850532077c15e82a7044224ac318869b0902126466e8703251220443a587571bb207ac498c2d505b2053445481e91fe107ae15e816120c6005c010810d1062214481d82d3094a09640f5882692570a9c0728221046e4c4c39f890d25120b546ec8846924b005c010892705aa04343e4885e83bf0af415380e50442058c0af86b50d761ae40ef87030e7e1d7c66e813128d60b8424080870c6206dc34d81d11135077e35a82df057a0a9c072822125121d5c6ec89250e0e1c143a1876128d60b8431881df12561a6c24c815905b222f2495c85f05b2230a492c2a701ca33749b381310902124c0da89b5257e259c44485a3135d246632c908682ab055435988e8922305840af8df71bae063470e490b801e00840b2815f01de0922482c0e510e123fe25b942491f3129c25984b1192d15de2c688f925ba118c23792bf04fe15da47cc27b050e4afc233857691db0ecc9ef48dda1b2420c08c8f4891a7081434581fe878f10f48c683c7119b115c7aa48bb92e638a2451c4a7113b122422689ac88bf124c073830305f61c24383878d0f4a0df422f83f491331c443828e5290e721cc3814891835e3faa446c6570ba6548a32fc83b0d55197632f865d09f90736a1981cd0fed09060d381ff254209040e8488789761a9a441c6830f3921f616188799d1a0502439d289260d21ae25b84990d5620ec96e4869aa3a4c1a1fbc48f01d60fda431c1031c3107363d287128397072c0e6829890b71a6c231846b0d564a8c346409183760242422c2bb1d86511c95f859509f920ee2a692bf0ada03da41ac06925cd1fd62b6854f09f91fc62518a768f730f5c250840e8adf129ca5b84ca810715bc0418362802300446944771802236ea39bc0111aa11c8600894608e3f004480246d78022342205ac01101691b3e0088d4e8d9b004469b469d80221b3a346c0110dad1a2e0088e2c8c6b0044a0045c980221722309c01115bd17b600894448b1f0044a1e45378022163a299c01127fd143600887f48a17004498f450580221a7207bc01101ed13f60088504804b004401244f785621c82277c4bb0cb21a9a1cfc39f20620e74921439f87360e7c81244e1807a0c2a239cab1011e2ea2192c001064a375469181bd1c6d11c6000819b032a37421e4c19b031a382a1adc00119b606e467f432580020d6c1928de886b706e40db8d3c864b06ec68d4317831a066466f4305800237d46ea818f19c50c0e073813285eb0a3413f824885e71fc40c441c182d20702178c011012a5302147c21504362b9a015d4cd0055090600885271c5905ee006932880e3184434c406f80de01c4617417986ca0eec1d880711871020604081791fb60dc47e8417986ea0de49094081a4ae3f9c1b992208057302c21f8c1280471124580401f8f4a1e2a00cc0b305b24b22008c01102f6090400c831702f2242c35d899e803300440bd8241062e05e42f6801102f60904251817912a2008c12089510032118c008817b29960c5c35d8ea10d16260c1d88324803300440bd84a304820c5c00c8481003e254401586bb0d16260c1ad83b12a664a0a015c241003e2544008817b094605e4011c68d0a65007e008817902f6090418b85ec80330904008817b062e05e40ac812b252e1a1c2f640118482020427e84ef05ea0bc41e484d109aa13341818011252e1a1c00c801f017a186443c83910b65007e040802a803305e44858473133d00461e484d1099a0c0c26a8023002203bc12085e105e60064178801f08e20a3c182899f08e6261c073895127da35246c48d871b1a02740d08d1088e71ad44ce447180460044077817905e6244448580e709c236241cd8d8c8607020418142418102090423883c909a21334181c8bb060511c666982418046004423983c909a2135426680ef048211c41ad80e70d7226ca238c17905e6138427b92971b1211c46c644f782f20bcc6c78d8b08e30e6c23844e181021382120c023002203bc0bc80811222090407384e19b3a367c94b447382f2142c0bd443581ce53b2203c2d927590d6e07389be860f12dc353424182f2249449885bb121505e60ab817b09c20d6c0ab817b02f210d43b883070d6e09040a88cf5130621a424289bf08921f5a183c24102a205e40ab817b10b6129c1838ce713e626cc224870f1bb10c1e0ab848902f509060bc835b02ae05ec1838771086905e600c84f706b60acc20392d102ae05ec18b84ef002201ec23982e7050a14340bc858912b638c4120866f1c720932286c35b056611cc17382870102004400c807b224e13dc20392d102ae05ec0e880cb12ca02aa239c15102ae05ec18b826708e625844699471107511ce133808102a2055c0bd831719ea122412084390cea186c1d68536880f0d6c04084f705a6069c69d435b86b60eb40ab817b0a1a0c5c1e784890c26) (ReplayFast.packedGroup 6 0x79c8b245ad82c2058c16c892a8ad319b498e44718d66249a21ac6c30d7627ba1e4c6c10d7627da1adc68905ba4a8a192d04f1f3a06f483c415581ce05520f4c6bd124103d607a826703d209ec0a64305a34a431c12c916281eb07a416a80f505a6209c4108305105503d60f482d305ae03d447a889f118e0c160b0815f0fdd03d607a81e905a60c1443682d3114a1a0c16a80170042043408083250e224a4a192c221054a0af43a0827919ca0b8c863430586b60224382830511d24d9c4d443058e0a1a0c0f482bd060a0c94a2c88de864b120c21a41458b82028c0a240f583d20b4c16b82d5057a03d4192889b13ee23cc42f88c3034a1a0c152822104f20d6e3888dd8864b0c940f482d305ae0af4340835b094e0f2447a889f118e0aa40d2822104f21c4498443c98d660c921adc32503d20b5c16a86b310c90c9607a808903d20b4c16b82bd1126278c45e88e913ba069411082a90d061d5c38181b3892a337207ac631001e00740f4827b0d36126c04e8481004203d416982d705aa0af418281b311ea231c4bf89bb054a08840d293af011e03ac3818d130ead06ce010800f01ea06cc41588d5011e0a0ca8743178442069438541b3854a1a0c0d988b712ce06949e141b3854a1a0c0af8221062e22bc9b380eb011e1c0c7cd81b31f390c5e11082a50d0606943ab870326cd0c160f482d705aa227c438882111120b969b382838e064a246ec41e988e207a4343868901120a0c44d889f0d66224a141c1e902c2057c1418579064a031c182831706b6064c6e8428383d211c4044828305ca19ac1e486870d12057c2d689f713ba23cc35b86a302d215a44f445ad83d211c4044828305ca19ac1e486890b5a23d44f18487131d16b627f84f909e2140c0af86b30d621a8c47489d502d215a66f4860b1bd90a0e0f4828305cd11c60f4828312ed0f260b0815f1c8637c40c68e1a85cb05840af82e51c6637540c88df485cb05840af8471079237920f4c00f02c6005c0b2801d03d20ad414c804b005215e497d809c83d324942d6856905ca0ac40f486a910e107a6158816102c6005c0108939126202f40a886a903fe07a249cc16102be06f436d493182c2057c49881b90db524c60b0815f1f6e3b540c78faa8ad305840b1816502be15a414c45ad809616b4951492b816607fa467d10b032a455a2d6c00f002e01ec15882e50b5a1aa617282b1001e00840a880ed119e1aa2482c6db11df3cd40c791628d53005c010810d0d51233e0b0815f0db6008400780ed02c205a40c68199120a3bc2354cebf119d16b60af816105fe13fc27888f310e2055c47488ef124a45cc2d686110c161acc05588f509921aa4334919c924b003c00b807a91df057c0b082ff02c6082410b88a511de07fc10080c10c1645ca48cc16302ca0acca70802f053124462d482bb29c123ee0ef835713ed238e49389210d6224b246cc16102c605940af856905320c1418b8d7a919f05840af86db20da21f60c69062908f13e400b92e4907b193c3e7462d85860b1443243578d7227a20efc6b50d7e27ba044c08901ce02240aac0e511bd03ce1e884d68113055c0a9815501e6237c4868153108e26d416181530d6a1254a9386bf01120f444d740899346005c01084b5089e135c23289bb0cb202220aac155119620ac729870325124c2425888d882ab03cc9b38707085651bc319884f12ad043e319946e81e7055421c844f03be18b400b84f9258e13c4007830f004203cc087807309aa039c0f5410f887218b400b84f9258e13c4007830f0a0600841f280f309321a1c26684d502ae054c08780e703d6031c014847f06ae123c41e88e3119620ac1eb8e53095a040c3818d770df120f6153894c8c5b233c4a480e902ae054c47d8855106d07ae0f5862d21260d0c844462d86620cdc84541eb9df23bdc1958efa83bf055422781df02a6211a0efc9a311be10e4256810302ae2434072887c82ab077c007802101da18b4153891101ca055c4868155010e04c43819289019620f20aac0e503d62504278800f079a0c340668155210a41fc1a38ef483d70b0c24c84d70c9212d44d1952703d6124c1e5896682ab13e4278800f002e05541e883cd019a19c44d7830d12824b9410d80ba92230a9c7288703251220f40aa863128dd20f624c84d7093e4c22316c021001e03b40ef8153054e03944238499002e04bc34384ff003a123c72887070f4a18b425a84d7079a0d8c41e883708fe112c17d83d507e918b60b0815f109610fc82b9069031e25322d7c44b12990f2e24c88850796167c9fe4255a0a6251c8a141eb93761ae44d741df82a620ac0ef88e30206008400b810f001e237c079843f01ce410a0efc49911be12d426b816302be077c15d8d0283bf039c2478871086a1c1c215884f119d055624c84ff09e21a5c9fa83d1079a16ba0a6c9111216077c0aa88cb029a4a8c34486870c5a23d20a6c1eb03be242c0aa88cb0042003c07682dd11ea1a0c16c88a5057e0a840b08149029a237c0738e5320c640ec7f8870304aa5142316c6b511e507ae48581df0042003c0768017021a20ac080903b01ce237a0aac90b03be0084488816102c6005c0b2815505320b5416981e9821a20ac0f488a482ab07ac34388f30d12055447a41eb802e0084086882b020236c20f4c10102fe42f20efc1631222))) (q (ReplayFast.packedGroup 6 0x8fc0f481df047e017427c84f1002e140c0b2808906b61a2410082db12420e2410b812f002221d21adc23f03be16b4493892d059620c408084b32a52039c48641df847e077c0f4c3c9040207a211fc05d047e083c46186c1117908fe454805d041221d4493823f0792246c46582690e060adc944835b111220c211fc16302be082443a8161002e008404482b703a205fc0a980c71062043408090a903323c1202ec16102be267c188805d047e005c010866b0cea211a02ec23f00ba212c4e48989122a0a8c25882c9078f0b8408bd28b2611017611f805d0222045c06f898302c2057c483883109620b2408390ab2176063c090405d83d208fc08b8161002e057c00e932f0792214410080b90a2601741e386c111e90f1e46180a3133108fe11f8311801e005c03d86da847f045c11f8153079108fe007802106b608fc0764117802e00844cb811707920c4413d94868623005c010835b0219045e4cb816102c6005c010815f0112045c08681130972522422788e3110a077c18883c7056e19c40e880c70f510c4627f84f1001e00742d9809d11f621d442f8fc4822f02244cb8161002e00840b2815f05fe0924127831104f619bc33181df2622238c4d18885097212d408b49a3801e007404e88fb1f75265e0af8161132e267e49287a8932f05844cb86750cd20c124cbc16102be265c88d9167031e249479e499782c2003c00b815f132e413c830818f00f63bca4cec11b218d265e49288df8236047c783443591be10d24c3c16302be4df407a49019e6606748c9485f924e160c48048519062217c3608850930720ac0ef497f85be238e21a882b11c5237e00b802111be05624bec29d116d10d627f84f909e2140c21a891b13c61ae44ea41e989fe13e4278850303d2246c6a589dc92f3023c6cc8cd892cf248448d83bf120123ee43a808f120123be25a844f1109237ea44838a83d3237c36081e891bf249c36189e887930f24804447185b223ea1e4c3c908e224b236dc16102be1b6c46f88ee92cb4ce4a7c4961856a1c7a4aed3eb27221a9a4adc61b0ada1872079c4b501e51dc60b6877092af034402986ca800f014c03e800692ab12441ac846092a3147428d86969293090c8ae4947801a0024089412d825a14cc0564945a1620e4a3dcd08502323d2a263c4c71f7d08d614e823487130e2404441cb88761ee2000c001039501be0bc806e8607123c181494182563782097c46b025d05ce019817288af0cec22b441f8682107a366c20d1cfd146630592ac82d714640b54385850e1b32041c385010524ee11f80f0845f0a941174939858e347205bc2c7016d08d615f8234926b52e46824931853a4062357c2bb0d5d1b3614a86cc8cbb12ec32e86aa925712ec15a82d70cbf197c98145a9857616a49ec48bd83be22f2452c2bb1149246604d8d7492170acc133890a91f71a1ca2948f59152028c48348cb892a058c0af873b19ba021c94d88ca91e70b6c14c48e9817a0742471c8fb11c5237e0b0815f118f1b6c0c681991e4d22ee48c80f4916f0b0c6d048a58b425382100c16102c608023edc2bb0fb5226e9b08136886b10d449686b7124121961f2939c90af1834101482ba0b60222316c2a1092604d21abc0e51175080616d8200862305940af82b70491077e188844f03be0c4425a800f02be0074044890b04f60adc1ab82bf1136081c4fb86b913d222144bc809d297e023c7e7893303723eb21abc08903be242c15b827b0622081c1ab86b5113d0d5e04481df12160adc13d8311096a003c00e86b50d7e081c4f7888512fe0274a5f937683bf077c32583110c5a1ad445289bb105622dc383842b109e25720efc3570622215c04486b5114a077c122867110c9229600b8021143a211e0868847086521960b0815f1376039c852906b0322417a42bc3570c5b0c4425a82a1002e008415f862d05c2086c4f4815307a2043441bd2cd09ad18b63b087050c590d5e18880890cb2199c0ef89f7057e0d5c18884b5001e008444288a501de0f1a0efc4b5001e008435a81df110a0afc4bf80ef29920f1c44f462d9ca626d21e3c16502be4e1a188c8650c5a12dc0a98311078e1aac32582bf0d7e215c4e28863135d0f1e13d8089057e1254007802102ca057c07782510c621afc42b89c5135e039c0e64389896e0f1ca4b8388878f003c010815f078d0c4631684b702a60afc04488650d02003c010815f11be09ec15b86ab06220f1e07788c68623005c27c92c70c960f4425b84f1001e00840af818109ae52fc18880ef15a2093c335807b078e252441b88631281237e1e88089096e13e4278800f002e00840b2815f12160e240c084d7062203bc1288671258e01ec1e38949106e24ec4a0879d12690e26485800f004205940af86730711235612886730491231e3368665049d21964328088915f0f5c1fb4865939218b443282b706b6217c457949912f2124c150816302be512409b48af90ca0adc0b1815f01360742432c9c905420afc0a988ae8c5b13e428186610042005c089816102be18b44e489f70c9e041485c90c5031a434a316c1530c5a1ad44e78865020a12b4a9488b781ce26ea457c89b10be08546d048a5913653244bc4889894e4c22438c20b05c10d6e095835a9057394c4dd4827820244c2410c49b28111c2e10589328403173c10046a983da) (q (ReplayFast.packedGroup 6 0x20cc48484b10db622aca1085b710751c7e96f83a48db70b341d3468d82ae0c6c1a9892f11fa1a34481818112460edc484468d82ae0c6c47e83af12110d4e18d815711fa0bbc17686830c26240c1a983bd1246054c419849309661be43818cd910ee4fb449488b3121d0d4e0ab831b0c26240c34188fd05d20bbc17582ed02a620cc24984b30da61e0403c83530896243a309c497096a17b61e684d68acb046c77b449185de0bac346431b82a617b4248831b2762159218dc31b092e184c38f449186360f341e8849112e917b621c844f0b921eea2b2c5ed0636159436d871f8d3a25a236dc5650d421c7c24b86db0b9212d422784d68b93172443a46db892e15940a987f5109a1ae442f86db0d6a21423fac153092e1fd22b2c31b0c2615923fac0f30d722162309c497126e112c4b445658d421c7c21c856508721a8438f831b0fea1ad4449889f0c2620c244fc59f279e0f2ca86952c9127272c2228958908f186441fc63b01e9184e222861313a120c64a986b912bd1fd649b844512d91c7e18d83cd07a21c7a32ec7910749124618d87f5107d0c6e18d849112a626c42258846892320c425b865d09220f4426b846509de19642e58431085a21ae03692e48cbb054c1e8865d108b21144a1843f1295197624888310c921eec32e8850908b112c22289a49073211441c483182a617b434182c5106221ac42484b305de0bb424986f90c6a1c0c08d862c90d7224c259886a9127112c41c486b8542122c34182ef05da1be43818e5090630c6c42385ed10622124259868305de0bb424986f90e06336444593ed0d6a26da418c5ed09161a0c3dd84b3058a208e08086348bdb26f434e844b12bd124622785ed0922274421c85c910611246227843905be0ba417684b710d612449f681531046124c0478cd90e121e341c0857900a2138c13d86650d5520a616082c31051208e44785c9104521b610587cf858220aa248c44f08721f3c340849110da21d634e89a490db21ac227843910da1eec98e866d27a621d243dc51324cd21d6175869d128626141d783d123d121b616184ad020e18d2435c31b0872113c4e3885f82a6172442c485193961724430484b861252e429486968f0b1e141fa45ed8bda1ad4425844f0d060bbc176849319b21c0c0a986f909562132425c43906361f3c42393ed02a6208a423c69d136117b634184b30bda10e42e4844f134917b617782ed09161be43d085ec908b22b41d3893c8b9312b42e492ff29fd20ee1d292df26110c6e18d83650fe920c60a988668637054c35f886110720ef482d882d057e0c6a3fac6bf0d721fd44bd8981093212dc82d88d7044220c44b6820704f61a6ca3c8968906325f4a3f82130c964b0445847f58d720b0c3fa89f912be0ef482d831b11ed1fd616184b70fea25641de899b05d60bb425883a7118a0b6ca0f82070b6e272c1d292df26bd1fd624982c30fea20c441d905b05de229c46882db040e4c44472864b020211143fd483b85860c6e24982e905da337441587090bfe0c6a418c2c304260e9c415905b11b520ae150936119b90e9e05183a68feb0ef41d9893c8f9f1a744db47bb8d3a2122390c10512611c7e4c086b912e91b6e750882d05de167c34b88490c620fda36bc49909ad1a7617482ef0633123c07383191ca51a3628987ad081d197e0a98832874f0bac17684b1074e050a32ec68105de0bb432e89a5091a22cc38186f90962262a32ec681095a040c24a82c90c6b0bbc17684610e320502314c2ef05d6041c20787b50e324d7a309c6b9138d17b621c82e905de039c1fa45c985de0bac081840e87f30fe422a83fc8b5b18a446740b5816a053a079c44f01e5163e0d393008a6f069c3f386ed017a195c32980f703ad14ce66e8df90f9d144e17682ef0da514162c9801c8a071264339866d0d3609ec98844ff80d20c9a263cfdf098d13f6031932e870f0e1ca5c44f98b464aca278c5a10c3110d633586aa85e30b5c15a849b05e10f260d680848713011c794435b82a62972192c0b304050c4607280e71735003e0078960825b003c09642f1801e197a171c00f125508fe007865c8403003c3fa41e9801e20ea0efc00f10890596007886a82c7003c1784161801e1c820afc00f0e3d055600786d6816b003c05a414d801e1a72097c00f0d1903de007863481eb003c2e440ed801e184a04ec00f0bd90226007858e80e3003c29b405d801e14ca012c00f0a09008600780f6803b003c27e4011801e0092000c00102ed003e00e800f12fe004441582df09fe05642d68d18803b003c0088021003a03044158434803b1b6c0078021124200440b0815f1056007443a82170f52238c33587ba80430044343898711760b8c02e401d8022003c0b0816302be0aec48881d112ce032c055400f924a004445280f51056008400e891b0db6003c10488a90b5a056200ec011114a20ac010816102be08543d486db0cea003c044894f089626a2007c15f02c21ea400888a510560084007801d0ce219d404484c901560f3c3088071013a1f4c49d8155064902260b0815f298d00860b0815f112600843d486db10f619d403c844d1e79008607a88751126083c35d886d0402227a008c011130e031c00880f50566053407a800f0042242c07682b305c6055446c405d818e1b6a00bd04f20c2064483b40118622) (ReplayFast.packedGroup 6 0x52e4294869881ab19ec33e86190c76157c044401f803e03b40a189f901aa1a0418d848910ce129c45240d582a203520a1c0ed06360354359831b05de0bb4a21871102a2376443040ed81aa007c07687070e1a1e940e389bd063622a40a141c78636122417782ed0d06129423040ed81aa007c18d848901da26f435b89b12a4a25a466c888b0b12337447040ed81aa007c18d848905d20bb49b380ed11ee1f4c1338ea10c8615e424d898119b222842d094470b2a27c41df837b0f161e940a18439087619ec20089d082870c6c073885e81db0c6c224831b094a1a0c07640d5803e050c18d892f0d06129418d890f01aa03b6073868c81ab22c418d401f82860df400f87d1040e124415e82db05d622ac1d38908803f0c6c1be86bd0286144c16b80d51052269442285c91d421f4c13386431ab6118c24d80ed0a4e25b4a23824f077e223c06f808f003d03560a1837d06361af4221831b01aa0efc1dc899b12c6261424d81c71d42236a06ac51309ca105c18d848901aa132c32587c3071e1e442db87810f75144e2728417122e20cc314891710ea0c6a272c41706364c743258151122e0bac43b80d485d7197c18d40d58636122417782eb01aa527220bc417063512463e88a1d10650df60a1831b06fa105e25084a70946227c41987d110990df620b814306fa124427282750d02050c1ff87d110521a7448744e582861a8420b837d09221a04362881b0fd20c6c3dd851309ca21841d5887b1092071c41645138a26272c38883ab0e0a1d62272c31b09ca18a49af87a109921c5436d86df0b8620ea3ddc31b1316210c456862889230c6c24482ef05da118438c87bb09211fd61da84ca8f771f44103883312120b6c44944918636122417682ef08c21c64289935f0636122443d81050921144e984884c86fb287498e8801029a195c033803f0e3e1eec1be8151122d0df618d84890a261e4c97585b7263a192c1be84c9107622b23ddc2e905d63984744852d1bfe06446ee471fa58e0ca4034838a882f050c18d848905de0bac17689230fa2271c250871f0c96041420b87ad0e0a1b4c4d8826f1ca11e8618d84a105de0bac461471f8636050c49187d1138e128417582ed263a0e3c42c85b70c524d7c4ca84c90e3d1d664d2936711c9050e18d86c30d761b040a1469d840e0b6c13d8a1d06360eac6e2869d038e132422388388d3b0c6c46d882d114e235c1d883a68b9326940e388e487571a1c75087d30572190c23284630b32163442d812f050a18bc35385cb0111071e18d936701d61c1c3d2885e82870eac0a183ab063626dc4de89b1117626942e487bb263a4bac0a6864b0b6e26149e781c7076225a20a1c31b137a081c50e827b05b6050c4d88849117237144c287f512d1050e0a189ea8803196c32a801c87570c6c224869c8637208c18d8759123a0eac4f2868305d20bbc17686b50d72277c4eb840112e2124c37c87030f0e1e8442888eb0fa616242bc8895011e0e02428c4930636214444a85010c62233c4d5485186364ebc4d5440186360eac4f28759123a1ae44eb86b513be208c34182ef05da126c2cf89ab1d421a5c24788eb0c621be4200475986361d644d5482386360eac42889e48eb30c6c24783ab13ca1a0c0a8885309660b4441144018f42233a1d5c31b13561d644e0843f063610044ef88bf123a0b5c15a8977063626ac3ac89c111d64d9ca4d89910e060eac42948bf86361d644e088bf10a612b44d5843f0c5122fe18d840113be0afc46c897111a220040a688bf288e1c2c44a48d18636264497585b7263a275c1d988d091b30c6c20089df25d64c744d5849b279e3a8409788eb0ada51f4a3748d186361d644e089910c9626ac21f81c6881b02fc9ab43ab89520bbc17582ed0f221eac20780f90716103404f864b1a1a0eaa3acc65909760c6c355827b05ae0b6c48e88bf0eb20c6c98e88530802277c34d849b12e21a6418d840113be15e44bc88950a02275c4c883b30db51d6618d89ab0802277c318946f0c8623aa31ac5c70aed100618d89910c6a0b7425f86ab25ba192c32c85b70802270231ac31b10a6264418d8759123a0b0c24a868105de0bb425886d30c6a1c4498388bf05b60c6c103810713811d6624a868106360bbc17687d113821d6442984ad0da61c449af475986361f444e092eb263a16dc32589910803125434082ef05d60bb4254875908021b7c07c8d810755100624a868105de0bac1768400919f0ba417780eb07f5232e25e809d029d23160d581a92739230e083935f25fe105a45ec64b1f6922ee2248443134922c6224890e915b110c4c548a98892110c4de87d11349229617782ed10ce4ef4984489f85ba081c4c54893a60e22aa43dc84d0876212243bc91710eb10ec487485f85d20bbc24183f490a312bc4c8482993961f4449441438cb212ec18d89df05d60bb4a1284ef263a266c46288290b6e218425180a307564b7c0a1483b85d60bb425183a49063172c27747f587621b6a3c0c2eb05da0ee41d2468d85d20bbc17684830f09197e1dc8908891706dc119435382fe098200fc2e905de0bb400f41f5834a07d218dc31b02ae197c1a9831b02ae245c25688fd088a18a20e3c2ef05d60bb425483a5038e10321bec2ef05d621ea00fc48b06fa007c1fa4353889e0c6c17582ed02ae0d4c497868d02a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e43e98bbe9317128c24282c10c7233c4105808f0af220ac4f087d3179118e601186391601262625184850f2923f636186bb11c6116c25184c3193614042c48c890c620fdc5df48e3890a1e542c488a109961f1438282a1119333744714795967e32ba31cc4cb0f2a394a1e9c6391671027604e83d3180a28743598c068c6f188431b43d3813a0f4c59c8a1d0c731acc59d43d3813a0f4c50e890e8ad71af45fb43d387a6113450e84e797d61acc5f643fd98221acc60743d3a95a287425184cb0f8e10ac3e287050f861e444088359097a23f416785c10d4a0e94359864b0626510c1ea843701f2303c17ec0e7024908fe0d5823e813b02745f7848909460bf45f88449099626b43e28b870e0a162423e8abe85fb02745fb86b7143a2fea04ec485143a027459784a305fa2cc422489e1135a023c58b8589152d0bf659d86b7166d027604e8a1d090a0bf41e98c0715822ff425283d9811e27821e9d5190946121426589ad0f8a1c143c48cd915521f4c2bc8ac327e20bec55e42fd943a12142c485010c62546417e8c0715a62e2217ec3590946121426589ad0f861f143d38b8b172a232440887910e0a1e8c07383031ca20b3c2e094430d4a25841fe808d011609b41ec83db0c9a02841bc82fd0ad6139a04eca1d090a0f4c251809d0c722a6c04789e1181918e656486b715990f4e60186b7180d027650e85db013a112447d86b71821027650e83d30946121426589ad0f861f143828789013a2364233c6b717210276242868f1c42190c75087d311d61194233857927e23384018808701390f4e2df85c11845027632d879106b2128c0d88485097a13044b083a5013e0c4c21b810907a60274753926924d605b437c862103120f9c31c498781ce2e2a4c2c6810c660884074940a93072fdc35b8bfa93032c4c2be8b1492ff16f4601497ba9d625de7108645003925d6992820092e33fe475547bf8c3a18642af8cc90f7e177a4b6c44909c925a64ac818892cf00f418648b59ffe22d40e94963830a4fac2a5861492c3128c9ef4959aa2a25624afc52304a1150e2a1831e92b345940c891be8f7f06ac3df4957859215ba4a9c2c70a65253e24489e09297146c9c148bb88c64cfa2ecd357117617620c5c18b085d16ae0eb89150b5517769c881830bba19e22d6c5ad2236459c0c891c49277195449d4943926e10c249fd38f03ad24f664c86b3193524ee32d866712750f8623c83e0927720b434c4937a14e10b249ac1a705664f84959492f89d23e52496c449188524ae9cb81d49253186c4ad85de924f19ac30e49258892113462386b31889248e51386b3144924865a586b31691247676c81951da5246e5b686b316dd1ede16982b32646161c3db92a7254a3b2c28547b785a6069c7559323002a1eda48bd0991ee60464877491583ae149c0e843e187be0f846d3801c888f12242238c6c922308840728236921f2fe43598bfa921b2e543598b9292170d441a28f56921311342b746e986b2028c3744907920e1b0c35d86c11985241e48386b30d6e3082483cc230d7a3092481cc0d1166308247ecc111166309247dc4491819239632188e50eed23de30d861911eb157c07b48e5a52a4c32297c8e50a5d23ce995930c91db06ac00e48eb905a1f4a472c3090a5224d20eccdcb03b1238e7288bc891c3221c46dd2910859236660893671729235e20e81d491a32f8c9b38b8488e3069c23848cf8892294a461cba501d6311a45fc44914f922ee0d581d691731a240d388f291634ce48c2489f9e9245bc0c9919a845713a427684eb04564c3a27dc4fb113e4cb227dc4f509f64cb210ec21d25b922b63608c7c915713d497648a988ca44fa453c677048a19f2452d43b083e24fc902409d821602742868084914311342248c46816b0b6405a489f8456369a44ad339260a4aa2449c3df0c5d223e2d092a09117120c2428c6e90f705fc12d4877949a1acc52548758b9e3552433c86715261af454a48678d661adc5484861825e172c1c7485f99421adc652485988923282429c63127e9214606c81fe909b1d64522484995362b122c7c2bb0b42163c28045778b9e15dca1284630dda195c329884301124f32422d447025d210e09795229077511c0ef8ec302aa195ca9148398ca60552419c0e9024920b62d3859500391fb63f686c30d7632e23f6cc150d6e30623dbd2a704550fee31883fa8e3f4c1c5ff46d5858a1c7a0f9c4a703e5139e36a84e683e7128c53740b782fe07cc05b85b70c960e3a31bc6370fda1eda00fc01f12ad001e00f80068db3007c36c46cb803e1b2a273c01f09cd1ede00f87b68dab007c36a46d1803e1b4208ac01f022920a635f86b51971208e25887a0903703940738bc08f770b640a7445f8896117a3d0c2c90f1704043c0c0e72a511d6618d8bfe8e3f0b045bb46db8d7a1b0460a46c587c62f3234ecb090d6e2c12346c6b30d82306232fcc170d7632ea314c6b71975172654286b71511144e2898cba8b8712c464545138d7a32e2272c1010add124635b86b3196d105e2bc8978874f1c4438982790e9e517a18dc4b106350df615d816486f705fc1079162863716fc051930725be23b2177c4a507620d64176d307014617049eb42eb9bb64c22174c09f11d9036606c811380d6044a0e3c54d26ae1f4a0a1c5530e3d03b615d86f50612) (ReplayFast.packedGroup 6 0x1d0c384878d090a0acc0d3893b04e229dc48892b106b20ec4348816728920dfa4e5c7eb1393337466c8aba938b129c1e187d1090a54444de83b10996113408082c9118654a24decbbf136f040416489ac8faf0efc53947338f4e1cca0f8c2c702fe07c2037c1e31e65008e03787d1004601bc3eb8b590d661adc2528b5716aa27345a78b1b08922d3c0a889d914351f5e011806f0fae26dc4de8b81077e2dbc224848502a20e5c51349bd8d6e26f40a88a22937b2dac22484a5137a2a8c1ec83b116c126f65b587f113b22c924dbc06f0fae008c4e689b716522dbc2248151144e129c4ec49b780de1f5c4e680230142054449684a5090a26dc26583bb14320c4472c49b78f861f1494487051bb227124d9c9b317061af45c049b38d661adc5bf47d7804601bc3eb848516960eec226839702a2248a3ebc06f00461f5a490ccd9077654ca3ebc48502a2248c168810102f224821cbc4a70fad008e24480228117160c661402380de1f44011808b00de0e5c4eb8c6f059a26cc4b648eb8772319233dc10110f10e5e0458397004619ec037815114d6129c4e688e598de27645d9467b889a30ca011c06f0fa226dc1cb808b00de008c4e4867b0fe205444de47f19d42118c23282671c42190c15a88eb1326196c142867911ca152421b467b8cf611240a88a808cf70544272ca3b0fe2333a011c06f072e26dc04589cb139213947108439138e19ec54d865b11d6008a272c2cd09c9272e4db808b059a26e625389b90892266c5e449b9894e13941df8cd117b526de03787d100de0e5c0a8808b014226dc5408a5d14260eec047845e936f0b3425388a1139a04040bc8ba513b2311a4bac0e710f10e5e1cb808b00de1f4464089d7094e230698487110e0a22cc63741c399b2023c0e14397918201bc04587d102a22a5453b83b1129e1c143e289d3072d253e4598a809277054415987d114760aa4110868107c64ac438187090e0e059c3ab878d0e86068c48881d10d22021c6708a76918301bc04588c09213160c1568cd9011e1c24395942c9183129c46092e32611230616687d1118204040bc8c5a91830b3425387d112120acc460826713260a14143930902021c4449bc705100e0abca94873b01be021c126941d03ad2426080817915b923063e884a726121c4438282cd020205e41f18ba490bb0ec466747bd894e23023bfc3b119391a964c78a2c8c9b2b8455683178892276217ec44d0995022e04586b700de0c5c635844918d605443268a670e2610ac08082fc8c9b05446ec8a66862f022c037864d014227340a882cf0d061a945308a2d140a03a415283172a351a9605089cd0d4a25d425286d981ce3962352cae1175237644ef87108c9b01bc0a886b3011629a432686b318c60ed4618464d894a318c9838c31251211343de417987762422045c6b700de022c28684a502f2132c3e187c7251210ac0a88dd914b229f4073884e863b1124667408b80de022c0a880a1139a0f6c252831d07760ec44db43db889a112452982ef18690c7625284cb199e1f0c3e292890e0a272c66c83590b8221a44ff40a1856a14042d0858901420a1c98040a18a0218ec3f9846308ca511c2c482b505ce50ac49d8673035610b449b854f0039022e4dc808a811b0eec1d88c3a81171acc16784a50d060ffc4f1885d14ea29fc1ac83b10b821124073894f0996023404587c30f8e20443c886f908561a944b083a507b6193405086d9109e1dfc18e49e3859e0bbc6438101089215bc1dd8c3a93c31294667844d14b5277e167868328b1277666e8aac93af054453549d58946129453b49d3889a29724ddc59d1a491aa64dd86a92026079480549d18afa160450849cf818a40324e6c2b50c861f4c2c4899304ce0a1473d467b8c86099c33d49378fe638d42328463126e22a24e5cdd919b2281a496c44d08922d02286c44d125905c602e882d03ae07540d5850d02e200724e4c3bb077e31620c5c18b0859271e2248cae938b33644fe49c199b2284a4dfccd9141d26f65098a9b152526ee8e1918903c640b24dcc15100dd25d622694d6915b1b0c456493b857624ea4aac68112a9000629380008baf175c4ba496187622582488c2a7122121862798860907b0b2c41e488f920e4bf22c7c2bb111d14562c4858e82e714540b9483d820a20f24d9cc33078231fa262c20b1055027616082c3144501be4dc809d00de26cc26284c90d761b044dd83b518ca318c50e83ab14be31744ec8ba6937730cc6188a1d0756293c61489d9172d26e604e806f13660eec1d884c509921aec3608c3d187628741d589b794a230d44ec8b98936b1aec3608a1d193926ce04e89b1935e2fbc1da8bde935f0eec1d88be0935b0394a9449ab876226624d4ccd9158126963218e210fa619dc32d808893470ec41df8c02933f267c5fb83b11805267e1dc83bf17dd266ea2593089333301c3598c04813b027429c49978946129c52043d9890a0f624caccd919ba2aa247eccd901ce2b0a04ec09d11fa1aec3608995143a2e0a4cac09d0d821aec47e8a1d1902327424284a30d761b044c8898b099526462268c5a93170a8416087cd0ed225e610782e091fb027450e86bb11fa2d645b2848509462cfc5b748fd813a1aec50e88fd18ca128c637888b167d23f604e8a1d090a1aec47e898b05822bdc10589791056)) (q (ReplayFast.packedGroup 6 0x24b4011817902a221743d88485020a110c4d584cb0f8e10ac093807917d924b6011817902a221743d88443090a278435987c310223b3c2db8019167217044cc485d8d1a305a3dfc10506ad0f6e082853282f3008c0bc83db090a0fd227dca29115e290a1fac4430b12540c23583ad09961f0c3e292890e961eac38284fb26120fd227dc4210c9e041441e8ddf146111ae280863b0a2a16241f5846b08c60aec2d0868709e218746e3942b0f7e1514143800d09f50f6e2d0858901e21454a8184850982206c076845107b64284846885d06e2298454b43db925a0f6c450485d890a4284846837109950bbe0738bc882f305e401184c105de0564011950310ba205e2218485102e0f0c49b87c309960ec44f48a74926f4a243a58421107a28e242ec443090a2a544de8c9c902f110c242885d0f86023426547178e2e205c767485da51220442108a2514ea170476742efaa06121460b8cbb150e4c24388870519ba2f3c1e18b7505de323a0bcc0230d66540c0bc84430d66121449b885d10ee26644dec1030762255a42ec443078626f453b885d147526f622184850206255c1d889bc926f110c3598485126e21dc59d899902060b341d8856e926f110c24282b3198e132c1d88a7716ca26f40819309059a264c1338711050a0a1c49b4cc78f861f1494487052612253a0bcc48515120b240808179189d27f6511821913f91a9e0708a7c82270b7434481a7044a02cc1c5811303fd172e31d86a70b96007264dc14d0b3a158430e80cb137531b616f8538984f0ec46134c5d95961af45644c39a1ba32b261ac4850c9929863e187c525121c14530487b858e21ea42dc2b70d12190c3e994470b2a216a3f3c68905b608940d382b70fce4fa4057812d00ba364439b4c27877e32325d3c1050886128498e864b082a0f8c5c48315170914de159853694c32b849838a6081c30f5c728830301ce03825acccdd146d2cfe0728b1c95c333745db4adf99ba2f3a569c29f053a2aea4a0ccf11921210615b81a710822502556c3b119210fd666e8a3a84df0a7410a816925aa09dc11940e187ea09bc070436d8f461c14221848507ae039c181944306da0fd20e0c21703812a5e6678b2094c333745194a198762323a4f5c3b117fd19363e2951113d5139669680f480471394011942f0c9a1aec1508c6f0892394c3819289111229ac16c80b31ce203e4898464d804650bc272864d1306243c5fd84890a2a129455f8bf1089211f44fcc7050f8a26c426546a599ba2e1a2b5c56b17f119360a8802305a613943e8864d14d6264c5d989ed18dd1936272802305a6193425286b71326299c5d7831718d51936011887509ca19343528c3311470ed463246a580461394326887507862ecc4eb88a3186519360a8802309ca0f0c3598489094a27e432686a51409193632687eb0c7127e61e185a714d251c45d849b599ba28b231cccdd08fa2ea2272c63913f21394011942f13470efc1d889a30d76326a272c02313f218e41d884e505b202cc7388109021626d450c8a6101f221d426489b10d760a7c54b4a6190ea2b0435d8af6936b21d44da899893132874447463989ca008c16c80b31ce2042c08489f90c721304a17888f14c227dc55689890d861604568ccf1180d2626611898919352ab635d84a50d6e0f646064a61a592017415d92a7048127e60a884e491fb23f456686c1162923f635d86b3159518e6272802305b202cc73880f902a221d431c88fd13f20a7c53084a309862a5e8988c8894c321d42428cd90e0a1f1445084ca93f3286c1ec8c1091fb129435d89f88c730b640598e710216054443a848511fa298457b84a30c7123f616c80b31ce2042c0a884850d7612945308ac30892132c3e287c70e0a10ac47e4a61834e3aaa52fc5811841286e25184a5180d05c62a88e710212042c0b848fd82a20b6405988fd1ce105c615d92a702e123f607c88fd0249286602e858e93f7085c0b4911e93f3121466c87050f8a546426549f793ee2b343618b1293ef1aec35b8ac893e711245e449f1a7661c0a4f7ca0f0b062a424f0c9ab0995272e94488888faf0ec43eb49b9815e02c400844e589ca14e24bac9750d761b0c549497594921adc526487790ee1aec3608a94927733645668e53160118e631c8acc89cb008c16987d1132624ec4ba89b915262a041df84e49373129435b88bf146e333c1d88a7292eb0b4c4c987d1090a25d416489b892eb129c16886b7138a2f14224867b81ce19ea49dc97500460b4c4c987d1127612144e5851513c228ec4c78a1293c3008c28a84a513c228c44ff83d9076228ba4f0c4a500461454242898f1412281c224885c93970b4c4c987d1152a28e453a83b113c125d6011893b12ea129c16989930fa212144f78515139527be25382d313261f446668bdc93db129c18b497585a2129c01182d3132627b428a89c51bb20404388870519b22ac4224897493db121449d802305a6264c253951113d20ec4265844d26121c443828cdd1745139622484e493d71c144f149e9a8e22ef24f2c2c912e9277e3bf84ca8b4f0ad496582d3034e14042d089df260108ee112823b0af2169c0258d211a5a017405888d293c7337466c89fe93bf168411d49c5894e333249dc0230d661f444e2893b142627662c18cf114ed24ee1e187d10d66271451d83e30e0e) (q (ReplayFast.packedGroup 6 0x1efc03384850046305456484a108861a9a089c1130f7e0c74033802305ee0efc35b848506060b74a6683690942132c66787c30f8a1c143d180e110b62e2a1b4c85b0dd50c0e242885d0f621fb426587c30f8a24b460842f782261efc18e806700463054250844305ee0b7442d8b91133e333a17bc443094212146118683181a0f5c073836d0f8a132c17b830306e60da43c241138f7e019c24280230db61284221811318ba1a9e66c87050f8a1a9a089c31d0f7e019c260888f263a192c01186db08861284242893d077e1af426587c3199e04143a58b9302260d4c59c493d863a1efc03384c1111e008c36d8443184204141ab8b91022624f459b49538e061eac3f2493d8982223c36d8443020a4c7432584a1090a1a9c3e1874b06a524263818105117b1eac6ef42f78e060bdc383485999e232323dfc15106391a9e4cf84ca8b931c4c208c74f06a50c7620880670982172418e8158872f2b146798bfe863b008c18e83970d4e0efc24287bf0942110c26587c30f8a1c143d18cd901c228223dfca0b19e629ba353c6a715090e5e24283970886040c4a98397094e008c18e87bf26121c4438282c9121233647508afd08c622f4431439780460c7416b8859077e264c242839690b3129c2428b0510b2336438287c5184e132a18ec2d7127a0c7435383bf10b626ba353c7d70886128424284cb0f861f1438287a30d4d0c7654283bf10b628cc53c81f30639254e1df8956927b254c16b848512e6216c49e49738206110c4ab495385ae12144a983bf10b60e5e1cb8449138a2f024a9c48510b2309c1cb4941a5b229222e4c0670822172429c46db8db6305a3dfc103088612144ab45c98046172422184a1090a269c4a089530e0a1f1426583bf15221efc51b495396b21af41f18a389283110c242810312ae24f625093090e221c14484c3bf0762121466e8bba8b930b5c33d8485132622249a985c88cf72a1435e8a868b931b1435e8ade8a27040c168856e8823008c033885d2a06144c1df85c90cf62a4c53e83d706da041432787ad082119ee011806710ba144c01183bf0b92040c1d8885d2a0619ec4f28cae90bf03944b9467b88421c441b68c848b932174a8185c919720b4433d885e90bb110c224885e8a27540c242851310ba242454084cb0f861f14496c7050f460382484c4850d6e29f41b6934a90bb121408189568a27540c26587c3251222242e444918b060ab40e14133927a1adc35e8c9c811b12442894067811a04cc0338151263a192c97585c71002121401183ab108a533437584a110ba0ec426587c50e0a265242ecb2f10ba2e22375cbff094626aa033c133011a008c98e815100ce03e4400864b090a14dc37584a1088624b426583b1165e30144848ac0925b1f0c3e287ab0e0a10544d4831519b22af2033d31d25d6171c09785611002019c1c580c50c3a149c4d889688dd72ffc56286eb182d14de64d89b10a6e128422184cb0f861f143d58705174d14de5ff8b8d17ca128c44e436785663992046c133098202344d38158811b04cc260815900461214046857706ce128422185370762250229bc4430a6e28bc536810511cd14de22184a1090a14da42ec10512a514de08182c92a4e21e40738bb486cf07cc40d8367089a11245b38c83125a29e21b3c1f3090a0d9c1d88e5914dd0236011885d0886128424289bd0a6e193426583bb076202340828357173126f622184a1090a26f41dd83b1138229d43df8a2e9383270459f8e5893830b34a938b98937b110c25084851283132c3e19289128226be0828443090a128426587c70856333c093807914552506250930890bb12140f9885d0a6e1bb461a864b12820eec17e4941973a0bac52a485d890a21741d8848510ba07cc1b3844d14aa24b459089b716e924b63de85b7071e192c1758b9c90bb323c5708a6f176e2d7434082af0e060404110948c90670ec44f3436783e62a5c53084ca838b04143278dde82f3193c431413382f2008c09981510f6207141b388330fa615e442e42f78f4a0bda42ec85d15a22b3242ec443090a1a0c42e87ad0f8a132c1d8892d19b21c0c38387a505ee2ff2496cac30c9e04143f2485d8e0a0db466c8ac290670d9c0118179026605443d88443090a27e44ca446199e22ffa1b3c02302f204cc0a88ac519b21c143e287b113d61214265844d17c907163d8848511fa217404782ab088604dc38287c513c104ce0bc85390046540c09981c5139a0d9c221894113822a0451d8707020a10ac4194367aa062a24652831717a1071601189cd038a11841b348179bc620ca1b3c4430d0612144f1864d0e061c1c38684cb0e961e9441e8a3107ae039c1b3446188421c443828cd9102d0d9e1b38460902f108438882d1090a549c1b68ab0838b12140e28a0b131e28ca0e2c92d156627b457c413380460714a818485102e26bc1e1826713260a1415e89bd14262a545138583011e06944078631026526f6221848502064c242b7871107621c1466c8af6935f250450989d915292506242935f0e221c144e4481799762c242c18940838b1acca818817135d04ce15582b12a6209340b380df02661c2439581c4935f2c1c543892d99b2272c381417982f21214011892d0b1205443d894cd135626bc26587c50e0a2364665836d171526ae5c689af199d24de319945a925b) (ReplayFast.packedGroup 6 0xbe41fd41b58e821c1409a8131046608dc22c81bd036a08ba2e1c4ad0b85057e16d93cf0ba6057c13e892d02aa224400e492d8c761bfa2e9c4f30ba6210a495cb710d9a322a48fc8f92611243e85b8a83024a10fc53d48eb96461b345dc41c38386227458541c38386238c1508cc5143a2c0c0828afb11cb10fc89848e38d722c3a469c75f08ba52aa0e1c2190b020a7c0e1827310bd2336109820b16150bb625782ec91830a3411388d2917b1c1c3a19416915b1cb40f8484186b22102362c20f0d89227615f94c891174d9c605483b8d9e30022e8c2db1076118ca0f86ab0ba22112438ca0d0d9e29c2397caf10e5e322a42fc219126521760478ac683eb170405181f4908312a4a134165857205923fdc5cf0dda195c69d47e589520d641d78c2c8f9b01740ea47178e2e4d7a3e3c5610b3a187229bc537260d1efe16089788f631da44aa47198e3225523cac29f26ce1e1638291e48c9b1934190477fa9724bc430e476386b2028c1d78cf88e5f4b8c9af4417882e1f4a375c87319b11b3e2498581011e33649d287c0838f4bac98e812b0c8e1b3c0e346e5841625f236cc49329c51b1614e8fcc847b08f498046a7a42a49541a38f748d4b53c421e88cc8c9b153c214820301624b9a31cc54f0c5b4ce410145cb801202e22b5d19723360dcc7dd4537857e4a243af897889871484128447392560a344af44558cb20c1a1fac75f02250efe2b0801c85ef019c001802307ea0bdc2108443077e115416e931d0c9611cc36182a1020a44c463544738912110c08283eb170e216c5f88abf0fca49f423e442197e61b0c63843bf915a15aa17bc3f503b3019c001802308aa0efc1d5931d0c9620042448369029a07642b085990e061eac17b80f90842110c3f283eb175110865f98b5117562b8c1058930877f008c22a8067263a192c40083f50006108408283bf0d820a8415f8b570823083c3b18352877f000c1fa8489004610840338455263a04143258801165a0efc208872e88ab0fd429c442198e61b045f943f580ce000c011815109120fd42508443134e041409383eb1c0628b21faca6318ce129c2248a630db2319a1f5c85f19b90f6622a86e4877f4bac40085370b6e2cb40f88abe824f03940738ba880cf000c033812718fe0efc3618bfa877f049c0018067004631d44eb888b020a110c63f82c911d615ba093c0670006049c35d8982824f054403380030046049c35b8a6718d60e5e168817886db1084094d35308f9049e35b8c7080cf019c00180230d7631d422182a1138631ba033c489024e12840338003025205444878bfb0b122afc5f8847d020a193c1abc8bd0e0504a6093844300ce000c0a88b870d4a1c1c21580e5025201e45ef412780ce000c011815117e5019e2448003024e019c51f8a6b139a1acc5344067824e019c221800302060d5c4e68bf107ae2fec164864f0ff50d5e09380670046540c001890f07860d5c4608c8086af040c21086b30e262d5c3a7864f06a5049e0338003024e29ac4da8a2d06071c0c3a5883c824f000c03381270886008ca8188e508421c4438283f503b318e44ee41278206110c0938c8106ae2eca093c2d10d66549c5d840678046540c0018a6318ce112436c40038046019c00181d90d860c0c16e931d0c960db41cb812710b60efc22184a1090a1c0c38287ab0f8a132c1d88c85020a377a1dfce5319b22bf2093c44309424c7432586c30d821214082812709960ec464c412785420afc3e187c70f9a1d2c215876904c2049c0c982e0872f13041cb83bb23e50e5e15084430942333c082913117890db6011806700060764181931d0c964bac2db82dd0d861b0465b82bf06da216ca648b0486db12143628bcd0e0614cc3c880f90716027c4b08c8c860731b403341d985be1fb425082df0d861aec24289a30f29038614e82e080070764070806700460eac2bb83030942110c1b4836d029a15842cc84850006132c66787c50e0a538c729847286db110c25084850c9a132c1d8836d19b21c0c3839289085653fc5178105123d0db65578a07131a2a721b4c63507d61404a23884508c6172a181c3ab0aee18d416f8485057e206c29c931d029a21142b08599060611245e08b67098a2be2181c62d0e0e10ac09280f905ef0e2c062861c83b307641d883bb05ee019a0ecc0670d76008c07083030886121425084cb0f8a1c140ec82df12750766011806701c20c0c25081d886071aec55686bb06062c2464884a307b23292181c6bb0d86140447185890c62116c2618ca507ee2f4217bc6bb1879076636186bb11c5044e14f82c110e1038603386c100460384636931d1002192c089814d03b2110c250848505ee132c1d88b6315ea0afc38542f78f861f143a5870519b20bdc55241d98ac216740018443094212142658ccf0f861f143a587050c5a538c06f8087060619140b782b703b10c0e59382f7820a0d4a089c80116ea286416081130e162c1a089cc8f0946326c5e7889d1899038636086bb05be121465d84a1088631b407088fd19b21c143e289de81c31b0435d877f0542110c25086c10d7612142658ccf0f861f143e387cd17ba1d2c382842b0ed2538c04382bf020a0b844c5812703262e0c12d821f1081019e3df80230226019c1df8485072e128422184cb0f861f1438287a319b2038456140678226)))) (q (q (ReplayFast.packedGroup 6 0x3262d085e1057606c43479039208e40f43648511103a1f842c284db0ace0de48248f992856258c14b81c9019220bc81a40d981e2036407281710bb607041ed8a2105ca2da21edc2a707b62a2c2de821120f50f6e16582210d0604042598dd905d60e9c351907a838332fc5be8c7b151e0c6c64b417181ca1f4416b8111216e37bc81b817f16a628845b884930592549a06ccbad16460f6c5e94041836a070406c81590b1e1f6c02081a7025602cc16c897108e103660da81c10ba2069c0ac812b080e02cc16c847103fe15440b880d9029e118c0ef4237846e0bec22587470eba0fe20e0c1c1171e2f9c60582a70c6b01e42d741c1836a07045d686350542124c5e18501173e039c728863105f6112ca1887068c6b2c8c15f8bd304260a8417087610e0a39445e143db87b628d20e0c1b5057607042d092bf0d321204315c6310aef33741f3c7070e8624420e0c2bf036a40040e085930bb615dc7488683053a0aec35c8c771926124c11084af06b217040728cdd0e061c1ca2387570df21d0c0788ca7034624441f38e41212107060e08a208b270aec34382dd097e4c744228595035618ac05e81d683832a2c0e08a648aef31ec5eb8b7d197e0b040e043db86362ee20e0c493042620aa0dac1b503820ae46e281c1036a27341ed81c1036a2b1c3e983ab05422c3c57d8e530e061eac0e28b031c4202242af89a50872253403c8ad687b707040da89cd07b62fd463482bf09170a7c3c28e5287b70f6c165848b2992302a245c2cb0556023c0e08ea10902039c09c87070856532424541c5895607121edc1b503823a8424083ab18f632ac04782ab01ce04e4381928907b6054444e8c1e87b70eac48f8a8e87b3126c2cf86970c76371413d93cf0c6a04bc72e801c838307040a883d9156a28340808afb0b262b5a1ecc1b5038254940a883d907b628d43978bd687b706d40e0952501ca088415288bd0ccd0f6607882b50fa24e7c85b811107b20aac38043d981ca05a481a41c187b22ad45638221057e0a7457d848f26ce1c0c3a5815907b62c3c34186c50eae2c0c0d181c101660b640ff905d1ce10f6e50e931d1606192c1ed43d9836a0f645c7829f178611f4381870525121d840898b230aee2f5c6ec8a3501660b643808e7101f244c42258b9e8e032f0c5e5948113850f661ec8c0b091e263a1ecc26907b11b1641e8105087e205a1ecc0f101ca085483641c38936167c1e793cf108e1a5a0e0cab515422bec16086c4824b039409283d907d506d60da81c1197e2c2c0e18c1b02a22a2c6ec88cd0e2107060da8b0b0386306c15587d1194e32c40a8843f1516040c89841b5838606d40e08151158d07060da81510381174e2e98e0716f91bee0bf8b5e87db05fc5be41c187da1df40e043ed836a05441f645938896239a1f6c1c3171e0fb441d8bf501ca057c60f8c010b76085c078870120f64a940ba43ed83862e3c15281b5166a069454d8bf504420b1ca1f89110c620fb460f86830eae1c0c44543ed89364c749e786970b2604ba1ecc3d90df507060e183ec836b070c0da81c1158e283415a872904ce4b2c587893915411ca65879471156907060ac872905a6264c0ac81c1056a28d453d939f01e203a4a494729838228843948ea109362a6c5324729836a07045478a210b7a083451a8a7b01d2176c078907a838305640e083c3038206d4750849b0e521cbe6ec87110e0a199a394cb7d153631ea0e0c159056a06d40e0939f01e21c045e181291bb11c06072949283830ad45eb82210382126c65594790d3507065eb81c118f5199e23e8cd918d1174e2de94148917213c5f341b5838606d45638a0d05ae2bec073848b040e2c0a245c101059212b421f8878836b122c16b89930369122e0e1848b166a174c0af8bf48ba7070c41d448b8386291c3668c0084e7005400494c4836b070c0da8273158e283455a8af101ca0a9c24d93d10c62122c0af8aa089174c1c1088e6d0e2209dc3944273836a070c2e9849b09160b8c9e8863104e603944888701121d09ce24d93d10c6250642bc82e304e5122e2458a468ba7057c448427382be0394152892b042e05a411c873f0e8a4a2439587f704e606fa245cc010d9a057c59a41b5836a2b945068ab525c2124c4cd41b58386174c1f682d70cce0394155872f18be12c4164822126121c443828741036a122c098472f89261b3c39784bb05920404a1185328ccf21c453245d3975a1b3c5dc41c18b02336404787090e5607021f6c83b17e9070e2e98811197e070c63b849b1616199c162829f07da1d843829367194d038615f829f01c120462e981c318ee057c4714257895e170434188110e5a095c3ab48e38ba62c2c5bc81130ec22336382847d194d09be2bc826e8ccf3a845e945d38ba6238c2e986670386057c57246678ba62a8446682c105420b843b087051ca62bea2e9c2a10386174c33382190386057c15082bf125a0b82333c2a10386199c2e9d40709363a8415f82190ba61d840da93c48ccf24c466288eb1262126c66284bf025608643438a1d263a4bac9e780f10a9a04bc9ab835d0d2e199c313866507160304a4f493183862d4c089892d8ec21c147298c6891d70ae474e41b581ca08840da40e181ca038411081b50ec122464758a348ba70afc1fdc21905c108be25993ee837b126c2c992810d2e) (q (ReplayFast.packedGroup 6 0x28c98388fd0e2a1cc439940ed856e4f6c04d89bb01d91cce0d2820928191cbe16684ef0b6e070457a8adb15fe0ed4394c48312d91be6710883109de01c42e3801d0ac21be2380d40f03e11be61e7861c8c4f14dc13a81710b16189c52286c1150d189e2c58877040e13bc33385b70872189c36486f90d8228440e0c1c103e11be64cb8a41147a28041b4c3b506d207c2364c28704f64f6a362c44d119d199e7108659106213bc2e38977003a158433b45df8bbe151430e453784ea05c43338537182a1b0411f8cb68a6f008c3be86990d8a1b04150853719311b161fc877d0d32129c10382bd18421e2c606469f98060ed45f4469992821b0454846678d86199c36d8a450efa1d64210466780461af436183f90efa081c4a082bd181e533c4b683b91809191e2248cac8c4f121c2418a7e8c2b1854109820b141d1856524820d1401176652483b914810e86083856e8573171c4bb427582e20ae450a85d904ea2c9c24386b316521f445908b1d0886040c164856f076a2c6213ac275057217640b88a15163e549459286b716521f44590813f163909d62ec82df057205c418e8b1a827f0f5c08184490906129c1dc84cb0ade1f0c3e2827525121eac36983a1027d176615c8b170d861aec3608b2516522c9c2ebc3d905ed0ae626d8171057217644d384a7047e264c15e81012a52039c48d42b989b605c42eb85d905ee08fc4d38b830562040494987110e0a264c14393db0571176611f82670562399449145d7847e269c4d944db82e214e2233c3b50add0ae65b6847d154905c60b882b908ce136c0a88b1689b7175c0a884da8baf054459b877d0d7a2ce226dc0031659119e26d8151057205c458b8b3b00ce1df43598b388573054415c42e580062eba15cc2e5057205c42338b910bae1af45c98a1d1d3a2e3498e829b1716041432589531ca1119e0b882b908ce175e0018b8688cf11c4172c151057205c45ca846702a20ae40b8806705ca0ae40b88067172a0b3c55481a5121a371414d8b891716394410482570e05172e5c886b7172916f65ed86b317b1169e17f90551c61163e5d286b31745144655c86b3157510365df86b317790b9637a890c85730b940b882b886af0e6c20a42b985ee0ae464d840c84ef09dc43d42b982a20ae426084db13121b6c98e94830c96128428886bd181e04141ab8e508a23240c4848c0c8947033493c43a18742072a220c5c112fd0fe6483849b0a210f6e21d844117c50e9e2df8c0685cb05c417283a709460544483806708d6520c1fc86b307b60ed45f543f982a20fe41da8bec87f3128c1edc489112e0ff21d3c15113310b5616a899282e305c41d383f905ee11c41d3817107b510de361953a874f0bdc1d382dd02e210dc3618e9d05360f641038bcd178a110c4e14437874e05c436186c108e22f621d3c0670542122416081710d761b045ee86f511922aec382820b110105c617b8171086e163c47586c3074d163e23884368a233a8448344378efa1aec3608b82881b026c15b931d25d615342ec4171886e14440b8851105730eac15c86430d324bac74e840c8b0b1274313451189b61b0416082a10a221b0c98e8cb70c960414208451185be13044c444db85ee11c61e7814d0ac2166c30e443785ca0b7c21b890705ee11ae15b85a3079e4f6c893861d0356157c2ef443785be23f436086bb193a101e25184890d761b044c881130ece1e9c26583b518b50fe63618b2487b71aec59443a78d822dfa1c4c6bb0d822f721b4c73309950ba63608bd885cb1df4033423f9d42126c17b413d82020e9c09e81e303c2504211ed0df27d642f211dc3cf0136168c4a28918839f0b349f1419f923a064c0cf8fb883930f3ca4841c7a8264d0430a41c5832e3fd20e0c7310eca044a064c0c9036b06d448586a6836b0cfc1a5834d1eb506c67ba94bd06723d92064d1611ee502d62258445193d0286023830c80bb05a450640458016172a020c1b50dea06d415d8687008203240958045034e101c05982d908e234b412081ff044a025c02e855100d620b405a823d08c61a7a022c0c902a206d406480410b120284750848102e201140d88d95038a41840e093eb183e306c2de907a838b39140738cab0d72329a022c1b5019201042c481711d42120432380a101be4aec0c181b122c601140e281c1857e07020e2cbf5183e306c0e285bd166907166058c1f25761f4c2ca8ea108c611943238589038a304c2008be700f20bec99781c707124c320e3c431086e19d42eb8901222107160e287b31d9d0706150873d05c106c61f6817f1d222cd20b8c589038d05b6a5088df207204747794145812e345a064c041036a0aec34381590192069c75782d3047503260da8159008216243e987d90fe2099c4c9816d1ffe073c08890b7050a1ddc0778015030643547d390c7217a03241b990d9019a064c78440ed850e08fa06cc54d0039032663b821116a50286050821b041e2de2050cb350422306a020c1b5008202842d381510ba203245d68bd3146a2ee406c8bd68193028402081b50b4e054416985d1034e0aec0648221054e51c453d934f27ce059c47487b681b323e46ec93e70b761c543db86df05d103265478cab044227c49b340a1836a010416f80f1288e054406c8369014211ac08890b701da0324072881b164628d45dc814517ad) (ReplayFast.packedGroup 6 0x167c34b86f5079e070c9e781750c6212241ed84e507ae0fdc5c2827502e22e241b484fa89cb2e2c5618be317fa0ed4a9043f38912055409984a107b6139428a85010c6226c426587c30f8a1e4438287a311b2234439483f317fa170427843f387ae4d9c1f982fb170d13c65fe87e517e113961ed84a113f2139226cc51509e10556099809902aa0e261c4890c82ab12840998443199e13640aa472582aa1c9426cc3b509b11c961e781c92a4104ce39285d702661b043db84870906122417b823b08e228944368a108267175c22187b7090e120c25082f708e229040998cce8f6f101c17b47b3820a0faa241c1710905115e9af897d0e22082c382845687eb4d7ca4d928916b60fd457643a189120e820a1c1432639072e1cd81ca890728a43608a38839b120c0e6469fa19642d40c681992186453478846478cae3972242c4851065172e5c986bd17210fe61fc85ca8b431f1c0a645898c8e1a7a278c2bb0b1216842788501288e187499e93010abe23b21d3c441074d1eae16582c71675177e1e785a30bbe449a3d3c5a31232072404d915a8a27110c289478b896221a2251c037094506d621c81b4816b113405a41c984760722246c48d126d1cf6161873c8cc3025c330422f894e08ba2e1c4a70b851e1627488608eef09d45914487845a121a076c22d01d9000e1b280028ecf0aa44c242e3956e2ae455986b705c62aea3b2c4c703111d760b48bc88eb305a45e3447788ee3f040dd8fb088ef456423b91c68e8f160c52f47458582289239fc57f19011cf616882cd16751ca613a936716611c7e55b83b9155d101e1e785cf0dda194c20346c5842a46da352c31b1581191e1e083b917c118d65d083b5177515a638f8b328a73173c69f82290a36210a273c61513f913962728ac326ce2aa2272ccd905562fc40758b8688af33645a743fd8e0a336435d8c6e86bf041c60b435793022baa192ca7d08762a12120c3b9180d08a62e78618835b0b6c42d40958d120b6c11282b70136025405688b8812b0adc0d3809b012a19840eb891504520042057c6dd06ad0266116848701320f0c29c4095835a02bc1af8095010908a605888c083e712840f941fb85921ca204cc099045a121c12082f682ab139c36086bb18b5026617b822d090e05542b4877d02a22004a4188fd01660b6426080991d6a3aac6f592bb08a205b410a84e70c6a0ff204cc4c1016605541e785690d4a200416c86c5029e026405982d9098205544008569079e1a9427286c5029e11b422b94b301de4aec0fd83251156101a0fdc6a50b9a07ec32385610cd608a2323c61d12d201c42648d670cda16b204cc46f08c6026432346c5928e4c3422b94b289cb1a9440082d909ca3aac00492bb08ae093a352c6450c7a03d42034569879e02cc7108627080e02642e680cf00e2128a0aac77d02a202cc16c84c107f226241c592eb263a356c0aa803f26d202cc1c582d91d6a09fc3628569274652a4a8b44d993321b0435d8c9c88af45240bb84db0e7910f6a7886a5087a115c26c473d88a219da114c22901e91c6619b923e89cb0a3413f8d6b0e3239ec5a684e48e6719bc127462781660b64738810b0212232c0b186268e5f534c6b14719a52a4aba387c0e7190918a606680c727f20264066862889cb22ec0a7401985b204ac0d38d01056e139400c403b8076480a0d7c1af04090aae1558489026917be6f3870f0bd217bc936470fa4e617ec93746f98c9a48ca362c947255e1a661468850848302cc16c812b034e0adc00c809b1a5a0902330c1a7056e3642323c0cf0c5300f41c84627835a4eaa29bc719039d136e27684e90cc1121e07684db02e2121a252d1490c39121e1ff8443020a099c08884c108a2436a099c3b5147904a634c86c3128103b607681330252264c36482f688cf2a1c3598a88825304cc09480ed04ea05c411f8467094e0b344d384870d661e2c6524487960e2224388870508fa328a235c2092929119e11f8a870d66269c544423faa4a0bda099c0ed025204cc17e846705fa269c11f42fd8dea0bda11fc6bd0c5104ce0b8827501da04a4099823f08ce1af417e8b0688cf0ac465b86b312de32e217ec6cd0d7a323a099c1330006298a099c77d0cf504a607682fd04ea04cc3e8802308d6008ca92892502510da62539307076a1c3a094c489059a04a4359846719120da46234467859a129c3c5412989120b340948c87188a0da6080846682530da457a812911110da625393070e224a2438287c308fa132c1da8ada826709d401187d102661df41b486bd0d66271a1b4c9910d6e191a099c3690d1e1af43598133195e4c1c9a988b286d3129c3be813309124c1c94487c309960ee41da8c56863b082440942fd81da09d40b882fd00461df43e889930d920c743628368880f186430d83ab8abe01c21b4c6b3094a12245088a5b14ea17041b4431d89122a544e98a5d129e1c143e289d50fea29da17ec0230efa1f4443340ed81da000c0b8853701da0bf418e83ab0d8231ca1d5c3ab0d7631d218ec31d17e50bf60768022831745040c540ed84ea189c25380ed0efa101c3608c8f260e4a243e18489189a0ed417e44078efa0b3460b848717fe0404a66856f076a2f92076c6270a6e09d437c86bb0d82162c076846b193a101c58a40ed8b1603b439746f98b160b3437c899908d6))) (q (ReplayFast.packedGroup 6 0x4fc08b82f709120f8c38287c502f21c0c37a89f7097a05c416c80b3029e03e447d83ea82f3286c35b8c070772132c2268bec82e30a946118b370d060b3c0d293b4827f08b40018129040e09ec011849b039a1a6a001c129022e02bc3f68003027e1b0c5e680ed0fa61df40d6857908422164582413f800602bc08b87ed02522e3407687d30efa06b42bc842108c22b12001c0af022e1fb4094822d027e1b0c001842102be1bd45b981cb160904fe05781170fda04a460a813f02be1bd45998bff158a16fc10683fd1026291209fc117015e30543f68129084204fc59985d117fe1b3c562413f9092164c4264129822e02bc260888f027e50bc09480ed047e1b0c2e54129822e1304057813f13122714094413f8db61b0c3608cb6822f05c408b81c303b1045e08b80af027e008c04c823b11fa1c941c44171822e02bc0768179004608ec0e086bb0d8205c413a8aa7170620845b78631262609c43ca4171822e02bc0768179004608ec0e086bb15a609040b88a3b1576082c24483b1177e21cc728424183820b041078489105507060bc8023022e070413a83d310420884a3c8b30838302bc0768179004608ec12081c114522aa444483f326a60aaa0e0c1170f5602bc0768179004608ec0e04241822e1eac05780ed02f2008c11d81710383070441081cd8c6212241f983e72a35070647e82a7044206941f187030eae1a0c3408c2482f302bc0768117027e07646e2823b10420a6c318881b02f21aec36a8b7717a22c2424484c482f32e3456283e302d24e2209fc68d0cbd045e3db85d7015e03b40bc8275090604fc2538023047607043608117157107065c48b8b03f60ed45c24179815e03b40bc8023143a13bc103823b0b6e0af40e686c10382129c120811713da2db2120c9ed15fd045e08b811283831b0405780ed004608ec50881c1144907360e6824105ca0c744f68b3085cb27b4561424193da2ff20e6ca171496280452181a50ecd05e605780ed000605e43608b7518e608ec58381cb8226332c3b0417980062fcc1f18703251215a42388a44827f2e343608bce815f04fc0bc80af07fe072c169899302a2073435b83db078228ec15a844305ee040c17380f11792044424d80e70c7e410a0e6c179039605441698993027e02bc1ed82e507821bd40e641cb827e02bc0e586c304820ba61fc82f6848304fc0e586c30d6e128412041cb815e04fc04c81cb07c61c1c3a187090e56241c17b86f513ee0394221849b05d21aec65788af0c6209bc34b42e9815e02641fa41cb886e2e4209fc2fd02f20b6c4c9815105d20f6c0e586bd14722f1c09f8bbc85fb0ba436183db02f202bc0e580990b950ba60bc83db05b602bc174815113262eec51b844302061224164856f076a2e82174c3db02f202bc04c823f02be0b9211fc2e91721072e0af82f682f30bf424381cb015e08fc1ed827502e205e20e6cbdb178a28dc1b68ab682f30ad40bc86b7179228ec17b82c701ce126ca4781cc82f32f6c5e28a37059e05e21e0c5bd0d7a1adc5ee43bb82a2219a17ec3db02e209d40e58487015e08fc17b86f5001e195c1c785b707761c7c17e870111110bf651b83b9145d08fe1ed8275058e05c424380af0912110c082823f0ade18d435e83c1174508fe51c86bd146d072e250848703961b0c35b823f172a09062218241199d08fe11f81cb0d8602bc20b82fc877f0ee466742fd890e0efc17e8434877f12241df8274886b10d45148b890d9a2aa221ac44309121284667898d0bb1105e11f81cb015e0ffc1fed31d0cae4bac361848709820bdc9ab849b005603c41f986970cca198c85085f7213d072e11f80af03960ff2192c09d09ce20aa0e5c41705ee1bd40e58324882f0f6c0b843fd890e02bc1fac4a11722110c2c48cce8743207c55b4369990a207c57e4325944609d4a4d8b6a8397027424483250efa0da40e583f51775072e98387110e261c1436e83a1156e2f14083820b102610ec0e5856e87434d9c3728afc86d30a8404e8a7d09ce3f3451b4325813a12841ff832506d20e845dd8af3082e31821d0c4a1260e1c4c36e83fd087612141d08ae7020e082c0e5881287fb2bf43758c6a86d30fd498387110e0a4d9c22b8afc864b12241928a670fae54cc4df423f815e12242438443047e0da436187b317b10da622184890f66172a11fc44309121af436087b3172104ce15983cf27b6026c2d18739035636bc30e82e7086a177a057c099026608fc099815106d2122422184a107b60ff43598a39177a2224082864f0e2e144c057871287fb12242218a3b177e040c164856f076a2e921edc489077f110c3d9436986d208ec17b43698f6e0ffc099878502a2044417b81c9077e110c2608368877f061422184890f66041413a846b13fd0eee22184890942333c26582750f864a243968ffb03e227fa1b4c10707fe114434f415580e205520bad0bd218e063485641558c3218742e383be826702640ba86bb02aa04cc1b483cf05ed0ec65e487cf16dd0da6221848909420ec424d859f03861a5c31883bb07b622bc5df827502e20da451d43db979232241da8cce8777311c4578ba48763110c26c84a107b60ec41dd88a2876330cc1d88c3c87b7122426587c50e0a4a0c46183fd17660f6c55d43fd888e0ff458043f381ca261a1edc489124105d60aa83f30936) (q (ReplayFast.packedGroup 6 0x145600186c68a27000c64f451180063102286c00318d114060018a7a89f7000c60544f980062da2278c003195113960018caa89b3000c62444cb80062a0a264c003182513160018cb08983000c65944a7800632d2250c00314ad126e0018a648913000c51a44878006291a242c0031515120e0018c1c88fb000c5fa447180062f9a235c0031835119e0018ab488c3000c5d6445780062f0a226c003179511260018b8e888f000c5e9444380062f52220c00317ad10ee0018b0c886f000c506443580062bc2217c00315c910860018ac6882f000c58543c580060f12207c003192910360018c92880f000c60043fd80062d4a1fcc00316e10fd60018b7887cf000c5af43e380062cd21edc00318ed0f660018ca687a7000c53843c180062ee21dfc00315190eee0018c528773000c60f43b580062a3a1d8c003197d0e860018c7a8713000c660438580062df21b6c003161d0dae0018c5086d3000c62a435f800630da192c003173d0c5e0018b4485fb000c56b42f789622eea178c00302ae2f4a174c6b917c50b8e845909b065e424a138cc5706d62fa212ec1a7289e4a82120c003183a090412e844f182d09760018c1d04e20b241ff835f095a09045f587f70e261b7412e82e285cb43a4a8f90f085c710e420783d7181d09060018beb183a044c60b8c05062a090452582e518420edc171810305d20f3406682f100f23d9a178d337064224bc2a7854921ee43e42f190f485d348cc99b90ee85cb000c1208a4b183a0b945fc8181184a0b440898c17180a12a45f583150fee0b8c08187130dba193c20a42e5800630741e882411496044c60b8beb180a0c541d7876316721be4171cbeb0872111460b81138006307425a8beb0226303c22580e705c62fe417d908d25760b9498680d7085e454c21842e597d6303c5fc82fb089600e403c8f5885c7000c3098c1c8557125c2f64113981e000c5f58c1d096a112c08984d7083a2fac22580cb070e11dc0ea8aca854b03d41c282048483000c0a98c1c8227000c60e84971ffe0be45fc830b24a64bc4a5c803d03aa2b2c089808f07a23f9476b834f0481044e0018c1d092e2fe45658113011e3f9a13ac51b223109c60a98a4a8483484c9298fda847f292c3588a488473305c3588c1483f71e8435f8b6a83f32cbc4118b3083e70a8c10793a683bf31845f786bf18c5076651f86bf14cd073615093611ca5072e0df81c0838712640ef41c185b64c420dfc839284106d613d90ae82f3000c6608bd7021e32aa0b8cb4b18660c6c61e413f80063a0a064c0c9036a04fc3538343243d04fe1a794e48253094c31641178c1624fa089cc21159616045fc40ed8d7e1ad454940dd8afe15f455f40af8006325a04cc4410131029e04d84f881332cdc2dd8b2e811b0b0c3a240678136069c15981d70b2e074448a809505ae04bc35589352162118c2378009072203147554023853a4412007c0c1014d000e046806701da000c0578113004603740a8809907821a3c15a800f0dea126c9cf92fb05ce1a6c08b82d3027e09d433785a7229a1cd42ab85dd1dc205e417180a3041202ec51540dd8006019c0118113011a03b4057826707821a3c34382b5279e003c37a849b27ce4e7c32d869b0c7e19c40948dd30aa2155c169815108664cac967829903f205c406680c705c605e406e84c9037e1adc4f941bf917e07ec5e240dd873e03720bccbbf0d6e2eea0b8c30f087a2e8435b8ba4827f196c33e8dd30a92544c9b986288227044c00182b500ce008c24d869b0c620f9c1f14129811a03b42d681178a1a1adc450411387c61c0c944808d01da000c44483ba811b000c04c806700465494076808d0b1e044c1da840c822703b400180670046549404c808d022611342c7411380ce000c01183cf013207240c480ed2a4a08ec046851101e2044c073847d20e61c1c0cc8e5682271d743598758811b000c04c8067004608eca9280ed07c61c0c944808d02a2222450986b314210236244898e80cf03b400180af0226023415a8099022e019c24d881b0d360f8c31887070e861bd434e82a502d208e208bcbcd0d6e2f42089c0ed0006044ca928066822702bc0768099022e0f8c38192890226540c9848466822f2f443598bce8227054400140ed800602bc3e882f7022603b415a815102be1df4178800f0dea4bec24f86570af20e3c2db8117179a2acc13a8a330d9a2eda08bc11716ce2dcc5ae8449077d045e08b8af9062e282a08bc209034a0a9c0b481bf115a1c9a076c0af00061f44089809901da0f8c381928902a2222433d411380060bdc16b87d1015e0f643c283cf02a2101c244899303e6055411d865329220e3c6f785b702262acc13a8a33063a2eda089c113131e2a7a089c7ef160e26dc50540ed979a1af45e74003822e04fc0768003013210da001c13f022e03b409481710dea27dc14e86bb0d86000c1f187050ec2044c5c0817912ea08549d34179891212f416c80b3029e03e44e383ea81db04fc36180030252045c057942f09de287407685b702f209d451b8bbb0f7a2ebc37a83a082f304a4001820704f613bc2db8a1d285e04fc361811702e21bd424d869b0c621224192946f06d22daa0b8c023000504fe08b8171027e0ba20b8c13f0006045c057942f01da2e445c48b8b143a28a41dc81fa827f13040ac81290006) (ReplayFast.packedGroup 6 0x11f211ec2a3055a1082119c48908c20f04374877683df069c06280cb10ae06d40ff41558f8e03d447b414780820496119848303de0efc09e8147098204140aa83890c9e08f42218125088a0eea11ec2a1047a193c25581050b6e0eec22282570b1e170420742578166080c207817d062a1d4c130423d857e3b3c40a88190e9e1da46e782e10b9600641a941558542130408282bf263a200432584110b1d05266ad8154828f07bc1df82330906287413681490216051c12b8eab047a069c21d423d857e085411e425781f2103c1c4848305420afc2c7820f0f7e1d7c3a5827704ad09b625e826d01661eea136c4830b1e0afc107823d839a13c2119c1ef008205441df41ef83de08f4020844304420404164840f01ca0a9c258812126121c4438987410e9e08cc0c7825a847b099c02082b10202399411e838883df04f4020824105a20afc02081ef09821fdc38992890e9e1d7c136820f042a163c6db843a84db040415f804104da0b842c7826b10f507be02088750b1e07bc2074353842a10ea168c04107120404020823d877601e47d182d083df083c0f7413d827a0ec4242810105920d4c11e43d985921d5c0d193b2876305442354353881a12c44d6423d85e211ac1e18151090a1d141fa817f07b213140888ffb0e261d3c1a98dcf0c960ec41c785b704ce08f21ecc151090a04f43e883b109661e841ec474582021d123aad2eb02b111ae23584c5008240044c4848488d7041409e846b054623941ec474582a21212363c4c9095211c401593be8d87101c25484af099228741dc46398c724542360d25d24e20cd492341b183621b0c36086c71ecd1cfe2f990fa8d7b1af41a0833521c11ce624c8040882f10ec20b86b106d900d61f88231036e00d2136c8750dda130432588b704d64a620f7c2c30b1e028c983871525121cc43af93a704da172c0f7473784be0efa39ad19d133a41b2394c0e505e11c7e38f9089212e0d1484a471f8e3e427c196908e8e3f0ce438f472797d2310c15f81cc8e4b1c9408d9077067241c2392d0c90672433238fc32f21191c6638c871f24c60cac916471f866a0cbc90e4719a47a48441a0924e8e2f47ac86b811d1e8d1bee8ee91e906623d2237cc2690ee51bde07384568b4b05fc59845058b4a1412375c13f084108de154863301d208da239c2b703aa11cc0e846d7896a113c36b45898b1228f2372c6b915291b6e3588bfa849743647a4811d23e9089e15b82270c7a092a0e2c1c51dd2403c0c79002838b071476e81911db507160ce81c48dab1b548c1818f22891b560ce8197220d1b1e36183351efd1b0e0d886c106960ccc7b446c1869e0d3438c41b1836252f41a8833b24690dae34e836a813b027415082e10ebe1d8494487051ca629f45b584bfa60e32120d4d351060d02660d48099184510168c0918f0816430a201c403080a43f220fc17b2661019625f88a5083e019235ed0f121da0cac87346bba3c647e41b98fce88331064a57462d820a04045314629880e1afc20745ab81da2a422c4c31b17c112fe45284bf06860cac7b444bf9eb60cdc90443db8ff24e6c18343a7857e0f8c166848686c318b435f8628835302641d38b3a81270a4c46240858352024c04283610b5508761ed821d02ae2fda10ec4bf043a299c1ed844f18e231ac44c94fe897f0f6c2c484bf18fe31842578c6b0d671fac729458982a6299a25fcc6b043a299c25f942f16aa394c3819289260e318225fcc7107b604140a98111185e0fec6308315088a43aa10ec15307b506ae25b8287034e06ac10e931087f70c849e9854f060d04f60208588824b049422983ea804704f4011425f8d660b7425f868900821a7409585e125ba4c74325854d0d76103c0a889890906130415f8105062a111425484150f6a1da43aa929f04be110c10f826b0f5e0fec21d46bb8d661aec35f931d0c961a740a88407099200ac0828315095210543d68705055e394427d46bb808217840a889888d6f0db435a84208d670544353c0410bc2223a28bc5172a823cf228bc517068e0cec8d3469fa8c61a7c8da8351236d1a7e19d833d23891a760a9804107761afc0a884708d1b52e446b468388ba1a0c507445d960a117456494ff0e221c147298afc88bb117417882b104ce1a3415e82e68d1b105c22e82f120b62c4458282f715f9199621f86648d07054c20b445d95fa1174a4d8b0488bb4d9c38182a702024a249498b13285e2a8c110930908ba523233dc3d115910b4625982d11c220502011c1010046234c899466581d221522c0c4e91d750d5e78490db023e40ea045c3570116160439f408b811631fa32fc9d1140a15fc534465b93de299a329c2210c664aaa119c22101ca08ca31ac3c10912028c3bb462985420afc6d083be8533147c292861c812f0adc14c87370ee2025c314462d898a1afc260462984fa3832309c09b07261074a9c45ed89da05522e9c09b0b460f3c1c94447910e0c82178c44705e2054c51b42f7895a040c3c042f185e22e445e28e530e064a2417b93088007000c2e945e380061bea1f6c00307d90176001805c8083000c02045df800621722eec003216d176600194808baf000c72f45cb800637022dfc0030ffd16f600186f68b77000c4ed459780062a822c9c0031441163e0018b7a8b13000c65e456f800631e22b4c00318bd))))) (q (q (q (ReplayFast.packedGroup 6 0x17840a3905b056a09fc13d83d10dae054c08893ed011215842af93410cde20841848d3b030a04d4a8481750ad6528c0cbc101032d04d634785e1028e19a4337855f04f6022413f8d3b030a1584410830920b64fb49a086ad056a10e41e886d702a60444193813502eb18b40ba4197a15a063485e413581e2044418294a30e7a077c111819706de0c444048134844706240c6916e83bf479c83f91db21aa102c40d4197a86e0dcc19580c71f9104d643c83eb096612b45e8412384b60b8a044c0890081034e07286f68113048c09a849903be065c34a81e90b3218ec3458223011203042cf84d709721b5c82d939b061203c420f82250622206c04b844501a610140ca923e844b1c7c404826c832f088c0918089018204d432484990d3619dc13d827f0a9a1ff40ff89288113077c2cf82230246166409a849909ae12e436b905b0d1e4e6c18480f103620c440cb86770a9a022408888090c3e412c81e90430eea3bb20cbd05b0446048c09a86d7273606c418880f103be16649f6863b0d16504c112882f209a41640cb8eee844b41dc827819d1de5077e09a82230c3904d630584e303be19c409184990cc64fac11184d715de1b5c9cd905b27da4d0425c80f102221cd409a82251036111412a818d080908963e494a2826b416c078831104d640ea091c1230c1619bc271412384461b5c9f6905b0932089441084e3009e1a6c078829b28264e6c130831102a6044421c905b02a608b424981350e0e10ac4049045206a06740914261844a208427194b904461b5c0328153083e089441084e32972088c82d93ed28260bcc07886d704ca096c130881a84cb099467b8cfb0cda1c64171881b0336102c91a425b84b6425c195908e84b70cd412d42658d7a0992136d0392082411481f85bf1fd909ae0a9880884cb43c4871832f21d1098608286bc84b70d04844423586f20dd4845422d97be30a45cb8a4f0cca30aa112c2230c76190433993ed20b6256c28585a684470f440204097812e15ec298421f89c601020efc641107d076e18d8c3a837f083c01282c1039a0b7c39386bf1889059e35f8a5a804b19240df8167079a0094163905b03be076c10980e11056124c56741df95561c2c5cb41db893206ac271869b04f61ab498882070c1a192c625868304161c820d5c6310aee51bc2498c2882cf0094163905b27da0aec9fa81ab0c62032c0e8816703b6084c178946f1885076e0e6823517350096012849903b62af49f686f50d5e2fa42c48bde83b7009482d8b8504420b1c24c81a5287e244431884e30d3609f413d86ad0dfe4c44306865717d2141454d8bde837f00940df8b2b11fe17440af81d997d22af45f086cf17bd06fe82d8649004a0f341e881bf0396070401f864104d219fa0dfc2bf20b62c6459e8b470926217c2bb8853153106be20e9014835b083c45b413991b622a207fc3590f15038e32084e281b70d8c2b981ae80d704e407f80e3261601ac0be85570aaa15440d880db097a10b423284d70c360daa06dc0f9021a036c216849f096a12841b482c926121c4c3a7825b04420c94133804108e2062e35a83ba8273038c09c8965097a05be9959330827301ac0ed933901c61ff49b99275229a03fc985846501b6043409c815104d104e603d8037007a19840a8815307221a9c020871d0c2e04f207fc0e3143a12ec035810d01b650bc0c540e38852044407f80e30d39041e9af84a081ff4c2c035876f03b6186c09e40e3a6164e8c0d840d38626034c360840b21ea0cd487740d38672100a04bc3130a620cb419c91ac812b03fc11180e307ba034a042c5e1028d012e0258157035a02543f3810703be041c02581570cc21a2416d8225137206b404a82b70fce4b2412e80870926021412082bf19320a8410d889a810b041c02581570cc21a2416d82251372069c0ff81ad012a0adc3f38085012e01ac1c592c904ba021c09c873b0e061afc9448a4126be50bc5ff413994e61cec3819289285e4d7c6464107812a1a2416d81ad056e1f9c330822513724b2412e8087020e04e425887eb0e7504e608384b10096055c0d680950fce090415f82a1027231f410d83c68273041c0d6804b02ae090425882db0cc21a2411289b9012a0adc3f392c904ba021c3f586d8820f012c0ab86610d120b6c11289b9034e07fc0d68095056e1f9c042809700d60e2c964825d010e05f4083824114d22a4424981c10c9606fc0b781d30af200bc3e088b90f0e087c3a594a4820f012c0ab86610d120b6c11289b9034e07fc0d68095056e1f9c042809700d60e2c0ec87e70096055c04a82b7035a0b6c3308689044a26e4964825d010e069c0ff8085012e01ac1c5817d0b6e041c5248359055e125434081a7056e08b40e0864b037e19640b78a8503a612a42bc802f1172087ca52874d0ea21c143c488070da61b7c09c83810d26188c3f28300820f12542be87c10f1e1c3439d404b8cc21a2416d82251372069c0ff81ad012a0adc3f38085012e01ac1c592c904ba021c0be85b7027a0f0c314810700961afc2434107827a120c10d942f06c1012e09e849500961afc23e404b8d0212c409e857d07660d6402587c1221a1afc45c8787285e087c3c8874b09920b241d2810708120992096c2c902024c2438887130e0a1d3c39d825b0ade09ac2498136812f04b404b42578bbe) (ReplayFast.packedGroup 6 0x51c1348deb034e415435b821512d6431c082844c80e30b64059815304be054400d838b00e209a4092414b80f20092092c041010e049412084c907721124181873a824b010409280870e761ad438180af094e11043c8814b2592026c2db83a10fca00920a5c5b512d61ada038c0c705b202cc00d814f08da0e2c0a9825f027a006409e808d00e2051a046c2050c360a3413f855f0ac20a9431e8d670cd61cba038c0870082173404685790a32203c318814b1ace03d403882992a1249fc032414b8a32371c29a838d27a60192046c61d004a19342b082a50c7a359c49386690119036e0d880248037054c228801a81770a64187401b928e4cc44a39337004a06c4986815304be04f499b802502a20104400856100360c3c06981ea80370b640598699003609fc75a401b84be04f400c89471fee097c09e80b305b23ad414a827f128e1a6400d8019266e4e8c0b383cf01b6097c09e83cf004a04ac0a580cb0b0a09447ff8177229202ec2749275033e095c10a813e82cf0094067816711aa094433881b082cf001469a806482cb1aec7e383711f950196032802482bf10f4012415585f60092097c41508b6104a075c5c9039d008e11082c3053a008a046c71704960ccc19b8f4a804b0094046815517da04bc5f28a1d147a2f8c0758beb0f4212c45f0412f804a02340758beb055e04bc38887051ca22f8a097c025011a11c49af816681d703ac012808d045a11c2075c025011a11c40aa8bed01d60f3432440eb811a00945f1843908e213540af88d10e0e1e9407583d7089e2f92075c025011a057c5c280eb091e11c40aa8bed07ee18c49f993cf037a09ec097931082bf00940468be108e205545f686f5157a162c0b28be905b60b7459586cd14790556012808d0596057c5f2864f02aa28f44318be282bf0094046847102be059e0a98a3c82bf02340128be30966057c3d08bea82bf02340128be308e21b5c1e681d882ab0094046815308e1041e4a1867c811b055c046832500820eec0d98703251205543e884d902a2041a0aac04107760da4046832503661c0c9448dd902a9023604685e102a2051c25089a706d212cc3d0851082ab0544250408d80820eec09e808d0d620da2046c36b09420b2402083bb092a0b5c10384d92a4e264c1924025811a059c0af869d0316009482d844f0a0603c41888111101240ea046c08d02be1a740aa86bf1692296c0ed8c30811b062c0b384b702be1a740aa8497079a0a8435f84d716920234227821304c1059e0af81ad02aa2d2c109869d14ba178461e83ef02e21afc40f87e318b62b740d185a8804b00940c5415f82be05540c581ab04aa2d1c0b3815f0356095462182a1044909560c582bf07a20a8412a82618316073461f88b702a6294a12ac4b7089e077e0cb81be8357057c0aa81ad1696311c16081cc82bf05540d6815f041e2d2a0afc18b0356057c0aa82a1041e2d245a0810f044a2c645a1844f0ccd06fe32c88e1086106ae0af8c570546310c0c581ad18b205545a3822502cf312c22781be82bf05540c5808920b62d1c178820b15b21bd40d593f482ab059c0af82c302aa0a7c0ef8219285e22dc0e68c3e83bf062c0b388ff02aa0a7ca178c4b044a310a0b3c15503be059c0d68c5918661b3c61e4167835a059c0448c5a83bf062c0d6816718b6077c1e686d682cf06b435f8c5902ce062c0d688ef03bd059e0d68c3302aa3364384878d0b06023c407870d035a057c24a8c47187a12c41ac943512a9057e0d6815f06b6062a0afc18b02a6062c47f815514b2294435f8a5b02be1b3c5274155835a059c56e818b035a077c25a825518b61afc2278c5907a205540cb84f50caa51a4435843084ab062c0d682bb27e618c43218ba528de311a0b3c255031612dc47f82db0d56192c0b3826115b21afc56d905b285e2aaca3f8ad484c30b6c0c584b70d56192c47f82610d7e012ca178ba128fe312a130c18b05b60df425b86ab0c96012c5d1942f28fe31320b3c18b140629641be816684ab054c0c541ad835a02240c5825509661ad43598c4484ab054c35a8a5a835b1a840d68255031506b616f86b904e1062e02083bb03160da435f813d035a136450e887509420d7c18b8101039e4a243af81f2835b01041dd82a303160da435f813d035a0c5c6db880105fa128410a88b6835b04140d684a103160da498e80410776192c151825b857e10420d6c04107760a8c0d6418b8082062a12ac2df01121ae40a9825514b20a0c729425581120ba4621422d83b2055c5f141d9a0b607640ab8b8483b3123c0ec862b27e907660ab808903b1077e627836903be316c82d8ba501ca0a9c623843f1ca222bc38487070c621cac3a1804f27ea138c5f6826f15b9077e1b481df02ae2fb2112c10511c9077e0ef8c4e8447210438141df86d20d6c16182f7188d065e23293c882eb12d441b40d589321a1c07180c9087a133c19084f509e60352071c3092972038a09ac13502ea0d441a3908e82eb3bfc1a28ef6826b427c77e8349211903569738013002a2192044c68f0bc2051c82d813502ae09a41e884990dae054c08893ed0112186430d80d5038e16342af802101e209ec13f87351a76528c9c88196826b1a3c2f0814707a20224401868f0bc2051c1e88499011204d434d866f0c3504d634785e1028e0f44044861b0d1e)) (q (ReplayFast.packedGroup 6 0x5c09185fd019a25a2091c0e7187103568b591cd0322447a04bc0250612025c2a792e522a201b40b640ad840e09ec142844f0cce115432c80791d0e1e5c33e4079848619dc2a292ee8097115432c86670276035433b86450486091410382bd285e416c25d804b054201e426b8175092e4caca8080b3018e11cc056809d039a0b843af86bf25122db49838c86815b086c0564079879a03340128309026a10f4073912b00da024c0b6404b8fa201e4227804b00820abc241407982761f440ac87d120b650bc03c81f9022501e63e880d520b6044c157942f0976257401280790b5e30342d282110ab645a206ad42f08aa15149c0404b8872113c41384fa805704f409181dd0382072c325803f00560bc402580d480570404164802a82470a840918e5316d604ec092c20f0139048e381870525121d8498484b10f7e2d82015c02b08a60baa06ac2c901aa2a8c2458b6a81ab0a84164942f08ba085445b81cd194102b60568b7f03f612c45b040ad820202b41058afd11e202de2258024815b0a8416493a7039a1d7c94484be8007000c09e40958cbe196a041c48308fa101c26484fb0d021254111873a80ff01fc06680828127083c10d8b6a8107010403f84d5010602dc020802527da416c078949f012a01e477a40838e720aec34d804100fe133c39c804100fe0aec1e680d50d0e024c056847f257e1654041836303a2002c4a440ad80fe032c05640d580fe010409183cd08f202dc01293ed20b6038c33880f101aa10f409a8427012a05b2091c04109aa01fa085c6090be2468a084c3570f72046c08e8ef4816b245c05a811b023e3c3a00dc01b004903e6851811b24dd032639c82bb0d3502de0ab8040816b4264820811d1df502ce064802480ff010482d807f02ae09a203fc04120b603c437a873905764afc36b93f5288e070c9f68157016601fc2a4866f0a96054c01280b5270a003c0888735012a21f205ac1eb012a527a03fc07f016754043ad89671c82054c005800927f6033a03fc07f08524ee4718407f81e201fc01240958e52086c1f94087877a009203fc123024e1ca41de8cfa80ef0dd46d9407580ea181439f4075a1a217ac866402f867a0092001c00304be0562001c041005e021c2218003054e097c1df840f096216ec35082df0fa2145426085dd103a0394164822126120484a93871100ea01dc22c870504f20254368807f0261021e4d38002805f00bc001405d888a0092017c9a70bc21f4412f8041005e122422685c30206017408882c9261254a438a871301be1cc43c1874f010e03e431a8777042202da043c25f0912113408183c10082178423382170afe1b3485d90cf0eee1604a0990ab004a1934412818f03220edc392835480bb178412f802f09121f442268103078210a402e8467042e04448648067862a009202ec17d0fa2170c16b80411bde019c0968087016500be2f087d105ae1a2412f8041016a22342ee811102124ce497693bb1a620054004805d0566069c03392c9126a032c017939903a642c4032402f805e08ac88c405d84be539c07a805d086e085c85541098bc21f4412f80b50222177402080f901ea017421b821701ca42ac9bc903881f3161c03380bd016502d63e882d704be17740888def016a164c07ac5c3136d02d610894948007000c133804104be02d41c483b508820394164810111f254a2001c5e1016a03d423483850422176c00191a281eb178402080b501ea105a05ac25f00821ac405a83bf0b1e51c41698993088503d610b825f00820e241da857f0202125486391a1131e4cac1d4844111e613da05ac25f00821ac449c83be8167069c16982b3256609744978d3a811b120424a84930fe615ba03dc0e501ce2ac2038cf4721ae0464840406b8bf201ac7d781b91fb101ae0db81bb228d00ee66e80e50df9006e37d94371e8a0cdc8ed4019969a4052000c2d90166054c12f813d02a20004738810b021200641e787a702c6189c067803b0c721dac01e84a30b3604f475a827f051a033c00d8e2123b2235415280f500d6080a00dc26901a6420c7cf908120fe06847f84019804a054c12f8001028e04f450e804100e21ad40bc8019003501c616c80b302a6097c0a880011ce2051c24a8a1d01f20ee420386c308fa0b2c1ac83af00e211240d983eb03ee14cc381833b0d461972038c15302a2101c23e83af04be04f400c825708be13ea015c3eb0aee515c299400182a6097c09e880102a2054c020825f027a00041e7864d004a032c06680b305b2051c01592c90032183c30681d51ffe1be2015c2af092a006c01284c90772101c0158257062a193c082813724fa04ba00dc2bf02e100060598071019e0004008c00d002a01ea000c0b305b2006c0a7846f00e20f240a9825f027a05441c581250032059c236808d0b9a033c231812b0c9a004400480611c9a0a3405a8001094902d61468025027a02342e680b5019e01040078d6b028e0afc0bb82a50c5e19ac33685ad12b20ccc1a586c5027d05de14c839102e31ad409f94c9074102d6322863d054900460128011007600e46f593bb051a09fc17a94b311aa19c405a85ac82cf11b40468407077213242db864f020a3b3c40a86dd0d8d04960a980b300360e2c0a88041024a090426483b908920c0c0d9412582a6097c0598071019e0b6400d838b02a2) (q (ReplayFast.packedGroup 6 0x3c847c682310d22134c26a86971efe02dc5e3422381a6135418480d309d20c2c00484e125ca0f443948605005501360268f888437047c012814f0356422c978909a837f02cc9d081be824304848d591bd03623cf207fc12f01fd041e2318465020d085627d815508f905263648148842747dc8ee817123d108460dd81672491075e2498cd9274a075a0a4c5d31232191c1e781492161083616e825f027a053432383cf0bd9081e1048206841709ec9b8420782d20222102c10101c107e626a80b702aa3d620fac1a1029e409a0dad02b037640720cbcf6f02c63dea090c1210356012c79b41219e7600948d440e980fe24ba044d11302423c54074911b029e447433580e9036a42ac3e5912502423c5488d814f223a009488a851f032e445c2a481ab03120a5c437867119aa448488f9123088e022429d85670a1e1a4431086a313ea04520cbc121032e3c520dac1b5223a048478a80e9223606848539116836b048478a80e9029e446a090c0e9223606d488b8179024106d609080e9223604e41cc911c832f03a40d0911a82c3065c30340e982c203a43d480e9223a058478a802f2672445a0b0c0e9223a03340c481ad031644549ea9116824303340c440f780120c3a074c6752225037e337872e81af035c33c40d9855a05a407486330dc6123206bc4db1ac5025e06b82390d72025a06bccbb10523062026cf7506ea3b62002c2d502ae021400282af03e20382002c2670786264c159828701ae00142c88157050a369415e836705aa013403980cd01be19fc33e80d90c35037e080855f01ee18f447c824d01be0482026d3db116a07d402681d1048e19fc308903302c1013602680cb044e23d405940059c92258c0da8005018e032c0b0c89f02960a440a2c04b1e95035e1598993050e4f6c0ab808504ce0a14145828906ce0b5404483c3093a05844b181b5028a031c065861d0c3219bc126923101be035c714847f0e06127c94493090b26052c6f941618af212540fc845102c219e40fdc631055e1a4c402880d25121b84459891f01c107e633786690abe093494a80f701ae359a0fac24d021218f408881611c4a03da0f8c0b702962532070c1f5148607ec50481f114fa08640fc80e1146107e608781f883f701fc0fcca7f03e229f40fa86bf148507c60fa8a43011229fc0f886b5150107d60ab850083e314040ab8a4311fe287c10784b7002e04444ae8a7902fe041485d41eba46e059c90b41df80821cdc0a341db89f6140445b851283b3139435a84fa82670f5c099840683af023c2c1837e81b3189406c41d383a6075c90d816724b5075e0bc81632449074e922920f009648ea0e7c18b02e2486a0e1c76508ee05e403541bf8b5a25a409c804b22f646b40c6913a804b0d1c01241bd869200920ddc345004906ce1db802483630d0c01241ad868200920d5c34d0049068619d8024833f0ce40124191866e00920c5c335004905e6199802482ef0cc40124171865e00920b3c32d0049058e1958024829f0d44012413f869e009209cc34b004903ce25880f2826f19ec2104133896214da053c0a7026504d6929868c8263005c1fd400f819a003a095c60b04e9044e28f9316821f416c02040f3859e07d206ac2db0ff502b684e82351f4102869dc951f0165025e4148cb680f3147c050402380462a12015c0250a2e4bc434f4023802e00ac60a40178046113c25d81df0fa2008ca178a1d07a201e41038287019609ec04b8455079a35e488c81d7015a0eb422780170976196406a811305e208743748b6b021e2dfa06ac7d1004650bc50e83d100f2081c14380cb04f6025c22a83cd1af244640eb80ad089e03cc06a86bf04322bd2079c7d1004650bc50e83d100f2081c14380cb04f6025c22a83cd1af244640eb80ad0056300a04bc023040e09ec22a844f0932192495f93f30c8201fc1e6935c80f3008ca178455089e12ec03c84d7012e183c6bc8296812f008c25d844f00f2135ca178455002e03c407983cd1af2025a03cc02308aa113c25d865908ca04e2025c33f0049008ea178023010a000a011c0230096000c50e80170912088411d8501093608dc012402380f20a8c00b80230eee0f9c25884f904424c2431991548047287402580790d02005c25d8659000608ec095802308c208cc097c3af0049008e34080228257008c1e0407980961f4400b8449040e13ec13d82871015012e00b87d104d2000c00b84bb0cb220c40c284ef040e171c14285a70ac200741ef88930cde06fa00bc4bb0fa2388400b804b00f217844189425143a199c0a384ef040e19d42db85c704f60a1c00e812f047a04ac24383e3080e0c74210412b874e04aa097d3db01ee14ba095c12305c21d7c944872d025610dc0f88592825704ac096cd7d07cd04ae98381f10869048e10a820f0b2d01e600b80028097081c13d828509de005c7108659009619e400188310571012e2a294d3003a171c00140178cb2113c00b88a708aa1514333942f2701005e22784bb055619643e8844f285e199c103828504f60a1c50e845520b6005c09186770cfa191403c9119250a012ca5141238a8a158c32284c28227035435f821904262a9206ac11303f208343528abe815b18542738a16802f081c143827b050a113c333942f08aa416c25d80ad04a2092432286712232257494287a901aa) (ReplayFast.packedGroup 6 0x68c99382fe808303ac2b68041029a001413389930b661c74293897a820f0bfc9c28e3081d716dc000861d0ac2157c08380eb025a0acc49f828d050e15d41f082e7080251cc00e412da68204b2075c0010c3a17840a380d30106001413382b113260a1407580df0c9609cc974843326564aba083c0010c3a157c2b080a71c42001413382b113260074142872f01be006433181072501029e0e480a7025b034c096814106da51c4233412d82861ddc380812c8287020c10381690286164a069c0d3078604ea069c0d3000208a40a6c5e1028e0abc0f880d581060384272947108ad034e00080d502760f0c06985e1028e38a438192890af204b424a82af05a61a0404182210ca60f64070413d8bc2051c24a808303f504b604184411bb21222075c0eb025a0694380814d027903ae04184370b2e10d408080ea825b04b497183fc82b308248b141519e46064c887412d810604b42c9413d8106126c983856882770564041c151010604ec0ef82af03e20762041c25f010604f20d1c61b040201920c1c14f236d03fe2e080ff01c105261eb843f063104ce5fc86b9190103ce0d5804b1e32063479440af835605e40258f54811b0d6410480f280030f44099814900820f3c00083ad011a1bac05786b5030502be1d081d706b202ba0c1c407030611f2099c1a3011a05241e883cf075a04cc47c87a126121c443828cd90a1904ce0e381830265071e0a883d2834702340a483d1079e00041d6842f086a0db41ac84af02820bb42cb83c3136e119a0c1c35903ad0536104849082930f44042414182a210da099c151093502361e880d880030f4404681330002258c0a64133811a0f44099800180020562099c611079e03340a6933907a20234062860d0b3a1d540a585e1028e060c004830d04ee052c0a081331eaa3b8c7af86b5074602ba0a0c149042a052c7af408d800a05341e783d1019603140a8808d25661834991408d810a0abc340808d05664fac9c8927b071e07440d381a3058e05049ba8488829b03340a641a78eee0e140a894710b2505360d3817f07a205342f081a7028e0abc24a868102963c940628edd03c24dd20a6c14d000a05341e881ef034e052c0bf81510c6a031476e414d87a2069c0a6826906f611220a6c3d103de052c0d381590bc2051c15781f1019626ec27d820f1e4a053435a83ec834f0f440f780410b1e0abc0f884f8830b069c44a81fe8267083c09941498772101c2e083e282874c841c2414191f2034c3ef413387fa055427c40f5816e017428940d981b2269c041815881ab03542b8853881b3020c0ac8141002e0b5c07880d30266021404185dd022240e406c85cf0dda071c33590350336411206cc1110bba03c40698def206e036424485d90eee170c166887881b3178c06c80f50995036625489b701c2036421b414181e2034c00b80830bba044481d41338106005c04286811b6e05240a18185074e177409984fb0546083c0ed41338266121c1e984cb09360a8c1eb84a90f621efa099c5c302824a243af81f3026506160c283e282671324099847c830b0fe427c859307fa1e741f341439b6e020c00b81110bba021416b89930f0a03c40698185207237f40c99036824703340af40838082054450e820d0286048c12b80828247050c00082bf04b6048c0e64143a63a28740a6803f041a050c2d080cd08a204d40af425b80024c7450e85e1028e0abc325851309f2041412d42498492097213bcf371e7205c479f4275892e19420f5c0cd073209d40f5804b02f2482a13ad2572442058c92042718a8a158c9d4803f04a9084610882712492058c92f4271835a05c491b4211a44e482c0c59216832f09c41088197033e482a138d22124da05c492042618bd20982137d1dd23ea00947a4423f847e3de2130c261235109b6939925102ce48ba135d1af2372059c8e340a39806028c5244265a37646c40b391c883cb17a42b381e50a7e171202dc05b0a8505de0bb92131eae0684902417784ca00940bb923284cb3d940b38f7284bb097490b423f847e4862130cf3b02ee46ca12ed23702ee3dda12ac307038235e2128d3391e59093612486010bce46c40d88f42849309240b181911eb9092690581b11ed5091e0bc804b1eaa3bdc853811b1e15091677f818b1df1090e87881b121cd08fe0bb81b1247108f633a873281db03b437285aa847708fc526416582ca48ec7bd8177243508e60d681bd1ef508de92f81b11f1108d60d681bd1eed08ce1198235033e00bc7c042359ed6053c92042339f1249b40d092488447088c8fc4231845a3e047ae81bb1f1108b61169221029e489a116c1bd004a49b2115c21d1932160c5794227844e3dac7c081671eb9089e11392210342482a113c02502ee4902112c1b103564882111cf4f0362478a0cbc211244d05960b2920f03223d820b2c1b1032d01de35d807702c9086e7a891fb032247c206ec24101ba2b242bf87470439039e07380e0824f03940738bc6809b03c409394b909c20c242748223009a086c3bf87288437021ca42821b023200bc2fb9257246e1c8c879404d84460c2429484e124a652e429692f1024e03c4026821b023208943bf8729010e497c069815707e6134434b818924c208c434888f1178d08967f2926d06ea4952111c3090a521384a5c852d25e2034c0a582231f12)))) (q (q (ReplayFast.packedGroup 6 0x4a8404a81cb0461025610e822b012a0d6425883a50f261c147298c388127005c0948001017e4d5c96d82db0302024c9bf85b126d61ce40f4827f0082048c982912c812704a40008017017e4d5c96d82db00fe04ac88c852501260266020812281274ce40c2406f8132034c0008c03025208741ac80170b6e0eb40508a490f162cdc0208093013a068c292851f0a52087c037409d8132005c0948001254a0c2204cc001002e033402080930396057a049c0d30002300c094821d06b2005c2db83ad014229243c58b37018a12c406583132672153c09883a504164b6c3c992a10e0a336409b406f8252000409a84e1070e03741194017802e04a4000821d008203340378fff02be036499c8093016e055490f819522f1024e020806f02523ffc00b80cd02be031499c8203000202845b58131012501be00080c501420334020801701a604a410e806f02be4ce4101809d029607045b5406f819a010403780170252026405181e102963c7c0cd8f7e81470314051820303ba04a4065801700de033404c80a100ba035407f811d033e066c78d411d83b23da476c8ee900ae14f41d1850881ff068408f811d029e425c94390ec81ab03540d0818281ab3ce40cf8f3e814704a400b806f0082033406280990146035401580ff029e067c7b681e71dc903fe0ec81e703ea3ba206ac1e101aa03fc017902f03ce49ba07fcee703ce3e0a06ad24303ce4092051c00101a62cdc15081f116d50276a5d80a3038902669728009061501be020812909d2005c0379339019a0c240af406f819a005c037812909d202844e780b70612057c2a9817f012704a4000821d01fe3212037c0c50406000400b808d025216b47ff80cd29a2036200bc0d30002005c2a485470a96010406680a1018a05fc10180930406052c04c8eeb00de3d0a04cc1250131024e5b0808d02963b9c7c183a31ecd023605b8b6a802f0234975817f0cd619a400b80d300020444011810500ba436a046c001019603542b1894b011a0284150809d03e2024a046c0d30252000410e83ad014229246018c23166e023409b4227966e2e045b08a2316e6220c5b540ff81fe32ba06ac23b01aa0004094821d0196037c2b1851f1296147410f8041019a089c04582c50d6a5324588423b818a000406a8203272600040698c030252087406580df0ac6075428e8137043e023c03587471fd20e8c7cb423984721afc35c8c9c847309043588c06845f44ac30d4229a11e04fc77b422182761a0a10ac24d047e09241268260839f073c10a81ad02c6493210ad20f031648aa106d1a9235a062c8d341d783ae426a104c18b21cd081e7878f0b035a3c4a100cf8d04723d820fdd1b302e246a20e7d261039e48ea0fcd17f02e245da0f0d1c51e7a00bc8da40d981b246b48e280251e7d075e84981712115074634280b483774bc418484e1061613a426f80da824304840e8417783c2075a08bc0eb072211bc08b40af82ee02bc0bb81bb1eb2058c7b341bb82ee06440d8920682a3462c1cc91808243054409c812082a305440bc804b241105460a89214826704cc35f86da82a3059c91a412183a2067c0dd920481e705440cc818d1e6102ae09080ab01e6544a0f9c13d03e507de09e81410efd051613781f7036205120fbcf450356477a0f9c0eb022d07be11985ef0bf617a40ecd24b03423e2a074c1d903de05e407441efa3ba059c8f441e183c205e402591a683c346cc0b391a883bf09942f2826a832f17fc0cb41dba02e06ec80841d9a3d647d40b191de83af46d48de8163235507460e89213240e062c90f41d183a248cc0b8925483a3058c0d6923e839b06240b19142800709d400141cb84e2000a0e4c2ab0005071e12a8002838307e4001416182c2000a0d7c8ef000506a63a4800282eb05d400140e381c6000a0d3c3db000504c60988002834b06a400141a38396000a0c0c1c1000505fe183800282d3140c0014159a762000a0abd3110005054e47f8002829b060400141478796000a0a1c6490005013e027800282832214001413d896a000a09dc44f000504b625b800282530f34001411789ae000a083c4d3000503d6268800281db133c00140eb892e000a074c04b23b5037e05f882481b303648d581bd1e7903660a781bb1e6d02fe07480be81af133400140d58a9204a2069c1570005029e05380d31efa06b47c740d3837a06c493140a7a45a3d8c09f921c8143054c0014085a1ce48b420592088107438c874817121e1010626a8002800b03b411d4003800a000a00cc8c71209001609d80d90002178404180190c32186c2bc8041000a099c1588993050a051c24a81fb0e5d01060a580410106021405081f7091102860fb844109661e8406a40418002006430d80d3206617840a386190af2020c080859302fe010424482a9092a039432980d48083034c0418593000a099c0ac81408033034c2f080830b6e01040a385dd0032099c0d385d7014e02842659471089902860bf80a0814f020c1da8441045e26b2050ce091d9d006604180410222177400080a7000a0ac44c9828501ae037c00c80a101ea43ac877816321c9035e000861d01ae15e409e40a781a64fac00080a705660b9c1438117020e1872053c0d327d616dc09685a6808316dc069800127d603ac30580410b36168c0538e2104ce0ac44c98285035e) (q (ReplayFast.packedGroup 6 0x46f40ca9254805300a400080b3015e4aec9744029800202cc0578549005204243358175064100a600080b3214e02ba010c015013e000401080b3004e06ac1238001016605f40a291090155009e00080b3015e15240678027268e092c335817525764b1a013c001016602bc85380b480430084028802700520004845811b21c6028401540278732009a014c1670042014401380290142046c000839921d200ae036841e805300041cc9092804f0004012c12100c600540be81be804300540be80010042048403181be804305e40258007002a05f404f8001004215242a28177040648340f185f50119008600392ef02f2012c00a8001073205dc0c69134802b00040108027004a00a4025817922ea018c27e90650236005485f4029800200948bb816722fe018c01484fd20cd00a6000811b218200560508014804b00a48bb80251e5500a602581ab1e51009e0008027229e4ce40904027800202cc0578429004e0512010c001004222c40108029035a00ac99c918a8057008401481b107320942014c021267245e2013d30b0cd605d2010c007000204840578177004e45e49c9854b272a158c41280d3006e252c1c9808103860082013c027000202bc0bb8121000e058c8c093930a964e542b1882501a600dc4a58393010201ac0104027800202bc0bb8121000e484c8c293930a964e540e68563104a034c01b84c712960e4c0408021851e2afa00bd01f204a058c814401580220432003c01500220054003805f01420432003c001002a031c0158177005200fc00392131fb640a48779233006201f402b8017230a078c00fc0fd02ba1b4437881010149005e00080c71fb601f4018807308f64e540e680fb0072056c84c801f0dce1c6c43f816b06ee00ea003c001002a031c0158177005200fc00b8021203e3f44872920700fa0e7401a917900c211eca32939522720774013803902b6001c068908c806b0e7402b81e301520414379877b00b500860008015018e00ac0bb8029007e005c2f08163204a3f54875807d00620dcc0298021212a00e49ca918102ba078c2de839f0c1607ac04886e70dde3c743654021802a031c015803f02c63f541b980310052409400b800102ee1564074802102a211ec3389143006a074a010c0d100fa000400a80c7005605dc014803f002e05740f1801f000e1b9c1cf80910041005600b8001015e0054a8f403f80de00ac0638055007d01be00b855901420004057801100de012c0b3806d27460b9408d8e75212501be00080af018e045c050806d015e00449d1805d016e319c6418e75025e422c08d90e280db02bc0b7816080ab06ac02580c7000202bc02a806d257615947854055a5d2005a01fc017000202bc2a48015064e53f495d80b48057000400b8029019e00549db4029802e000406080af002a13fa010c60b03d5005e00081210166018c11740158002005c3358014802f00041cc8144802b429c0ba4013805600a400a4001804200040e580210252000406f812900260c2400b803f0082077c2ff85f304d900fe010801300023e4a010c041004100ae0378029239900860159339007e008409480130612032c03a91cd1f8646b402a80d922d247141bc854f0186076c8e7863903da02dc5a74075805600fc010812900260c2400b806f002e44dc2ff823080df00a42f99276807f04a40098309000202fc01f809900ab454402080d8807f004c01f8001025202fc0108309002e00ac8a880410be63e2c9378025245100ae009812906120262010c12900260c2400b8001004215e405f802b007f04a4000911900fe4d72010c021019a010411840218bee005a00ac6050bd64752009c0170002004c9528021005213a400a802b8c0a17ac8ea8387236206f40b88f4322a246ea00ac0170002004c952802100520054094802b24ee148c01f4051802239d201fc0410ced00ae27485070be6474c8e6853b0d460e1c2938523235a02248e8815b0c4200ac2dc811507fe019c19091b6805731940aa8c88805317942ff85f7239d00860098017019604a4000851b0a3a252c10f80210116034c35c80dc8043034c28d801500aa147410f80010196252c290851f00264a942838017025208e4099802102aa48bc2f991ae8043008410b89fb011247548eb815b0a7616e431b402195861ae458040158002004c9528017025200540108387008200a2010c015007e026200ac001007e004c95284e9002e45443fc92e50652005400480ef02da17cc30280f900e9004e27584e9000204b400981c725ba09ec0158739004100ae0008013038e032c09692dd050e09ec48a8131007e005c09485b1008200a40cb81de80534bc427081ef0055004e08380011af20144058812900264bd40e382db0d1200a499c939b03fe0a4c2124051a25600a60208029000235e40c0803f024500a60968689019604a4185800b00124bd4014912b00a2041c23f405182520c2c00684ed00020f94028841b038d014609484e125e20e1c00b802b0bfe08ca00bc0cb0252000400b806f0126014417c8fff03aa010407680cd020e4bc4184830b109613a4952800b00124b9434492f5005208cc23f8c3907aa02dc18c40518082005c00080510396048a028c0170002014409885da80a3000400b8129014244dc99c93050626024c03785b701a6032c1d6820b00a2) (ReplayFast.packedGroup 6 0x8430185fd00b9005e09d82210046005c035402180be015a00cc04b0082002c20e801900420c3c99a84e9049e4aec976912e8043011c0138060803303c402580410016028403b8060801702849a48009001a002c98a841d047a044c334866f0082012c17c80d3027601dc46e808d01720604010821f007e1f342fe805b0c321f5400c405b800a025c03d8103002e40fa010c6692692002c004808d017206040258041262a044c03b808f0042237403a80710436042c02d8ef480434d240048113083a0082047c54526a902360898041268500862af80208117040c00240899dee06b477f4087835a058c8764077827605ec9a4807681030394177407b8e52049c2bf807a80ff426c302907280f30824041406180c2004a03bc041004d01d646e819100e1018603088dd0232064486b40399e26062c78740138072004c84b81912135004e01c8013027e424a01bc3832971009e0348323006e010c187806f0eb6108c013403781424cac0888423006d01a6036806880df0284088406d814204ec20f403b8076075a034c32300c9019e1038243037a04fc871402f832200bc87840619e923d1c0c58f4c806301841094015a736186a000c001002a08340b181ad236d007e00090f120563f7490a918700fa078c018801e80c301840b181ad23d901868f0818b23b5017e00085f70bfe46fa02ec6092399015e00091c10c0a497a02ac163236d01161f98729043201ea01fc03f00020924022841d00aa06448a3819923710156000803f049210740c4804503324702022c001007e092402a8f6b1eee015c05080cf1e82182498a8f01083a4d2402280f303fa3e4430c805b87361c3a02bc04326910156000803f00aa3dac7bb818b1f11015602a813f0322492202ad25f005e48da01fc03f05f20154118804100aa00fc11a823680ab547c09d8002807f00fc02a933900ae46440c991cc80af015c97480092691015e99c8057007e0154913917d00b6547c2a481af0ac5016e290818f2279015e01f805500b6489c000805680b70c2c00492e509d20c2202bd217044a19d4111403f807e01567ae8003009704ec024403f807e053c025841d033a4562025c13f008210740ce818880934b9c19084e901ed00fe09f8559045a010490b403b8076062c0d690888077425c0b1908e8073091477d4037806a0104067830f27ee13a41298026806b010401e8113262e4fdc2749151004d00ae18780278c3a071c0074015800207ec8df4013805e062c77d400fa54a000c00080d3014203d400780c7002a01942968012802b000c000851f0a3a254410a82490276059400280970d2232b41cb8cc28027003c06392a50002004c0328529043e009c015819103163e2c7c48f8d07360052015c001005306240a58f7503363cea013c0130002009c0a58f64804f0004032800324a6026c1108027027e49248db81b92289009e79c8f6b03723c6a007d2a50002003c1c982f90a3e14a42968613043e004c0698003027608840358025812e005e0338c850292300a007c00301ea034c95280010276005c0ea80250a3e254433a8027042a003c0088e75047a04cc0008087015a131c03d4027800201dc10e402583aa000c0098007843a001c11040178142034c95280011ffe148429580650422004c0e7821f018211ec10e8203044e1aa409780158d223262003c00100d61d9404781630316064476c84e11fa5000e00080070376000c0008007007a031c0e493f71b5d000e00380010006033c02181bb061e4d2427480db064204f40e44003800e000400181bb03e620d2001c0070002036c28f8003017a02840698015002e0c3c023817b008a00940a38153016e01746048ca50d6a328a012c003000202dc02e80b5190606cc6504021a5da006200bc0db0a3e0c3403c800d02f607440d581791df2046c78640158002036c09e800703924bc2001c0bd000e00040a58f731e7a008406d8f670a3e000c978830f002e011c7c18efd0bea0e6c0fb870e8007000401080db00064bc400340038002008406d814b1e7a3dcc05e80a101a6001c00b8f830bea3d9c0008f731f060e6c17c8003002a300c64681491909005679e8ed7029a051c2d18015036e3c7c02483a8802b2b0457a86b515ed000e1b280010006005200bc001002e182c6d78140802f151407580070a3e000400b8159072a0d742ea402182963cf4034933925d2534200bc0010a8a15b43ee801d025a050c0e4938c802b00047b98f3d1f023e0c7b385670a7a0e6c1e287990fd207942e28f2d03ba2ba2003c021002a001c000802901820e6400b4021802a008401285490056094c013402b802a0e64012c021000e000405780c12046059c80e4021802a001c000804b03560084057879f1dc500860bc804b002a001c060839920350056003800101660054010804b027203048104021802a00040598007018206d200ac0010166001c2ae80010166001c060902f035a407a003c029000200940148399000e00ac9778021002a00040bb8035031a44e201ac00102ee001c01592ef004200540c681cc805700ac010801502fa027c00380010a9215140bb8203201a0e7c5b085f52486058c911402b804200540be809f000e00048de81e3005600d42a485452466080c1f49258806b00ac0008021237a001c00a92ef28a900ae00a80210002))) (q (ReplayFast.packedGroup 5 0x19d400286870e7218fc027810f02d2087c01382810002038c00383f30e521ae40404007a7ee00240068525262e00dc00980d70832098a000c00b0ce6001401380c9021e013c02086750276001c00793b900760114000400f801e022439480452585003e03981b1027e08a402291ac800f002c0028027008219d40038073003601941918066800f00140058673004e03240b4810f009e010433a80070142005c03f800f008a46fa00bc023004e043c020813b0e52017c820400f8c0a17ac0fd91372385001e1008f571df60fcc39483f10d7203945e440058142001c09d93b9000a04ec003800f27ee034c0118041001619d403381a700b9003e09d800925cd001e00280070082002c33a806527ee0284020800b0cea01940238013083a19cc336813b02f6003c00b8267020a206a00bc01700ba529c0ab400f801e0062003c0050f36001a00bc729024e1afc1f94007818e034c06080a1001619d400080410cda04ec20f803900ba05fc0c0805f030e1824302902b00a6007a002c00b0cda001c01a800b0cea00140038021008219cc09d81cf04220284348841f152232dc0818038800f002c33a800500820194003841d05f20104005866d0cea034c05080210c26005c021802a802f088409d806b002e0092003c041001619d4032841d24a604d40108006800b04ec9dc813b003a012401f85fd0082002c3398675005e04fc10086910082002c33a813b02620c8c0028066805f00fc2fe8041001619cc33a813b02620c8c03380050d2248ac0d88200800b32dc08180d30142001200ec04b001619b40208675014e04ec214832325ce019c95d801b04b23caa00dc119213606f4845400b808204ec03780310276547c334866f007a002c06980a1003606a41c9847506ba146c017810f1ace0eac00e8545034a0174026402f81e20134017881b0206039a00dc0c7006204eca8f800b003500c609d800b006201942148e308063002c02b80630061015e005813b25ce00c201ec05b027600f421480571c61017e08281011509016e09d805a80bb022c04b405baa3e00f202bc03d02764ee201ec00b0046010401e804da1b2435c0b190d4807b00f4334804100160134082805723ce09648b64057801604ec00d847b09ba08f440d802e809b028409d862d02aa081201cc039010500f60058041006100e6043807921c100be841907f02c64202013c10f01e1008e09d806e8017012c020800b09c24bc4a6a92f7009a004a00cc0391e19003e01790ed027e43a2005c00f0016010420e80bb0c36010c01e80cf0faa44ba007c00b0096107417c80d300324c5c29280a1001e54e406380170043) (q (ReplayFast.packedGroup 3 0x36004800b0cea0014020806500a200ec036803901a2001c336813b241248b4042854100b2034c06080c720423f4c1ce807d005a0c7c3bc877b0da21bcc489820f0151002600280070082002c33a92150ce6073c0328069002200e40508e7500760fc4102400780160104002867500ca001c0c581fb033606540c4847b03f1001e0058675000a01040328007035a46cc0cd8195031211ec8bf400780ca08340cd8195226a11ec8ba4005800e002c33a804100020014025841d0c3618743ad80cf0faa1ea441780091e36062c790400983221b52003c041001619d40008005083a00a2002c79b0c390006020800b0ce6) (ReplayFast.packedGroup 2 0x30016010433a813b000200540028041001619d40038009041a01548df4009800a0104005867500ca01b401c80510076001c33981cf02760024006816300660fc406880c1018e02848138fd701c2014c03e837302e61db436581031341)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37516 : (runProg 6 (evenMask 217) (s37516,get4 s37516 0) p37516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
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
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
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
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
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
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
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
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h20 h27 h64 h72 h76 h80 h88 h100 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u91 := (R u27 Z1360 27)
  have u28 := (R u27 (R u20 (R u12 Z1421 12) 20) 27)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37516 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,Z7088,(R u1 Z6 1)⟩,⟨(R Z1196 u88 88),Z5211,(R Z7724 u28 28),(R Z1196 u88 88)⟩,⟨Z2196,(R Z5727 u103 103),Z2196,Z2196⟩,⟨Z2856,Z6416,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z201 1),Z4334,(R Z7239 u28 28),(R u1 Z201 1)⟩,⟨(R u93 Z1487 93),(R Z5297 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z5816,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6572,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4518,(R Z7489 u88 88),(R u27 (R u12 Z518 12) 27)⟩,⟨Z1734,(R Z5493 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2518 113),Z6014,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3437,Z6759,Z3437,Z3437⟩⟩,⟨⟨Z981,Z4619,Z7598,Z981⟩,⟨Z1949,Z5583,Z1949,Z1949⟩,⟨Z2750,(R Z6190 u28 28),Z2750,Z2750⟩,⟨Z3653,Z6864,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4194,Z7131,(R u65 Z31 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5230,Z7749,(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2224,Z5748,Z2224,Z2224⟩,⟨(R u49 Z2895 49),(R Z6454 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z319,Z4367,Z7273,Z319⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5426,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2383 45),(R Z5839 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z6610,Z3211,Z3211⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4538,(R Z7508 u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5515,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),(R Z6054 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,Z6800,Z3495,Z3495⟩⟩,⟨⟨(R (R u20 Z1013 20) u28 28),(R Z4649 u106 106),(R (R Z7638 u28 28) u88 88),(R (R u20 Z1013 20) u28 28)⟩,⟨Z1990,(R Z5613 u100 100),Z1990,Z1990⟩,⟨Z2775,Z6222,Z2775,Z2775⟩,⟨Z3707,Z6909,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4220,Z7180,(R u65 Z67 65)⟩,⟨Z1347,(R Z5260 u103 103),Z7777,Z1347⟩,⟨Z2247,(R (R Z5769 u100 100) u106 106),Z2247,Z2247⟩,⟨(R u124 Z2983 124),(R Z6486 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4404,Z7324,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5456 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z5868,Z2435,Z2435⟩,⟨(R u64 Z3280 64),Z6656,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4562 u100 100) u106 106),Z7531,(R (R Z747 u13 13) u16 16)⟩,⟨Z1830,(R (R Z5544 u100 100) u106 106),Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z6088,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3564,(R Z6824 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z1118,Z4675,(R Z7662 u88 88),Z1118⟩,⟨Z2047,(R Z5632 u106 106),Z2047,Z2047⟩,⟨Z2807,Z6270,Z2807,Z2807⟩,⟨Z3756,(R Z6975 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4247,(R Z7215 u88 88),(R u65 Z117 65)⟩,⟨(R (R u27 Z1384 27) u28 28),(R Z5278 u106 106),Z7805,(R (R u27 Z1384 27) u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5792 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3051 u91 91),Z6535,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4443 u106 106),Z7353,(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5474 u106 106),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2496 49),(R Z5982 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,(R Z6737 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4588 u100 100),Z7559,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1917 109),(R Z5562 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2665 124),Z6136,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3615,Z6845,Z3615,Z3615⟩⟩,⟨⟨Z1151,Z4704,(R Z7691 u28 28),Z1151⟩,⟨(R u109 Z2122 109),(R (R Z5709 u100 100) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,Z6374,Z2840,Z2840⟩,⟨Z3811,Z7012,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7095 u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z1202 20),(R Z5215 u106 106),Z7735,(R u20 Z1202 20)⟩,⟨Z2203,(R Z5732 u106 106),Z2203,Z2203⟩,⟨(R u64 Z2860 64),Z6426,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4342 u106 106),Z7248,(R u14 Z255 14)⟩,⟨(R u93 Z1491 93),Z5302,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5822 u103 103) u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6579,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z551,(R Z4523 u103 103),Z7493,Z551⟩,⟨(R (R Z1759 u100 100) u106 106),Z5498,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2523 49),Z6022,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R Z6768 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z4626 u103 103),Z7608,(R (R Z986 u84 84) u91 91)⟩,⟨Z1963,(R Z5600 u103 103),Z1963,Z1963⟩,⟨Z2758,Z6198,Z2758,Z2758⟩,⟨Z3672,Z6869,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4199,Z7145,(R u1 Z36 1)⟩,⟨(R u93 Z1299 93),Z5236,Z7755,(R u93 Z1299 93)⟩,⟨Z2232,(R (R Z5754 u100 100) u106 106),Z2232,Z2232⟩,⟨(R u113 Z2933 113),(R Z6462 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4378,Z7307,(R Z323 u8 8)⟩,⟨(R u29 Z1507 29),Z5432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),(R Z5845 u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3259 u128 128),Z6616,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4547,(R Z7513 u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1817 u103 103),Z5520,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6062,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3528,Z6808,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4654 u106 106),(R Z7644 u88 88),(R u93 Z1076 93)⟩,⟨Z2001,(R Z5618 u106 106),Z2001,Z2001⟩,⟨Z2780,Z6244,Z2780,Z2780⟩,⟨Z3715,Z6946,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4227 u106 106),Z7184,(R u65 Z71 65)⟩,⟨Z1354,Z5264,Z7782,Z1354⟩,⟨(R u12 Z2255 12),(R Z5774 u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2997 u106 106),(R Z6498 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z392 72),Z4425,(R Z7334 u88 88),(R u72 Z392 72)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5460,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u64 Z2452 64),Z5954,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z6668,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4566 u100 100),Z7536,(R u80 Z756 80)⟩,⟨Z1834,(R Z5549 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6102,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3570,(R Z6831 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z1127,Z4686,(R Z7669 u88 88),Z1127⟩,⟨(R Z2056 u8 8),(R Z5637 u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2817,Z6280,Z2817,Z2817⟩,⟨Z3762,(R Z6983 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,Z7220,(R u65 Z127 65)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),Z5283,Z7812,(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨(R u109 Z2316 109),(R Z5797 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3086 124),Z6542,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4450,Z7362,(R u12 Z475 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5479,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z5990,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,Z6742,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z894 20),(R Z4595 u106 106),(R Z7572 u88 88),(R u20 Z894 20)⟩,⟨Z1928,(R Z5567 u106 106),Z1928,Z1928⟩,⟨(R u49 Z2687 49),Z6148,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3619,Z6850,Z3619,Z3619⟩⟩,⟨⟨Z1160,Z4714,(R Z7697 u28 28),Z1160⟩,⟨Z2145,(R Z5713 u100 100),Z2145,Z2145⟩,⟨Z2844,Z6384,Z2844,Z2844⟩,⟨Z3818,Z7027,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R Z7108 u88 88),(R u65 Z23 65)⟩,⟨(R u20 Z1208 20),Z5220,Z7739,(R u20 Z1208 20)⟩,⟨Z2212,(R Z5737 u106 106),Z2212,Z2212⟩,⟨Z2878,Z6434,Z2878,Z2878⟩⟩,⟨⟨(R Z270 u8 8),Z4348,Z7253,(R Z270 u8 8)⟩,⟨(R u93 Z1495 93),Z5308,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),(R Z5827 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3169 64),Z6586,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4528 u106 106),Z7497,(R (R Z561 u76 76) u91 91)⟩,⟨(R Z1763 u106 106),Z5504,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2528 49),Z6034,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,Z6772,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z993 20),(R Z4631 u103 103),Z7618,(R u20 Z993 20)⟩,⟨Z1972,Z5604,Z1972,Z1972⟩,⟨Z2764,Z6206,Z2764,Z2764⟩,⟨Z3680,Z6874,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4210,Z7154,(R u1 Z42 1)⟩,⟨Z1327,(R Z5240 u106 106),Z7761,Z1327⟩,⟨Z2238,(R Z5759 u100 100),Z2238,Z2238⟩,⟨Z2946,(R Z6470 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z332 72),Z4387,Z7311,(R u72 Z332 72)⟩,⟨(R u93 Z1527 93),(R Z5436 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2397 45),Z5853,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3266 64),Z6624,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4552,(R Z7517 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1822,(R Z5535 u106 106),Z1822,Z1822⟩,⟨Z2575,Z6070,Z2575,Z2575⟩,⟨Z3540,Z6813,Z3540,Z3540⟩⟩,⟨⟨Z1095,(R Z4659 u106 106),(R Z7648 u88 88),Z1095⟩,⟨Z2032,Z5623,Z2032,Z2032⟩,⟨Z2784,(R Z6252 u28 28),Z2784,Z2784⟩,⟨Z3721,Z6952,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4234,(R Z7204 u28 28),(R u1 Z92 1)⟩,⟨Z1358,(R (R Z5269 u100 100) u103 103),Z7787,Z1358⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5779 u100 100),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R Z3020 u60 60),(R Z6506 u28 28),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4431 u100 100),(R Z7339 u88 88),(R u1 Z408 1)⟩,⟨(R u29 Z1569 29),(R (R Z5465 u100 100) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2474 80),Z5962,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3320,Z6704,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4572 u100 100),Z7542,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1838,Z5553,Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6118,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3577,(R Z6835 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R Z1142 u88 88),Z4691,(R Z7675 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2076 72),Z5642,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2828,Z6352,Z2828,Z2828⟩,⟨Z3767,Z6994,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z139,Z4318,(R Z7229 u88 88),Z139⟩,⟨(R u29 Z1473 29),(R Z5287 u103 103),Z7821,(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z5803,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3093 124),Z6550,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4456,Z7371,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z5998,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,Z6751,Z3384,Z3384⟩⟩,⟨⟨Z928,Z4603,(R Z7582 u28 28),Z928⟩,⟨Z1936,Z5572,Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z6156,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3635,Z6854,Z3635,Z3635⟩⟩,⟨⟨Z1170,Z4719,(R Z7701 u28 28),Z1170⟩,⟨Z2156,(R Z5718 u106 106),Z2156,Z2156⟩,⟨(R u64 Z2848 64),Z6396,(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z3830,(R Z7042 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R Z7122 u28 28),(R u65 Z27 65)⟩,⟨Z1216,(R Z5225 u100 100),Z7744,Z1216⟩,⟨Z2217,Z5742,Z2217,Z2217⟩,⟨(R (R Z2890 u88 88) u128 128),Z6442,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z286 72),Z4356,Z7265,(R u72 Z286 72)⟩,⟨(R u93 Z1499 93),(R Z5421 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R Z5833 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3206 u128 128),Z6596,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4532,(R Z7504 u88 88),(R u12 Z567 12)⟩,⟨Z1787,(R Z5511 u100 100),Z1787,Z1787⟩,⟨(R u49 Z2532 49),Z6046,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,Z6796,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4642 u103 103),(R (R Z7634 u28 28) u88 88),(R u20 Z1001 20)⟩,⟨Z1976,(R (R Z5609 u100 100) u103 103),Z1976,Z1976⟩,⟨Z2771,Z6214,Z2771,Z2771⟩,⟨Z3689,Z6901,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4215 u100 100),(R Z7176 u88 88),(R u65 Z63 65)⟩,⟨(R Z1333 u28 28),Z5245,Z7772,(R Z1333 u28 28)⟩,⟨Z2242,(R (R Z5764 u100 100) u103 103),Z2242,Z2242⟩,⟨Z2971,(R Z6478 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R Z352 u103 103),(R Z4395 u106 106),Z7318,(R Z352 u103 103)⟩,⟨(R u93 Z1533 93),Z5441,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),Z5859,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3273 64),Z6644,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4556 u100 100),Z7524,(R u14 (R Z696 u13 13) 14)⟩,⟨Z1826,Z5540,Z1826,Z1826⟩,⟨(R u49 Z2579 49),Z6080,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,(R Z6820 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z1108,(R Z4668 u106 106),(R Z7655 u88 88),Z1108⟩,⟨Z2038,(R Z5627 u103 103),Z2038,Z2038⟩,⟨Z2790,Z6260,Z2790,Z2790⟩,⟨Z3735,Z6965,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4239,Z7209,(R u1 Z103 1)⟩,⟨(R u27 Z1380 27),(R Z5273 u100 100),Z7799,(R u27 Z1380 27)⟩,⟨(R u45 Z2300 45),(R Z5785 u100 100),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3031 124),(R Z6518 u28 28),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4438 u103 103),(R Z7345 u28 28),(R u65 Z446 65)⟩,⟨(R u93 Z1593 93),(R Z5469 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z5974,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,Z6725,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4583 u100 100),Z7547,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u45 Z1873 45),Z5558,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2628,(R Z6126 u28 28),Z2628,Z2628⟩,⟨Z3591,Z6841,Z3591,Z3591⟩⟩,⟨⟨Z1146,Z4696,(R Z7680 u88 88),Z1146⟩,⟨(R u45 Z2089 45),Z5648,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2836 u103 103),Z6362,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3794,Z7004,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4328,(R Z7233 u88 88),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5292 u106 106),Z7835,(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2324 109),Z5809,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6560,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z512,Z4468,Z7379,Z512⟩,⟨Z1712,(R Z5488 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6006,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3403,Z6755,Z3403,Z3403⟩⟩,⟨⟨(R Z933 u84 84),Z4614,Z7590,(R Z933 u84 84)⟩,⟨Z1943,Z5577,Z1943,Z1943⟩,⟨Z2734,Z6178,Z2734,Z2734⟩,⟨Z3644,Z6859,Z3644,Z3644⟩⟩,⟨⟨Z1186,Z4731,(R Z7707 u28 28),Z1186⟩,⟨Z2160,Z5723,Z2160,Z2160⟩,⟨Z2852,Z6410,Z2852,Z2852⟩,⟨Z3852,(R Z7084 u28 28),Z3852,Z3852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,Z7089,(R u1 Z8 1)⟩,⟨(R Z1197 u88 88),(R Z5212 u100 100),(R Z7725 u28 28),(R Z1197 u88 88)⟩,⟨Z2197,(R Z5728 u103 103),Z2197,Z2197⟩,⟨(R u64 Z2857 64),Z6418,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4336,(R Z7240 u28 28),(R u65 Z227 65)⟩,⟨(R u93 Z1488 93),Z5298,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R (R Z5817 u103 103) u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6574,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z519 12),Z4519,(R Z7490 u28 28),(R u12 Z519 12)⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z6016,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,Z6761,Z3451,Z3451⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4620,Z7599,(R (R Z983 u84 84) u91 91)⟩,⟨Z1956,Z5586,Z1956,Z1956⟩,⟨Z2754,(R Z6191 u28 28),Z2754,Z2754⟩,⟨Z3656,Z6865,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4195,Z7137,(R u65 Z32 65)⟩,⟨(R u29 Z1260 29),Z5231,Z7750,(R u29 Z1260 29)⟩,⟨Z2225,Z5749,Z2225,Z2225⟩,⟨(R u49 Z2901 49),(R Z6456 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z320,Z4368,Z7279,Z320⟩,⟨(R u29 Z1504 29),Z5427,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),(R Z5841 u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3216 64),Z6612,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4539,(R Z7509 u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5516,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),(R Z6056 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,Z6801,Z3496,Z3496⟩⟩,⟨⟨Z1042,(R Z4650 u106 106),(R (R Z7639 u28 28) u88 88),Z1042⟩,⟨Z1996,(R Z5615 u100 100),Z1996,Z1996⟩,⟨Z2776,Z6228,Z2776,Z2776⟩,⟨Z3708,Z6910,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4223 u103 103),Z7181,(R u65 Z68 65)⟩,⟨Z1348,(R Z5261 u106 106),Z7778,Z1348⟩,⟨(R u12 Z2249 12),(R (R Z5770 u100 100) u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z2985 124),(R Z6488 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4414,Z7325,(R u72 Z386 72)⟩,⟨(R u29 Z1556 29),(R Z5457 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2441 64),Z5871,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3284 64),Z6658,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4563 u100 100) u106 106),Z7532,(R (R Z748 u13 13) u16 16)⟩,⟨Z1831,(R Z5545 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z6090,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,(R Z6825 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z1119,Z4676,(R Z7663 u88 88),Z1119⟩,⟨(R Z2053 u8 8),(R Z5633 u106 106),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2809,Z6272,Z2809,Z2809⟩,⟨Z3758,(R Z6976 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4248,(R Z7216 u28 28),(R u65 Z118 65)⟩,⟨(R (R u27 Z1385 27) u28 28),Z5279,Z7806,(R (R u27 Z1385 27) u28 28)⟩,⟨(R u109 Z2313 109),(R Z5794 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),Z6536,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z462 12),Z4446,Z7354,(R u12 Z462 12)⟩,⟨(R u80 Z1638 80),Z5475,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2498 49),(R Z5984 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,Z6738,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4591 u103 103),(R (R Z7567 u28 28) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1920 u103 103),(R Z5564 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6138,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3616,Z6846,Z3616,Z3616⟩⟩,⟨⟨Z1154,Z4706,(R Z7692 u28 28),Z1154⟩,⟨(R u109 Z2128 109),(R (R Z5710 u100 100) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,Z6378,Z2841,Z2841⟩,⟨Z3813,Z7014,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,Z7099,(R u65 Z20 65)⟩,⟨Z1203,Z5216,Z7736,Z1203⟩,⟨Z2209,(R Z5733 u106 106),Z2209,Z2209⟩,⟨Z2867,Z6428,Z2867,Z2867⟩⟩,⟨⟨(R u14 Z256 14),(R Z4343 u106 106),Z7249,(R u14 Z256 14)⟩,⟨(R u93 Z1492 93),Z5303,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),(R Z5823 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6580,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z556,(R Z4524 u103 103),Z7494,Z556⟩,⟨(R (R Z1760 u100 100) u106 106),Z5499,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2524 49),Z6024,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6769,Z3456,Z3456⟩⟩,⟨⟨(R Z988 u91 91),(R Z4627 u103 103),Z7612,(R Z988 u91 91)⟩,⟨Z1967,(R Z5601 u106 106),Z1967,Z1967⟩,⟨Z2760,Z6200,Z2760,Z2760⟩,⟨Z3674,Z6870,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4202,Z7146,(R u1 Z39 1)⟩,⟨(R Z1304 u91 91),(R Z5237 u100 100),Z7756,(R Z1304 u91 91)⟩,⟨Z2235,(R Z5755 u100 100),Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R Z6464 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z325 u8 8),Z4379,(R Z7308 u88 88),(R Z325 u8 8)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5433 u100 100),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2394 45),(R Z5846 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3260 u128 128),Z6618,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4548,(R Z7514 u28 28),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1819,(R Z5532 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z6064,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3531,Z6810,Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4655 u106 106),(R Z7645 u88 88),(R u93 Z1077 93)⟩,⟨Z2003,Z5619,Z2003,Z2003⟩,⟨Z2781,(R Z6246 u88 88),Z2781,Z2781⟩,⟨Z3716,(R Z6947 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,Z4230,Z7185,Z88⟩,⟨Z1355,Z5266,Z7783,Z1355⟩,⟨(R u12 Z2257 12),(R Z5775 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2999,(R Z6500 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4426,(R Z7336 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z5462,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R Z2457 u16 16),Z5956,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,Z6674,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z757 80),(R Z4567 u100 100),Z7537,(R u80 Z757 80)⟩,⟨Z1835,(R Z5550 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z6106,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3572,(R Z6832 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z1128,Z4687,(R Z7670 u88 88),Z1128⟩,⟨Z2070,Z5638,Z2070,Z2070⟩,⟨Z2818,Z6282,Z2818,Z2818⟩,⟨Z3763,(R Z6984 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4313,Z7225,(R u65 Z128 65)⟩,⟨(R u29 Z1469 29),Z5284,Z7813,(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),(R Z5798 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3087 124),Z6544,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4451,Z7363,(R u14 Z478 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5480,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z5992,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,Z6744,Z3375,Z3375⟩⟩,⟨⟨Z908,(R Z4596 u106 106),(R Z7573 u88 88),Z908⟩,⟨Z1930,(R Z5568 u106 106),Z1930,Z1930⟩,⟨Z2705,Z6150,Z2705,Z2705⟩,⟨Z3620,Z6851,Z3620,Z3620⟩⟩,⟨⟨Z1161,Z4715,(R Z7698 u28 28),Z1161⟩,⟨Z2150,(R Z5715 u100 100),Z2150,Z2150⟩,⟨(R u64 Z2845 64),Z6386,(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3821,Z7029,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7110 u88 88),(R u65 Z24 65)⟩,⟨Z1210,Z5221,Z7741,Z1210⟩,⟨Z2213,Z5738,Z2213,Z2213⟩,⟨(R Z2887 u128 128),Z6436,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u72 Z276 72),Z4350,Z7257,(R u72 Z276 72)⟩,⟨(R u93 Z1496 93),Z5309,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5828 u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3183,Z6588,Z3183,Z3183⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4529,(R (R Z7501 u28 28) u88 88),(R (R Z562 u76 76) u91 91)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z6035,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,Z6773,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z995 20),(R Z4632 u103 103),Z7619,(R u20 Z995 20)⟩,⟨Z1973,Z5606,Z1973,Z1973⟩,⟨Z2768,Z6208,Z2768,Z2768⟩,⟨Z3682,Z6876,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4211,Z7165,(R u1 Z44 1)⟩,⟨(R Z1328 u28 28),Z5241,Z7769,(R Z1328 u28 28)⟩,⟨Z2239,(R Z5760 u100 100),Z2239,Z2239⟩,⟨Z2965,(R Z6472 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z334 72),Z4388,Z7312,(R u72 Z334 72)⟩,⟨(R u93 Z1528 93),Z5437,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z5855,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3267 64),Z6632,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4553 u100 100),(R Z7519 u28 28),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1823,Z5536,Z1823,Z1823⟩,⟨(R u49 Z2576 49),Z6072,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3542,Z6814,Z3542,Z3542⟩⟩,⟨⟨Z1096,(R Z4660 u106 106),(R Z7652 u88 88),Z1096⟩,⟨Z2033,Z5624,Z2033,Z2033⟩,⟨Z2785,Z6254,Z2785,Z2785⟩,⟨Z3722,Z6953,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4235,Z7205,(R u1 Z99 1)⟩,⟨Z1359,(R (R Z5270 u100 100) u106 106),Z7789,Z1359⟩,⟨(R u45 Z2297 45),(R Z5781 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3026 124),(R Z6510 u28 28),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4432 u100 100),(R Z7341 u88 88),(R Z429 u13 13)⟩,⟨(R u93 Z1581 93),(R (R Z5466 u100 100) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z5964,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3321,Z6718,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4575 u100 100),Z7543,(R u80 (R u72 Z812 72) 80)⟩,⟨Z1840,Z5554,Z1840,Z1840⟩,⟨(R u113 Z2615 113),Z6120,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3578,(R Z6836 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R Z1143 u88 88),Z4692,(R Z7676 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5643,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2831,(R Z6354 u88 88),Z2831,Z2831⟩,⟨Z3771,Z6995,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z141,Z4320,(R Z7230 u88 88),Z141⟩,⟨(R u29 Z1474 29),(R Z5288 u103 103),Z7823,(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z5805,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3094 124),Z6552,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4462,Z7372,(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5484 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6000,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R Z6752 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z930 u84 84),Z4604,(R Z7583 u28 28),(R Z930 u84 84)⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6164,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3637,Z6856,Z3637,Z3637⟩⟩,⟨⟨Z1171,Z4720,(R Z7702 u28 28),Z1171⟩,⟨Z2157,Z5719,Z2157,Z2157⟩,⟨(R u64 Z2849 64),(R Z6402 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩,⟨Z3843,Z7054,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3887,Z7128,(R u65 Z28 65)⟩,⟨(R u20 Z1219 20),Z5226,Z7745,(R u20 Z1219 20)⟩,⟨Z2218,Z5743,Z2218,Z2218⟩,⟨(R (R Z2891 u88 88) u128 128),Z6444,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z289 72),Z4362,Z7266,(R u72 Z289 72)⟩,⟨Z1500,Z5422,Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z5834 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3207 u128 128),Z6604,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),Z4534,(R Z7505 u88 88),(R u12 Z569 12)⟩,⟨Z1788,Z5512,Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z6048,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,Z6797,Z3488,Z3488⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4643 u103 103),(R (R Z7635 u28 28) u88 88),(R u20 Z1002 20)⟩,⟨Z1983,(R (R Z5610 u100 100) u106 106),Z1983,Z1983⟩,⟨Z2772,Z6216,Z2772,Z2772⟩,⟨Z3690,Z6903,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u100 100),(R Z7177 u28 28),(R u65 Z64 65)⟩,⟨Z1335,Z5246,Z7773,Z1335⟩,⟨Z2243,(R (R Z5766 u100 100) u103 103),Z2243,Z2243⟩,⟨(R u124 Z2973 124),(R Z6480 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4396 u106 106),(R Z7320 u88 88),(R u72 Z380 72)⟩,⟨(R u93 Z1535 93),Z5442,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),Z5862,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3274 64),Z6646,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z724,(R (R Z4558 u100 100) u103 103),Z7525,Z724⟩,⟨Z1827,Z5541,Z1827,Z1827⟩,⟨(R u49 Z2586 49),Z6082,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3550,(R Z6821 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z1111,(R Z4670 u106 106),(R Z7656 u88 88),Z1111⟩,⟨Z2041,(R Z5628 u103 103),Z2041,Z2041⟩,⟨Z2795,Z6262,Z2795,Z2795⟩,⟨Z3737,(R (R Z6971 u28 28) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4240,Z7210,(R u1 Z104 1)⟩,⟨(R (R u27 Z1381 27) u28 28),(R Z5275 u100 100),Z7800,(R (R u27 Z1381 27) u28 28)⟩,⟨(R u45 Z2302 45),(R Z5788 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3033 124),(R Z6520 u28 28),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4439 u103 103),(R Z7346 u28 28),(R u65 Z447 65)⟩,⟨(R u93 Z1594 93),(R Z5471 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),Z5976,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,Z6734,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4584 u100 100),Z7549,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1894,(R (R Z5559 u103 103) u106 106),Z1894,Z1894⟩,⟨(R u20 Z2647 20),Z6130,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3595,Z6842,Z3595,Z3595⟩⟩,⟨⟨(R Z1147 u88 88),Z4701,(R Z7688 u28 28),(R Z1147 u88 88)⟩,⟨(R u45 Z2090 45),Z5649,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2837 u103 103),Z6366,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3799,Z7009,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4330 u100 100),(R Z7234 u88 88),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1484 93),(R Z5293 u106 106),Z7844,(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z5810,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6562,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4514 u100 100),Z7384,(R u12 Z513 12)⟩,⟨Z1723,(R Z5489 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z6008,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,Z6756,Z3432,Z3432⟩⟩,⟨⟨Z934,Z4615,Z7591,Z934⟩,⟨Z1945,Z5579,Z1945,Z1945⟩,⟨Z2742,Z6180,Z2742,Z2742⟩,⟨Z3645,Z6860,Z3645,Z3645⟩⟩,⟨⟨Z1187,Z4732,(R Z7708 u28 28),Z1187⟩,⟨Z2161,Z5724,Z2161,Z2161⟩,⟨Z2853,Z6412,Z2853,Z2853⟩,⟨Z3854,Z7085,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3873,Z7092,(R u1 Z10 1)⟩,⟨(R Z1198 u88 88),Z5213,Z7733,(R Z1198 u88 88)⟩,⟨Z2198,(R Z5730 u103 103),Z2198,Z2198⟩,⟨(R u64 Z2858 64),Z6420,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z244,(R Z4338 u103 103),(R Z7241 u28 28),Z244⟩,⟨(R u93 Z1489 93),Z5299,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R (R Z5819 u103 103) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6576,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4520,Z7491,(R u27 (R u12 Z522 12) 27)⟩,⟨Z1736,Z5495,Z1736,Z1736⟩,⟨(R u113 Z2521 113),Z6018,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,Z6766,Z3452,Z3452⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z4623 u103 103) u106 106),Z7605,(R (R Z984 u84 84) u91 91)⟩,⟨Z1960,(R Z5598 u100 100),Z1960,Z1960⟩,⟨Z2756,(R Z6192 u28 28),Z2756,Z2756⟩,⟨Z3661,Z6866,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,Z7138,(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),Z5233,Z7751,(R u93 Z1286 93)⟩,⟨Z2229,Z5752,Z2229,Z2229⟩,⟨(R u113 Z2921 113),(R Z6458 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4370,Z7281,(R Z321 u8 8)⟩,⟨(R u29 Z1505 29),Z5429,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R Z5842 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,Z6614,Z3237,Z3237⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4540,(R Z7510 u88 88),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5517,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),(R Z6058 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3514,(R Z6806 u88 88),Z3514,Z3514⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4651 u106 106),(R (R Z7641 u28 28) u88 88),(R u29 Z1044 29)⟩,⟨Z1998,(R Z5616 u100 100),Z1998,Z1998⟩,⟨Z2777,Z6238,Z2777,Z2777⟩,⟨Z3710,Z6918,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4224 u103 103),Z7182,(R u65 Z69 65)⟩,⟨Z1349,Z5262,Z7779,Z1349⟩,⟨(R u12 Z2251 12),(R (R Z5772 u100 100) u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z2987 124),(R Z6494 u28 28),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4415,Z7330,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1557 29),Z5458,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u64 Z2443 64),Z5875,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z6660,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4564 u100 100) u106 106),Z7533,(R Z750 u13 13)⟩,⟨Z1832,(R Z5546 u100 100),Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6092,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3568,(R Z6829 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z1120,Z4678,(R Z7667 u88 88),Z1120⟩,⟨(R Z2054 u8 8),(R Z5634 u106 106),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2810,Z6274,Z2810,Z2810⟩,⟨Z3759,(R Z6977 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4250,Z7217,(R u65 Z125 65)⟩,⟨(R u27 Z1386 27),Z5280,Z7808,(R u27 Z1386 27)⟩,⟨(R u109 Z2314 109),(R Z5795 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3081 124),Z6538,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4447,Z7355,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u80 Z1644 80),Z5476,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2500 49),(R Z5986 u28 28),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3341,Z6739,Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4592 u103 103),(R Z7570 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1924,(R Z5565 u103 103),Z1924,Z1924⟩,⟨Z2681,Z6140,Z2681,Z2681⟩,⟨Z3617,Z6848,Z3617,Z3617⟩⟩,⟨⟨Z1155,Z4707,(R Z7694 u28 28),Z1155⟩,⟨(R Z2133 u106 106),(R Z5711 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u64 Z2842 64),Z6380,(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3816,Z7016,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7100,(R u65 Z21 65)⟩,⟨Z1205,Z5217,Z7737,Z1205⟩,⟨Z2210,(R Z5734 u106 106),Z2210,Z2210⟩,⟨Z2869,Z6430,Z2869,Z2869⟩⟩,⟨⟨(R u14 Z265 14),(R Z4344 u106 106),Z7250,(R u14 Z265 14)⟩,⟨(R u93 Z1493 93),Z5305,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R Z5824 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6582,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4526 u106 106),Z7495,(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1761 u100 100),Z5501,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2525 49),Z6030,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,Z6770,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z990 20),(R Z4628 u103 103),Z7614,(R u20 Z990 20)⟩,⟨Z1969,Z5602,Z1969,Z1969⟩,⟨Z2762,Z6202,Z2762,Z2762⟩,⟨Z3675,Z6871,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4203,Z7148,(R u1 Z40 1)⟩,⟨Z1307,Z5238,Z7757,Z1307⟩,⟨Z2236,(R Z5756 u100 100),Z2236,Z2236⟩,⟨(R u113 Z2939 113),(R Z6466 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4383 u100 100),(R Z7309 u28 28),(R u72 Z328 72)⟩,⟨(R u29 Z1509 29),Z5434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),(R Z5848 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3261 u128 128),Z6620,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4550,(R Z7515 u28 28),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1820,Z5533,Z1820,Z1820⟩,⟨(R u113 Z2558 113),Z6066,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3536,Z6811,Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4656 u106 106),(R Z7646 u88 88),(R u93 Z1082 93)⟩,⟨Z2030,Z5620,Z2030,Z2030⟩,⟨Z2782,(R Z6248 u88 88),Z2782,Z2782⟩,⟨Z3718,(R Z6948 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4231,Z7202,(R u1 Z90 1)⟩,⟨Z1356,Z5267,Z7784,Z1356⟩,⟨(R u12 Z2260 12),(R Z5777 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u27 Z3017 27),(R Z6502 u28 28),(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4428,(R Z7337 u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1567 29),Z5463,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2468 80),Z5958,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3318,Z6676,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z758 80),(R Z4568 u100 100),Z7539,(R u80 Z758 80)⟩,⟨Z1836,(R Z5551 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2612 113),Z6108,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3574,(R Z6833 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z1139,Z4688,(R Z7673 u88 88),Z1139⟩,⟨(R u72 Z2071 72),Z5639,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2820,Z6288,Z2820,Z2820⟩,⟨Z3764,(R Z6985 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R (R Z7227 u28 28) u88 88),(R u65 Z129 65)⟩,⟨(R u29 Z1470 29),(R (R Z5285 u103 103) u106 106),Z7818,(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z5800 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3088 124),Z6546,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4452,Z7364,(R (R Z506 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5481 u103 103) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z5994,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3378,Z6748,Z3378,Z3378⟩⟩,⟨⟨Z926,Z4599,(R Z7578 u28 28),Z926⟩,⟨Z1931,(R Z5570 u106 106),Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z6152,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3632,Z6852,Z3632,Z3632⟩⟩,⟨⟨Z1167,Z4716,(R Z7699 u28 28),Z1167⟩,⟨Z2151,(R Z5716 u100 100),Z2151,Z2151⟩,⟨Z2846,Z6388,Z2846,Z2846⟩,⟨Z3823,Z7037,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R Z7111 u88 88),(R u65 Z25 65)⟩,⟨(R u20 Z1212 20),Z5222,Z7742,(R u20 Z1212 20)⟩,⟨Z2214,Z5739,Z2214,Z2214⟩,⟨(R (R Z2888 u88 88) u128 128),Z6438,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z277 72),Z4351,Z7258,(R u72 Z277 72)⟩,⟨(R u93 Z1497 93),Z5312,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5830 u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3202,Z6592,Z3202,Z3202⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4530,(R Z7502 u88 88),(R (R Z563 u76 76) u91 91)⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z6036,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,(R Z6794 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z996 20),(R Z4635 u103 103),Z7625,(R u20 Z996 20)⟩,⟨Z1974,Z5607,Z1974,Z1974⟩,⟨Z2769,Z6210,Z2769,Z2769⟩,⟨Z3684,Z6887,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4212,Z7174,(R u1 Z45 1)⟩,⟨(R Z1329 u28 28),Z5242,Z7770,(R Z1329 u28 28)⟩,⟨Z2240,(R (R (R Z5761 u100 100) u103 103) u106 106),Z2240,Z2240⟩,⟨(R Z2967 u60 60),(R Z6474 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z340,(R Z4392 u103 103),Z7313,Z340⟩,⟨(R u93 Z1530 93),Z5438,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z5856,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3268 64),Z6634,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4554 u100 100),Z7522,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1824,Z5537,Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z6074,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3543,(R (R Z6818 u28 28) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z1101,(R Z4666 u106 106),(R Z7653 u88 88),Z1101⟩,⟨Z2035,(R (R Z5625 u103 103) u106 106),Z2035,Z2035⟩,⟨Z2786,Z6256,Z2786,Z2786⟩,⟨Z3724,Z6954,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4236,Z7206,(R u1 Z100 1)⟩,⟨(R u27 Z1374 27),(R Z5271 u100 100),Z7797,(R u27 Z1374 27)⟩,⟨(R u45 Z2298 45),(R Z5782 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3028 124),(R Z6512 u28 28),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4434,(R Z7343 u28 28),(R u65 Z434 65)⟩,⟨(R u93 Z1582 93),(R Z5467 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2479 80),Z5966,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3325,(R Z6719 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z813 80),(R Z4576 u100 100),Z7544,(R u80 Z813 80)⟩,⟨Z1843,Z5555,Z1843,Z1843⟩,⟨(R u113 Z2616 113),(R Z6122 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3579,Z6839,Z3579,Z3579⟩⟩,⟨⟨(R Z1144 u88 88),Z4694,(R Z7678 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,Z5645,Z2083,Z2083⟩,⟨(R Z2834 u103 103),(R Z6356 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3773,Z7002,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4326,(R Z7231 u88 88),(R u20 (R u12 Z149 12) 20)⟩,⟨(R u29 Z1476 29),(R Z5290 u103 103),Z7825,(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),Z5806,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3098 124),Z6554,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4466,Z7377,(R (R Z510 u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6002,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,(R Z6753 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z931 u84 84),Z4607,Z7588,(R Z931 u84 84)⟩,⟨Z1940,Z5575,Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6170,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3639,Z6857,Z3639,Z3639⟩⟩,⟨⟨Z1172,Z4729,(R Z7705 u28 28),Z1172⟩,⟨Z2158,Z5720,Z2158,Z2158⟩,⟨Z2850,(R Z6404 u88 88),Z2850,Z2850⟩,⟨Z3847,Z7082,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3888,Z7129,(R u65 Z29 65)⟩,⟨(R Z1225 u8 8),(R Z5227 u103 103),Z7746,(R Z1225 u8 8)⟩,⟨Z2220,Z5745,Z2220,Z2220⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z6450 u28 28) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),Z4364,Z7267,(R Z298 u78 78)⟩,⟨(R u29 Z1501 29),(R Z5423 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5837 u103 103),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),Z6606,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4535,(R Z7506 u88 88),(R u12 Z574 12)⟩,⟨Z1789,(R Z5513 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z6050,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,Z6798,Z3491,Z3491⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4644 u103 103),(R (R Z7636 u28 28) u88 88),(R u20 Z1005 20)⟩,⟨Z1984,(R Z5611 u100 100),Z1984,Z1984⟩,⟨Z2773,Z6218,Z2773,Z2773⟩,⟨Z3691,(R Z6905 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4218,Z7178,(R u65 Z65 65)⟩,⟨Z1342,(R Z5258 u100 100),Z7774,Z1342⟩,⟨Z2244,(R (R Z5767 u100 100) u103 103),Z2244,Z2244⟩,⟨(R u124 Z2976 124),(R Z6482 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4402,(R Z7321 u28 28),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1553,(R Z5454 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z5864,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3278 64),Z6648,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4559 u100 100) u103 103),Z7526,(R (R Z745 u13 13) u16 16)⟩,⟨Z1828,(R Z5542 u100 100),Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z6084,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3551,(R Z6822 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z1114,(R Z4671 u106 106),(R Z7660 u88 88),Z1114⟩,⟨Z2042,(R Z5630 u103 103),Z2042,Z2042⟩,⟨Z2796,Z6264,Z2796,Z2796⟩,⟨Z3738,(R Z6973 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4245,Z7212,(R u65 Z115 65)⟩,⟨(R (R u27 Z1382 27) u28 28),(R Z5276 u100 100),Z7801,(R (R u27 Z1382 27) u28 28)⟩,⟨(R u45 Z2304 45),(R (R Z5789 u103 103) u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3037,(R Z6526 u28 28),Z3037,Z3037⟩⟩,⟨⟨Z455,(R Z4440 u103 103),(R Z7348 u28 28),Z455⟩,⟨(R u93 Z1595 93),(R Z5472 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z5978,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,Z6735,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4586 u100 100),Z7550,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1905 109),(R Z5560 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2649 u60 60),Z6132,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3613,Z6843,Z3613,Z3613⟩⟩,⟨⟨Z1148,Z4702,(R Z7689 u28 28),Z1148⟩,⟨(R u45 Z2096 45),Z5652,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2838 u103 103),Z6367,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3808,Z7010,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4332 u100 100),(R Z7235 u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),(R Z5294 u106 106),Z7846,(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z5812,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6564,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),(R Z4515 u100 100),Z7386,(R u27 (R u12 Z515 12) 27)⟩,⟨Z1729,(R Z5490 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z6010,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,Z6757,Z3433,Z3433⟩⟩,⟨⟨Z936,Z4616,Z7592,Z936⟩,⟨Z1946,Z5580,Z1946,Z1946⟩,⟨Z2748,Z6182,Z2748,Z2748⟩,⟨Z3649,Z6861,Z3649,Z3649⟩⟩,⟨⟨Z1193,Z5208,(R Z7713 u28 28),Z1193⟩,⟨Z2162,(R (R Z5725 u103 103) u106 106),Z2162,Z2162⟩,⟨(R u64 Z2854 64),Z6414,(R u64 Z2854 64),(R u64 Z2854 64)⟩,⟨Z3856,Z7086,Z3856,Z3856⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7093,(R u1 Z18 1)⟩,⟨(R Z1199 u88 88),(R Z5214 u103 103),Z7734,(R Z1199 u88 88)⟩,⟨Z2199,(R Z5731 u103 103),Z2199,Z2199⟩,⟨Z2859,Z6422,Z2859,Z2859⟩⟩,⟨⟨Z247,(R Z4340 u103 103),(R Z7246 u28 28),Z247⟩,⟨(R u93 Z1490 93),Z5301,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R (R Z5821 u103 103) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6578,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4522 u103 103),Z7492,(R u27 Z531 27)⟩,⟨Z1737,Z5497,Z1737,Z1737⟩,⟨Z2522,Z6020,Z2522,Z2522⟩,⟨Z3454,(R Z6767 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4624 u103 103) u106 106),Z7606,(R Z985 u84 84)⟩,⟨Z1962,Z5599,Z1962,Z1962⟩,⟨Z2757,Z6194,Z2757,Z2757⟩,⟨Z3671,Z6867,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,Z4198,Z7139,Z35⟩,⟨(R u93 Z1287 93),Z5234,Z7754,(R u93 Z1287 93)⟩,⟨Z2230,(R (R Z5753 u100 100) u103 103),Z2230,Z2230⟩,⟨(R u113 Z2927 113),(R Z6460 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z322 u8 8),Z4371,Z7285,(R Z322 u8 8)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5430,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2386 45),(R Z5843 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3258 u128 128),Z6615,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4546,(R Z7512 u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1815 u100 100),Z5519,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2555 113),(R Z6060 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3527,(R Z6807 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4652 u106 106),(R Z7643 u88 88),(R u93 Z1070 93)⟩,⟨Z1999,(R Z5617 u103 103),Z1999,Z1999⟩,⟨Z2778,Z6242,Z2778,Z2778⟩,⟨Z3713,(R Z6921 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4226 u106 106),Z7183,(R u65 Z70 65)⟩,⟨Z1353,Z5263,Z7780,Z1353⟩,⟨Z2253,(R (R Z5773 u100 100) u106 106),Z2253,Z2253⟩,⟨Z2990,(R Z6496 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4418,(R (R Z7332 u28 28) u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5459,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u64 Z2449 64),Z5919,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 (R Z3287 u60 60) 64),Z6664,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4565 u100 100),Z7534,(R u80 Z755 80)⟩,⟨Z1833,(R Z5547 u100 100),Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6096,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3569,(R Z6830 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z1121,Z4679,(R Z7668 u88 88),Z1121⟩,⟨(R Z2055 u8 8),(R Z5636 u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2815,Z6278,Z2815,Z2815⟩,⟨Z3760,(R Z6982 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4251,Z7219,(R u65 Z126 65)⟩,⟨(R u124 Z1452 124),Z5281,Z7810,(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),(R Z5796 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3082 124),Z6540,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4448,Z7356,(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5477,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2505 49),(R Z5988 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,Z6741,Z3372,Z3372⟩⟩,⟨⟨Z883,(R Z4594 u106 106),(R Z7571 u88 88),Z883⟩,⟨Z1925,(R Z5566 u106 106),Z1925,Z1925⟩,⟨(R u49 Z2682 49),Z6146,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3618,Z6849,Z3618,Z3618⟩⟩,⟨⟨Z1158,Z4708,(R Z7695 u28 28),Z1158⟩,⟨Z2144,(R Z5712 u100 100),Z2144,Z2144⟩,⟨Z2843,Z6382,Z2843,Z2843⟩,⟨Z3817,Z7017,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,Z7101,(R u65 Z22 65)⟩,⟨(R u20 Z1206 20),Z5218,Z7738,(R u20 Z1206 20)⟩,⟨Z2211,(R Z5736 u106 106),Z2211,Z2211⟩,⟨Z2872,Z6432,Z2872,Z2872⟩⟩,⟨⟨(R u14 Z267 14),Z4347,Z7251,(R u14 Z267 14)⟩,⟨(R u93 Z1494 93),Z5306,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5826 u103 103),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3158,Z6584,Z3158,Z3158⟩⟩,⟨⟨(R Z560 u76 76),(R Z4527 u106 106),Z7496,(R Z560 u76 76)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5502,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2527 49),Z6032,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,Z6771,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z992 20),(R Z4630 u103 103),Z7616,(R u20 Z992 20)⟩,⟨Z1971,Z5603,Z1971,Z1971⟩,⟨Z2763,Z6204,Z2763,Z2763⟩,⟨Z3679,Z6872,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4204,Z7152,(R u1 Z41 1)⟩,⟨Z1316,(R Z5239 u103 103),Z7759,Z1316⟩,⟨Z2237,(R Z5757 u100 100),Z2237,Z2237⟩,⟨Z2942,(R Z6468 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z329 72),Z4386,Z7310,(R u72 Z329 72)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5435 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2396 45),(R Z5849 u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3263,Z6622,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4551,(R Z7516 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,(R Z5534 u103 103),Z1821,Z1821⟩,⟨Z2574,Z6068,Z2574,Z2574⟩,⟨Z3539,Z6812,Z3539,Z3539⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4658 u106 106),(R Z7647 u88 88),(R u93 Z1083 93)⟩,⟨Z2031,Z5621,Z2031,Z2031⟩,⟨Z2783,(R Z6250 u28 28),Z2783,Z2783⟩,⟨Z3719,Z6950,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4232,(R Z7203 u88 88),(R u1 Z91 1)⟩,⟨Z1357,(R Z5268 u100 100),Z7785,Z1357⟩,⟨(R u124 Z2274 124),(R Z5778 u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u27 Z3018 27),(R Z6504 u28 28),(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4430 u100 100),(R Z7338 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1568 29),(R Z5464 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),Z5960,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3319,Z6678,Z3319,Z3319⟩⟩,⟨⟨Z776,(R Z4570 u100 100),Z7540,Z776⟩,⟨Z1837,(R Z5552 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6114,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3575,(R Z6834 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z1140,Z4690,(R Z7674 u88 88),Z1140⟩,⟨(R u72 Z2072 72),Z5641,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2822,Z6350,Z2822,Z2822⟩,⟨Z3765,(R Z6987 u28 28),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4316,(R Z7228 u88 88),(R u65 Z130 65)⟩,⟨(R u29 Z1472 29),(R Z5286 u103 103),Z7819,(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),(R Z5801 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3092 124),Z6548,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4454,Z7370,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5482 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z5996,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,Z6750,Z3382,Z3382⟩⟩,⟨⟨Z927,Z4602,(R Z7580 u28 28),Z927⟩,⟨Z1935,(R Z5571 u106 106),Z1935,Z1935⟩,⟨(R u113 Z2713 113),Z6154,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3633,Z6853,Z3633,Z3633⟩⟩,⟨⟨Z1169,Z4718,(R Z7700 u28 28),Z1169⟩,⟨Z2152,(R Z5717 u103 103),Z2152,Z2152⟩,⟨Z2847,Z6394,Z2847,Z2847⟩,⟨Z3824,Z7039,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R Z7112 u88 88),(R u65 Z26 65)⟩,⟨(R u20 Z1214 20),Z5224,Z7743,(R u20 Z1214 20)⟩,⟨Z2215,Z5741,Z2215,Z2215⟩,⟨(R Z2889 u88 88),Z6440,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z285 72),Z4352,Z7259,(R u72 Z285 72)⟩,⟨(R u93 Z1498 93),Z5420,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z5831 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3205 u128 128),Z6594,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z564 u91 91),Z4531,(R Z7503 u88 88),(R Z564 u91 91)⟩,⟨Z1786,Z5510,Z1786,Z1786⟩,⟨(R u49 Z2531 49),Z6038,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,(R Z6795 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R u20 Z999 20),(R Z4636 u103 103),(R (R Z7633 u28 28) u88 88),(R u20 Z999 20)⟩,⟨Z1975,(R Z5608 u100 100),Z1975,Z1975⟩,⟨Z2770,Z6212,Z2770,Z2770⟩,⟨Z3688,Z6896,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4214 u100 100),Z7175,(R u65 Z62 65)⟩,⟨(R Z1330 u28 28),Z5243,Z7771,(R Z1330 u28 28)⟩,⟨Z2241,(R (R Z5763 u100 100) u103 103),Z2241,Z2241⟩,⟨(R Z2970 u60 60),(R Z6476 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z343,(R Z4394 u106 106),Z7314,Z343⟩,⟨(R u93 Z1531 93),Z5439,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z5858,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3272 64),Z6636,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4555 u100 100),Z7523,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1825,Z5538,Z1825,Z1825⟩,⟨(R u49 Z2578 49),Z6078,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3545,(R Z6819 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z1107,(R Z4667 u106 106),(R Z7654 u88 88),Z1107⟩,⟨Z2036,(R Z5626 u103 103),Z2036,Z2036⟩,⟨Z2787,Z6258,Z2787,Z2787⟩,⟨Z3733,(R Z6959 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4238,Z7208,(R u1 Z101 1)⟩,⟨(R u27 Z1375 27),(R Z5272 u100 100),Z7798,(R u27 Z1375 27)⟩,⟨(R u45 Z2299 45),(R Z5784 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3030 124),(R Z6514 u28 28),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4435,(R Z7344 u28 28),(R u65 Z441 65)⟩,⟨(R u93 Z1583 93),(R Z5468 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u128 128),Z5968,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3326,Z6724,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4582 u100 100),Z7546,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1871,Z5557,Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R Z6124 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,Z6840,Z3589,Z3589⟩⟩,⟨⟨(R Z1145 u88 88),Z4695,(R Z7679 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),Z5646,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,(R Z6358 u28 28),Z2835,Z2835⟩,⟨Z3793,Z7003,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4327,(R Z7232 u88 88),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u29 Z1477 29),(R Z5291 u103 103),Z7833,(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z5807,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6556,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4467,Z7378,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5487 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6004,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,Z6754,Z3390,Z3390⟩⟩,⟨⟨(R Z932 u84 84),Z4608,Z7589,(R Z932 u84 84)⟩,⟨Z1942,Z5576,Z1942,Z1942⟩,⟨Z2731,Z6171,Z2731,Z2731⟩,⟨Z3642,Z6858,Z3642,Z3642⟩⟩,⟨⟨Z1173,Z4730,(R Z7706 u28 28),Z1173⟩,⟨Z2159,Z5721,Z2159,Z2159⟩,⟨(R u64 Z2851 64),(R Z6406 u28 28),(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨Z3848,(R Z7083 u88 88),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3958,Z7130,(R u65 Z30 65)⟩,⟨Z1254,(R Z5228 u106 106),Z7748,Z1254⟩,⟨Z2223,Z5746,Z2223,Z2223⟩,⟨Z2893,(R (R Z6452 u28 28) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z300,Z4366,Z7272,Z300⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R Z5838 u106 106),Z2382,Z2382⟩,⟨Z3209,Z6608,Z3209,Z3209⟩⟩,⟨⟨(R u12 Z580 12),Z4536,(R Z7507 u88 88),(R u12 Z580 12)⟩,⟨Z1791,(R Z5514 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2551 113),Z6052,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,Z6799,Z3493,Z3493⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4648 u103 103),(R (R Z7637 u28 28) u88 88),(R u20 Z1008 20)⟩,⟨Z1987,(R Z5612 u100 100),Z1987,Z1987⟩,⟨Z2774,Z6220,Z2774,Z2774⟩,⟨Z3696,(R Z6906 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4219,Z7179,(R u65 Z66 65)⟩,⟨Z1345,Z5259,Z7776,Z1345⟩,⟨(R u12 Z2246 12),(R (R Z5768 u100 100) u106 106),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2979,(R Z6484 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u72 Z383 72),Z4403,Z7322,(R u72 Z383 72)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5455,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u109 Z2424 109),Z5865,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3279 64),Z6654,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4560 u100 100) u103 103),Z7528,(R (R Z746 u13 13) u16 16)⟩,⟨Z1829,(R (R Z5543 u100 100) u103 103),Z1829,Z1829⟩,⟨(R u49 Z2588 49),Z6086,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3563,(R Z6823 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z1117,(R Z4672 u106 106),(R Z7661 u88 88),Z1117⟩,⟨Z2044,(R Z5631 u103 103),Z2044,Z2044⟩,⟨Z2797,Z6268,Z2797,Z2797⟩,⟨Z3741,(R Z6974 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4246,Z7213,(R u65 Z116 65)⟩,⟨(R (R u27 Z1383 27) u28 28),(R Z5277 u103 103),Z7803,(R (R u27 Z1383 27) u28 28)⟩,⟨(R u45 Z2306 45),(R Z5791 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3042,Z6534,Z3042,Z3042⟩⟩,⟨⟨Z459,(R Z4442 u106 106),(R Z7349 u28 28),Z459⟩,⟨Z1606,(R Z5473 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2494 49),Z5980,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3335,(R Z6736 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4587 u100 100),Z7555,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),(R Z5561 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2659 124),Z6134,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3614,Z6844,Z3614,Z3614⟩⟩,⟨⟨Z1149,Z4703,(R Z7690 u28 28),Z1149⟩,⟨(R u109 Z2121 109),(R Z5708 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2839 u103 103),Z6368,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3810,Z7011,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4333,(R Z7238 u28 28),(R u1 Z200 1)⟩,⟨(R u93 Z1486 93),(R Z5296 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z5813,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6570,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4516 u100 100),Z7390,(R u12 Z516 12)⟩,⟨Z1733,(R Z5492 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2517 113),Z6012,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,Z6758,Z3434,Z3434⟩⟩,⟨⟨(R u27 (R u20 Z941 20) 27),Z4618,Z7597,(R u27 (R u20 Z941 20) 27)⟩,⟨Z1948,Z5582,Z1948,Z1948⟩,⟨Z2749,(R Z6186 u88 88),Z2749,Z2749⟩,⟨Z3651,Z6863,Z3651,Z3651⟩⟩,⟨⟨(R Z1195 u88 88),Z5209,(R Z7715 u28 28),(R Z1195 u88 88)⟩,⟨Z2189,(R Z5726 u103 103),Z2189,Z2189⟩,⟨(R u64 Z2855 64),Z6415,(R u64 Z2855 64),(R u64 Z2855 64)⟩,⟨Z3861,Z7087,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37516 ok37516)
