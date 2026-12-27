import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s17007 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7379517383576880857140) (lf 90119) (lf 90119)) (node (lf 93091568025198314593337364) (lf 114355115524152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16443580645) (lf 3506557)) (node (node (lf 1155085) (lf 1130511268005314572) (lf 1155085) (lf 1155085)) (lf 8389107757) (lf 17114718443) (lf 900818892459933748)) (node (node (lf 14429642887) (lf 138004279394392) (lf 14429642887) (lf 14429642887)) (lf 57729796874309) (lf 7986683961) (lf 783720896249823248)) (node (node (lf 57727112224777) (lf 1153030366190682132) (lf 57727112224777) (lf 57727112224777)) (lf 1098999269653364884) (lf 3326245) (lf 900812289283194920))) (node (node (node (lf 2483101701) (lf 963869282746941492) (lf 2483101701) (lf 2483101701)) (node (lf 30239992635415) (lf 1153049061109858372) (lf 30239992635415) (lf 30239992635415)) (lf 7986798631) (lf 10939269136)) (node (node (lf 1215997189231337478) (lf 137998776336406) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 1564847) (lf 140753462198480) (lf 1144021519950659638)) (node (node (lf 319523) (lf 9127264264) (lf 319523) (lf 319523)) (lf 936859236700815496) (lf 141304224719085) (lf 95663954444304)) (node (node (lf 11745452171) (lf 17181212708) (lf 11745452171) (lf 11745452171)) (lf 53332287348821) (lf 3350935) (lf 9297969755648862617644))) (node (node (node (lf 7231862348606289805445) (lf 963880277192015936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737953542185) (lf 15638257833) (lf 139651063988240)) (node (node (lf 1543675923) (lf 16845930564) (lf 1543675923) (lf 1543675923)) (lf 1728707) (lf 139104664461525) (lf 1135017068199903304)) (node (node (lf 99517413499013) (lf 8560226073697495678984) (lf 99517413499013) (lf 99517413499013)) (lf 16040681671) (lf 1148555360443678910) (lf 1144014369366392848)) (node (node (lf 1062952877763625100) (lf 1153049059096592422) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2056403) (lf 3457357) (lf 963864884700430380))) (node (node (node (lf 1122313) (lf 9371909876321398472788) (lf 1122313) (lf 1122313)) (lf 1564851) (lf 16980484269) (lf 94568939257900)) (node (node (lf 1252047979033059346) (lf 138005219033144) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 14430052551) (lf 140204310421687) (lf 1144031966183538774)) (node (node (lf 100617059360903) (lf 9002893890470824935436) (lf 100617059360903) (lf 100617059360903)) (lf 14295916691) (lf 3162383) (lf 117654187327504)) (node (node (lf 7717969971) (lf 127556637229126) (lf 7717969971) (lf 7717969971)) (lf 1990885) (lf 3211625) (lf 819750796135940142)))) (node (node (node (node (lf 1138821) (lf 9297978767246163886132) (lf 1138821) (lf 1138821)) (node (lf 134702322458773) (lf 1062977062656868408) (lf 134702322458773) (lf 134702322458773)) (lf 15906676933) (lf 3408255)) (node (node (lf 139277) (lf 1130493676355878932) (lf 139277) (lf 139277)) (lf 16980091053) (lf 17114718383) (lf 1135006073083625524)) (node (node (lf 1237129) (lf 1130533264412213352) (lf 1237129) (lf 1237129)) (lf 57729259970569) (lf 7047159865) (lf 900814488306286608)) (node (node (lf 128104447402149) (lf 10067050518) (lf 128104447402149) (lf 128104447402149)) (lf 1761367) (lf 3457321) (lf 7896107275837910876200))) (node (node (node (lf 4630683653) (lf 954863182198341686) (lf 4630683653) (lf 4630683653)) (node (lf 93696104703966975552176150) (lf 140750776631366) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15638257863) (lf 109964249595920)) (node (node (lf 11745222791) (lf 1130537657895387172) (lf 11745222791) (lf 11745222791)) (lf 1441187619047702584) (lf 16577880275) (lf 117653516083264)) (node (node (lf 1400995) (lf 17180983304) (lf 1400995) (lf 1400995)) (lf 1925323) (lf 9445872513900345131228) (lf 900818886352863248)) (node (node (lf 24741897609229) (lf 108862791794726) (lf 24741897609229) (lf 24741897609229)) (lf 5973401673) (lf 3473729) (lf 819749696624312364))) (node (node (node (lf 4764852231) (lf 116554675683392) (lf 4764852231) (lf 4764852231)) (lf 516157) (lf 1049465172316979368) (lf 819747502097350696)) (node (node (lf 3556941843) (lf 16846225512) (lf 3556941843) (lf 3556941843)) (lf 117111478853765) (lf 1135041812513980628) (lf 963886879429279828)) (node (node (lf 8412490009117514285188) (lf 78074720927756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114362766901390) (lf 3195139) (lf 6442975248)) (node (node (lf 11142112669538808283150) (lf 720952) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 16913244372) (lf 3359063) (lf 1144008871808598060))) (node (node (node (lf 79791760605864921497911300) (lf 1144031961552781398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 2056371) (lf 69826438324271) (lf 1135001672419401772)) (node (node (lf 12282159251) (lf 138001863344196) (lf 12282159251) (lf 12282159251)) (lf 8486466154191170060422) (lf 140204310192311) (lf 139646433230915)) (node (node (lf 8486285992611741450374) (lf 9002947933666353479692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1744981) (lf 3490065) (lf 139646433230864)) (node (node (lf 16308936883) (lf 135253889826896) (lf 16308936883) (lf 16308936883)) (lf 1990887) (lf 3482023) (lf 1135002771931004974)))) (node (node (node (node (lf 1138823) (lf 98962489475124) (lf 1138823) (lf 1138823)) (node (lf 1098977826827436180) (lf 891820484265033796) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15369543845) (lf 92369915805712)) (node (node (lf 94567463469188) (lf 137998642118676) (lf 94567463469188) (lf 94567463469188)) (lf 4362592303) (lf 17248936145) (lf 100066497396790)) (node (node (lf 19059408916) (lf 1130538762775740532) (lf 19059408916) (lf 19059408916)) (lf 57730333745161) (lf 1040507) (lf 1135001672419213328)) (node (node (lf 127554691580068) (lf 1153035863883120662) (lf 127554691580068) (lf 127554691580068)) (lf 103367511432038939215151174) (lf 3309875) (lf 6641611587432091074604))) (node (node (node (lf 11074084997) (lf 954863183003811894) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974220161190) (lf 140751447720016) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16577781959) (lf 117653516083216)) (node (node (lf 44531361898509) (lf 1130511269750145062) (lf 44531361898509) (lf 44531361898509)) (lf 175926223011896) (lf 8389566579) (lf 138549404860480)) (node (node (lf 88255274378863047984037892) (lf 882780299661443080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7315529741) (lf 9335178535360133824700) (lf 1135006070465789968)) (node (node (lf 130303739125925) (lf 134151559610406) (lf 130303739125925) (lf 130303739125925)) (lf 6510288969) (lf 3178821) (lf 954857684640202796))) (node (node (node (lf 9597689991) (lf 1135024762163740736) (lf 9597689991) (lf 9597689991)) (lf 516139) (lf 9224444023324234301610) (lf 92369916264488)) (node (node (lf 14295408787) (lf 16846340214) (lf 14295408787) (lf 14295408787)) (lf 954873085387358340) (lf 9298262528114529304756) (lf 1135023665269669972)) (node (node (lf 30239724216359) (lf 90169349013516) (lf 30239724216359) (lf 30239724216359)) (lf 1712209) (lf 3350935) (lf 963880277192015888)) (node (node (lf 855780147877691534) (lf 16509747256) (lf 855780147877691534) (lf 855780147877691534)) (lf 53332690018385) (lf 3318163) (lf 7822230230848925761582))) (node (node (node (lf 11342520453) (lf 137997836550152) (lf 11342520453) (lf 11342520453)) (lf 4362575925) (lf 1958123) (lf 963865983540813870)) (node (node (lf 1761431) (lf 138001997561926) (lf 1761431) (lf 1761431)) (lf 57729259987013) (lf 1112522164304265398) (lf 783718697226534928)) (node (node (lf 31338833174565) (lf 17181032462) (lf 31338833174565) (lf 31338833174565)) (lf 64327135043605) (lf 3277079) (lf 7379472340983537303592)) (node (node (lf 8929043885775664726162) (lf 15972810840) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1925315) (lf 3539321) (lf 9371900848231422787630)))) (node (node (node (node (lf 1597579) (lf 900818887963639860) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 8560226106682844512324) (lf 31339772796967) (lf 31339772796967)) (lf 7047274567) (lf 98966985670672)) (node (node (lf 11543879812) (lf 1130494776001740822) (lf 11543879812) (lf 11543879812)) (lf 8523341871) (lf 17248886993) (lf 107214598307894)) (node (node (lf 1564823) (lf 90169080578056) (lf 1564823) (lf 1564823)) (lf 128107132035269) (lf 2056427) (lf 95661806960656)) (node (node (lf 3154485291) (lf 108862657576996) (lf 3154485291) (lf 3154485291)) (lf 118211594469526) (lf 3359035) (lf 9371729710346070769708))) (node (node (node (lf 13221601413) (lf 9371909859828724056118) (lf 13221601413) (lf 13221601413)) (node (lf 3825655861) (lf 140753863868504) (lf 3825655861) (lf 3825655861)) (lf 1908841) (lf 138549404860432)) (node (node (lf 1225023080250851340) (lf 1130534359494672422) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 680003) (lf 68727329169461) (lf 954873083104755784)) (node (node (lf 95119098552453) (lf 891787498916200456) (lf 95119098552453) (lf 95119098552453)) (lf 14027415751) (lf 14093884496544365527102) (lf 954863182198259728)) (node (node (lf 1062952877763674276) (lf 1153029267886997542) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1810643) (lf 3227975) (lf 1144008871808335916))) (node (node (node (lf 11208351879) (lf 1144052852273938496) (lf 11208351879) (lf 11208351879)) (lf 1564861) (lf 15906726061) (lf 878297596391964716)) (node (node (lf 14295670933) (lf 138002668585016) (lf 14295670933) (lf 14295670933)) (lf 12027664485213765386246) (lf 8523800631) (lf 117660831187030)) (node (node (lf 100617059377319) (lf 9395961868) (lf 100617059377319) (lf 100617059377319)) (lf 1712329) (lf 3178761) (lf 963886874261880848)) (node (node (lf 1071961176664227982) (lf 13154058308) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 193520556769360) (lf 3490145) (lf 9371756733043346669614))) (node (node (node (lf 1006739467) (lf 1130531058946473992) (lf 1006739467) (lf 1006739467)) (lf 4094074925) (lf 16040911023) (lf 1144009971319988270)) (node (node (lf 12282159251) (lf 1130533262801600592) (lf 12282159251) (lf 12282159251)) (lf 57730333745223) (lf 7986913369) (lf 954855485616750608)) (node (node (lf 57728185999399) (lf 9932832788) (lf 57728185999399) (lf 57728185999399)) (lf 117112149942421) (lf 3473693) (lf 9371729708147047514152)) (node (node (lf 31339638464533) (lf 135255500439656) (lf 31339638464533) (lf 31339638464533)) (lf 7047258181) (lf 3391869) (lf 1135002771931267118))))) (node (node (node (node (node (lf 155655) (lf 7822239241346715402292) (lf 155655) (lf 155655)) (node (lf 134702322573477) (lf 1044949469739221048) (lf 134702322573477) (lf 134702322573477)) (lf 15638241477) (lf 3539325)) (node (node (lf 3020005387) (lf 1130531059214909452) (lf 3020005387) (lf 3020005387)) (lf 1024061) (lf 140203773485231) (lf 954862087988478004)) (node (node (lf 14429905047) (lf 138004547862616) (lf 14429905047) (lf 14429905047)) (lf 44535120437257) (lf 7852597337) (lf 810742494416699408)) (node (node (lf 57728185999369) (lf 936830092259754004) (lf 57728185999369) (lf 57728185999369)) (lf 1098995421161226388) (lf 3162407) (lf 92365419708456))) (node (node (node (lf 4630585349) (lf 1135006070466150452) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 936857580050448454) (lf 65424633159703) (lf 65424633159703)) (lf 6912794663) (lf 4496818192)) (node (node (lf 11745222795) (lf 1130538756467507222) (lf 11745222795) (lf 11745222795)) (lf 17114325167) (lf 140753327947984) (lf 109964249595968)) (node (node (lf 417827) (lf 114358336749576) (lf 417827) (lf 417827)) (lf 1044945627757707400) (lf 141304224719069) (lf 1135002771930857488)) (node (node (lf 15772016811) (lf 1098968476816965668) (lf 15772016811) (lf 15772016811)) (lf 5973401685) (lf 3375425) (lf 9371756731943835041836))) (node (node (node (lf 1006706695) (lf 109957605818432) (lf 1006706695) (lf 1006706695)) (lf 4362543157) (lf 15638241481) (lf 774711505823563816)) (node (node (lf 3422724115) (lf 16845946950) (lf 3422724115) (lf 3422724115)) (lf 5704851525) (lf 139104664461493) (lf 1135017065582231619)) (node (node (lf 125906229502117) (lf 1044909887320686600) (lf 125906229502117) (lf 125906229502117)) (lf 13624729743) (lf 17249067261) (lf 109955995140112)) (node (node (lf 1433647) (lf 13153894456) (lf 1433647) (lf 1433647)) (lf 2056395) (lf 3391829) (lf 9298122878036193493036))) (node (node (node (lf 40134926016521) (lf 1135023662652194900) (lf 40134926016521) (lf 40134926016521)) (lf 1564843) (lf 139104127590573) (lf 107213926957100)) (node (node (lf 10256777044238822162438) (lf 17181925432) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 15503794375) (lf 135805995245751) (lf 138549404860512)) (node (node (lf 127005875364007) (lf 8560181039900245147660) (lf 127005875364007) (lf 127005875364007)) (lf 16309215443) (lf 3244303) (lf 1135024762163740688)) (node (node (lf 92487031301390908245950482) (lf 13959364688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1876163) (lf 3285391) (lf 9371765740242601426990)))) (node (node (node (node (lf 1204357) (lf 900818886352961588) (lf 1204357) (lf 1204357)) (node (lf 846776247694688404) (lf 140753058463800) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906676901) (lf 3441023)) (node (node (lf 3020038157) (lf 1130494775867523092) (lf 3020038157) (lf 3020038157)) (lf 138551150149804) (lf 16040960233) (lf 1135006070465912884)) (node (node (lf 1220745) (lf 1130537662458789992) (lf 1220745) (lf 1220745)) (lf 57730333810761) (lf 1693418338862694456) (lf 954857684640038928)) (node (node (lf 128104447402121) (lf 135249997512726) (lf 128104447402121) (lf 128104447402121)) (lf 65426915254343) (lf 3375405) (lf 9298059825442386935848))) (node (node (node (lf 4630814725) (lf 963870381587300406) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407757334) (lf 1153049061244076102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638257831) (lf 116553869975568)) (node (node (lf 1171591) (lf 140754334023716) (lf 1171591) (lf 1171591)) (lf 1441187619047702584) (lf 16577880243) (lf 10939531328)) (node (node (lf 1466531) (lf 140746615619592) (lf 1466531) (lf 1466531)) (lf 1663115) (lf 9445872513900345131196) (lf 954862082686615568)) (node (node (lf 59926403915789) (lf 114360350015526) (lf 59926403915789) (lf 59926403915789)) (lf 53332287332425) (lf 3506497) (lf 9297978762848117375020))) (node (node (node (lf 2617434119) (lf 1135023662652096576) (lf 2617434119) (lf 2617434119)) (lf 499763) (lf 7449976939) (lf 92369916002344)) (node (node (lf 5704687637) (lf 16846258284) (lf 5704687637) (lf 5704687637)) (lf 125907571875973) (lf 1135041812513980596) (lf 963886874261880899)) (node (node (lf 8412526037914533249156) (lf 81373255860236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 130855844003982) (lf 3219847) (lf 138546787123216)) (node (node (lf 11142328850567594852366) (lf 15570108472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 6510338135) (lf 3359067) (lf 9372080991117006307372))) (node (node (node (lf 9740205152082650513412) (lf 9372081014206750490710) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 2056363) (lf 69826438291503) (lf 1144008871808360492)) (node (node (lf 14429642899) (lf 1130537660042870852) (lf 14429642899) (lf 14429642899)) (lf 1646665) (lf 1144050111280365782) (lf 1144052852273938499)) (node (node (lf 8486322021408760414342) (lf 9529917454) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 64327403610181) (lf 3522833) (lf 1144052852273938448)) (node (node (lf 12282388627) (lf 17181573200) (lf 12282388627) (lf 12282388627)) (lf 1892547) (lf 3252619) (lf 1144009971319963694)))) (node (node (node (node (lf 1335431) (lf 1135006070465888308) (lf 1335431) (lf 1335431)) (node (lf 9002857884217955877012) (lf 8560181070686570725444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9003074085041038983332) (lf 94568939094032)) (node (node (lf 9463480452) (lf 1130531059751780372) (lf 9463480452) (lf 9463480452)) (lf 8523358271) (lf 17248919785) (lf 100060054945846)) (node (node (lf 19059408908) (lf 76974940848136) (lf 19059408908) (lf 19059408908)) (lf 114912455614661) (lf 2072827) (lf 1144008871808172048)) (node (node (lf 127554691580040) (lf 140747555405846) (lf 127554691580040) (lf 127554691580040)) (lf 135804116164807) (lf 3424565) (lf 783720897457799212))) (node (node (node (lf 13221568645) (lf 9298113876334496874550) (lf 13221568645) (lf 13221568645)) (node (lf 1107989974220161174) (lf 9076843033735778336848) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16577781927) (lf 117660831105040)) (node (node (lf 44531361898505) (lf 1130512369261789222) (lf 44531361898505) (lf 44531361898505)) (lf 565315) (lf 8389566549) (lf 138546787147840)) (node (node (lf 88255274414891845003001860) (lf 8560172030501967134728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 7315431437) (lf 2089087) (lf 1144013269854748688)) (node (node (lf 130304812884133) (lf 135251071254566) (lf 130304812884133) (lf 130304812884133)) (lf 778323) (lf 3195205) (lf 963864884029161516))) (node (node (node (lf 10134560903) (lf 1144031961552699456) (lf 10134560903) (lf 10134560903)) (lf 1007679) (lf 1941613) (lf 107213658783784)) (node (node (lf 117110136283283) (lf 2097403) (lf 117110136283283) (lf 117110136283283)) (lf 1026930679425286276) (lf 1135041811574325428) (lf 1144030862041055299)) (node (node (lf 30239724199943) (lf 91268860657676) (lf 30239724199943) (lf 30239724199943)) (lf 6510223433) (lf 3449251) (lf 109957605818384)) (node (node (lf 1071961176664260774) (lf 2097208) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1585320401457315920) (lf 3375457) (lf 7896017207143898185774))) (node (node (node (lf 13490004101) (lf 1130511267736879112) (lf 13490004101) (lf 13490004101)) (lf 4362575917) (lf 16040943791) (lf 95663954616366)) (node (node (lf 12282159239) (lf 1130538759688732742) (lf 12282159239) (lf 12282159239)) (lf 40136939708425) (lf 1144050110474928310) (lf 819747494782369808)) (node (node (lf 22542605918217) (lf 140747018272782) (lf 22542605918217) (lf 22542605918217)) (lf 12544308436063486623812) (lf 3375389) (lf 7822194198753371848744)) (node (node (lf 1482805) (lf 16375513176) (lf 1482805) (lf 1482805)) (lf 1990851) (lf 3187075) (lf 963865984212058158)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298059832039456702516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772698647) (lf 1153035866970128452) (lf 31339772698647) (lf 31339772698647)) (lf 7449927751) (lf 98960543219728)) (node (node (lf 1171471) (lf 16845553686) (lf 1171471) (lf 1171471)) (lf 12819292335) (lf 1153052362330144976) (lf 1135007172595253302)) (node (node (lf 1564815) (lf 1153011673687425032) (lf 1564815) (lf 1564815)) (lf 114912455598217) (lf 2072701) (lf 900815587817930768)) (node (node (lf 11745468587) (lf 114360215797796) (lf 11745468587) (lf 11745468587)) (lf 135254360342678) (lf 3391803) (lf 810742495222071340))) (node (node (node (lf 11074183301) (lf 1135007169977778230) (lf 11074183301) (lf 11074183301)) (node (lf 35737953558569) (lf 1153056760107286632) (lf 35737953558569) (lf 35737953558569)) (lf 7047028777) (lf 138551552344080)) (node (node (lf 1225023080250851336) (lf 1130538757541249062) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 1614019) (lf 139104664576213) (lf 954873085252239432)) (node (node (lf 125905692598437) (lf 8560181037701221892104) (lf 125905692598437) (lf 125905692598437)) (lf 14027415695) (lf 9445881521099734106302) (lf 963870381587218448)) (node (node (lf 1062944631225090188) (lf 1153030367398641702) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1810635) (lf 3260743) (lf 7822320301741961707564))) (node (node (node (lf 11208417415) (lf 9371900862525073948744) (lf 11208417415) (lf 11208417415)) (lf 1548467) (lf 139104127639725) (lf 810742501865848876)) (node (node (lf 117110136283269) (lf 16845045816) (lf 117110136283269) (lf 117110136283269)) (lf 12027736542807803314182) (lf 7986667575) (lf 1135024762163740739)) (node (node (lf 127005338443943) (lf 134149814779916) (lf 127005338443943) (lf 127005338443943)) (lf 5839167571) (lf 3211529) (lf 116554675683344)) (node (node (lf 8781505959233624260750) (lf 127556503011396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 106994141370981130044981282) (lf 3514795) (lf 819750793988456494))) (node (node (node (lf 9597722763) (lf 1130538755527983112) (lf 9597722763) (lf 9597722763)) (lf 499765) (lf 2089199) (lf 819754099167117364)) (node (node (lf 14429642899) (lf 1130537660848177232) (lf 14429642899) (lf 14429642899)) (lf 48933166964745) (lf 7986913337) (lf 963862685005709328)) (node (node (lf 57727112241161) (lf 17181081620) (lf 57727112241161) (lf 57727112241161)) (lf 121510330671253) (lf 3490077) (lf 7379508369780556333096)) (node (node (lf 64325255864357) (lf 17181868148) (lf 64325255864357) (lf 64325255864357)) (lf 7315693605) (lf 3416479) (lf 1144009971320225838))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896026217641687826484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702859460773) (lf 1107999865461932088) (lf 134702859460773) (lf 134702859460773)) (lf 15638241445) (lf 3359103)) (node (node (lf 106507) (lf 1130537656284774412) (lf 106507) (lf 106507)) (lf 12685058221) (lf 17114718439) (lf 98966986031156)) (node (node (lf 1237141) (lf 138005084799064) (lf 1237141) (lf 1237141)) (lf 57730333745221) (lf 7852597305) (lf 819749693805658128)) (node (node (lf 10920940896786378440712) (lf 91269531746326) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 9003002017000365523092) (lf 3260711) (lf 1144006672785080360))) (node (node (node (lf 1409392645) (lf 1144013269855109172) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855654) (lf 1153035867104346182) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16040927463) (lf 13086752784)) (node (node (lf 1171595) (lf 16845668388) (lf 1171595) (lf 1171595)) (lf 2089151) (lf 16577896691) (lf 116553870237760)) (node (node (lf 1351843) (lf 9127526408) (lf 1351843) (lf 1351843)) (lf 1044949476249747592) (lf 141304224719037) (lf 1144009971319816208)) (node (node (lf 8633859947400709554314) (lf 140748494929956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53332287348809) (lf 3408193) (lf 819749694476828716))) (node (node (node (lf 2617319431) (lf 1135017065582231616) (lf 2617319431) (lf 2617319431)) (lf 3825639465) (lf 15638241449) (lf 783718705078321192)) (node (node (lf 945853788350218387) (lf 16846028880) (lf 945853788350218387) (lf 945853788350218387)) (lf 97926681115941660810297348) (lf 139104664330421) (lf 1144024264971190339)) (node (node (lf 125905692565637) (lf 140746615881736) (lf 125905692565637) (lf 125905692565637)) (lf 16040648847) (lf 17249059068) (lf 116553870213136)) (node (node (lf 61026049810471) (lf 13288128568) (lf 61026049810471) (lf 61026049810471)) (lf 137453719142602) (lf 3490133) (lf 9371909854331165917228))) (node (node (node (lf 9740061023700435124228) (lf 1144030862041153620) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 2056383) (lf 1135037413930598572) (lf 94564442988588)) (node (node (lf 1252047979033059334) (lf 1130512371275055172) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 15503909063) (lf 140204310323415) (lf 138546787385411)) (node (node (lf 6715398561535624495238) (lf 1153030365653811212) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14430134419) (lf 3408145) (lf 1144031961552699408)) (node (node (lf 12282405043) (lf 127557308317776) (lf 12282405043) (lf 12282405043)) (lf 1876131) (lf 3309935) (lf 900815587818078254)))) (node (node (node (node (lf 1335429) (lf 954862082686713908) (lf 1335429) (lf 1335429)) (node (lf 1098981675319574692) (lf 140753461166136) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 16443547845) (lf 3506559)) (node (node (lf 3020005381) (lf 137998641856532) (lf 3020005381) (lf 3020005381)) (lf 1564735) (lf 17248936173) (lf 1135014320561684532)) (node (node (lf 10067542152) (lf 140754334580840) (lf 10067542152) (lf 10067542152)) (lf 48933703852041) (lf 1693418338057388088) (lf 963864884028997648)) (node (node (lf 128104447385737) (lf 1153029266813255702) (lf 128104447385737) (lf 128104447385737)) (lf 48934106488855) (lf 3457325) (lf 9371846801737359360040))) (node (node (node (lf 9463472261) (lf 100062001102902) (lf 9463472261) (lf 9463472261)) (node (lf 135801968320663) (lf 1044949469739286608) (lf 135801968320663) (lf 135801968320663)) (lf 16577847527) (lf 116553870237712)) (node (node (lf 1433743) (lf 16845684774) (lf 1433743) (lf 1433743)) (lf 175926223028284) (lf 9224480056519836713138) (lf 6442999872)) (node (node (lf 1351717) (lf 7305793433487435923464) (lf 1351717) (lf 1351717)) (lf 7315529797) (lf 9445872513900345000124) (lf 963869282075574288)) (node (node (lf 11068316684945203691532) (lf 11140792358) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 6510288981) (lf 3522881) (lf 9371765739143089799212))) (node (node (node (lf 4764917767) (lf 1144030862041055296) (lf 4764917767) (lf 4764917767)) (lf 1007677) (lf 16040960235) (lf 954870334661230632)) (node (node (lf 10182981059645083369476) (lf 16846274670) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 125908377182341) (lf 1135041812513849524) (lf 963886881576763476)) (node (node (lf 8412526040113556504708) (lf 7674512144379207122956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 130855843971214) (lf 3260675) (lf 139646432968720)) (node (node (lf 131403384971407) (lf 15838576696) (lf 131403384971407) (lf 131403384971407)) (lf 8523620447) (lf 3391835) (lf 6715425586424339398702))) (node (node (node (lf 11342520455) (lf 1144052852273938528) (lf 11342520455) (lf 11342520455)) (lf 1126004373065187498) (lf 1648386740300103782) (lf 107214061174830)) (node (node (lf 1237127) (lf 1130538759554515012) (lf 1237127) (lf 1237127)) (lf 44535120453701) (lf 1144050111280365750) (lf 1144052856904466556)) (node (node (lf 8486322024707295297670) (lf 114358739402766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 48933972254741) (lf 3293461) (lf 6715389554328785485864)) (node (node (lf 16308953267) (lf 15570108504) (lf 16308953267) (lf 16308953267)) (lf 1892515) (lf 3424633) (lf 9371846805035894243374)))) (node (node (node (node (lf 1597575) (lf 1144013269854847028) (lf 1597575) (lf 1597575)) (node (lf 1098981675319459988) (lf 1153030369411907652) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1892455) (lf 107213926793232)) (node (node (lf 94567463469188) (lf 1130537656821645332) (lf 94567463469188) (lf 94567463469188)) (lf 4228309039) (lf 15906709713) (lf 963870381587324982)) (node (node (lf 156134677839884) (lf 9076428662987640897544) (lf 156134677839884) (lf 156134677839884)) (lf 110514274869385) (lf 2089211) (lf 810743593928343568)) (node (node (lf 127554691563656) (lf 91270471270436) (lf 127554691563656) (lf 127554691563656)) (lf 135804116066455) (lf 3359031) (lf 7822203208151649861676))) (node (node (node (lf 10000375941) (lf 9371900852629469298742) (lf 10000375941) (lf 10000375941)) (node (lf 9076653868811560468630) (lf 140753058463832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15503777959) (lf 6442999824)) (node (node (lf 44531361882121) (lf 137999850078246) (lf 44531361882121) (lf 44531361882121)) (lf 581699) (lf 8389566517) (lf 138551552344128)) (node (node (lf 88255274414894044026257412) (lf 1153029265873731592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1495239061718728716) (lf 14093884496544902529086) (lf 100059853537296)) (node (node (lf 130303739076749) (lf 17181229094) (lf 130303739076749) (lf 130303739076749)) (lf 1007711) (lf 3342661) (lf 94564442964012))) (node (node (node (lf 11208302727) (lf 138546787385408) (lf 11208302727) (lf 11208302727)) (lf 417835) (lf 8389500973) (lf 1134999476013858856)) (node (node (lf 12147925125) (lf 138001863180344) (lf 12147925125) (lf 12147925125)) (lf 1026937276495052932) (lf 2023543) (lf 1144030866671910996)) (node (node (lf 88859811084653856798556166) (lf 9395699724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510223377) (lf 3514795) (lf 1135017065582231568)) (node (node (lf 1071952929991475342) (lf 108864805060676) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 193520556818520) (lf 3408225) (lf 810743596881182766))) (node (node (node (lf 13490266249) (lf 1130512367248523272) (lf 13490266249) (lf 13490266249)) (lf 532541) (lf 17114718439) (lf 107214061436974)) (node (node (lf 14429642887) (lf 138002668650576) (lf 14429642887) (lf 14429642887)) (lf 48933703852103) (lf 9372058511608756486326) (lf 92363272028176)) (node (node (lf 57727112241189) (lf 140747018534926) (lf 57727112241189) (lf 57727112241189)) (lf 12544308436063486623764) (lf 3391773) (lf 9371720700947792756776)) (node (node (lf 31339638579237) (lf 16509747288) (lf 31339638579237) (lf 31339638579237)) (lf 1990819) (lf 3219847) (lf 9298122879135705120814)))) (node (node (node (node (lf 872488965) (lf 9371846808334429126708) (lf 872488965) (lf 872488965)) (node (lf 65424767508519) (lf 1044942872669519940) (lf 65424767508519) (lf 65424767508519)) (lf 7449927719) (lf 107214463729680)) (node (node (lf 9961448974183116652550) (lf 137998776074262) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1564855) (lf 140753462198504) (lf 1135007169977540662)) (node (node (lf 12751913102) (lf 91268592222216) (lf 12751913102) (lf 12751913102)) (lf 128106595131529) (lf 1711436586065756220) (lf 954858784151683088)) (node (node (lf 11611234443) (lf 11006574628) (lf 11611234443) (lf 11611234443)) (lf 135254360244374) (lf 3473723) (lf 7379508371979579588652))) (node (node (node (lf 13221666949) (lf 1144014369366736950) (lf 13221666949) (lf 13221666949)) (lf 4362543159) (lf 13282128667113555558440) (lf 139648916504592)) (node (node (lf 1225023080250834952) (lf 1007672) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 1630403) (lf 139104664576181) (lf 963880284506996808)) (node (node (lf 99517145063557) (lf 1153030365385375752) (lf 99517145063557) (lf 99517145063557)) (lf 14027382927) (lf 1153061709118619838) (lf 100062001020944)) (node (node (lf 1062952877763674252) (lf 936839987864404006) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2056413) (lf 3293511) (lf 9298113870836938735660))) (node (node (node (lf 13355901063) (lf 9298122893429356281928) (lf 13355901063) (lf 13355901063)) (lf 1548459) (lf 16980484325) (lf 878300894926897196)) (node (node (lf 1237015) (lf 138004279394360) (lf 1237015) (lf 1237015)) (lf 98531217821732469624815622) (lf 69826975031351) (lf 1135024766928781398)) (node (node (lf 100616656707719) (lf 17181016076) (lf 100616656707719) (lf 100616656707719)) (lf 14430150867) (lf 3293449) (lf 1135023662652096528)) (node (node (lf 1466419) (lf 114362497499206) (lf 1466419) (lf 1466419)) (lf 1892581) (lf 3539297) (lf 7379517380278345973806))) (node (node (node (lf 11476787339) (lf 1130494775330652172) (lf 11476787339) (lf 11476787339)) (lf 8389107765) (lf 17114718383) (lf 98966985769012)) (node (node (lf 118209782145171) (lf 1130538760359821392) (lf 118209782145171) (lf 118209782145171)) (lf 57729259986953) (lf 7986815065) (lf 92365419511824)) (node (node (lf 31338833158153) (lf 81369766494228) (lf 31338833158153) (lf 31338833158153)) (lf 1098999269653364932) (lf 3522845) (lf 810740298346299432)) (node (node (lf 64325255864341) (lf 140750642249784) (lf 64325255864341) (lf 64325255864341)) (lf 6778560549) (lf 3441021) (lf 9372080992216517935150))))) (node (node (node (node (node (lf 1106053) (lf 819754094670823476) (lf 1106053) (lf 1106053)) (node (lf 134702859460757) (lf 17180590136) (lf 134702859460757) (lf 134702859460757)) (lf 16443613413) (lf 3383707)) (node (node (lf 3020038157) (lf 1130485979774369812) (lf 3020038157) (lf 3020038157)) (lf 16980091061) (lf 140203773452463) (lf 107214464090164)) (node (node (lf 10134659209) (lf 138005219033176) (lf 10134659209) (lf 10134659209)) (lf 48933166948361) (lf 7852466233) (lf 94562295316496)) (node (node (lf 92919941079177) (lf 10066788374) (lf 92919941079177) (lf 92919941079177)) (lf 1098999269653250196) (lf 3309863) (lf 7822320299542938452008))) (node (node (node (lf 2483134469) (lf 900819985864589366) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 1044943972181147718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577798375) (lf 109955995164688)) (node (node (lf 11745222795) (lf 137999715598372) (lf 11745222795) (lf 11745222795)) (lf 1441187619047702584) (lf 16443662515) (lf 116561319460928)) (node (node (lf 1368227) (lf 127552476479496) (lf 1368227) (lf 1368227)) (lf 1044949476249731208) (lf 141304224653501) (lf 98960341893136)) (node (node (lf 1417261) (lf 11140530214) (lf 1417261) (lf 1417261)) (lf 6510288983) (lf 3440961) (lf 7822239236948668891180))) (node (node (node (lf 4764803079) (lf 1144024264971190336) (lf 4764803079) (lf 4764803079)) (lf 4362543145) (lf 15638012073) (lf 810740302842593320)) (node (node (lf 1220629) (lf 2056280) (lf 1220629) (lf 1220629)) (lf 125908377215173) (lf 134705544077493) (lf 1144024269602144328)) (node (node (lf 125906229436549) (lf 1153049057083326472) (lf 125906229436549) (lf 125906229436549)) (lf 130855844004038) (lf 3187075) (lf 117653516058640)) (node (node (lf 61026049777679) (lf 13959299128) (lf 61026049777679) (lf 61026049777679)) (lf 16980353237) (lf 3539285) (lf 1135001672419639340))) (node (node (node (lf 9740205138888510980100) (lf 1135024762163822678) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1466539) (lf 1957999) (lf 1135001675037114412)) (node (node (lf 1237139) (lf 1130517868833275972) (lf 1237139) (lf 1237139)) (lf 14430036103) (lf 140204310323383) (lf 138551552344160)) (node (node (lf 8486322024707362447522) (lf 936825694213242892) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 16309182611) (lf 3457297) (lf 138546787385360)) (node (node (lf 12148170899) (lf 134154378182736) (lf 12148170899) (lf 12148170899)) (lf 1925351) (lf 3342703) (lf 95663954591790)))) (node (node (node (node (lf 1597573) (lf 963869282075672628) (lf 1597573) (lf 1597573)) (node (lf 1098981675319574676) (lf 7674737355146901635140) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 16443547813) (lf 3539327)) (node (node (lf 368653) (lf 1130511268542185492) (lf 368653) (lf 368653)) (lf 4362592311) (lf 17248936169) (lf 1144013269854871604)) (node (node (lf 19059081228) (lf 1130537662727225452) (lf 19059081228) (lf 19059081228)) (lf 57729796874249) (lf 1024123) (lf 94564442800144)) (node (node (lf 92919873962120) (lf 936831191771381782) (lf 92919873962120) (lf 92919873962120)) (lf 65426915254295) (lf 3359023) (lf 1144006672785342504))) (node (node (node (lf 10000343173) (lf 1144014369366474806) (lf 10000343173) (lf 10000343173)) (node (lf 855784546461073558) (lf 1107999865461997648) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040911015) (lf 116561319460880)) (node (node (lf 9346855575561) (lf 137999849816102) (lf 9346855575561) (lf 9346855575561)) (lf 175926223028280) (lf 2007157) (lf 13087014976)) (node (node (lf 29140078370853) (lf 7674728314962298044424) (lf 29140078370853) (lf 29140078370853)) (lf 5436383245) (lf 9445872513899808129212) (lf 98962489376784)) (node (node (lf 11068532865973856059404) (lf 127554489745446) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 5973385289) (lf 3547567) (lf 900814488306450476))) (node (node (node (lf 4765048839) (lf 117654187327552) (lf 4765048839) (lf 4765048839)) (lf 516147) (lf 16040943787) (lf 963877533915988008)) (node (node (lf 12147925139) (lf 16846323828) (lf 12147925139) (lf 12147925139)) (lf 1026937276696404162) (lf 1103514964915290292) (lf 116561319559252)) (node (node (lf 1368103) (lf 82472767504396) (lf 1368103) (lf 1368103)) (lf 130855441318030) (lf 3318163) (lf 954873077803057168)) (node (node (lf 131403384938639) (lf 16375513144) (lf 131403384938639) (lf 131403384938639)) (lf 8523604055) (lf 3539291) (lf 810743594733699118))) (node (node (node (lf 13490004103) (lf 16845438984) (lf 13490004103) (lf 13490004103)) (lf 1548349) (lf 17114718443) (lf 954858784151855150)) (node (node (lf 1499287) (lf 1130517868967493702) (lf 1499287) (lf 1499287)) (lf 48933166964805) (lf 1144050111280234678) (lf 774711497837576208)) (node (node (lf 1384489) (lf 9530179598) (lf 1384489) (lf 1384489)) (lf 64327403610133) (lf 3211543) (lf 774711499179786280)) (node (node (lf 16308920467) (lf 15838576728) (lf 16308920467) (lf 16308920467)) (lf 1990891) (lf 3449251) (lf 954858784957300782)))) (node (node (node (node (lf 1335435) (lf 7822320306140008218676) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 936856480538820676) (lf 1499191) (lf 1499191)) (lf 7449944167) (lf 107214061027344)) (node (node (lf 11543879818) (lf 1130538756333289492) (lf 11543879818) (lf 11543879818)) (lf 8523341879) (lf 17248919761) (lf 963877534855512118)) (node (node (lf 1237135) (lf 78074452492296) (lf 1237135) (lf 1237135)) (lf 128106595147913) (lf 2056435) (lf 819750793317302288)) (node (node (lf 1400875) (lf 11006312484) (lf 1400875) (lf 1400875)) (lf 135254360342726) (lf 3424567) (lf 783720899605282860))) (node (node (node (lf 11074117765) (lf 9298122883533751631926) (lf 11074117765) (lf 11074117765)) (node (lf 35737953558581) (lf 140753461166168) (lf 35737953558581) (lf 35737953558581)) (lf 9076870068535266164902) (lf 13087014928)) (node (node (lf 1224988445433233416) (lf 1130533259983028262) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 614467) (lf 7852433461) (lf 139646432993344)) (node (node (lf 99517413531813) (lf 7674737322161552801800) (lf 99517413531813) (lf 99517413531813)) (lf 1495254454881517580) (lf 14093884496544902398014) (lf 900819985864507408)) (node (node (lf 846771849111306380) (lf 140748628885542) (lf 846771849111306380) (lf 846771849111306380)) (lf 1558312547588390986) (lf 3162439) (lf 1135001672419377196))) (node (node (node (lf 13355786375) (lf 139646433230912) (lf 13355786375) (lf 13355786375)) (lf 11585104751533025017898) (lf 16980484331) (lf 1144006675268616232)) (node (node (lf 14295408773) (lf 138001997414456) (lf 14295408773) (lf 14295408773)) (lf 1630279) (lf 8523800663) (lf 117654187327555)) (node (node (lf 88859811120682653817520134) (lf 114358605185036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 53331750363153) (lf 3547567) (lf 1144024264971190288)) (node (node (lf 1071961176664260750) (lf 114362363281476) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 193520556818512) (lf 3473761) (lf 9297969756748374245422))) (node (node (node (lf 900812293645844612) (lf 137997836812296) (lf 900812293645844612) (lf 900812293645844612)) (lf 8389140541) (lf 1958119) (lf 1135014320159031342)) (node (node (lf 14429905047) (lf 1130531063778312272) (lf 14429905047) (lf 14429905047)) (lf 44535120453641) (lf 7986913385) (lf 900812289282998288)) (node (node (lf 31338833174537) (lf 114359142055956) (lf 31338833174537) (lf 31338833174537)) (lf 12544308436063486509076) (lf 3440925) (lf 7379481348182792060968)) (node (node (lf 31339638579221) (lf 2097240) (lf 31339638579221) (lf 31339638579221)) (lf 8929278100447367282850) (lf 3375485) (lf 9371909855430677545006)))) (node (node (node (node (lf 1409359877) (lf 954862083492184116) (lf 1409359877) (lf 1409359877)) (node (lf 65424767508503) (lf 140750642413636) (lf 65424767508503) (lf 65424767508503)) (lf 7986798663) (lf 100066497314832)) (node (node (lf 1215997189231337482) (lf 1130512368188047382) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 17114325175) (lf 130857723298000) (lf 1135014320695902262)) (node (node (lf 303139) (lf 1153012773199069192) (lf 303139) (lf 303139)) (lf 1044949476249747652) (lf 1711436586065690684) (lf 963865983540641808)) (node (node (lf 15772000427) (lf 127554355527716) (lf 15772000427) (lf 15772000427)) (lf 1108003719927611542) (lf 3506491) (lf 7822230229749414133804))) (node (node (node (lf 13221798021) (lf 954873077803057216) (lf 13221798021) (lf 13221798021)) (lf 3825655849) (lf 15638257865) (lf 139646432993296)) (node (node (lf 1204243) (lf 2056248) (lf 1204243) (lf 1204243)) (lf 1663171) (lf 134706483601589) (lf 109964249792584)) (node (node (lf 125906229469349) (lf 936823495189987336) (lf 125906229469349) (lf 125906229469349)) (lf 16040730767) (lf 1153061709118554302) (lf 1135007169977434128)) (node (node (lf 8707709974640019669132) (lf 140748629147686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1728715) (lf 3342663) (lf 9371900847131911159852))) (node (node (node (lf 13356032135) (lf 9372081006510169096264) (lf 13356032135) (lf 13356032135)) (lf 2056381) (lf 15906676909) (lf 819749701120606252)) (node (node (lf 1252047976952643590) (lf 138005084799032) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 12027736550504384708614) (lf 140204310421719) (lf 1144031961552699459)) (node (node (lf 127005875314855) (lf 140746884055052) (lf 127005875314855) (lf 127005875314855)) (lf 16309199059) (lf 3326217) (lf 1144030862041055248)) (node (node (lf 3691421747) (lf 13288276038) (lf 3691421747) (lf 3691421747)) (lf 1925349) (lf 3162467) (lf 7896026214343152943150))) (node (node (node (lf 909820592747806859) (lf 16845471756) (lf 909820592747806859) (lf 909820592747806859)) (lf 499757) (lf 1958063) (lf 98960543318068)) (node (node (lf 12282159239) (lf 140754334384208) (lf 12282159239) (lf 12282159239)) (lf 48933703852101) (lf 7986815033) (lf 1144006672784883728)) (node (node (lf 57728185999397) (lf 1153029266679037972) (lf 57728185999397) (lf 57728185999397)) (lf 990909030104334484) (lf 3178789) (lf 819747497601056808)) (node (node (lf 64324987297813) (lf 140750776483896) (lf 64324987297813) (lf 64324987297813)) (lf 15906709733) (lf 3473789) (lf 819754092523339828))))))
set_option maxRecDepth 524288 in
private def p17007 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b262088148862f015c18b8076958f00cc18e8076946701140bd8a32839f073c2178a7c8bbf073c2ef4aab853a08ca1b3c367095603121bdc04d06f516462c68590952b0f542cd85d486bf079410541a3886605a20b6c1ed06bd02860d183f6813f05b408e40018142000404f4a8f853a0472540c18b00aa01da2f4c267045d17860f580c4887b17a44cb4029887a0fe401485e10b660b1221ec3f9087928fe55586078ae2013a2ffc40905a517ee1df83488bd3267c0bc89948bbf10bc0b445db886a0ba22ecc42905d117461dd83488b9f09fc51f45cd850217fa2e5c127150117162878a8e826b144c54a411f823e04d2099c11f026516be11b85de85bb0ad416e41558242055229ac5110a6914de288853685bf0ad416f451f8a1e147a29cc5110a7115f62d7857c8ad716bc2b545c18bb617622dfc5db0b8916f62e885bc8b3f17a42e045898bd216222b3c5e90acd166e2fd859a8a9b17ec2a6459d8c0e16722cac6070b290ede2e783b68b3b172c1db459b8b9a0eda12bc59f04ad16462ce82568a9b166c12b41e38b22078a002c54d0009013e02785be95830bec560416d824e05b20a6c12502990d7e28b835e82630fec0984aab809e2aaa2a5c2bb0a952a1615d8a84895b145c25641a58252069229ec5150a7914fe28a853e82d3049c0b44167824e059a0a5c12502950526092814882cb049c0b242d185760b42228c51908a114b6289852c8a57144c29545298a2614a2174c2bd05d107c609581f08a63144c2984ac585061472169c2bb05a50b3e15d82ce845b016c116405d8862017204bc515012d29d602f8a7495070aec5414abd84ce098c11841c181ce006a0ddc1bb04ba070253fc4090841293e14d8a4e845b049c1168a7e8b8717ec2e145f394aa0a9a1bdc2b50be50de61bd8378858b0acc16241578242055a4f3c05b024e08b44f34a6d880e2af2519c01f00d517ce1c682dc8ac317cc2b0456d891215b202ec2bd00ba0e5417440c1809603022f1c3cd146516e615d840300660b4a2ccc6070b32095a04ec09d1589107e143820a870f049c536438387060ee41c340e3809e107a04ec09d01c616e22d0c3bf072d108615d803905a5107e20f8571024210822b8c5a10b790b662b885e305b12b1620d82da958700d40494ac1808e107a0b5c12702d52abe0908045084310845574abf8566008c1624abd894a148426445eb834609b22dfc1210846055a20fc2b5083e0e2c16e455f8abe01aa2d0c5d10b0d157e2af85a10b7e0b6a16cc2b50b760b622c2c35d0735158e011806a8abb17442ae40e38bd6158a060c1210182086c0ab80e30b0a08562f185708423085412d821094db017c5364abb81e20e6a53bc2a314ed1e863d0881305021e6a3d0c27704e209cc3d044d3877a0a7c29e44cd89a60f8426645ff8a1e022c5478455035e17fc2c6c5e90b192ae625a84b710950536208814c86f30de41e24ab7894a132a0b6c29d054205b2279c29b045d04c608f8027035604c2277c5150a2615121f4c4ef07d213ca55ac12713cf10cc0b645ef93ce279428189e28b2f17bc2cb4ab3837207040ce809293f301ec049435f86be12b24f4c9e913c927d64fa89f8956304a40ce801a953f011c54f4aaf843a055a556c01307ed2aae21182db856a0b6a554c2b5009e0b72553c1e504d92a96093842f07ed2a8e2c1855895432a8439884b30e552a8625a84b70eb92a7e15a82db00d216de2db85f38be6156246fc8df03f222524f4c9e709ee27a254ec3f70a2e12a41e24a9b8c1e0aaa2fec291055117b62fe850b0aa7154c2f64a998be616da54bc11f02612a56262852c813303c408e4097854a14fa004c09700120262549c35501712a2e54583d4940b0a445024a91898212ec1fb4a8f8502115428f4a8d87ae2a2e1568a898bb2176c2d5452f8a2614b429784a5080e0fda2a5c03d05a11526002854b0a9128ce1eb8539145f18142e949f993da272c28089f893eb28bc4e484ff13e928be28484fd13a115b615185408a770a7c29d454f8a9e15b2502c2770559280e5178a01140613f45024a2f945e28b42808a32945f142427f8a2e8a8314542a042d585760b52543c2bb024a00fc00d4a8588120b3a541c411007e0b4a2c0c4a509e115462a88580950314540b6842f0866150253fc43302d529f6093816c94f702b40eb40d781a2035c00d4a798336075a53bc515091214fa53ac127086a05b2539c54310a929c625284c894df125c24989e48beb144c29745b38bea16ca536c43502d529ae2e985c98c0e1722534c5750ba9164e2fc85d48aef164c2f785768a77145429d47e585260a643f24a678b2617bc2fe4a658336074a531c3dd09d929862bd860094bf10b42764a5d8c0a17da52bc27b14ad296e094812b04d929660cd81bc8a3b143c28e4a578a1e12d428e45df851e177a52ac5a50aeb17ec2ba45698fba0aa22aac5550ad1294e09b8285036d294615f82c10789293e0f28a4d83360a1413647dd8bf21692307c291051e1f722efc1df044d160e2f985828b5b183c2abc2a90a8f155c2d643db8a8e177c1ed458f8c0e163a525c35d070117e62fd85f88c0b181c3024a49850a06e2523c6050c0e168a522c291148709d4520c2ad010e16ac089857b8aaa15ea51fc087022602e4158c5750bf61592157c2b104920aba51ec329068d) (ReplayFast.packedGroup 6 0x2f9c0884c0d821608425d5c47b181a2eac2e68796975709dc5d54c0d97c2146c605c285053e079428a8bb301de296c27384e104562f7409b8afd0416033c06a80d917be0f8c2644c09965e1f02603cb2f0f512fbe073836097bf02ac5ef42258b2a163c0a8823b17dd071612a81c5044930160f38a4c98072bf4600c20b095e031c5ffc28317ee04425fec345067e0c7a5fdc1e9094a2bf25e9c0a917a52fe60a080d504212f765b280ef17ba05a2585cb2516152fde5308ac497eb16342bc4bf384ee2e725f8c09b04551dfe123877e97df2bdc12a81c897db15d40884be396362f8c1fb437986f2083a5f5c2ad0b4a15d45978bea95f3079413b8af896570a4450281991656168a5f5c27717561e5a5f4c4c9041d1dfe11e877e97cf29541564be581de2dc25f1c443093d2f8613b8bbf173b2e741564af9855a16941428af897bf029400d45cb93ce172c5eec05904552f6e0e785cb17b3016c08e4bad975a2f5e1338af8975b2eb40de4197832e09b25eac26704ba02825e9c0a300352d2615f8b4897a307a42564bcf974e180a53cc2a3015a29e25e6c32908a12f2e076811c97930a145268a5b03d20fda5e3c1050239115614084550a3e18042bd8b469763139c5d845558aaa16aa5e2c3bf068d2f060e98bc103ad2f0e21884f08143296c050826c977f0a445df422983aa03740a78228978301640b54b9f84ee2e7a5dfc28f0fc12ef61518a78977707a41364bb987c20f742784bb783d2084a5c5cb8b04252d4615f8b50976b01540b241a580fa06925d9c2a50a81121e24383f6976313841fb4baf958a031c2578382975b02045bd4bab973a28125d4cb9d0555173613b85c50b9a180c1288ba78a8e0ab25d2c29d04d92e8e09b8b6104152e162238b84974307945b24b9f855e2e762d28b9b8aea095a5ccc6010af6095a5cbc5a50aea2cba5cac13f03292e4e597857d0c0617125c8c1e5171f03bc1194b8d965e1f225c5c267037d2e260638110970f11c423b83f6955707945554b8580ea2e0e09b819497030a140a18b7f833606e25a5c47308f20fda2f1c5110bc501ae178806a961f09dc587409d808a2d2a024c04901392c8614f8b2082bb01b40ae4afd850a2bf2519c3111465019e17b806683c7048c0f14b7d84fe2d1a574c29715d12dee1418112829710140a54ac9807e2b22571c18d15c516e618e85b88bb7017c2ed414d807e05325bcc2ab14aa2d1a53fca8314fe06da57cc2830aea17e40888af915892dde14380d9098a083a5bac15909e52ba61e78ae896e709cc1534b71854202b408e4b6f879a0f525b6cb6d07ee145c0f48a4c96db056c23c8a6496d70f2c1ea4a8f82062a3a5b4c3d5145f28bc29b4ae585362b925b3c2a50a792d96077829d045d2d8e23d809696c3099c12d813703712d7e1428af195e20832577c27715dd0ff614182c5822615f4301851e84af0224089422b854a047210cc28f03320a9c12b8219039101ae01183f9083201ac2ad85590b662a6416283a305b908a6115824f045100ae01583fd05892a5e01583fd152d2ab600a8aac96bb13a41cf41b5806e102c0da814896b70c7c03b4b59811e1c0a5abc02d00ed2d56141851e95af017c56b4a9f85ee2a7a2dbc38d0b6d2d4e21180c096a30af41a34b4f811e1c225a6c0f702191c06047870085bb011c16e432385760af41914b4b82ee01aa2f2c5bd0bc92d2615e834e826b0f1c1438134968f023c0894b4582b2064a5a1c0d902191c6e38e83ab0e352d0616082bd0731165e15585970b4d040607d81010035166e1e685110b352cfe0d081d6967b117422b83f6967712f426183f696730f345738a2f07a92cde1e583cd10a52b9e14b8ae6966b2cbc599ca6907a92cc6597856b94d20f5a05cc3d9017215ac2ee4b2f84fe021c089415d82ba063a0ecc2e7069d07560ec826303a92c862748b209003090c11e8800965b13344fd4abd82b22af40e942a98552291c29b4b2b8b1e07220b3c43302cd2ca60cc85cc964f0d940624b2580b20592591c38706992c8607b823280ff0cac03f4af9818e2be258fc15903a52b9e1e68ae682c305842794b1d89c2139c58dc45f08b20fda581c3cf16052c661498536962f09f425c851c962b122415181d6962715a428e4b1182ba08ba587c2a90fba147a586c0d90701299e13e8a670a392c2e0b38a75090a0d32584c42f02cd2c1e302853886c30d840624b0582e626ba2e3c57d0b8d17c62a385f09607135c29b4b018506114c28f4aff8a4206e257ec13704192bee1ae839895f312bc1074af782a2089257ac4b3096a205a579c4610be9299e533820095e3099c0dc4aef89661472576c4b315892bae52e851c8c17142c2a9860a95d3137429b4ae789b214da19ac3350b3e15e22ffc37d007a17fa572c15903a116de02282fb084601ac2db82dc95c710140188148839f01640e745df80b2177a0a5c18902952b8601d840f0412052a56fc03905a12b76208803f05a9113e22781a495b70d0c1e24a9f8836007405a8a9e95b303641074aa383ca08ca0aac41d008a02cc0e380691546055256bc43502d1019e20d8047003a02d416d85b700cd2b561428a589497036452540eb81d60312569c40502912b461ae83c48b6b00ac1fe8ad103f216d42a8813295a30db41624acf8822052a566c26303792b2e019831b00ed)) (q (ReplayFast.packedGroup 6 0x1c0f982290d5e1aac42b851105322cbc2b98579004218142cc858d013607740d6812d170e082c00480cf01aa1aac3578105023a098c03f801b1876213c0ec82e7155904ce00382290f69048e3f387970ff6011613a82931481008614c8511033215cc2bc85750af6163c2cc85670b1a16940e581c9024602dc0d781ad08d611a4022817307f60084099857f0b06055c0f082190d5a0f6a4cac4af000e08a442a89150f69248e14a8299107924660f28b20922b2fdc59744dd97ea06b2240c17f135d11ce0d2826c858b101c200849a83030f041de837e802310946214007800e307c008416782ce267c582892682cf059c0bd8181132905860828c4a802300440038513149e0b12079c0f302c10b1611486ab0d5e00440038513058a30140cd848117f22f4c23981d6890308a4416878300220b1411f819b000e144c1428a4d040606e429089d2858b0a84008c01104521e0c3f38923174231044164011853a00420b2c0af124100461318007050a11840dc81bd028208a404987830fce20b40088151047e05944d34167923205d448e41198a7e14f42408bb0821f0a1426184630a55018e044810e800f0b1415082c5054a0b141308c39050a001c09b8c02800f08a43c18a6515ae215c162829d023604644168b0902ce05945da839d0022001c42784dd069a0d6404988430112018c48a4bc1818e2e3e1418110956b0b8c1a64a6584520b1414e882d189a1f9c3c181511791238e58d8bcd07ed22ae1418256858b0b144558515149e0b140cd822914ca22ac35586af156a2f02455c22914ca1aac35782c5171e07940b18159149e31243c184ef0286238c4554b8f8452215c4168297058a066c61c8bd903ae119c26c8535171e1822244c48903b5313e1418b9a87ff08441ff810b03292ad60cd8285026e2ad40dc4c49949e145c28c83f6978312242b6843317812f6605682c494cb0b1423f8a6497570d141ce4b8f85062eaa5b0c1e5045d25263028ae8858b3124491894902be0a140f28c1515fa04dc11486ab0d5e0b14077819516c208ca4a4cc49124604dc162894892472f6449181e502d210cc5c74bd982ca2c945ec4c49845231245d0882c98933124626c137031e0b1609b8c39050a042c162820a989308a462487e698972f7c08e4c49845231043c1496d95f613c24a4c1950856248c53e4917922e252405a896c988f0eec1a748e3850a238a622c8bf03062322491c05917b102c648b89130162248a5b0c4a508020fda162c28304ce2d8452984530589310e21385409883054411f89a6921b0b841a348e38286100410648ab91c624340bf88aa987f10cc02c8168987b109c2764c3b85322c0a5c0c1e501de2e045b24bc98a8a08fc4db4b81846610cc0b48059023911ce5c0847308f22d2c28b8bc8987308a442a4b6d92b22494057896e956b2e0422c8b6c80ab06540c8805515692c4607f8b10986f066c53d4c35854229325c0c45f170129ee1508a7a9867099c1054c31853e13a460e4c2f853e308a614cb09185130b6198851e8bf717ec1cc4c2b82ce29d40b2805b073930a653a8b250699309e13b851c984b13a42a04c1d88f6150253dc47f14f5302e13a8293181d2fb65f685a497c304145b84a5594aa17f20e2c1c50a692f6e13a8ba8978b09d40894b9d826e06ea114c22904ea2f822f3c2750522303a2a8c5510bcd2ab61df83988ff32f141cc47c98652120422847c784ea2e72291c52314a22cea3c7c13d042107065e5822b14a207022e5c5cb17b62eca114c2290ff230740f287c70f92293c53b878e8ff31454289886c8f931f1c60e81e5155a1f24289828718161fe2611c47b0a7d302e14f80ef012e09b4115846f03492ab63e38c1d03ca0a143e4851308c214ac60f84bd09862ab23e4c2290f8e2d8c43647c7983a2f943e3478f8f922cbc2ba85a5055e091c5c6878e8f8f08a413a81e518161f1c2a187f98ff629143e447c790da1fe43e3829103320ab42d1858f01de2d94115814f01360722605c22904ea302c2a187fb173b0a445ce4aad81de2d9414e826d046610cc0cf8aad02d1302e436847b181530761148c1d181220ec41e8c218a8629da5bcc27516f1307e143813708c22acc5b080d5041530765df8c1b84ea2e72604c23d180f0abc57cc5a50aea281613a82568eff084c5418382845328145f2822915f228141498277055a16942ba85a30c0a301c5748bbd181108a6502877f0452305e0f28b8d82b22d92114caf904ee08a441e8c1717191ea659f801a84a303640f38bee8453281457c8277045215e42ba857d0b1a169430182ad15de094414788310f5203645628087095e30660d6812d042108a623e8bb309aa09dc603828f055a168c2ca823d015a08a45b84c17851e2f9a3bfca0517ca1dfa5f9c247055d2e7e2d282ac8eff1dfc5cf4beb821208aa5dec0f116e12be657c829317e50b1604082c4975717e42ba8b7b0a3e02042298ad494f3122453c4af9940a2be45f9828f17ca20f257cca0508fa0a8c53281270a2a30140cd8bbd050a2fcc1478af90d322ecc5e98a4d086605040f48b1b03712be628a8a4e940b2eac57c8277140a0a4c5f54a058ff628142d2857517192be65d5827715f21fec5f0c29317392be657c8be0982b14640cf826c95f30a4457c45558aaa02ea609c0ed038130460288076981f) (ReplayFast.packedGroup 6 0x2ac052847b1766150c1e48b5107ce2ee462f8347077e0a9428a828514b62ecc08b8011093e29b45fc801b03ce2f8a008cbb9002213c45fd84488b9717ac60680ad08f62ecc05580a50a860f245a885150b9603c43fc839387262b6a2e5c2a50b962ecc1f38bb908ca127c008844909e20fd40f484a90bee006c6098be3819e03122f5c47b17660a946068b510a2a17ac1428a5b183e0b8427284df147a2f8a60fc2a50a2a0a1452d847b1766150c1e48b5107ce2ee462f82850a8611ec5d98bb9054a045c61c84f10022307c16a831e987307a461c810b17d1317e1a1854c8bd711ec2f582e118bb24341df8c5b81e20e622f5cc0d08f62ecc2a183c90a2a0f9c5dc8465093e10fc27884a915b62ecc1f385431772119424f843f09e2129408b85ea923f247c4aa45eb9872042c2f54c398642043406a82d4981b02b423d829f0a82139c0f28c3116a2045c5ee8b61024e30e42ed8a3d1762111409f849f032a29b46064c39853e02b423d854109ce07945ee8075088e30e40ca4c5987621c2219cc35d15a20ce41cc4c4382ce2fc20aac96f188625e44f88925135a278c00f815498af17041eb47dd8fba0aba62ac3ad07621d3a629c3a7075a1d62628c3ad0e1617143ae4c4d87760d1a624c277179e309a621c9e3124a0c0c4ec456995de09dc2b44c3995ba0c9a612c9ed124a0bf44ef4c1f80e62f0c1a18324883b26b410d8988818310740604c19848e1dc241fc3b1075a20fa5e1c359121a2f0c1a34af7852a2bda602c5dd0a8e0aba3b9c3ad0e151dc63b883af0ee51bee1d386fa98070efc1a74be9841e12945f44bf7822e2f7c0f3836097d306bc5f44bf58b820f622aac555055d2fc61d383b10f112f9e1a7834b06b201721c8c3cb0721198e35a866d0cc62ca43124bd987e60fac27845ad852616b458144cf87e60f8c2674ba585ca0e7a28fc2830aea17e45bd851f01022e925e4c4b7040109e60ef827890c70b4c1c1481f903e218c411481f896a207a2cbc28f0b2d04be09789968bef04f4038818e83e312ac0f8427d878e17d20fac27d0bed07360fc89a0835b03a40e6411583ea06b408a4bbb85ca0e7240fc4b3103d2a762d181e084fb09f4070454d88622a7213cc19904f215325dac24312ad2ea6144826c817701840848bf10175165e11b8596840309ec100892284ab116c2318bb083b309540ee81d90391218e25b8862974b114c0dd4ba187ee2ec42428540973313a42c248079732204411e88069733090c11c882c972f07b41184b93892a24a44ae80b513d52e261388ace82c309d415640e584f6095a070c1df02c1000e072800301c112761708324867f128c19f849c96eb144c1e3835d168f2b6c1cc448384ea120a591c575124529864918a61162d2c86077811c962304e40388194832304940938190960b0cfc08e420181960802572c02d01252b8e0f5823282c3144426c8160959f0a4c556c243055520f61478293107929de13f8be7168d2996077822a94bb12942764a4f853e30922c8c42907ed07de1488b78835b07e40fb8591035907d613c81f4949b2b941338b749483090c5cb82ae939b066414881c90a9a053c0ee8b64933f040c2c2458d89aa2aea0e6c1eb16e901f60e6807c83eb15cc2bc85990b1a09540fa81ac932b295c52e8b028b5f15f43018a568b2f165c2d7496b88060e0a4abc2a70fba295a491c27b01960442305cb71045a13722fbc5f714ad15de5cc8a56895b00fc56744878802132a241c237175110be13b8b12840315dc10043ff802e00340494229806e00d4105416592aa05944b541978906121a010c4d90c15001e0108197182e08a400387b5085e146c010882d07fe29cc42b892316f90ffe010819704521abc21782870a2629dc4ca852d0a560ffc1dc8a7b177a255c13383e9095926563578513097a130c4abc2a114f613740ad8bd4924715cc3028ae9177a213a0cbc00704521ed404386af00420a8421782870a26296c4ab81e512460a0459d819692af08a441682290f06001c3da8087001208fc4aa494f841e00ec106492383ca058c5b08231022e10b40ea491f92a6086c4a743ff827e0ffa48bc019001e02423cbc287098a0f1c298478f82f2247a355c28f054d17ae57182108b170b842fd44dd815a11fc0ea43ef964607521f3c3ef07ce13c20a3c147042111ae0d0807e88d327344cb81ab12a9052610581af0291113e0ad81d4885f001c11487b517262152140c5190bd503e607f80f90035016e0568b710502016c0e843db8a2e2eea16fc035006e0842140c1d703a210bc0b5407d80fa113a058c0b1122e02bc059895683c309cc15641d9829e08ba0d7c20b081e083a099c04d05bd04b614e8b10824707945d24021825a008409181af050e150c099827f010e06640f081d903ba07944918a450b32144442b41af824604b414380210a56114c0d78132832f065c0ec41af84fe021c0cc8b2f17ea06ba10cc0d50f1d07160818b60825b08a40964161852a18142ca81c50b3104b6010800710aa1f9c3da850f05022cbc04381990ae615e42c681ad025a084406a80cf0432083412c86ab0d5e058210cc1dd03ca166414a882c83c309fc2b9858b171230620ecc27f041a083c09684dd171100864ca802102af150c5b1412384521f9a010c995000e048c0998199010e09fc26184bd050e))) (q (q (ReplayFast.packedGroup 6 0x46c09183db039e297c0c983250b69068e14985e280b301640d146c987860d1a16fc2830f6d055616f81548d73049409481b68cef182c2a240358126050401a46638612285a305c4610f2d0e5e16083f307d613b41cb45e587621e322a8c2c107e60fac276839e82ab13bc0aa82850236296c08b80110bee02ec2a883f307d62d0424c84eb13e90bf617e8a1d05e6289a2ebc1290371170e178893885fb0bf41848a108b7f2724492817d133916d650181790a651596205846487e30d4c3ab41558a82055408d80ab015a0a1c28985650932064c05d83eb07e229f40d28aa681d70d9407543738522078219dcb7d0aea15f42ea860307b21714114c35306e505560aa856509320d4405680ab0236045c114809b034616d2114c1170236026c1ec85d50aea0cec0d181790451068e59281a3154516d60bc87710b9e0eb437c45658a820a1c2898b51017515563b9805b0e3515465a885ea8a8300442a2453386a60d5437b451d95060b3c2a5840d042111b620084050419112e044874c8887164c28e441784ea2a2a16aca770f8909462df85aa807300fc01c415586b20554192825106b2055422182d506410fee1d383ad0d910d0e1d383ad10c100d60dc8035186509460aa8359064a00440aa8359092610fc6268a3d0a8a0866006800f050e2cec29841c1879a2da20aac0110a8a0a1c27782bd0177046c2fb8a5b0bd5009e22e82d48023004405d8bea802311ec05d8027002205541ac849901b203040c98195027a2a0c0e08343069d070606c847b1692017c2ed821906ba03ac15187a882cf279c1cb415588f602ec008834b069a0efc1dd82a517662f1c0b3822a818304940e040bb804e030424c80bb00f6024c572813d032902ee2a180c1067a126424b835906a2009c008847b173a026c08b8bb3015a094406c8b4315f606440388bdf0576198c5ec838303ce12bc0a78275057614cc0aa83fb0176316430b8b2b0c750fee2b285670bf216a461382ad052219da060c3fb08f6009c008854316a205bc08b8bb3015a03645a1807117ee049409583f5024e0f941f6821116ca13c416984af0712049c09280c10762105a060c9f1135a26244bc80c113910fee0138011022e01d45a141e783ca0a7c11740eb83ce03aa1cac03305a508a65be86ee840f06ec0dc8ab304ce08a2069cac906fe08241be4027802211ec29981f3054a2ecc0698359092e12643058207178e2f2c11581a30212017404c80ef069e2ee41df83bb06fe2a0c2108c43004d0cee04480b8840f11ec5d980d30c1602ac0d1833d0932125c1ac80110a6607cc16f8c11159624745ab80db070612bc01382a50a86045c5b08afb07620fea069c47b17660a9400880d306960d345e3822b077e0eec0b3c431072a03bc1c084bf09e1034e23d8b51054a004428a833b08963044019816701a60d1a0b3c0110676112c48e8c1101b6084425f84c7095e00cc016800d08f602ac056816716a22ecc2a1843105d20fdc236825d040d11b610884af0a8611ec1058267040f2f34103841706a6275c1828a6e882f105c4cd89c713ae25dc4d581710b69081e4ac89e3065e2762069c3bb077e0dfc1be80db01a6081c52d8bde88970b7c00843fb882e0fec1d3884087f709d430783fb151a0f2c42e441786e60fec1aa874287f7183c624437386aa1d521a1c3bb077e0dfa19dc01108f602ac056816716a22ecc152811701b20b7c0398bf716c20fd41f68bc3068625b216fc0d90bed0b6e2e1837284df0ec41d686b884330ba453a41c1824e063a0b3cb0b03460a7c2a0413f853e13845cb411f81aa0102008c5430022126408f8359079211ec28a82a517662f1c115805d01e203bc1a78bb9065629c41088125038208641528bc708f62ecc11580f101de2ee45388211079201741a7832b021208b409f817917e104fe1528515024a070401b8b6d184a05e437b411f80220cec19e85430792126424b835906a211ec28a8533022e2ecc0568a51078a047c0c885eb021a01c45ef82d103ce0d945f4826f04ba2f3409f8211095e055441f8c53017615942b385f90b52175c28e82ad07ae0a441e587f4827f09bc03882d103222ecc09f8bb102ce20fc62980bb0ace16a42eb82ad07ae0a4414783cb0fbd059e2998154823f029408b811f15ca2b0c086411f976614541e48a51054a047c14281bd14b6099c2f58be8823f2ecc05680ab0346145429981f305b6009c41f8275023e1c6c6288291179d047e04d811f00c215542e78c18823f026c0b385cf0ee1009e4ac89f113de26744f68027082e112c1fd81ab08da154408f42db8792294409285eb123a17da0aac9f113b226244f789ed13be105c225804d05e20b6c2f2846c80b70a4453b405780ae00c403b401188f600442a183c906960cac1a68515054a2ecc5e3822b08620424077839509e20fd40f484a503822fa416f8211007e086412e805b15ae02c46298925139226b40bb8154923b00c460845f7822e04322f5c0d5019e2f7a01cc285007200f45c542e988f630c414f82e909ce1502109c26704ba084a2e5c6430c221914522864a82f305e44d389af030624720bcc5cb124e05e449045cb82f605dc4e540118a860f2423d8b510a2a0a945d985cb050a296c00884e509be0e4c58d8a3d093e0fdc202840115e1004615285150b960a1452d85eb181a) (ReplayFast.packedGroup 6 0x1ae4437802303122324011806b0be610cc27f406b80d62304467804702de145c289840f073e156c2d984c906d20b72035c30902de01ac28288da8613140c47442dd87f20c2455f42318ab22a642d6838907d1038e28b851509d613b41c482170ae1008e01186b90325008e2208022813b200441382391015008e09284050b2216dc45f80e30d72146428b85f307ee08c447280230dee05bc28b85150b7a22cc4798aaf0b0e157404e423185ba0bcc30388d104d20994118816f0a2a1a5c28088b48d2f087435084d70ae1181e28b85150b7b13ac07b84ec8ae3181c2d642dd82de145c28a88b1084616f447684eb09da0e2410b86f7009e15c416e45bd916205bc55785870b7a2b0447445b78d7221ba2c8c5190a2e0af42c845638a121414482439f8612158a071c6b903261104092826904ca08bc35c8193080a1bd428c85170be60fdc15e826904ca08bc0b780e310e222bc44e88db11ae16dc46a40e387820af41cf80e3113222cc45a88bb0716087c34b40e3857a1bdc1e0839f0df2228c45080e3113d1be615e851504361a8434b84d710f623cc47689070b6f008c2db46f78dee21dc47882f311d11bde37b887305f6239237bc2ef060e21d237ac5190a2e145421384f516820fda378c4fd0a12238227fc8bf09fe2342377c31505a51ae60c688c90bff22fc28488c68be7146428b8125057610441fb446b852611aa2f7c3ad16dd176e11e86aa8baf175c2ed893c807b00f42f2c0330219176e50a83071451175e2eb894505e6287a2ebc2ef05f624d22e8c1711369170e10b8583009d16b62118aa88aab27fc17789fc8a830e845b545238aea2e3a28ec3cd0aaa2c62242c9bb05de26e223bc3bf07760df2238c3cd07f505f650389a502fa2512235c27716de07042ea85dd0bf2151c61384fb055511960f28ad8889317b46134435890a0d1a214c271048616b21edc27115590de61e5834f874e0f521a1c299038101ae023806a858f09d4163434181a22fba053c0a708d503fe13a80fe83ab0f340ea83d486470a4c148828f0fc50c06498830112850b7e13f8112858f09fc16f417982f21af41d086ba84130504105411f8282047a0bcc3a507561b320b4cb7d0f4903fe2f9811281d7033c07540bb8aea2dec040828517ae06f203ec0c10891017609b805c806b10d41fb4027806a123c03e847f08ee009c5c180ff02f202ec142848d07b611c423b8491091e004427785450a4614cc2f740bb806a009c142848d07b612442478327064a0c8c1a080bb058e2e1c28b81e9097e0de205dc035091e0044013848d08ee11c42488327050a0f6c27785450a4602ea01cc03905a102c61fb819f11c500d601380110cee00d202ec285040d00d603e8b49004e0a14008854508c201741a7832b016200d40dd415585fa0252058c1250282082202ec07d004e13bc00885450162017428e8461093e0d445c1813d070e05e40b48099051a055441f85e504ea08661e68a8c82d3055441f834302cb0f340b440b188c20a1424c842906960f6c1dd83290161025649885c31285017603e802700220d6455a834b07760f0c194832b050a151423080b10432024c35c402780fa009c02e85410f2e13141e38497091a0d2c1df85ff00bd0176013807d0022017202fc3bf07760e0202ec3590a8a1e5c26283c7091a0d2c1df8b0c804f004403e8095004e123424b834b077e2d241a685450a420594093843500be027c59e805d17a1059603e8095004e124c0c981790a660592013c48d092e0d2c1948b4909262ad4193840908ca1484143802715ba003401e8bb71679172e1e685368b7f09d454645b5850e14c22aacc570c190fee51783d684df09d460741d5960e174a0e7c3cd163105a613a81d4827b0a7459040ff961205a414e80ff023902560e780950932065409e80c109220d6403e80110a8a09bc5a48b7105422cfc609426f832a04f40c980c1169209bc104834e84df29d454785da84130a1c1dd832b0a62304c104810c839f025424c835906a2059628e807d0022002413782a10132073c41f8c5306860f3414983d70bba151c0b281e1183109be00481cf107e15540b282470bca16d43b841cf93da272449289d903060c243c0878d05260f3427f8b68812b01f400880950182073c247847f08ee11c40c98b950a8a13bc29180b10772174415e805f154a027c4f38bd0839f0254060807d00220d2c1a6849f07760f0c19484290a8a02c614385d6812b0254238847708fe123c03e80110a8a13bc14380b10a62073c29183fb04dd02c62e8800915ae02c40bc86f10dea1bfc377829914ed073e2a2828709de294429884c3097a148c552812902f2048c0e743fb8022151404a847108ee11fc247807d064a2b5c170817909de00242e580b10a461bec4f989ed0a0a272204ac07d06960d3424f83bb07860ca4214807d002215141438095043214c456984c30a46112417083fb0b7e2db430845d78a4614c22dac27f0aa30f340eac293151905560ea89f1124a27644f6896f135a0c240e3817b0eed025624c834b069a0ca419584290432025205dcadd16bd01f60088155091a11dc238807d050a0f6c2778545091e2e0c2ef8179068a124408d81170a462d8419280bb0a6615445ec89e887b704942eb41cf8c922ce432b407d8022151414384ef02aa01f41a28491091e)) (q (ReplayFast.packedGroup 6 0x25416e803f0312062c118816f139226b4098857f0b06013c084841c82630aec16e803f031227640c6899d05da27bc0b78a970262069c48b8958831308c40c482f113d90bb624a8497146a0aec11882f1143d0b7615e89df05760b744f682f113b10b7615d809505d6005401f82bb16ae12544ac89d9066627ba04ac9e305da276201fc03f05760af404a82dd03690bce5fa860085bb12642eb41b585fa0bec18883071425025601f82dd093206d404a42dd85760af42eb41b5857a0aec0da80bb85de0be4499403f807e02ea04ac2bd057602520dac92d03030c1449d40bb857a0aec05d893112720bb449f40bb857a0aec05d82bd0576285c1798a2280a70aec15e8053036a060403582d705fe275216bc2bd13b9060603582bb05ea0bbc4eb403f807e0af415d8180836b062403581b505da08c615e89de836b014c4f14189857627620c0c181125a0bd4497418185fe0bbc49b40bb86060bdc508403f860e00fa029c0530176295c07140bb80a618042bd88ab0c6d014e05d851b001e0aec00c809300a60f2431788ab011206044408a5083030d4403582bd0aea15f42ea860307b22d5418282ef0666258c24c896480a70d4403580530baa0ec41ec4179835e22aa029c2bb00a502ee1a8806b02f20eac1ec85d50aea29840c085f916aa114c03582eb0a36313c19d80bb0c290606455861c82f32984071406b8302011e0c480470baa15d42fc8b7b06662d52023c06b008e0f5c1e583cd02f201a615e82bf06b201a20bcc1790dc106be0448334831301ac15d81891436011c15e82bf063e123c1a3418986b2011a0c0c51b07c60fcc15d863701c6001c5308a5709961b3c30083830af62f02035c06b008d02d614982aa80d70aec05a851b07c6003c1f9801900d618dc07180930112001c25a84cb12c1038e31b80070d0d02d607180b500f21752071c35105760af419080e302122d020bccb41057a040c1cb40e3879a0f2c1a882bd057e01a437040b580920f5403dc3a706aa18ca033c3a70d99014e2ba85f9175e2e3a023c6bf0c520d5435f82bd008e0f641eb805307961aec35e806581e22bea023c2bb0baa15d42fc8047171e2b1406384af07061aec03388e900c901e614185750bf230b45bd406b865e0cb41fe406988f60d1a033c5750bf22e3c1b88ac480cb0da428d83c914a1014e1b48179009303c45a040478bf215d415d8ac5171e12bc063836f07061aea01fc2bd05760c3417d8a0e806b02bc032403180f202bc0244029898a1192011c4070a422ada00fc035003e23d401485f311b2140428488fd084e23da00fc029150600a401f801f00462b842f9803106360c64189804700520c6400f85091191014600386fc808f145444688dd10e2235c3788433115e28cc0bd807a803f008c01f8ae1112200a446d85f3082a00c4541831b06320c4c43b890111e2007c0c180470abd00fe0148add004600a4256825f04d22b6201ac0290be600d42188351085a1b2201ac4ff007e00a401a831d119100fe01f80e300d6230a01fc2d706a2146401482bb0a2e10441fc803f005217cc011805100a6232c46481b5084a21fc03388cc80a70b5c1a8818110f10146028886f08720b5c01485f3086e00fc01180310a2a011c622805300f602d4034801d035d02d601f8023016a06ba03dc5590b8608c2029c03f004622dc45c81b5153e21f2028c0290be610b427f403f80a621bc01180291592114c135825f037a0d440c48029004612b401f82bb078609a41e081250692014403d8a870bd6304c062418980520c54541405386a200a42f98061150610fc02940e386a200a42f98439006a014e1718324806b2a0c014c8c101c600a401a88c9057a145c092818905ba140c27e890f1222014c2188b1a85bb0af428c83c3077a04944818905081613dc18440298052230a029c5190a261592014c053118a0b74014848f11a500a64608023065a0cbc0148909036a220a014c2dd11820cbc02982d707860d2401185df10fe22b401b802900a60b5c011817b10de01445ad42dd85ae014c3644181884a1b22014c8c10052038e1968053118900a607180530062060447c838d11ee1064014836d11e906060c480e3018e060402982d70062008c16e8439063e1e1c1b6837112090b7607180c7030200c4011832f05ba0dc43c3864d1196008c28c8517024a06d42058883087e0fda1fccaa50d910b76011890f036a2212071c2dd01c6014c0118ae111f6236428388f4871b124c47f42dd865a0cbc01181af90fe06d446540e39122223402982d70062008c12f851304d204940c080e3081e10140d78895063e0fe2071c0e30a02225a071c2dd05ae146428b83c1071a0e64116888b01c6142444940e3884e038a1c6c64f0f120fdc213831e85bb145c28a8389071a221c116888b147e085c27a8509084e224a029c0530313103c0c44053918e014c16e890b0a0e23721fcc78b0f0e12e43bd41898046145c2898ae103021322029c49911a500c6175818900622a0c37b4031806209940288053023900c6011803105d601da1cfc39f07f223c417688f487f30bfc17788ee873f239447382f511d10626175818915062302184c54d120d06260358305118d01ae4648035824a10142c8402380d6230c0118189024a00d420788c905bb158c45f40358a32145c15e803480d7) (ReplayFast.packedGroup 6 0x191c0458951129607e44aa41d18256049420f417380d6144c0938129024a088c044894b12a205cc328864b0c860d542e7809b0432096414381d10c8e19140fc81f68433296c058828d0431088e11183708433194432586430cae09cc10c437180d6049c08283710c92190c045891e86e302240b9431d863a25721b7c12b024a0a14105436d84760aaa1b4cbab176506ce13a828f0d5606cc5894349853a071219ac12504ea0ab40d98c4886670a1419a41b3895e16940d982108443164c1bc41a996ca187a060c3ad07a902c628a82a514b501ae093812b018201ac5b280b10c3e08f41478b790c2502c60588c090cbd02c613981090216049c092833301620a3c11e898716e622f44cb89a712aa08842d181a90b3102c60958125010e25544ac82430a0e19ec4ad891512ba082c292869a80d7030408480610cc2088c348862107da049c1fa806b09da08ac04d808704fe02c2111c12702562d92037c2ab0be21432035c34900de01ac4c3406f844601bc4d3434993a201bc4c5433b824e04944d085d113a50cd6095812518020832199c00d002e02420b9c127024a254c489817312a10cbe1978689096e1b42197c4b509661a0a196c997124205cc4d343258d0a12d43714237846e0aba18fc681096a1b0218ec0870c850c6e22b853f04b2098c2fa83bb08a10c66117853a862b01c409c818e8627131452543098ed2136439e42fd800e1d4a17cc0bb125903ee1b280fb07350ac627284df00d1087e1708398843b09d45f680b48367031c29141b1896a090c22441898196062205bc1b1036609b2037c21f043626ca035c98b043a2612021c07300de006a01ac42d0bea1134035401d8086007401a40b1816e0ac4089400f801e02c2178c00f0bd50956007825481f3003c07c42c1801e304a15fc00f1741065e0078196857b003c5c342bb801e312a08cc00f023109a60078bde84cb003c5e940a1801e028212fc00f17a908be0078bb083fb003c58e41fb801e2c6a0eac00f16950406007810081af003c06b41b7801e2cf20d5c00f167505fe0078ab080fb003c548406b801e14ba034c00f07ed006e007801a80a700cc3774049879a07041ea8249088500b62ff88c9005a234c1e085130a2e01a424383bd00a6100c1be8499118e233c4628049118221bc1b5830d102d01a612f826908da014e034859100a501a61f6807c8093007c45f88a503f6233a016c8c9003e145c12f82650a2609a4084810b041601a40168a81045e01240bf848700d505fe1e0839b003e09a412f820b117e231c1328269045e226c468821f071e2012034c01f04d2097c10588d304d60ef41e081b7092601a42dc837f02fe1004035879d0f3e0b0c47488eb06de223a035c01f00d505fe1e083bd06fe144c00f826904be082c28b84d1093205fc035c06b114e22a40fe888882ff1e7432d8591073d01ae46f81fb03fe2232034c01f114a21fc0d588ca80cf217c40e8a6110b5014e24784990d91012628b851518790066133825d041500561d381c0801f01ac007805304ea012403480150ba61774302854700321bb40bf81cf159e0a7407784d515461a32024c3a700a6006402486dc8033006428983c714a10066035804900ce01a4024801900d6003c5b785dd0a8e05861498160803301ac37086d5074201ac00c8a6916d5006600782750032044a01fc4d71631003e01f8513001e294200ac015057a0afc1ec8351068d01a6034806a816b09d405a41a3879a011a0bfc6ed15ce1a7a0bac18302fe246a03dc43d00f605c42404067875a019a05cc09b017101ee4d38175139500660448640802b01ac2338015003201ec1e685e307ae0924176407b8346189200cc467002a0d5423f86170532075415e82c118b601ea00ac0150032123c03482bd05760bc418f86c685e30af415d835313ca275c17889dc803301a400c83550c8100664f5801580d200641ac80150d8d00661a884670346006217bc08f12b90bd614882ac85df15ac5be42ed9736175216bca89055509f60088c2280d301a4029827d02ae0b5c147823d01fe022431d427d80d209d41c483790baa17742ba85470226095c5be808105da150c13e82870c2a11845ce8ad505de2f64566853c85df0fac0f28bdc84fb150c13e865d04860aac1488c210cb109f614481a708c209f426742ed80a618ea16ec23d055d0b5e15e82c10dba1a7c07b8b5c80d301a400a86a284630a745c841a785121184295418b85122bca0c4c9230b8e0dd2098c243096a09dc52b8a670c06093c2ab406b8d5e09d40358bed0bb60abc1568699048e090c14886530d0e305c33a40e388c22dfa035c01501c601ac37340e3818e04c436780cb01c504c615d82c1012b0f1c1bf409394d20f62027c2930381011e1aa83d6803311fc2f182990cd9003e35780150d46003c00c80470d6a0f1c35383ad0c4a024c1aa808906b2259a01fc0530d690056027809505ea00fc00a82bb13ad0056027809505f200fc15d89db0932005204ac03f057a0aec4ea403f809e0bbc17f82d7002a013c18282ef057a12644f04015807e0bac00a800f00ee013c0988189009e00fc15e82bb03162854084810b13020db41d88094831705bc15e82bb05de0be451081090216062c4c6897f16a612120c4c2bd05761552098c3a9009d025615e86cf15f61b62027c2bb0462)))) (q (q (q (ReplayFast.packedGroup 6 0x86438f819b0542038c52c81f9081e00dc4fc84a700f6075a10cc1af0ec605e40c583c70eb208641a883530ea2093439689230aea1754060424d834e118408784bd0232003c21f849a84330a642df8746835f06bc0d641fb85220a0c54641af85061d1c2a8874700f216940cb41ad96c61d920bcc70d00120bda0b0c60b0ec203043ac407788aa1d8a037c06f035a0e9c03b86a90c62058409e8c090d29058603b81ad00de0e9c31886a9015a1f1c338407780de06b41d88077054a0584078809916ea2bec17086c302f2189a0b0c1ad00de0eb431686a5177a1f1c337406f80ee0a940d68161183a13540d783cb00de1acc35484e90d2609f433f823905f501be0d68077054a307426a806f036205e413e861a80df09d40d681af079601dc0b082a5183a135436d82bb09be13a4272869d0bb60a3c2d285ab00de15d42e0843907b20d4403b8b7d0cd211ec03e849e835f01dc0b082a5183a13540d682b9056a0adc54a83d50a1e094c12685d30d6608642e482bb05b505860ab807782c21adc03b82bd04d101de16083c70a2605840d681fb05662b440d783d106a601dc36241af82c21adc0d7863e83f70b040b086b7035a07ec3cb868f048609ac1d383b10dbe1b14178c35d04750b060b086eb02c205e431f42bd977a19e43e3863e82f306b41aa817883f705840fd4269835a0b040b086b704d21b7a0b0c1ad079a0ae415b859b0baa0f5c15e81ad05720adc2cd85a502c10ace0d683cb079a1b7a0fdc2b3056e114c23081fa85b70e4436d422f878e006c29441fb8cd6023c5be822f0af106b60d686e90d5a07ec1e786d7177a0b6c31a41fb8d5a09d40d686e9052614440fd42db8f8e19ca0d6c1ad02ae1b9216bc1df04722f2212fc46f04bd06b60d6867314f2115433241ad8d5a0a4460d863480db01c40d6806d00250b2e1b4822a806b00d41ce420d85c214e429b846709aa0832164c2e707310b061d383ad0d950af61aa862284a309c425b825105550aee11e82430d3a246434542b1854a0262134c6d307960acc15c80c104d209ac2ea84fb05b509ae15c82b707aa09ac2e9824d0b3908861108a5684d70ae415b821904a62a52134c2b9056a0e445358b6a82f30acc15b817884a309441bb426594ae090c3ee407785660ad4170832b15f628441648076831312dc0c4425585c20e643fc85fb06c60d942478bfd02320b2c06b423b85c2316a117c59f066d06be15982b7035e2812106c5a1121907f62598c4883f70ae415b8ba7076d07de09d84450329075625f8016816302c408e41cd800e1d220dbc0070ecd05de505894702ee27020d9c1a3035729a40724055826e01520d4c29b1579065e149827708d60aac280850715d6073a0c8c2fd1031003600682d6831f003418c4043801a010a0b8c00d056100d60068034801f0034007412f801a0bc2095c00d04a903e600680f8825300341604127801a09aa092c00d032d046600682bc820f003415d4101801a046206bc00d04d102c6006826481230034117408b801a07f203ec00d03f501ee00681d480ef0034080406b801a035a034c00d036d00ae00681aa8037003403e4017801a01a2009c01b001b049c035812500f605bc006801307ea04a40458017090e02441968997134e273c18b8ac700ee05c44e182eb1392108c1b5802b0b622a641bd8987020e0e0c1974091831e091c03540178252022c058818f00d6049c006812b024a005c142809103ee021c5b286670cbe08ec0d94129831e049c09581290c7204bc19a828f035104be0948639031e049c035812500f60fd430c8487048212d44e74129816206440c7806b001a049400b8527050e0a2430c80910c26090423440b18252022c0c880b10a8904a60928129024e01ac03d8191092606e40e6818f0c32184c123812e839b063c09283e507ea04ac105820d018e0364264827501160734607418f8c420c7404586b10666022c358812700d6049403d83f50cfa121c1c78245031e268a18ec06b001a005c33080910c42021c0fb41cd81620e320c8c33b00d505c60358127024a26644d481711389063e0358127136205c44e7406b83220c740358127024a063c085836f063e022c0e68618863f0c740358127024a063c085836f00ea06441f283f5099627ec4fb832507620c7a0c8c191063a01ac092849307fe06ea0c8c1910639073609289d3039a25ea1c7c4b50cf90e3631082930c790df60088b62863b192c1c78655024e04ac18e837d051e2d94324431d8c220e3432b80b1071e1944006801701220a2c008831c871b0e3c325865505260e321c7c08b0c210e361be84550c850df613b8125055a147c2d24375855a168c30281cf0b4a17e461384f908d50dc625a8c48865b049c092832c80772b2401d8382863707ac59342fb896a17b452b427f84860862112c295044902de00f80b6807f0f3401f40bb85f602ea07bc0f71731097e2a1831a80530a1c014424f84c6097a08ac27f0229076612781d880732a1401c400f857a003a15fc2710b2d09ae14f82be82330a7c08c425f84d6097a16bc2b10a79088e1ae821e84330b5c1ea41f98a262ea2071c28901c5022e04582890252049423083ff037d022e00680170122022a0e8c027000d05ce1498bda811701ac0b9810b03a2022c04481f7824e04944a8895302e22552045c1250c86) (ReplayFast.packedGroup 6 0x13405c81310b1a0122098c35107b217742a3835d01e22aec57d84d5067a013c547832506460f6a026c003009a11841e38289023314c426084bb001e0464172834d016703c45ba404d80ca0034001835d1576013426a804880cb00b40018065016602e61e380f1067102ce0328351001a000c61b835d01e22aec57d84d5067a2a3c191809307621d5413a809d12ae1ca2049c3b105a90196016800306ba03c457d82e505ce0c5c00180f115f60b9c172835d157600342a28093001a15140018065186e0c8c059845307621d5404e8b0e816703c457d82e506ba2aec27683e114ba12841a2809904b2098c0de84210706031c1d8875502621ca2032c003009a11841e382890a62130425d800f05ca0192026c00d00060d742a280f115762bec17282e7009a024e54784e3014a0d14007807d00d6126c162896a809b03c457d82e506ba2aec26a8c3714ea090452e84ed09560d0402684a101260c5406b409381320d2c12c826314fe11da026ca75068a026412c8263009a122c53f83830216064a026c4a3037206344f58971016624a2006c47b1766139426f800f05620294055800d0006024c02680b882670ec43a140b980d617dc48e8ae50375024e19e8268809b111424f4003800630dc0ab804d01260b840788c5b02c20ee40c5409398aa02e43a287270e860d4c04989228173315405c8b6f0baa15d417e835302c902e63af87330e4a1d5c12182c301960a44128404d800602e40c583b90476013205cc04d01e20582026c00302ae013441f835507b217542ba806701ca20fc1aa8215151e022405c406781ca2052026c00302ae30dc026835507b205942ea857505b6248c192404d86aa0ec40b282f6800705145b18003056e01342d285d5079a09ac0cb83d48007019c1ac814516c60d5417082eb071228940788c5b13220e743fc83630006085c52f4067828a13340338171107e28e2033cc37028a2d8c1aa80670712071c5188217053a2a3c0818133132607442dd413393262c1419e8a371452106c099406786aa0ec40b28066838f071c1d882ba828b151423d84ef07920ac45d98393028a0d6462e4145879213bc2a282b108f62ecc1c984e509be003c00684cd01e2051215dc1c706ae0f642ea85dd0aea17e42a382bb15de248c16e880885770aec16e883285770aec6134145849a1fe40a284990631071e04e82750c1e0aac2d285750bf20c7c57a8c26813f0a641aa831d0bc60eac0e08a3109aa0e74173833d12ea027c0e389be848309041e68b190c1a1704023424186460c945ed87c704821de2192c7c70fb106b60d6884a863f039440d431d835a211218cc1bb15be104a026c04d0ebd0c5e1e383c505830f1c194832b003601ac1c042b78aea17e415b82c10eba248c39842fd8e9e248c39442d992461c9a026c73314c21daa001c003009a0b6216ac2d505ef211c3e387ec85b721343e387f085ab0f343f283fa80ef09c403b421b937a086c50042c19542309a03ac44700ea127215ec13714910aee52b82770966176c40142358bbe08d20b8cab9102612cc406400d854a116422f8171001a0ae62468bb2856f1d143a58b170e4d0a5e0e0804f052e1cd215ac3ad0ebd065e1d681970e890ace1dc839a855f1d343b58aef0ebd09f659c8735032e1cfa135c5ef0eb90126135804f0e960124393426b8e9a1dac0d8873284d3045c57d423583ca08d20c1c18302ed094e59c87da849b035c1b28b4681630a840584049896a012211fcc030731085659c87fe834708fc57b416186b20952037c01915fe0842031c063006e213c0b08a050aea1694003882102ae2e24434406380c601bc01b80e386aa0592037c06302c200dc0d180e318421f140378a4281c705840ab80e305a9068e0b0803702ae30dc3e387f680c70584289803706aa08544298b37034606cc59885d30baa203c3d986050aea0a1c03180c715ce20ac0f2820b026e08660f28c35027a03bc14e805916c908560ab81608337026c09e4005842a00120b0c16110ce066c3e1803710a20864022886a843300dc0b0819b0f862cbc2ba85a504e60d542e7809b0bb608ac077883683f709ec089419b986e066a0ebca691409066e0b0885102c21fd43e3803682c307ec0cd81d702c200da037cbe500dd07ee0cd81fb006d01b6222806d168907ee0448bc50aea15f42d285d50c060abc613850706aa0f620ebc1d7006e066c3e387f281c70a4c07141d7833600dc60d828d05260a443fb827d04ca1f4a0e8c215000506b60d681a2835f15d45d6418383061e3a0d6cc4f0ba9066e01b884f06aa022445585790aea15f42b385d50c0602f40d18a5700c2214c40781d116c501be149828f10710016037800482f301bc2a44161986e17343e040e385221fda01bc03702ae1d8c22a870d0ec205e401bc0370eca0f343b04037806e1d8203bc291151900de03b80370a861d9403b8747033603043ac83c707aa0f5c14980e30e1a0a24230816106a61cb43a88243171203fc2d185310662181425d84c11632003c27e843f1411066e2e985dd0c0a151c5738b1917121cec26a82310e59038e149805b16f21c7c11e8be50e7501de07180770e1a1d8c0bcc747054a0a0c61b827d0e3e1cb41488bb481c71d9403b870d0ec60a0c61b871f05321d1c0fd8079173d00de0d68179035e1d8c1448461034e)) (q (ReplayFast.packedGroup 6 0x2f43c2807504a220ba03ac4db00e902f6142813701822164230820680eb16540d1824b0896044a02cc1bd0f722cbc2ba85d50af2159c043837900c603c403a8059038901d603a80bd07b201841d68b43109901d61a8835700ea211a0e2c82f04761e120dec299038a05dc26b81bc838b0a640e2825f80c6005626b801484a30a745c041c5853203ac0788251038a0a7409e8107025e01c42fb4251853201640e2c35504a10166078829d027a01640e242558f4a0eb459a4251879a2cc423884d90f4907861d08b34837b0d5423840e38e0e11543a54093879a0d545984079874e06f202ec0f906bd008611e8020806b00d403c805d0fb2055c049405d806a01e414980e303c21e4402e817681c700d403c85a30b5618142e0803f039e2b9c2f7806309aa1f344cf87d0812700d403c87150fae09dc049879101c605da049c03500f21f5c2e6871480f300d403c825106fa1c94049805d00c5024e392809301e21c741d6804f16721354555871684a301e401a872303720df43924079806a01e210cc4d70a3901e603c81770307075c1bc407986fa01e2071c3a705da2daa03cc07901c61e6203cc04506aa097a01ac7c7006a0a4413a82ad0b5617041bc817704a901761d384d7009d00d63e38079006a000c305851308c201740a18063052209d4128403585220df401a8417079a29dc3894035806a05861d38062806b0a1c04980f118aa0d6410f82e101b205841dc803480bb017410c40798f8e09a4148818302ee0f2c13b80790559060e134827705220ab42d285f903720df40c14269852209ac0bb83cb04d109ae1488a770e2109a61d3841684bf1e6452185cf03360c8a12ac05b0e05094e59785750baa0f2c02340798b4a01e4546425187960ab454585a307421814124c75f15d21ce2074c0e915c508be04d81d883eb07d4006c22f001a08d2117c2ff06160c3449941f5860224fa0c7c2630bd1059e1e384bb02cd03460f580d106c106361d788428037150c12f818f003505760c68608828b090c0fa41018a5a17d4203810080af0af409b8057012305740ce80ce80d3031c10e401b84be150c117801b08ba0244034410f84be150c0a284d309ce043a093c3c70a62049c0cf87c88483207c59640cf819e0354009423b985631020b6ca5512450246048816c844b0d6c1d1818883eb091c3be41e3847207d2066c2250b460a441b640c38186078c2a780cc800b001406f4235943228b41838940843705540da82f8828b150c12f8145031f0f740c7412789761304093410f89c20244034810e831f11d40c7421596fa1eba0adc15b09b908261428122834f092412b41438a86069c12f8b67012e10b401540f9826e14541428123033a0a7c0f28c150286050404880f9176608d4115412b88c6148422d812b02da049a0f4c7ad06e61f8a0e8c26704ba083a0e3cb7d0e0d06f626b8342837309dc1498374832f02b40cb41af84e609c438141ad88f2113a0cbc47f07dd00860108ae683270d4c1aa8708831b0a64288827883071dac2e28712828f1ff42e2879881b7131c06d814682f7022438041778006018a0b8c2731399059e14484610a61059614882930e490516143802b0a5904c65be87b882330a3c5bc410f850e130c29540fd84e617f207ac27b0f4103161638112816329d40588398818317e458081ae816329d40b3409f81ea0b2204ac513078e2b42037c35d0129019e13380c502fd0196084858a80ab0f845314033949e13a45d5402f806600bc1bf404d821a0b24035404981fa0c6a008c177030624ac0bd89b6801b0c44182892e80070044001800d16c60302006c04d001a1d141d680110006019c5b1873516721d32006cbbd00222d8c0018067009a0124078800d034e062c03784bd077213b41728398801b0d5441f80f116c600341298343035a13545dd809e801b213400688588073010c2fb402781e202c2008cbbd0006004433b80030022013401387450e9a0eb459c80670e69009e00180110a8a1184013804d02160424033804900ae0154614883f06aa00e44c7821b00ca285a049c3c70625019641482c3104d0136026800300ca0302037c10f034e062c25e83b9174a003a02bc285174501360268359009a0d44049800318aa0f641be80670baa17742fc854700ae135402782dd0e81015e001806706fa046413e82ae80ab0df4078828509321244013854502160464037805500ae247411f404d8006013409880f10126000c62a806514620fc41498b390382051426a8aaa828b0d4c39b413181e20954032813080730b3c2068038826315140498c550006019c08c84d5052e1d5c3a0823d06a6280208cc46101e22aec159839d06c616d417284c3001d036617087f88183019c1ae8285009203640788abb15f610c42768a5d03d21dfa05cc3b30181024e61b806500062be40498067951e04bc033409384ea0c8c1564067850a079414e8103164e0824083406586fa000a026c37d00930d641708bbd01e22e1462d858b0ff20e7461f83630236071452f402d825e0432006caed075a0bca001c00305e200b4001800d009a01940248461078e0a2405c811880930d742a280f115762bec26a804906aa0f6451885d30baa0cf430285750132019c14685ca80cb01340068003186e0d74099858d06aa024a026c00d000600b461b835d00ca) (ReplayFast.packedGroup 6 0x17742a385d50aea071c01d817b0189009e55b83950705008615c8b6680330f9c0f8847280230064008800500c603c41ae83990b0a10c41648bbd003e00d4010835509aa0f341eb851d08e2175414c85f914ae1fa2010c0050022018c1ae80f10732161421882c9003e088c26a801900ea013c0dc83b10ea9006600c801100c62ef401087b90f8e1e62010c0050022018c1ae80f10732161421882c9003e2ef400c8b2f0afa180c03c87c7028d007e1ae82c10129006600080270e250046008803100320d540c9800500021c0c383801f00421c12018cb7d0aea17541bc40278e661d345be805b0aea1c942d28be5046e1d02010c0ef027a034405280ab00d600e2008c021079600040088027036610a4383402784321e6a008c0010e2600443d1402187960bba00ec199022900460d583d6800b004400e8021006a00143a287b1165e15f4301815714ae212a002c021003a0044013800500621f1c3ca4031948200d2002c2b101360e2401a870b0c561c74121829106e6066407f826f0b46023404180c90b1e072c0e484671766293c26a8739057e054c00240278042018c1e58035004e0d3a010c01d00621ec4010801d0062094c3a24031977a0074008800100c600c4129879f044230843de403180021cac0b0802716d5007600e8035124615d42ea83ad006100ee14883da806302e40c4401d977a0072013c2431809007600e8063079615042ea8575124600c200ec01d00c6075c2a0401d800200dc2a085d50aea0b6401b85410baa15d400081af12462d6408940118022009c01a801d036600ec426401d804e0074008871d0e161d7c3a2829906e60f342d184170b7e18141a8820d18a9009e5de801d803a00440138001109a06cc4064027803a00443a2401d802209d403183cb004e00d400e803b0526011400f87950f4e0bd4077829d0b4609bc2df811d0c0a031c1ab80a5039e04343dd84d501d2010a01dc7bf148a1fc200ec027006a09d4008871d02ca1c2c3af83730332007428885a30b3203bc14e813d0b1e08ba013c0110002009c01d80450f3e007c5f287a680771efc521828f17ca20d2013c01100021d7c395801f17ca1ce2008c011004e0f3401d89230ae615d430285d50a820f541eb83ab06a2008403183550e321d0c14c820c8077009c01d8bbd006900ee1e680318002018c39381e10f35009e00080270af215d42b385d50a8200c401d8063151e1d343dc809b010e2a4a01dc001004e15d42ea881504f615cc3f5874d0f7220bc0cc81df052a16641da804680632ef400080270aea17542a080628023004401a80cb181600d449185750baa150403185a5046e032c13a81e9151e026c01882f50f320d542e7403182ca09ba008c02100020f2c1d085410baa15d4008802792461ccc59787a280432ef4031401f95d2291c11b401d8ebe1ce40ae8248800307cc000803480330d5438940118526105a000c001002202b45f5401180023084000856d0022007400f822b020a00640d68b150b02074200cc001003e08ac082801d0ada00441f38bb9054208b4244826704ba00640e8814917d2129406d8125086200c200fc0a30152033c2fb401183ca03bc079822b0bee028c067400197ca00445b88109177a02b40b780c10386000200ec0f100b2009a008c00916e22ef45f080a70212018c09483cb0022084401d803f01aa024c1eb4011977a018c1e583e916e203b45f080ad0182151400482a1038612bc0108133002200640ed838702d610ac1a6835101aa05f41d2801c80232ef42578021026612fc263806307962dc407680ad01821514150801f040a080c050803105c60e1c2ec80110a660352018cc03188e034a010c063007e0584010809307b100760be803102ea28ec1c58a2a8003018c1e5854502c202f44ba8945015e000400e402781d6009a05ec3d50baa15d407180bc81ab03541eb407380e60432060c513050e04c40f280ef01e6048c27981a102c6033c060413182620a1c5f08a7b02b6099c060413182620d440cb403f80c60f2c0b083d506aa00fa098cbbd02c22ef403183d901aa024c09a8797092e065a049c5dd0a8e17542ba85d30c0a0f2c01f809315d205545f9825481272fcc098403f8baa15d42e986050796071c01f809282ab281441440d58bba151c2ea85750ba6181406a8b2f02a9008603183a7004105563b782dd0ed900861ec85d50aea174c3028021165e1bfc57386f280431dbc3ba80210ed902ee0aa821b036a02ec0c04031925625cc4ff803112bd00062b08000806300c45064133898e12fc03d40db929e036c0ea40e38baa15d42e98605165e2dec3d58ae90f9503563798ae90dfd030615082810056083a05ecb7b05be1c42049c713056a2ccc5be407990b211543dc406585c20d64032832080eb000c071405981aa043201ac059006a1f3c1be87eb079a1c641aa80750006018c1d383d30ba617543028575034e2c0a03ac37d0fd60f3438c835516621e4a02cc059006a1c9c02c807500f205dc01a83790baa15d40ab88ab102501e603a800300b200d440a8079101d01d602c80350e4e01d402c80350f36055c594881280eb016401a881501261e6a02ec28500b901661be803500b21d3414c825f053203c403a81c116721354118873480eb0eb409982230e8901660de805902ee0de42e985d50aea))) (q (q (ReplayFast.packedGroup 6 0x9200bc001043a009a009c017000e02740098a8f025e2d32009cbbd015e005c00780f1017200b40078027002e03ac000801d01e2026413180b50b46181429a80ff08ce020411f807f05ce2de4009811f00b1005e0078001003a00ac09e80990216098412c828d000e083c04e8027017212bc21780b5008e169c5bb85530112142c1d78065002d00ae03080eb177a029406b804300e207cc00080070176014404e80a117e610ec2d48589030a053c0a88349014d003e5de80f1054a08ac01982cb001e026c26a802b000e03ac09780a1014e041c086827500e20334028402b81e208ac019800f177a02bc015802f8002301a015c0a700e60dc416b8023808e2dd4044402180ce024c16b8082803b03c401e801d05c2087c1ce83b907820d8c126813d0562297c11f401d81e200f400e813d05620b442c2805505a5007607880a50042013400e402181e200f406b836507320b9407d8bbd02161784593836704b6099c2768053001e102420882d1016627e40df8021008e115402c400586ba0012010c0af183500762a585e505a1003e04e800700ce00c45b1400d85260aa2005c51501f2084c1044001801e085c006800b000207cc003810f04ea011c123850f00a2008c0508291003a01640cc8a9d06e607f462485990b4a12c42ba8b7b171e0234061401d80ae022c0104001801a003c005802f0002008c015400b803a00340058067013a025c018c27b0aee02a200ec47b0019003e058801d00150036006800f003b02c411e8007014d003e006801d005e0004007802b8f8e090c008401d800e0034123804b004e079414e8b65182e057c050801d00b20a1409b8afd182a0d7c257802b018e2ffc023401d8a220dcc2d185a50b1e066c0b8400d813a00340038030801b0274006800701610036006800f853605640778b8d149a063c0f680a3163e01b403d400d813a01040038067008a0074077829d00820a64033803b001a1104222800e807707b411984e300ee00ec11281670105007602282990a2202740278087003901361ae804c800300040a240bb80020642028c00100a102e60008308816f000441e40b18002201a057c001177d02a60008a72814f000439e40a180021c8204ec0010e91025600087e0812700044164091800220ea044c0010eb50216000883081070004424407d80021fba03cc00110c901de000884e80eb000442a407380021cba033c0011021017e000882280b70004412405980021c3a027c0010f69012e00086fc808f00043b3404580021f9a020c00110ad00fe000886c804f00043b4402580021fea00bc0010ea5003609e8b1113f204f405580a51622004c0f58b65053a03a421980ef001a07e400b8187021606ec1b3807c802f0a740ca81f7016e003c19f84e10a89003601f829d01de099c0ce818f025a005c03580250272061c0a58add023a0104193800d004d01061ac833d0176009a00bc0ef031e057c133812d053a08cc0cf8041037604e409d817f06ce005a020c18f02be00fc230808b00fa12a4017854500ce01c45c98b10804b06ec0778267025a0a74119819d007e01ac230808b0a8a009201fc137050a294c048835e8077000442b899510a900e6000818d109100360fa800d007208d41818a1c80730c3c33140358002204425b8848806300040a28811048a1e0a017c0010e5e090c3a440278002210c1218818804b0004120402388fa0a8c0ac81a9027e074c27381a100da093a00ac001036d001e0008006801700040e6400384720382000c003186e0002004c28f0905000e011800b006a06cc004800303061faa005c009006a000c012400980120a6400a4009806a07cc00081770796002c0138291001205da013c35500ed002e001800102ee0f2c01a874d0006112c00581fa802b0054000400980061d340048732804b1c942148718802b00540bb4003800600d453c80008007055c0128001000608840314025800200940018063048630141bc40258006018c3a581ab06f1008e0bb8000801309ec004401985120f1c080812b0512049a008c0350fa9002e1aa856a80130f2c1d3827e800b027c00f400180220a9460e84d508f6055c0028001001203d41458039015a00d408b802306a2002c07b80d90452295c30086030af6151c00c83b1013a2a6c10a401994ae18042bd82fb036208e40b4400b854a307408b80ab014a01ac0ab800b00e6035c1a080d103de2ee42788ab705c6017c21a400b854a3074056811701560294035847b02ae145400580d105d2035c626834700760efc017400b9772006455b800b10c5008e0008005002200e41528c1d02ae02b408b803501560294035847b184600fc018806301ee0d7406c80b109be009c06b80bf004a01040118487093d01060008009070605344cd8041076202245a740258012259c4c1898f137a0094025812101be15bc0428178804f0004002801100720a9460e8157051602b408b847b007e00d4018806301b203dc05580a500d6145400581f104da06941ef80270bed01064a681ff12d100fe0008005002200e40ab80ad022e00d419e8afb00c600c61d38030807711ec60e85150016006417484e709c231341a38a3d002e0efc1668385081e0102018c3cb07a617542ba80e5006100e623d82a5183a055c09e82b104562ee40828ab700be2f9a018c3cb07ae) (ReplayFast.packedGroup 5 0x102003c007000b00740028021003a027413a8001004e007c00684d509ae018c0818aab0021001604e80a10522001402c801d04ea000415385a30b4a18142ba80150016005c00c8088802f09d4491811100e6031c02e4015802a009a005c001013a011c1b8842f171e01cc25780c70015001600b801d013a09d4000801b004e001400f823109aa003200dc017011200740778001013a299404d802300360282011c01d004302b4532401b8522066407e85a30b4a163c2ba81c91246053c0f38072802f007404e802100e6004400d80168023004400e4021803a03bc14e809d04ea0004014823116c213540a780230042009a011c047003a027453280ad01362cac050401d813a029c16e85a50aea00245bd801d011e016200ec09d014e0b742d2857500122dec040828f00022c3c229856901120dc4039827500462b545ce809b022e0284025801d0199008e142809d014e0b742d1859500560a9428a828f00020ac4115803701ba03b408280e709b6089c0ee826d041605040bf401d89aa136c2c28062802303bc013801f00e6027413a8001000a10a4008800c802f0994023401598760072004c0230012005c0ab80010029005e01180090006018c0ab80930082005c4a48572802b02dc5ed40098046002400a805e8013024400480748047011c04e8001004a150c13a8022804b0094015818b078e0224053814305ae01ca015c09d04ea0004011402580b202740008119014d008e04e802701720086006801f879e00760018036802f001c072806680270a0c00382570b5e019a008c06309aa1612007c00f008a0a64020400f85260a440124005813a022400b80cb00e5000e001802b0216003c002801300ce000c01580a50002007407880310042020c02480cb008600e44be40058046000e0028013177a000c00887c700e5000e0028099051a004c0078001177a03c4001802d06e20d7457d803f013e0b9400f4003800a0264146813d177a00cc001809505ae01f2001c27500020aac00185a516460212001c2750556000c2d14033800a04f40078001003a03c42c28afb05ca29740348382800b04f4009800f177a03c4022804100ce00840498afb05ca00140f18074805703c4015810c804700ac009800f003a2ef40788023004a00445c480310b4a2c8c03e4023852209d4009800101e20aac2d285750bf21f1c0398a571246008a018c58515f601bc1c18ab7067a0d142a282c48057046c05580a5002601ac018802b004100c60098001014a02ac035809b177a03c4015804500ce00d40418201124615cc2c781d8805b09d4012805b02da01e2015c00f018e00045de80690bce)) (q (ReplayFast.packedGroup 1 0xc603804080070044003806704f6001412b85730c0a2f94007800300150046000817300090036006802f000900366178005002602a2005c0771606) (ReplayFast.packedGroup 0 0xa00bc0008013001100060068001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17007 : (runProg 6 (evenMask 217) (s17007,get4 s17007 0) p17007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h60 h64 h76 h79 h80 h88 h92 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s17007 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5588,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1330,(R (R Z7705 u92 92) u108 108),Z1330,Z1330⟩,(R u113 Z2550 113),Z3878⟩,⟨⟨Z247,Z6064,Z247,Z247⟩,(R u29 Z1509 29),(R u103 Z2827 103),Z4430⟩,⟨⟨(R u79 Z556 79),(R Z6632 u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1830,(R u60 Z3062 60),(R Z4799 u72 72)⟩,⟨⟨Z1005,(R Z7264 u64 64),Z1005,Z1005⟩,(R Z2185 u108 108),Z3496,(R Z5363 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5638 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1374,(R Z7758 u64 64),Z1374,Z1374⟩,(R u49 Z2590 49),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z6268 u108 108),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,(R u93 (R u79 Z1593 79) 93),(R u120 (R Z2890 u88 88) 120),Z4512⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1866 u108 108),Z3195,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2243,Z3613,Z5441⟩⟩,⟨⟨⟨Z87,(R Z5711 u96 96),Z87,Z87⟩,Z1424,(R u120 Z2661 120),(R Z4048 u72 72)⟩,⟨⟨(R u1 Z408 1),(R (R Z6456 u24 24) u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u113 (R u65 Z1705 65) 113),Z2989,Z4582⟩,⟨⟨Z926,Z6857,Z926,Z926⟩,(R u103 Z2015 103),(R Z3263 u111 111),(R Z4848 u72 72)⟩,⟨⟨(R Z1147 u88 88),(R Z7622 u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2323 109),Z3675,(R Z5494 u112 112)⟩⟩,⟨⟨⟨Z141,Z5842,Z141,Z141⟩,(R u93 Z1489 93),(R u120 Z2775 120),(R Z4326 u96 96)⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R Z6528 u92 92),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,(R u103 Z1796 103),Z3038,Z4692⟩,⟨⟨Z979,Z6998,Z979,Z979⟩,(R u109 Z2116 109),Z3382,(R (R Z4889 u72 72) u112 112)⟩,⟨⟨(R u29 Z1267 29),(R (R Z7654 u24 24) u88 88),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u113 Z2508 113),Z3794,(R Z5527 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1353,(R Z7718 u92 92),Z1353,Z1353⟩,(R u113 Z2554 113),Z3882⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z6180,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,(R u93 Z1535 93),(R u103 Z2833 103),Z4462⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6656,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1834,(R u60 Z3072 60),(R Z4803 u72 72)⟩,⟨⟨Z1019,(R (R (R Z7336 u24 24) u88 88) u108 108),Z1019,Z1019⟩,Z2189,Z3512,Z5376⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5656 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1384,(R (R Z7781 u64 64) u108 108),Z1384,Z1384⟩,(R u113 Z2604 113),(R Z4012 u72 72)⟩,⟨⟨(R u79 Z343 79),Z6392,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1628 u24 24) u64 64),(R u113 Z2933 113),(R Z4531 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 (R u103 Z1911 103) 109),Z3205,(R Z4828 u72 72)⟩,⟨⟨Z1101,(R (R Z7569 u24 24) u88 88),Z1101,Z1101⟩,(R u60 Z2250 60),Z3617,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5733 u96 96) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1468 29),(R Z2678 u124 124),Z4266⟩,⟨⟨(R u14 Z465 14),(R (R Z6472 u24 24) u88 88),(R u14 Z465 14),(R u14 Z465 14)⟩,Z1753,(R Z2993 u124 124),Z4650⟩,⟨⟨Z932,(R (R Z6889 u24 24) u88 88),Z932,Z932⟩,(R (R u103 Z2025 103) u111 111),Z3319,(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨⟨(R Z1169 u24 24),(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R (R Z2381 u78 78) u102 102) u112 112),Z3716,(R Z5502 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5856 u112 112),Z164,Z164⟩,(R u93 Z1495 93),Z2802,Z4363⟩,⟨⟨(R u76 Z541 76),(R Z6544 u108 108),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1815,Z3044,(R Z4707 u112 112)⟩,⟨⟨Z985,Z7013,Z985,Z985⟩,Z2136,Z3397,(R (R Z4897 u72 72) u112 112)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7665 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2512 113),Z3830,(R Z5540 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5603 u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1357 u92 92),(R Z7734 u108 108),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2558 113),(R Z3986 u72 72)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z6208 u108 108),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u29 Z1555 29),(R u120 Z2874 120),(R Z4470 u96 96)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z6704,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,Z1838,(R u45 (R u29 Z3121 29) 45),(R Z4811 u72 72)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z7376 u64 64),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,Z2210,Z3560,Z5418⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5688 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1408 u92 92),(R (R Z7802 u64 64) u108 108),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2615 113),(R Z4027 u72 72)⟩,⟨⟨Z357,Z6412,Z357,Z357⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u60 Z2947 60),(R Z4546 u96 96)⟩,⟨⟨Z906,(R Z6841 u108 108),Z906,Z906⟩,(R u38 Z1940 38),Z3209,(R Z4836 u72 72)⟩,⟨⟨Z1128,(R (R Z7575 u24 24) u88 88),Z1128,Z1128⟩,(R u60 Z2259 60),Z3632,(R Z5457 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5741 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1474 29),Z2731,(R Z4294 u112 112)⟩,⟨⟨(R u76 Z489 76),(R (R Z6488 u24 24) u88 88),(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1760 u102 102),Z2997,Z4666⟩,⟨⟨Z941,(R (R Z6947 u24 24) u88 88),Z941,Z941⟩,Z2030,Z3328,(R Z4862 u72 72)⟩,⟨⟨(R Z1195 u88 88),(R (R (R Z7641 u24 24) u88 88) u92 92),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2440,Z3756,Z5514⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5988 u92 92),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u29 Z1501 29),(R u120 (R u103 Z2816 103) 120),Z4399⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z6576 u108 108),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1821,(R Z3049 u124 124),(R Z4785 u72 72)⟩,⟨⟨Z991,(R (R (R Z7117 u24 24) u64 64) u88 88),Z991,Z991⟩,Z2156,Z3427,Z5317⟩,⟨⟨Z1304,(R (R (R Z7669 u24 24) u88 88) u108 108),Z1304,Z1304⟩,(R u113 Z2516 113),Z3864,Z5571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5612 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1362,Z7742,Z1362,Z1362⟩,(R u49 Z2578 49),(R Z3998 u72 72)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z6244,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,(R u29 Z1568 29),(R u120 Z2883 120),(R Z4496 u112 112)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z6794 u24 24) u88 88),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,Z1856,(R u109 (R u93 Z3151 93) 109),(R (R Z4815 u72 72) u96 96)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7503 u24 24) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z2237 u108 108) u111 111),Z3589,Z5430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5697,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u60 Z1417 60),(R (R Z7831 u64 64) u108 108),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2628,(R Z4042 u72 72)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6436,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u49 (R u1 Z1679 1) 49),Z2965,Z4562⟩,⟨⟨Z921,(R Z6849 u108 108),Z921,Z921⟩,(R u103 Z2004 103),(R Z3235 u64 64),(R Z4842 u72 72)⟩,⟨⟨(R Z1143 u88 88),(R Z7596 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2314 109),Z3645,(R Z5463 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5752 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1484 93),(R u120 Z2764 120),Z4316⟩,⟨⟨(R u76 Z501 76),(R Z6504 u92 92),(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1787 u39 39),(R u60 Z3006 60),(R Z4676 u112 112)⟩,⟨⟨Z967,(R (R (R Z6975 u24 24) u88 88) u108 108),Z967,Z967⟩,(R u120 (R u103 Z2062 103) 120),Z3351,(R Z4883 u72 72)⟩,⟨⟨(R Z1199 u88 88),(R (R (R Z7645 u24 24) u88 88) u108 108),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3762,Z5520⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6008,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1505 29),(R u120 Z2820 120),Z4419⟩,⟨⟨(R u79 Z550 79),Z6612,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1826,(R u60 Z3055 60),(R Z4792 u72 72)⟩,⟨⟨Z998,(R (R (R Z7231 u24 24) u88 88) u108 108),Z998,Z998⟩,Z2171,Z3455,Z5339⟩,⟨⟨Z1321,(R (R Z7676 u24 24) u88 88),Z1321,Z1321⟩,(R u49 Z2525 49),Z3874,(R Z5579 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1342,(R Z7706 u92 92),Z1342,Z1342⟩,(R u113 Z2551 113),Z3879⟩,⟨⟨(R u14 Z255 14),Z6080,(R u14 Z255 14),(R u14 Z255 14)⟩,(R u29 (R u14 Z1510 14) 29),Z2828,Z4442⟩,⟨⟨(R u79 Z557 79),(R Z6636 u108 108),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1831,(R u60 Z3066 60),(R Z4800 u72 72)⟩,⟨⟨Z1009,(R Z7265 u108 108),Z1009,Z1009⟩,(R Z2186 u108 108),Z3498,(R (R Z5368 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5645 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1380,(R Z7769 u108 108),Z1380,Z1380⟩,(R u49 Z2591 49),(R (R Z4007 u72 72) u96 96)⟩,⟨⟨(R u79 Z340 79),Z6288,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u93 Z1594 93),(R u120 (R Z2892 u88 88) 120),(R Z4516 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6821 u24 24) u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1868 u108 108),Z3196,(R Z4824 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R Z7519 u92 92),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u60 Z2245 60),Z3614,Z5442⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5712 u96 96) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u60 Z1426 60),(R u120 Z2666 120),Z4254⟩,⟨⟨(R u1 Z414 1),(R (R Z6460 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u38 Z1723 38),Z2990,Z4583⟩,⟨⟨Z927,(R Z6863 u108 108),Z927,Z927⟩,(R u103 Z2016 103),(R u120 Z3292 120),(R (R Z4849 u72 72) u96 96)⟩,⟨⟨Z1148,(R (R (R Z7633 u24 24) u88 88) u92 92),Z1148,Z1148⟩,(R u109 Z2325 109),Z3708,Z5497⟩⟩,⟨⟨⟨Z160,(R Z5845 u112 112),Z160,Z160⟩,(R u93 Z1490 93),Z2778,(R Z4328 u96 96)⟩,⟨⟨(R Z536 u12 12),(R (R Z6532 u64 64) u92 92),(R Z536 u12 12),(R Z536 u12 12)⟩,(R u103 Z1797 103),Z3041,(R Z4702 u112 112)⟩,⟨⟨Z980,Z7003,Z980,Z980⟩,(R u109 Z2121 109),Z3385,(R Z4892 u72 72)⟩,⟨⟨Z1278,(R (R (R Z7660 u24 24) u88 88) u108 108),Z1278,Z1278⟩,(R u113 Z2509 113),Z3823,Z5531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5598 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1354 u92 92),(R (R Z7722 u64 64) u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2555 113),Z3883⟩,⟨⟨(R u38 Z263 38),Z6184,(R u38 Z263 38),(R u38 Z263 38)⟩,(R (R Z1552 u78 78) u96 96),(R u120 Z2867 120),Z4463⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z6664,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1835,(R (R u60 Z3075 60) u64 64),(R Z4806 u72 72)⟩,⟨⟨Z1025,(R (R Z7341 u24 24) u88 88),Z1025,Z1025⟩,Z2197,Z3527,Z5380⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5657 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1385,(R Z7786 u64 64),Z1385,Z1385⟩,(R u113 Z2605 113),(R Z4021 u72 72)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z6400 u64 64),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2934 113),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6838 u64 64) u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 (R u103 Z1912 103) 109),Z3206,(R Z4831 u72 72)⟩,⟨⟨Z1114,(R (R Z7570 u24 24) u88 88),Z1114,Z1114⟩,Z2253,Z3618,Z5452⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5736 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1469 29),(R u49 Z2682 49),(R Z4270 u96 96)⟩,⟨⟨(R u14 Z478 14),(R (R Z6476 u24 24) u88 88),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1754,(R Z2994 u124 124),Z4651⟩,⟨⟨Z933,(R (R Z6905 u24 24) u88 88),Z933,Z933⟩,(R (R u103 Z2027 103) u111 111),Z3320,(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z7637 u24 24) u88 88) u92 92),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u45 Z2383 45),Z3733,Z5508⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5862,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u93 Z1497 93),Z2805,Z4367⟩,⟨⟨(R u76 Z542 76),Z6560,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1818,(R Z3046 u124 124),Z4731⟩,⟨⟨Z986,(R (R (R Z7107 u24 24) u88 88) u92 92),Z986,Z986⟩,Z2150,Z3399,(R Z4903 u72 72)⟩,⟨⟨(R u93 Z1292 93),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2513 113),Z3854,(R Z5541 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5606 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1358,Z7735,Z1358,Z1358⟩,Z2574,(R Z3990 u72 72)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z6212,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,(R u29 Z1557 29),(R u120 Z2877 120),(R Z4471 u96 96)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z6719 u24 24) u88 88),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,Z1845,(R u109 (R u93 Z3141 93) 109),(R Z4812 u72 72)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z7382 u64 64) u108 108),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,Z2229,Z3566,(R Z5420 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1409 u92 92),Z7806,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2616 113),(R Z4028 u72 72)⟩,⟨⟨Z360,Z6416,Z360,Z360⟩,(R u49 (R u1 Z1669 1) 49),(R u60 Z2958 60),(R Z4547 u96 96)⟩,⟨⟨Z907,Z6842,Z907,Z907⟩,(R u38 Z1943 38),Z3211,(R Z4837 u72 72)⟩,⟨⟨Z1139,(R (R Z7576 u24 24) u88 88),Z1139,Z1139⟩,(R u45 Z2302 45),Z3633,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5742 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1476 29),Z2734,(R Z4296 u112 112)⟩,⟨⟨Z495,(R (R (R Z6492 u24 24) u64 64) u88 88),Z495,Z495⟩,(R Z1761 u102 102),(R Z2998 u124 124),Z4671⟩,⟨⟨Z953,(R (R Z6959 u24 24) u88 88),Z953,Z953⟩,(R u38 Z2041 38),Z3333,(R (R Z4863 u72 72) u112 112)⟩,⟨⟨(R Z1196 u88 88),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R Z2456 u46 46) u64 64),Z3758,Z5515⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5992,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u29 Z1502 29),(R u120 Z2817 120),(R Z4403 u112 112)⟩,⟨⟨(R u76 Z546 76),Z6596,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1822,(R Z3050 u124 124),(R Z4787 u72 72)⟩,⟨⟨Z992,(R (R Z7127 u64 64) u92 92),Z992,Z992⟩,(R Z2157 u46 46),Z3451,Z5320⟩,⟨⟨Z1307,(R (R (R Z7670 u24 24) u88 88) u108 108),Z1307,Z1307⟩,(R u113 Z2518 113),Z3866,(R Z5572 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1368,(R Z7747 u64 64),Z1368,Z1368⟩,(R u49 Z2587 49),(R Z3999 u72 72)⟩,⟨⟨Z300,(R (R Z6248 u24 24) u88 88),Z300,Z300⟩,(R u93 Z1590 93),(R u120 Z2887 120),Z4506⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z6805 u64 64),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1857,Z3158,(R Z4816 u72 72)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7504 u24 24) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R Z2238 u108 108) u111 111),Z3591,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5700 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1418,(R Z7842 u64 64),Z1418,Z1418⟩,(R u60 Z2648 60),(R Z4044 u72 72)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6444,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u113 (R u65 Z1695 65) 113),Z2978,Z4564⟩,⟨⟨Z922,Z6850,Z922,Z922⟩,(R u103 Z2007 103),Z3259,(R Z4843 u72 72)⟩,⟨⟨(R Z1144 u88 88),(R Z7604 u64 64),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2315 109),Z3647,Z5466⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5773,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1485 93),Z2769,Z4318⟩,⟨⟨Z505,(R (R Z6508 u92 92) u108 108),Z505,Z505⟩,(R Z1788 u39 39),(R u60 Z3009 60),Z4687⟩,⟨⟨Z969,(R (R Z6979 u24 24) u88 88),Z969,Z969⟩,(R u45 Z2084 45),Z3352,(R (R Z4884 u72 72) u112 112)⟩,⟨⟨Z1200,(R (R Z7646 u24 24) u88 88),Z1200,Z1200⟩,(R u49 Z2505 49),Z3763,(R Z5521 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6024,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 (R u14 Z1506 14) 29),(R u120 (R u103 Z2821 103) 120),Z4422⟩,⟨⟨(R u79 Z551 79),Z6620,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1827,(R u60 Z3056 60),(R Z4793 u72 72)⟩,⟨⟨Z999,(R (R (R Z7237 u24 24) u64 64) u88 88),Z999,Z999⟩,Z2180,Z3456,Z5342⟩,⟨⟨Z1322,(R (R (R Z7686 u24 24) u64 64) u88 88),Z1322,Z1322⟩,(R u49 Z2529 49),Z3875,(R Z5580 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5592,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1351,(R Z7710 u92 92),Z1351,Z1351⟩,(R u113 Z2552 113),Z3880⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z6092,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,(R u93 Z1531 93),(R u103 Z2830 103),(R Z4450 u112 112)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z6644 u108 108),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1832,(R u60 Z3067 60),(R Z4801 u72 72)⟩,⟨⟨(R Z1014 u24 24),(R (R Z7320 u24 24) u88 88),(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z2187,Z3503,(R Z5372 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5646 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1382,(R Z7775 u64 64),Z1382,Z1382⟩,(R u113 Z2602 113),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z6356 u24 24) u88 88),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,(R u93 (R u79 Z1595 79) 93),(R u113 Z2921 113),(R Z4527 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1869 u108 108),Z3197,(R Z4825 u72 72)⟩,⟨⟨Z1091,(R (R Z7551 u64 64) u108 108),Z1091,Z1091⟩,Z2247,Z3615,(R Z5443 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5715 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u60 Z1428 60),(R u120 Z2667 120),Z4258⟩,⟨⟨(R Z455 u77 77),(R (R Z6464 u24 24) u88 88),(R Z455 u77 77),(R Z455 u77 77)⟩,Z1736,Z2991,Z4587⟩,⟨⟨Z928,(R (R Z6868 u64 64) u108 108),Z928,Z928⟩,(R u103 Z2022 103),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z4852 u72 72) u96 96)⟩,⟨⟨Z1161,(R (R (R Z7634 u24 24) u88 88) u92 92),Z1161,Z1161⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3713,Z5498⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5846 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u93 Z1492 93),(R Z2785 u102 102),(R Z4351 u112 112)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z6536,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,(R u103 Z1808 103),Z3042,(R Z4703 u112 112)⟩,⟨⟨Z983,(R Z7008 u64 64),Z983,Z983⟩,(R u109 Z2122 109),Z3393,(R Z4893 u72 72)⟩,⟨⟨(R u93 Z1281 93),(R (R Z7661 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2510 113),Z3824,(R Z5532 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5601 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1355 u92 92),(R (R Z7729 u64 64) u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2556 113),Z3885⟩,⟨⟨(R u14 Z264 14),(R Z6192 u92 92),(R u14 Z264 14),(R u14 Z264 14)⟩,Z1553,(R u120 Z2868 120),Z4464⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6672 u64 64),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1836,(R (R u60 Z3077 60) u64 64),(R Z4807 u72 72)⟩,⟨⟨Z1031,(R Z7361 u64 64),Z1031,Z1031⟩,Z2198,Z3531,Z5381⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5658 u96 96) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1406,(R Z7797 u108 108),Z1406,Z1406⟩,(R u113 Z2612 113),(R Z4023 u72 72)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z6404 u24 24) u88 88),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2942,(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z883,Z6839,Z883,Z883⟩,(R u38 Z1936 38),Z3207,(R Z4832 u72 72)⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z7571 u24 24) u88 88) u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u60 Z2254 60),Z3619,Z5453⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5737 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1472 29),(R u113 Z2708 113),Z4288⟩,⟨⟨(R Z483 u12 12),(R (R Z6480 u24 24) u88 88),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1758,(R Z2995 u124 124),Z4652⟩,⟨⟨Z934,Z6909,Z934,Z934⟩,(R (R u103 Z2028 103) u111 111),Z3323,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨Z1190,(R (R (R Z7638 u24 24) u88 88) u92 92),Z1190,Z1190⟩,(R u45 Z2385 45),Z3735,Z5509⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5868 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u93 (R Z1499 u77 77) 93),(R (R Z2808 u39 39) u56 56),(R Z4380 u96 96)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6564,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1819,(R Z3047 u124 124),Z4732⟩,⟨⟨Z988,(R (R Z7110 u24 24) u88 88),Z988,Z988⟩,Z2151,Z3418,Z5315⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2514 113),Z3860,Z5550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5607 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1359 u92 92),(R Z7740 u64 64),(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2575,(R Z3992 u72 72)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6224,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u29 Z1564 29),(R u120 Z2878 120),Z4491⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z6729,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,Z1848,(R u109 (R u93 Z3147 93) 109),(R Z4813 u72 72)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z7489 u24 24) u88 88),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,Z2235,Z3572,Z5424⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5692,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1412,(R (R Z7822 u64 64) u108 108),Z1412,Z1412⟩,(R u113 Z2617 113),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z366,(R Z6424 u108 108),Z366,Z366⟩,(R u49 (R u1 Z1675 1) 49),(R u60 Z2959 60),(R Z4548 u96 96)⟩,⟨⟨Z908,(R Z6847 u64 64),Z908,Z908⟩,(R (R u38 Z1946 38) u46 46),(R Z3233 u64 64),(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z1140,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1140,Z1140⟩,(R u45 Z2304 45),Z3641,(R (R Z5459 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5745 u96 96) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1477 29),(R u38 Z2754 38),Z4306⟩,⟨⟨(R u76 Z499 76),(R Z6496 u92 92),(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1763 u102 102),Z2999,Z4672⟩,⟨⟨Z959,(R (R (R Z6971 u24 24) u88 88) u92 92),Z959,Z959⟩,(R u38 Z2045 38),Z3337,(R Z4866 u72 72)⟩,⟨⟨(R Z1197 u88 88),(R (R Z7643 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3759,(R Z5516 u112 112)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5996,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u29 (R u14 Z1503 14) 29),(R u120 Z2818 120),(R Z4404 u112 112)⟩,⟨⟨(R u76 Z547 76),(R Z6604 u108 108),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1823,Z3051,(R (R Z4788 u72 72) u96 96)⟩,⟨⟨Z993,(R (R Z7157 u64 64) u108 108),Z993,Z993⟩,(R Z2159 u46 46),Z3452,Z5326⟩,⟨⟨Z1309,(R (R (R Z7671 u24 24) u88 88) u108 108),Z1309,Z1309⟩,(R u113 Z2519 113),Z3868,Z5575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1369,(R Z7748 u108 108),Z1369,Z1369⟩,(R u49 Z2588 49),(R Z4000 u72 72)⟩,⟨⟨(R Z323 u39 39),(R Z6252 u92 92),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 (R u79 Z1591 79) 93),(R u120 (R Z2888 u88 88) 120),Z4507⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z6806 u24 24) u88 88),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,Z1860,(R (R Z3181 u46 46) u64 64),(R Z4819 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R Z2240 u108 108) u111 111),Z3594,Z5433⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5701 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u60 Z1420 60),(R Z2651 u56 56),(R Z4046 u72 72)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z6451 u24 24) u88 88) u92 92),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u113 (R u65 Z1701 65) 113),Z2979,Z4568⟩,⟨⟨Z923,(R Z6855 u64 64),Z923,Z923⟩,(R u103 Z2010 103),(R Z3260 u111 111),(R (R Z4844 u72 72) u112 112)⟩,⟨⟨(R Z1145 u88 88),(R Z7605 u108 108),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2316 109),Z3649,Z5492⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5777,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1486 93),(R u120 Z2771 120),Z4320⟩,⟨⟨Z512,(R Z6512 u92 92),Z512,Z512⟩,Z1789,Z3018,Z4688⟩,⟨⟨Z970,(R (R (R Z6981 u24 24) u64 64) u88 88),Z970,Z970⟩,(R u109 Z2110 109),Z3357,(R Z4887 u72 72)⟩,⟨⟨Z1254,(R (R Z7652 u24 24) u88 88),Z1254,Z1254⟩,(R u113 Z2506 113),Z3764,Z5522⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6052,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1507 29),(R u120 Z2822 120),(R Z4426 u96 96)⟩,⟨⟨Z554,Z6624,Z554,Z554⟩,Z1828,(R u60 Z3060 60),(R (R Z4794 u72 72) u112 112)⟩,⟨⟨Z1003,(R (R Z7241 u92 92) u108 108),Z1003,Z1003⟩,(R Z2183 u108 108),Z3458,(R Z5347 u112 112)⟩,⟨⟨Z1323,(R (R Z7696 u64 64) u92 92),Z1323,Z1323⟩,(R u49 Z2532 49),Z3876,Z5586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5593 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1352,(R (R (R Z7717 u64 64) u92 92) u108 108),Z1352,Z1352⟩,(R u113 Z2553 113),Z3881⟩,⟨⟨(R u14 Z261 14),Z6172,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u93 Z1533 93),Z2831,(R Z4452 u112 112)⟩,⟨⟨(R u76 Z593 76),(R Z6648 u108 108),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1833,(R u60 Z3068 60),(R (R Z4802 u72 72) u96 96)⟩,⟨⟨Z1018,(R (R (R Z7332 u24 24) u88 88) u92 92),Z1018,Z1018⟩,(R Z2188 u108 108),Z3505,Z5375⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5653 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1383,(R Z7776 u108 108),Z1383,Z1383⟩,(R u113 Z2603 113),(R Z4011 u72 72)⟩,⟨⟨(R u103 Z342 103),(R Z6360 u92 92),(R u103 Z342 103),(R u103 Z342 103)⟩,(R (R Z1627 u16 16) u24 24),(R u113 Z2928 113),(R Z4528 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6823 u24 24) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1870 u108 108),Z3199,(R (R Z4827 u72 72) u96 96)⟩,⟨⟨Z1095,(R (R (R Z7567 u24 24) u88 88) u92 92),Z1095,Z1095⟩,(R u60 Z2248 60),Z3616,Z5447⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5716 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u60 Z1431 60),(R u120 Z2673 120),Z4262⟩,⟨⟨Z459,(R (R (R Z6468 u24 24) u88 88) u108 108),Z459,Z459⟩,Z1752,Z2992,Z4588⟩,⟨⟨Z929,(R Z6873 u64 64),Z929,Z929⟩,(R (R u103 Z2024 103) u111 111),Z3318,(R (R Z4853 u72 72) u96 96)⟩,⟨⟨Z1167,(R (R (R Z7635 u24 24) u88 88) u92 92),Z1167,Z1167⟩,(R u109 Z2361 109),Z3715,(R Z5501 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5855 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u93 Z1493 93),Z2787,Z4362⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6540,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u103 Z1809 103),Z3043,(R Z4704 u112 112)⟩,⟨⟨Z984,(R Z7009 u108 108),Z984,Z984⟩,(R u109 Z2128 109),Z3395,(R (R Z4896 u72 72) u112 112)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7664 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2511 113),Z3825,(R (R Z5537 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5602 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1356 u92 92),Z7733,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2557 113),Z3886⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z6196,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,(R u29 Z1554 29),(R u120 Z2871 120),Z4467⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z6680,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,Z1837,(R u45 (R u29 Z3115 29) 45),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z7370 u108 108),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,Z2199,Z3536,(R Z5411 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5662 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1407 u92 92),(R Z7801 u108 108),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2614 113),(R Z4024 u72 72)⟩,⟨⟨Z354,(R Z6408 u92 92),Z354,Z354⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2946,(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z894,Z6840,Z894,Z894⟩,(R u38 Z1937 38),Z3208,(R (R Z4833 u72 72) u112 112)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7572 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u60 Z2256 60),Z3620,(R Z5454 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5738 u96 96) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1473 29),(R u113 Z2720 113),Z4292⟩,⟨⟨(R u76 Z488 76),(R (R Z6484 u24 24) u88 88),(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1759 u102 102),(R Z2996 u124 124),(R Z4656 u112 112)⟩,⟨⟨Z936,(R (R Z6920 u24 24) u88 88),Z936,Z936⟩,(R (R u103 Z2029 103) u111 111),Z3326,(R Z4861 u72 72)⟩,⟨⟨Z1193,(R (R (R Z7640 u24 24) u88 88) u92 92),Z1193,Z1193⟩,(R u45 Z2394 45),Z3741,(R Z5510 u96 96)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5984 u24 24) u88 88),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1500,(R u120 Z2815 120),Z4395⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6572,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1820,(R Z3048 u124 124),(R Z4784 u72 72)⟩,⟨⟨Z989,(R (R (R Z7111 u24 24) u88 88) u108 108),Z989,Z989⟩,Z2152,Z3424,(R Z5316 u96 96)⟩,⟨⟨(R u93 Z1299 93),(R (R (R Z7668 u24 24) u88 88) u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2515 113),Z3861,(R Z5567 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5610,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,(R Z7741 u108 108),Z1360,Z1360⟩,(R u49 Z2576 49),(R Z3996 u72 72)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z6228,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,(R u29 Z1566 29),(R u120 Z2880 120),Z4492⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z6736 u24 24) u88 88),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1854,(R u109 (R u93 Z3150 93) 109),(R Z4814 u72 72)⟩,⟨⟨Z1042,(R (R (R Z7501 u24 24) u88 88) u92 92),Z1042,Z1042⟩,(R (R Z2236 u108 108) u111 111),Z3575,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1414,(R (R Z7829 u64 64) u108 108),Z1414,Z1414⟩,Z2626,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z6432,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u49 (R u1 Z1678 1) 49),(R u60 Z2962 60),(R Z4551 u96 96)⟩,⟨⟨Z920,Z6848,Z920,Z920⟩,(R (R u38 Z1949 38) u46 46),(R Z3234 u64 64),(R Z4839 u72 72)⟩,⟨⟨(R Z1142 u88 88),(R (R Z7587 u64 64) u92 92),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R u45 (R Z2312 u13 13) 45) u46 46),Z3642,(R Z5462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5746 u96 96) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 (R Z1483 u13 13) 29),(R u120 Z2762 120),Z4310⟩,⟨⟨(R u76 Z500 76),(R Z6500 u92 92),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1765,(R u60 Z3005 60),(R Z4675 u112 112)⟩,⟨⟨Z960,(R (R Z6974 u24 24) u88 88),Z960,Z960⟩,Z2048,Z3339,(R Z4867 u72 72)⟩,⟨⟨(R Z1198 u88 88),(R (R Z7644 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3761,Z5519⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z6004 u108 108),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u29 Z1504 29),(R u120 (R u103 Z2819 103) 120),Z4416⟩,⟨⟨(R u76 Z548 76),Z6608,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1825,(R u60 Z3054 60),(R Z4789 u72 72)⟩,⟨⟨Z997,(R (R Z7230 u24 24) u88 88),Z997,Z997⟩,(R Z2162 u46 46),Z3454,Z5330⟩,⟨⟨Z1310,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),Z1310,Z1310⟩,(R u113 Z2521 113),Z3873,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5633 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1370,(R (R Z7753 u64 64) u108 108),Z1370,Z1370⟩,(R u49 Z2589 49),(R Z4002 u72 72)⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z6260,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,(R u93 Z1592 93),(R u120 (R Z2889 u88 88) 120),Z4508⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6817 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1865 u108 108),(R (R Z3182 u46 46) u64 64),(R Z4820 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7506 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z2241 u111 111),Z3595,Z5436⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5710 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u60 Z1422 60),(R u120 Z2660 120),(R Z4047 u72 72)⟩,⟨⟨Z406,(R (R (R Z6452 u24 24) u88 88) u92 92),Z406,Z406⟩,(R u113 (R u65 Z1704 65) 113),Z2982,(R Z4572 u112 112)⟩,⟨⟨Z924,(R Z6856 u108 108),Z924,Z924⟩,(R u103 Z2013 103),(R Z3261 u111 111),(R Z4847 u72 72)⟩,⟨⟨Z1146,(R (R Z7617 u64 64) u108 108),Z1146,Z1146⟩,(R u109 Z2322 109),Z3651,Z5493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5788,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1488 93),(R u120 Z2773 120),Z4322⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z6524 u92 92),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1791 u39 39),Z3037,Z4691⟩,⟨⟨Z971,(R (R Z6991 u64 64) u92 92),Z971,Z971⟩,(R u109 Z2115 109),Z3359,(R Z4888 u72 72)⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2507 113),Z3765,Z5526⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z6056 u24 24) u88 88),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 (R u14 Z1508 14) 29),(R u120 (R u103 Z2823 103) 120),(R Z4427 u96 96)⟩,⟨⟨(R u79 Z555 79),(R Z6628 u64 64),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1829,(R u60 Z3061 60),(R Z4798 u72 72)⟩,⟨⟨Z1004,(R Z7256 u64 64),Z1004,Z1004⟩,(R Z2184 u108 108),Z3488,(R Z5358 u112 112)⟩,⟨⟨Z1327,(R (R Z7704 u64 64) u92 92),Z1327,Z1327⟩,(R u113 Z2549 113),Z3877,(R Z5587 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17007 ok17007)
