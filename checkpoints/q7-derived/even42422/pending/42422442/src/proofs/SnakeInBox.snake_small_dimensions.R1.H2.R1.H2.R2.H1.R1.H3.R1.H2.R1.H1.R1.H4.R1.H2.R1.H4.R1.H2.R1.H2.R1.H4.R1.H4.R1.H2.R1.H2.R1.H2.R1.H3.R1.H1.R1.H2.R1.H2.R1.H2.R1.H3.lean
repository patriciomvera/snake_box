import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 57349) (lf 57349)) (node (lf 1269899) (lf 95667175669776) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 891797947497889800) (lf 2056383) (lf 2056383)) (node (lf 696349) (lf 792708304966385672) (lf 696349) (lf 696349))) (node (node (lf 9731907719) (lf 3293509) (lf 9731907719) (lf 9731907719)) (node (lf 7046897713) (lf 6641602571436743295004) (lf 7046897713) (lf 7046897713)) (node (lf 11953868503918561476612) (lf 1130500273425743892) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 135249863294996) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 918841536031588368) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062963875027697860) (lf 1130512369261789222) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911023) (lf 15838576696) (lf 16040911023) (lf 16040911023))) (node (node (lf 6641530511650192507012) (lf 954863182198366262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 8265006136212335362102) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098997070630109380) (lf 1130534361642156102) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 134706483601589) (lf 8560081975002093977638) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1204363) (lf 3473693) (lf 1204363) (lf 1204363)) (node (lf 999886538786652302) (lf 6715317487938654404632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 1153006725885853704) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062288) (lf 666609714423037964) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 24740152582149) (lf 3293529) (lf 24740152582149) (lf 24740152582149)) (node (lf 8633859947400709554314) (lf 7822230220953321111580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1468229558381068294) (lf 1130534358420930582) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15503777959) (lf 108861718052886) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605750792) (lf 711654507528044572) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288719377) (lf 8265060173910305767468) (lf 3288719377) (lf 3288719377)) (node (lf 1071978771065159822) (lf 936845489918836784) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 70926084186193) (lf 135253889826896) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 118207768879251) (lf 14228414548) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1130538760896692312) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 9445795906519405789222) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 7084333434206809341976) (lf 125906229436549) (lf 125906229436549)) (node (lf 516127) (lf 891797947766325260) (lf 516127) (lf 516127)) (node (lf 1876131) (lf 9445480640251838119948) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 112160655638556) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638077639) (lf 14496784472) (lf 15638077639) (lf 15638077639)) (node (lf 9224444023324234301610) (lf 107763145932836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936845489248239752) (lf 918841536971112478) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524526737) (lf 7822284274044454305838) (lf 97318524526737) (lf 97318524526737)) (node (lf 1974481) (lf 138002668585016) (lf 1974481) (lf 1974481)) (node (lf 141303419363505) (lf 140753863966836) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7896026205551489900690) (lf 16107724912) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505322663) (lf 8855446073854818779212) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549291054346960920) (lf 78074452492296) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 140753864818904) (lf 8781587024572645507120) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 4765048839) (lf 4765048839)) (node (lf 3825524773) (lf 8265006119719660945432) (lf 3825524773) (lf 3825524773)) (node (lf 141300197744817) (lf 1130494775464869902) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 135249460641806) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060967) (lf 7527091324072197799966) (lf 61026184060967) (lf 61026184060967)) (node (lf 972891882010476680) (lf 90170355810340) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1080994218402152620) (lf 130853024677926) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321931657363) (lf 11544059948) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 8855256909476329340980) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130522266879852612) (lf 14430134419) (lf 14430134419)) (node (lf 9445818463007429755056) (lf 1044925280483213348) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10330573011789929414664) (lf 7822122127965194256400) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825639449) (lf 698139315229851656) (lf 3825639449) (lf 3825639449)) (node (lf 15101272217) (lf 140746616209416) (lf 15101272217) (lf 15101272217)) (node (lf 141303419248833) (lf 8707908145663846449220) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 155655) (lf 3244303) (lf 155655) (lf 155655)) (node (lf 86321998758028) (lf 7527091316375616405520) (lf 86321998758028) (lf 86321998758028)) (node (lf 1400987) (lf 972862740790706184) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 9445525674049088651272) (lf 15101321375) (lf 15101321375))) (node (node (lf 10268778629) (lf 3260743) (lf 10268778629) (lf 10268778629)) (node (lf 10920940896786848202788) (lf 8264916049926136627228) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14295867589) (lf 1130522263658627092) (lf 14295867589) (lf 14295867589)) (node (lf 7986798663) (lf 747678905762365460) (lf 7986798663) (lf 7986798663))) (node (node (lf 9346855575561) (lf 9664225296) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 95669054717996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062963875027648652) (lf 1044926383417786406) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 70926084202605) (lf 108864805060676) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957683957892) (lf 13087719478) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 8265060179407863906358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070629994644) (lf 1130531063778312272) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1103514964915290292) (lf 9445525690541763067942) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 698139315498287116) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 96766418878476) (lf 843877) (lf 843877))) (node (node (lf 24740957888517) (lf 3490145) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055082509) (lf 98966515908636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1892551) (lf 11141341222) (lf 1892551) (lf 1892551)) (node (lf 16175145191) (lf 140747555733526) (lf 16175145191) (lf 16175145191))) (node (node (lf 114908697059469) (lf 864780749122306076) (lf 114908697059469) (lf 114908697059469)) (node (lf 62125695688721) (lf 8265096202707324796972) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 1130531061630828592) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926083956785) (lf 135254426697816) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 100615582834823) (lf 1008923970718318659) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633258007) (lf 116561118134336) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 1071984265065775208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001705) (lf 972874282441310256) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 7084360455804573614104) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292335) (lf 972862741059141644) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 1098955282677432332) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 8855401011470265925660) (lf 130304007577741) (lf 130304007577741)) (node (lf 15637995657) (lf 15838961772) (lf 15637995657) (lf 15637995657)) (node (lf 13429734148749317144620) (lf 127554355527716) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013707411) (lf 10603749406) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849681) (lf 7822338317239982850094) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948497) (lf 138004279394360) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347153) (lf 7969741127546529169444) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253401) (lf 6641512492847125954576) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161174) (lf 117661971955796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311441764505) (lf 81372987424776) (lf 119311441764505) (lf 119311441764505)) (node (lf 1720445434319454270) (lf 8707908134668730171440) (lf 1720445434319454270) (lf 1720445434319454270)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 3288653833) (lf 7896161310237346398232) (lf 3288653833) (lf 3288653833)) (node (lf 140750441922748) (lf 882790748645785614) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 792711603501269006) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956875) (lf 3359103) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169894) (lf 105563719991326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044953874766004360) (lf 1130512369127571492) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1080994217999302828) (lf 114361021104176) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108525670547) (lf 11678277678) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 112162266251316) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 1130533261996294212) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 8560181053094384680996) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 86871082516496) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 10402988040) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 7969732104954111623176) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 8781695128555888640080) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 105562780467216) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 1062934733338279944) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1062924286098341896) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3211601) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 7527055294175667142684) (lf 3154485291) (lf 3154485291)) (node (lf 14295801989) (lf 1071941933398343700) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 882786895388934164) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898505) (lf 819744752580083736) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 98967589650476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040681671) (lf 1071947981182058534) (lf 16040681671) (lf 16040681671)) (node (lf 62129856913489) (lf 140750642741316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650343447) (lf 13087801408) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 116560447045686) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 1130534362313244752) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798647) (lf 1062940778772758566) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 86871619387416) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 747682759690207244) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 127552744914956) (lf 876647) (lf 876647))) (node (node (lf 86321394720907) (lf 3195235) (lf 86321394720907) (lf 86321394720907)) (node (lf 90671650296583557193433100) (lf 8264961085922410414108) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 1269816) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 7305703369191469744150) (lf 16175145189) (lf 16175145189))) (node (node (lf 114908697043081) (lf 954870333855924252) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416605713) (lf 123156845821996) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513271053890756684) (lf 1130534360165761072) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192107241) (lf 135255500439656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 8855446067257749012544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1071986464089030764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985305) (lf 1098975073886732336) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360903) (lf 7084369463003828371480) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 1062934733606715404) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 91268994875406) (lf 1990819) (lf 1990819))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 131951865233436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638143173) (lf 16846323828) (lf 15638143173) (lf 15638143173)) (node (lf 132507057873101) (lf 135250937036836) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 7896161322331974303790) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085556881) (lf 138005084799032) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419314353) (lf 9445480653445977653284) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 31337759301641) (lf 8855121781696298680336) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 8855446079352376918102) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384921) (lf 91268592222216) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 9445831940813982957616) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 11208417415) (lf 11208417415)) (node (lf 7046750217) (lf 8855401009271242670104) (lf 7046750217) (lf 7046750217)) (node (lf 565315) (lf 1044920335231418382) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1044913185855307790) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 112160789856286) (lf 97318524510351) (lf 97318524510351)) (node (lf 1925323) (lf 1071946881670430756) (lf 1925323) (lf 1925323)) (node (lf 7449927727) (lf 130853695766576) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525703317) (lf 864790095440904244) (lf 117108525703317) (lf 117108525703317)) (node (lf 8929043885775664726162) (lf 116560312827956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 1130538759554515012) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056519836713138) (lf 8707908128071660404772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972861642219094152) (lf 7527046280379342618640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 747682759421771784) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 9445471630853560107016) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 1138823) (lf 1138823)) (node (lf 157234323775502) (lf 117657408552976) (lf 157234323775502) (lf 157234323775502)) (node (lf 4094074925) (lf 1098963530357309448) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 8560262102494514708488) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476787339) (lf 3490135) (lf 11476787339) (lf 11476787339)) (node (lf 11611234443) (lf 95667980976156) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 137998776074262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 90170020102166) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398541) (lf 1008913529116033048) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040648847) (lf 138000520904752) (lf 16040648847) (lf 16040648847)) (node (lf 62129856716849) (lf 140750776959046) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447049751) (lf 13691543628) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098981675319574676) (lf 123157516910646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1540295949585793046) (lf 1130533263338471512) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16577880247) (lf 9445669805729839185958) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483200005) (lf 3408169) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404677) (lf 7527046284777389129752) (lf 55528357404677) (lf 55528357404677)) (node (lf 4228309023) (lf 85221546852364) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 6493992581253686394892) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3260777) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307602444) (lf 8265006121918684200988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564253893) (lf 13288824902) (lf 14564253893) (lf 14564253893)) (node (lf 16040960235) (lf 9445795897723312766998) (lf 16040960235) (lf 16040960235))) (node (node (lf 936828446616682632) (lf 13087506460) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7583834161) (lf 8264961095818015064110) (lf 7583834161) (lf 7583834161)) (node (lf 15101206733) (lf 107762541953080) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363561) (lf 140753327095916) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 8855392030659290234956) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 1108016360619688046) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753999134952) (lf 9076689893756261417008) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583015338118) (lf 8264961083723387158552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806492703664705601592) (lf 1098963530625744908) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315726437) (lf 118756785979406) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980775231620) (lf 3309941) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 8264925058224903012382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335753) (lf 17181925504) (lf 14564335753) (lf 14564335753)) (node (lf 132507057823917) (lf 114360350015526) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190542357) (lf 918828892922937388) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 123156980039726) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430150867) (lf 891820488761327684) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107210014896) (lf 9445525689442251440164) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 48929945329673) (lf 6641530507245635469328) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 698134917183275016) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 118756383326216) (lf 14564368537) (lf 14564368537)) (node (lf 70926084087873) (lf 1062977062656868408) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 3825508361) (lf 131951596797976) (lf 3825508361) (lf 3825508361)) (node (lf 1663171) (lf 1130534357884059662) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 96766955749396) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480971) (lf 878285499884830736) (lf 10671480971) (lf 10671480971)) (node (lf 105015240155279) (lf 8855446048566051340318) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 91269867438118) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 13288128568) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864371) (lf 123157382692916) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 1044943975603830854) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724904574675183108148) (lf 9445795905419894161444) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118757524668552) (lf 7084333429808762830864) (lf 118757524668552) (lf 118757524668552)) (node (lf 2056381) (lf 85221278416904) (lf 2056381) (lf 2056381)) (node (lf 794709) (lf 8560036922513145774088) (lf 794709) (lf 794709)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 90117) (lf 90117)) (node (lf 1286173) (lf 6715425569931664982032) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 1130512367248523272) (lf 1466539) (lf 1466539)) (node (lf 630813) (lf 7969786148149640167432) (lf 630813) (lf 630813))) (node (node (lf 10268778631) (lf 3162439) (lf 10268778631) (lf 10268778631)) (node (lf 7046832137) (lf 6715389547731715719196) (lf 7046832137) (lf 7046832137)) (node (lf 11953940561512599404548) (lf 85222083723284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 140747421515796) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745353871) (lf 963877532305375248) (lf 11745353871) (lf 11745353871)) (node (lf 105015105872015) (lf 7527055302971760164908) (lf 105015105872015) (lf 105015105872015)) (node (lf 936861435992506508) (lf 936839992360697894) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1080995317913796782) (lf 15972810808) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822122132367603810436) (lf 1080963977066709046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864341) (lf 105565330604086) (lf 64325255864341) (lf 64325255864341)) (node (lf 972894631594852500) (lf 1130537660177088582) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443547861) (lf 8707655927592038826022) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335435) (lf 3490077) (lf 1335435) (lf 1335435)) (node (lf 999903581552459926) (lf 8264843990133075312664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559197) (lf 1153059502443986952) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668568) (lf 8559955859918876213260) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 7896017197248293535772) (lf 1417261) (lf 1417261)) (node (lf 12027736550504384708614) (lf 1130537656955863062) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 118757322850326) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389090457605734408) (lf 783715955829489692) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7583703087) (lf 8855355984270085161004) (lf 7583703087) (lf 7583703087)) (node (lf 1071978771065127054) (lf 1130517867491098672) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129722499121) (lf 140751448047696) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87421443301511) (lf 14227767363) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772698647) (lf 7896161332227578953792) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 1153059507812696152) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001717) (lf 882802288551723056) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11074084997) (lf 3440941) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 7895990173451506008088) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575607) (lf 1130512367516958732) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 792710503989641228) (lf 1925351) (lf 1925351))) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 7896161312436369653788) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027382921) (lf 16846094424) (lf 14027382921) (lf 14027382921)) (node (lf 1941613) (lf 108862657576996) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 954849988058832926) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 8265006131814288850990) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712273) (lf 118757658394680) (lf 1712273) (lf 1712273)) (node (lf 141303419347177) (lf 140753998184566) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026202252887867526) (lf 5756068777307456864272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 123158993305676) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 6051171642093026263048) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 9445669811227397324848) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 9597689991) (lf 9597689991)) (node (lf 2617548809) (lf 105563317338136) (lf 2617548809) (lf 2617548809)) (node (lf 141300197728433) (lf 792718756098211854) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693605) (lf 140747018862606) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060943) (lf 8264961087021922041886) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476048404616) (lf 137999715598372) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8855504637150434525356) (lf 135251071254566) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190675) (lf 11543273516) (lf 99516071190675) (lf 99516071190675)) (node (lf 7717969971) (lf 100067638165556) (lf 7717969971) (lf 7717969971)) (node (lf 16309182611) (lf 1044942876092203076) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 1062939679261130788) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988180) (lf 8855139796094808195088) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 1130484879457419272) (lf 4362543129) (lf 4362543129)) (node (lf 1777817) (lf 6125057697579801018376) (lf 1777817) (lf 1777817)) (node (lf 141303352131776) (lf 9445795923012080205892) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 286727) (lf 3375377) (lf 286727) (lf 286727)) (node (lf 103364630364308) (lf 100065222246416) (lf 103364630364308) (lf 103364630364308)) (node (lf 2056363) (lf 1130522262853320712) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 882780298319167496) (lf 1827031) (lf 1827031))) (node (node (lf 10268844169) (lf 3293511) (lf 10268844169) (lf 10268844169)) (node (lf 10920940892388130586632) (lf 8855211860285916020764) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 15369609413) (lf 1044920335634071572) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 792714902036152340) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854093) (lf 13087408144) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651750) (lf 7527082324569524437036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1130531060959739942) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946257) (lf 114362363281476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957885309060) (lf 1080969474624847936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 8855355989767643299894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1062963871671484496) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 882796790993584166) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 7895918115857467949080) (lf 319523) (lf 319523)) (node (lf 864795044384964764) (lf 1130484879725854732) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 876645) (lf 9395699724) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 7084369465202851627036) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630343) (lf 16845684774) (lf 1630343) (lf 1630343)) (node (lf 16175145191) (lf 6494001593950499291158) (lf 16175145191) (lf 16175145191))) (node (node (lf 97316511015049) (lf 918823944650850332) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477613) (lf 116559775957036) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395921) (lf 1062946279485440048) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279995991999184944) (lf 140751984918616) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 118207768879239) (lf 1080981571400237142) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633159703) (lf 8265105220901695832128) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1130537662458789992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249001689) (lf 1044931877552980016) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 7822230218754297856024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 1130522263121756172) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 9445777877827245113356) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884133) (lf 117658213859356) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564335813) (lf 16846258284) (lf 14564335813) (lf 14564335813)) (node (lf 110016382146554406048989228) (lf 129753378816036) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 13087522846) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 7896125293534955274286) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206733) (lf 138004547862584) (lf 15101206733) (lf 15101206733)) (node (lf 141303419347121) (lf 8560036937906308562980) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13745439023113) (lf 6715299469142098378768) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986125593821334) (lf 8855446078252865290324) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272279) (lf 6493920521460625080328) (lf 15101272279) (lf 15101272279)) (node (lf 210015311806526) (lf 8781695110963702595632) (lf 210015311806526) (lf 210015311806526)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 7046832167) (lf 8855392002071987912728) (lf 7046832167) (lf 7046832167)) (node (lf 1153027620231151792) (lf 1130511268139532302) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443580645) (lf 9445525677347623534606) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 7822338308443889827870) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679563) (lf 1044925283906158628) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 118759067680816) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 11677491246) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 7896161325630509187124) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1071964473856475204) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 8707755005684329529380) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307280507029) (lf 6420241635954756255760) (lf 119307280507029) (lf 119307280507029)) (node (lf 516147) (lf 16845438984) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 8560027915313891016712) (lf 1826971) (lf 1826971)) (node (lf 3227907) (lf 9445777915210640457808) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (node (lf 1288063580368977934) (lf 8855355968876922372112) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362575925) (lf 1130533257969762312) (lf 4362575925) (lf 4362575925)) (node (lf 6510288977) (lf 1071931485487300616) (lf 6510288977) (lf 6510288977))) (node (node (lf 9597722763) (lf 3244369) (lf 9597722763) (lf 9597722763)) (node (lf 7181017131) (lf 7822203199355556839452) (lf 7181017131) (lf 7181017131)) (node (lf 15369543813) (lf 1130534358286712852) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 891794094777892884) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398543) (lf 864780748853870616) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959233624260750) (lf 8264961094718503436332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13624729743) (lf 1130534359494672422) (lf 13624729743) (lf 13624729743)) (node (lf 62129856913457) (lf 114362497499206) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47830836387863) (lf 954875284275494988) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 8265105215404137693238) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130537660848177232) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 1071947978161717286) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 6641602569237720039448) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 1130494775330652172) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 129751768203276) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3178857) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 100066027552796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 2056248) (lf 14430036103) (lf 14430036103)) (node (lf 1908965) (lf 7969786155846221561878) (lf 1908965) (lf 1908965))) (node (node (lf 114910844559501) (lf 1080971123422527516) (lf 114910844559501) (lf 114910844559501)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271052884082704) (lf 1130537658700693552) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 141303419363565) (lf 140753058660456) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782145171) (lf 14362894422) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 123158187999296) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 1130534364192292972) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 1107982273275691056) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 7527091320773662916632) (lf 127005875364007) (lf 127005875364007)) (node (lf 70922862534705) (lf 1130533258238197772) (lf 70922862534705) (lf 70922862534705)) (node (lf 1597603) (lf 96766553096206) (lf 1597603) (lf 1597603))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 8264916051025648255006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564237449) (lf 16510050422) (lf 14564237449) (lf 14564237449)) (node (lf 132507057873069) (lf 140748495257636) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 116559910174766) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132505178579089) (lf 138005219033144) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 792723698129174564) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 48929945346057) (lf 83572547584016) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655861) (lf 123159664394326) (lf 3825655861) (lf 3825655861)) (node (lf 15101272277) (lf 96766150443016) (lf 15101272277) (lf 15101272277)) (node (lf 8657969249) (lf 1062957271447273528) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 13355901063) (lf 13355901063)) (node (lf 3825606693) (lf 117657945423896) (lf 3825606693) (lf 3825606693)) (node (lf 581699) (lf 1130531059349127182) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1098956382189060110) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671497359) (lf 3506559) (lf 10671497359) (lf 10671497359)) (node (lf 105015240155303) (lf 116558836432926) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663115) (lf 1153059504323035172) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 135251742343216) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516071190661) (lf 954862087988478004) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 8265105214304626065460) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 1153059506470518852) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 8781695104366632828964) (lf 2007157) (lf 2007157))) (node (node (lf 118757524684948) (lf 8264916043329066860560) (lf 118757524684948) (lf 118757524684948)) (node (lf 1548467) (lf 1130494775062216712) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 6494001586253917896712) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 9445795942803289505896) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 1204359) (lf 1204359)) (node (lf 1288063580368977934) (lf 8855446040869469945872) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4094074909) (lf 1130537656016338952) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 8707908112678497615880) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13624270987) (lf 3539287) (lf 13624270987) (lf 13624270987)) (node (lf 15772000427) (lf 6715425576528734748700) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 1130511268676403222) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 91269531746326) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 10939990040) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189365777) (lf 8855301941074556616748) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978771065159878) (lf 882802294390292528) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 70926084186217) (lf 118761215164496) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 84023517546404981246148614) (lf 13690830915) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098977826827436180) (lf 131953610063926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 1071975468972752984) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 8560262118987189125158) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 8264916047727113371672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 137998104985612) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 738667308461096972) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292645) (lf 8855301932278463594524) (lf 97318390292645) (lf 97318390292645)) (node (lf 15637995717) (lf 16845946950) (lf 15637995717) (lf 15637995717)) (node (lf 15906726091) (lf 91270471270436) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638247921714299016) (lf 774708756708950046) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7583703057) (lf 8855256906177794457646) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 138001863180344) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 135255903092846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145159) (lf 16107044899) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418983) (lf 116561923440716) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332377) (lf 1153059509691744372) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753999134936) (lf 7969930285327948841008) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 100065759117336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806492703664705601584) (lf 1153006726154289164) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852597349) (lf 127552879132686) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980976582788) (lf 3252619) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488437388) (lf 95668115193886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077577) (lf 747687708499165220) (lf 15638077577) (lf 15638077577)) (node (lf 132507057627309) (lf 118758396592166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801155093) (lf 918841537910636588) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564880016) (lf 131953073193006) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16309199059) (lf 1130512371275055172) (lf 16309199059) (lf 16309199059)) (node (lf 8892402629997261095088) (lf 882795691481956388) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 48932092846101) (lf 6715317483540607893520) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655833) (lf 1130480481410842632) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 127552476479496) (lf 14564368537) (lf 14564368537)) (node (lf 17248952545) (lf 1071984262045827128) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1677860873) (lf 3195205) (lf 1677860873) (lf 1677860873)) (node (lf 7046897701) (lf 7526983236581629083676) (lf 7046897701) (lf 7046897701)) (node (lf 1728707) (lf 10403086356) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9932570644) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222795) (lf 878288798419763216) (lf 11745222795) (lf 11745222795)) (node (lf 131404458762415) (lf 123155906297886) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162573) (lf 137999849816102) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 13959299128) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140480991253) (lf 131953475846196) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 1130531063107223622) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675403389523623988) (lf 9445831934216913190948) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1286299) (lf 7527055287578597376016) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 137997836550152) (lf 1564851) (lf 1564851)) (node (lf 794701) (lf 8707610875103090622472) (lf 794701) (lf 794701)) (lf 3178761))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (node (lf 1279055281468375052) (lf 98965710602256) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1466523) (lf 936833943771676680) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 8560081958509419560968) (lf 15101321431) (lf 15101321431))) (node (node (lf 84122371432581) (lf 3211591) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046897673) (lf 7527046286976412385308) (lf 7046897673) (lf 7046897673)) (node (lf 11953940565910645915652) (lf 137998641856532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986864231) (lf 9002749779680795328532) (lf 7986864231) (lf 7986864231))) (node (node (lf 6420178585566483398790) (lf 1008913528579162128) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 8264925065921484406828) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027697804) (lf 1130517866820010022) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1974385) (lf 16509747256) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309074) (lf 12215148598) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64324987297813) (lf 7822338321638029361206) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070630109332) (lf 1130522267685158992) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443547829) (lf 9002803832771928522790) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597579) (lf 3359007) (lf 1597579) (lf 1597579)) (node (lf 999903581552459918) (lf 85772107743256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 698136016963354636) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 90169349013516) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 8264952078723155656732) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736550504384708614) (lf 11007123492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 127553416003606) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 810737553593761820) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622097) (lf 112161729380396) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978770662473870) (lf 1130522265537675312) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 70926084153425) (lf 127557845188696) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100615985504407) (lf 14228676692) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 8265096213702441074752) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 1062977065811017832) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896681) (lf 891809487940681776) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631049378) (lf 95667712540696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575599) (lf 936833944040112140) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 882782497342423052) (lf 1990887) (lf 1990887))) (node (node (lf 112710479126669) (lf 3342701) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 8855392004271011168284) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143175) (lf 15570526312) (lf 15638143175) (lf 15638143175)) (node (lf 62129722466349) (lf 114360215797796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675923) (lf 1008893184392585246) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783057) (lf 8855301942174068244526) (lf 106114751783057) (lf 106114751783057)) (node (lf 16175079633) (lf 138003205521464) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856721) (lf 6494001601647080685604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026205551489900678) (lf 5829855753602429288464) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 855784546461073558) (lf 131955086458956) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 639585917635510280) (lf 14564384981) (lf 14564384981)) (node (lf 2056427) (lf 9076770958549554233392) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 10134560903) (lf 10134560903)) (node (lf 7046750245) (lf 7896125281440327368728) (lf 7046750245) (lf 7046750245)) (node (lf 106115624304816) (lf 85221681070094) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564549) (lf 738668407972724750) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874094915720) (lf 882795697320525860) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1080994218401956012) (lf 140748629475366) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117108257235091) (lf 13087637548) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 8265006135112823734324) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 1130531062973005892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 1071946878650089508) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560988168) (lf 85771570872336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516157) (lf 698140414741495816) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 6493992579054663139336) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 9445795924111591833670) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103364630364300) (lf 8265006115321614434320) (lf 103364630364300) (lf 103364630364300)) (node (lf 2056347) (lf 1044920334828765192) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 972852292208754696) (lf 14967038111) (lf 14967038111))) (node (node (lf 684626317392527492) (lf 3342663) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940896786848202760) (lf 94568469331996) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 13758931077) (lf 1130531059751780372) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 7969786154746709934100) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898509) (lf 734172511369134104) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781442908838841073806) (lf 7822230229749414133804) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 1062940781927301158) (lf 14027382927) (lf 14027382927)) (node (lf 62129856946225) (lf 129755526299716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 112162400469046) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 1130533262801600592) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896983) (lf 972868784883171366) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 8264852997332330070040) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 10403020812) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 107761535320076) (lf 942181) (lf 942181))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 7527091322972686172188) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503909063) (lf 11812429872) (lf 15503909063) (lf 15503909063)) (node (lf 1908967) (lf 747680005273993238) (lf 1908967) (lf 1908967))) (node (node (lf 114910844559503) (lf 918841536836894748) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288702993) (lf 117659287601196) (lf 3288702993) (lf 3288702993)) (node (lf 62127843418129) (lf 1130533260654116912) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279995991998988336) (lf 129757942218856) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118209782161559) (lf 14362001443) (lf 118209782161559) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 8855401031261475225664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 1130538761970434152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577798361) (lf 1062946276330897456) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 11074183301) (lf 3440943) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 1044920335097200652) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 9445795892225754628108) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 8855446047466539712540) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077637) (lf 15973179502) (lf 15638077637) (lf 15638077637)) (node (lf 13429734148749316948012) (lf 130852890460196) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 12013723795) (lf 783720904101576748) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 8855355985369596788782) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948557) (lf 130852286480440) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 8707610890496253411364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31337759301653) (lf 7822104113566684741648) (lf 31337759301653) (lf 31337759301653)) (node (lf 1107989974220062870) (lf 123159530176596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777879) (lf 82472499068936) (lf 1777879) (lf 1777879)) (node (lf 210015311740990) (lf 8781713125362212110384) (lf 210015311740990) (lf 210015311740990)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 3825524745) (lf 116558433779736) (lf 3825524745) (lf 3825524745)) (node (lf 140750441922736) (lf 1130512367651176462) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241477) (lf 882783596854050830) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 7896125284738862252062) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 1062939682415673380) (lf 15772262603) (lf 15772262603)) (node (lf 7584210991) (lf 127555160834096) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321931657349) (lf 13087653934) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 8265096207105371308084) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1130534361507938372) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 8560262117887677497380) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280507017) (lf 6641602564839673528336) (lf 119307280507017) (lf 119307280507017)) (node (lf 417835) (lf 738675560167014408) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 8707601867903835865096) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 8781713142954398154832) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 157232243326990) (lf 112159850332176) (lf 157232243326990) (lf 157232243326990)) (node (lf 4362575917) (lf 1071941932593037320) (lf 4362575917) (lf 4362575917)) (node (lf 70925010280529) (lf 1098953083654176776) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11476770955) (lf 3359063) (lf 11476770955) (lf 11476770955)) (node (lf 7181033515) (lf 8264925057125391384604) (lf 7181033515) (lf 7181033515)) (node (lf 125908377247941) (lf 10403102742) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 1044916484390191124) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175837705) (lf 918841536568459288) (lf 26939175837705) (lf 26939175837705)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 16040681615) (lf 1130537658029604902) (lf 16040681615) (lf 16040681615)) (node (lf 70926084202577) (lf 118760544075846) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 47832447000599) (lf 963882483530252364) (lf 47832447000599) (lf 47832447000599)) (node (lf 846776247694688404) (lf 117659958689846) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1540279456911376406) (lf 1044953871208480856) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 13798700558169410289718) (lf 1107976775717552166) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 6715389545532692463640) (lf 1351717) (lf 1351717)) (node (lf 532543) (lf 792718755963994124) (lf 532543) (lf 532543)) (node (lf 942187) (lf 135249326424076) (lf 942187) (lf 942187))) (node (node (lf 112709673787531) (lf 3211625) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421184014633310388236) (lf 7527136358968959959068) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15503777927) (lf 13154607172) (lf 15503777927) (lf 15503777927)) (node (lf 1974505) (lf 9076590800270807924758) (lf 1974505) (lf 1974505))) (node (node (lf 114910844559497) (lf 10940022812) (lf 114910844559497) (lf 114910844559497)) (node (lf 62125695672337) (lf 98967723868206) (lf 62125695672337) (lf 62125695672337)) (node (lf 1513271053890756624) (lf 1130538758212337712) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507192107217) (lf 130857722298476) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985488007) (lf 15033720928) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 131954281152576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 1130537662727225452) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248887001) (lf 1153018270220484656) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 1543577607) (lf 1543577607)) (node (lf 819750800901554310) (lf 7822239225953552613400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806208975238779568176) (lf 1071941932861472780) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 9529917454) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 94568603549726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15637979273) (lf 16846340214) (lf 15637979273) (lf 15637979273)) (node (lf 130307900154029) (lf 96768163708966) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509587) (lf 864785697394393132) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080969475564880044) (lf 117659421818926) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16175079633) (lf 140747891277880) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 7305703376888051138596) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 48932092846103) (lf 6346382602065745772560) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813337) (lf 131955757547606) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622493337) (lf 9127264264) (lf 123709622493337) (lf 123709622493337)) (node (lf 8657969217) (lf 1044949469739221048) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 3288637449) (lf 8855446045267516456984) (lf 3288637449) (lf 3288637449)) (node (lf 1614019) (lf 1130533258372415502) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 82473304375316) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (node (lf 97318524477583) (lf 8265105202209998159902) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 792724804284579878) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 140749300564016) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108257235077) (lf 1008905283517022260) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579237) (lf 8855401024664405458996) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 1130517868967493702) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675403390463279156) (lf 9445777891021384646692) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 972861642219094152) (lf 8855211853688846254096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 792718755695558664) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 747672308692598792) (lf 1663131) (lf 1663131)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 1335431) (lf 1335431)) (node (lf 105014031999119) (lf 123154966773776) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 1107970729612066824) (lf 4094009373) (lf 4094009373)) (node (lf 141302345441489) (lf 9445777875628221857800) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 7084360458003596869660) (lf 11745452171) (lf 11745452171)) (node (lf 1468229559387742274) (lf 1130531059885998102) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16577781959) (lf 96767089967126) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035244958226898321416) (lf 10201096216) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62125695688749) (lf 105564659515436) (lf 62125695688749) (lf 62125695688749)) (node (lf 999913480043151502) (lf 1130511270421233712) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129722695761) (lf 127557308317776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87421443301523) (lf 13691805772) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857884217955877012) (lf 7822338327135587500096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1130534362850115672) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 8707908129171172032550) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 8855211858086892765208) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 882790748511567884) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 8707601870102859120652) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720901) (lf 3178861) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292621) (lf 105563585773596) (lf 97318390292621) (lf 97318390292621)) (node (lf 13356277897) (lf 13959913552) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 96768029491236) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248256140) (lf 878297595452440606) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 62126769446929) (lf 100067235512366) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027432081) (lf 138001997414456) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074417) (lf 140753461313646) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6715326495144419672198) (lf 16107462768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 8265105227498765598796) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549287205854937112) (lf 5460866824533992112136) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 135256306680024) (lf 8560226095687728234544) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 7822284261949826400280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806492703664705568816) (lf 1130485979371716622) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047258181) (lf 129751902421006) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3277175) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 8264952079822667284510) (lf 1433647) (lf 1433647)) (node (lf 15638143113) (lf 792723704772952100) (lf 15638143113) (lf 15638143113)) (node (lf 130307497500845) (lf 127554489745446) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 1080958479508570156) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564863632) (lf 7084369478396991160372) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14295916691) (lf 936856485035114564) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107209818288) (lf 891802890870915108) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48932092846089) (lf 7084252365015470014480) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 698136016694919176) (lf 4362543157) (lf 4362543157)) (node (lf 1843417) (lf 129751499767816) (lf 1843417) (lf 1843417)) (node (lf 17248952513) (lf 1153049056546455608) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9739988966106397196292) (lf 3227973) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046733833) (lf 86871887822876) (lf 7046733833) (lf 7046733833)) (node (lf 1613893) (lf 747682760227078164) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 118757188632596) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911367) (lf 774708755769425936) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 131951999451166) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 882796796832153638) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 14496235576) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136348821) (lf 864791194952532022) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987412517) (lf 7527136373262611120182) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307415701) (lf 1130533262130511942) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662549) (lf 792724797640802342) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302683) (lf 8264925050528321617936) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 882790748243132424) (lf 1564843) (lf 1564843)) (node (lf 794653) (lf 9002758780282980319240) (lf 794653) (lf 794653)) (lf 3211529))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 90119) (lf 90119)) (node (lf 103914386137229) (lf 7084369458605781860368) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 1130517864806744072) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 9002803816279254106120) (lf 1843423) (lf 1843423))) (node (node (lf 9731907717) (lf 3227975) (lf 9731907717) (lf 9731907717)) (node (lf 10920724719606016802824) (lf 7822194192156302082076) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 97926681115943859833552900) (lf 1130512368053829652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 9076536755975767752724) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 8855220876281263800364) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062962225558880396) (lf 1130522264866586662) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 17180917816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230218758660702340) (lf 12214362166) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93089501971846011145191444) (lf 7896125297933001785398) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098995421161226388) (lf 1044949473161969744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443416757) (lf 9076590809066900946982) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335443) (lf 3408159) (lf 1335443) (lf 1335443)) (node (lf 8191210140077751713934) (lf 7084261376612771282968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 1130481581190922252) (lf 12685058205) (lf 12685058205)) (node (lf 140752589619408) (lf 91268860657676) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 8855247889082935050268) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761479) (lf 16845668388) (lf 1761479) (lf 1761479)) (node (lf 1621357445551800420) (lf 135249997512726) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 97316511015053) (lf 819740898585133084) (lf 97316511015053) (lf 97316511015053)) (node (lf 62126769446959) (lf 7896161321232462676012) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 1044931880975925296) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 130856380121176) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118208171548823) (lf 1008923970718318627) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508503) (lf 8855392024062220468288) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 1130533264412213352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896665) (lf 936845484885475376) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 6715425574329711493144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 1130517865075179532) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 972854491232010252) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 116558702215196) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564253833) (lf 16846225512) (lf 14564253833) (lf 14564253833)) (node (lf 13429734148749317144652) (lf 118758262374436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 105564793733166) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206673) (lf 127553751547960) (lf 15101206673) (lf 15101206673)) (node (lf 132507057856689) (lf 747687701855387684) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7896026205551422750854) (lf 6346364587667236257808) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220161190) (lf 8855401042256591503444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384981) (lf 8559928836122088685576) (lf 14564384981) (lf 14564384981)) (node (lf 8658018415) (lf 9445705840024416354352) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 3825606695) (lf 112160387203096) (lf 3825606695) (lf 3825606695)) (node (lf 1153027620231151792) (lf 137998239203342) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 8560027918612425900046) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387275) (lf 3416479) (lf 96216999387275) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 7527136360068471586846) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874766020744) (lf 891802896575283236) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1067481769849749676) (lf 11811618864) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626131) (lf 918829992434565166) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1062957274601717828) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1153011673150717988) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560971784) (lf 7895918111459421437968) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499763) (lf 1130485978969063432) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 738665109437841416) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 8707908152260916215888) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 8855301925681393827856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 1130531058946473992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 1044909887320424456) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3178833) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 6715398554930970476572) (lf 1400875) (lf 1400875)) (node (lf 15369674949) (lf 1130533258775068692) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 9445525680646158417940) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854089) (lf 810737553325326360) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715651726) (lf 8264952087519248678956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730767) (lf 1130533259983028262) (lf 16040730767) (lf 16040730767)) (node (lf 70926084202601) (lf 135253084520516) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (node (lf 103915996881045) (lf 7896161326730020814902) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1071971070926241872) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896951) (lf 1044926379994841126) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 8855148807692109463576) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 738675560435449868) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 114358605185036) (lf 827427) (lf 827427))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 7822239228152575868956) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 16845766704) (lf 14430036103) (lf 14430036103)) (node (lf 16175145189) (lf 792716001547780118) (lf 16175145189) (lf 16175145189))) (node (node (lf 97316510998665) (lf 954852741669879836) (lf 97316510998665) (lf 97316510998665)) (node (lf 7583703085) (lf 8855446056262632734764) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192721) (lf 1071953478740197424) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279994892218925104) (lf 130857453863016) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 100615985488019) (lf 14362632278) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 117660629778496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 1153059508886437992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985321) (lf 1071953475719856176) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 13221666949) (lf 13221666949)) (node (lf 3691372583) (lf 98966247473176) (lf 3691372583) (lf 3691372583)) (node (lf 864796144030826654) (lf 1130531059214909452) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925283) (lf 90169483231246) (lf 1925283) (lf 1925283))) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884109) (lf 123155772080156) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027366537) (lf 16846274670) (lf 14027366537) (lf 14027366537)) (node (lf 13429734148748914294828) (lf 134151425392676) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 14161207443) (lf 878297596391964716) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 112161863598126) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432081) (lf 134150821412920) (lf 14027432081) (lf 14027432081)) (node (lf 141303419314385) (lf 9002758795676143108132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 48929945346069) (lf 7895891089861657165840) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 131955623329876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 90169080578056) (lf 14564384921) (lf 14564384921)) (node (lf 210014640652350) (lf 9445795912016963928112) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 7046897703) (lf 8265105198911463276568) (lf 7046897703) (lf 7046897703)) (node (lf 140750441906352) (lf 1130522263255973902) (lf 140750441906352) (lf 140750441906352)) (node (lf 15638241445) (lf 972855590743638030) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 97318524510375) (lf 8265060166213724373022) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 1130533259848810532) (lf 13758980235) (lf 13758980235)) (node (lf 7449960495) (lf 129754184122416) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339658901) (lf 819754099167117364) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 8855392017465150701620) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1130537660042870852) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 8707836070477622345764) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122707067016) (lf 7084324422609508073488) (lf 84122707067016) (lf 84122707067016)) (node (lf 1414164371881738282) (lf 1130493675550572552) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2056403) (lf 9002749773083725561864) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 9445795929609149972560) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 157234323775510) (lf 116557896908816) (lf 157234323775510) (lf 157234323775510)) (node (lf 4362575901) (lf 1130534357481406472) (lf 4362575901) (lf 4362575901)) (node (lf 1585337444088873040) (lf 1152996279987929096) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 13624254603) (lf 3424599) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 8855220867485170778140) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 1130500273559961622) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1153002877057695764) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361882121) (lf 954852741401444376) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719405) (lf 7822284272944942678060) (lf 3288719405) (lf 3288719405)) (node (lf 14966907023) (lf 96767425577008) (lf 14966907023) (lf 14966907023)) (node (lf 70926084202545) (lf 135253218738246) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 30238650327059) (lf 1080976073842098252) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098981675319574692) (lf 8855446061760190873654) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1540295949653041174) (lf 1130531064315183192) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 16577880279) (lf 1153012772662345766) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630618117) (lf 3375401) (lf 4630618117) (lf 4630618117)) (node (lf 3557138469) (lf 7084324427007554584600) (lf 3557138469) (lf 3557138469)) (node (lf 4228309039) (lf 1130500272888872972) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 140746884644876) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3228009) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 7822284264148849655836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027382981) (lf 16845930564) (lf 14027382981) (lf 14027382981)) (node (lf 7449976939) (lf 7674737329858134196246) (lf 7449976939) (lf 7449976939))) (node (node (lf 792713258540826760) (lf 10469531676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362477585) (lf 7084369475098456277038) (lf 4362477585) (lf 4362477585)) (node (lf 1712333) (lf 1153059505128341552) (lf 1712333) (lf 1712333)) (node (lf 132507192107185) (lf 135255768875116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118208171532423) (lf 15033172035) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730988573316399126) (lf 8265096220299510841420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603545) (lf 1130537662861443182) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153056760913527000) (lf 7969885249331675054128) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531652258) (lf 7896026202248525037592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 96718788228421268288241712) (lf 1130534357749841932) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 114358739402766) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980976582794) (lf 3195253) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 7527055295275178770462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638143185) (lf 17181139072) (lf 15638143185) (lf 15638143185)) (node (lf 132507057823949) (lf 11140530214) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004497941) (lf 918828887084204067) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 8855446057362144362542) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948497) (lf 140754333728824) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014928) (lf 9002803831672416895012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31337759285257) (lf 6420169578360718196752) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543159) (lf 131956428636256) (lf 4362543159) (lf 4362543159)) (node (lf 1777877) (lf 114358336749576) (lf 1777877) (lf 1777877)) (node (lf 8657838145) (lf 1071971067906097208) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046832165) (lf 123155503644696) (lf 7046832165) (lf 7046832165)) (node (lf 1630403) (lf 1071941932995690510) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 90169885884436) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 131954482479139) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 117658348077086) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 1130500274633703462) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090799) (lf 13153894456) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136316053) (lf 12080930868) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 117659824472116) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 1130522267014070342) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675403390463148084) (lf 9003074047650059616292) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 118757524684936) (lf 94567664025616) (lf 118757524684936) (lf 118757524684936)) (node (lf 1548443) (lf 1130500272620437512) (lf 1548443) (lf 1548443)) (node (lf 1126021966727823514) (lf 7969741112153366380552) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 1597575) (lf 1597575)) (node (lf 855771350710796430) (lf 131951059927056) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 1130538755527983112) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564909264) (lf 9445795890026731372552) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 7527082315773431414812) (lf 15772016811) (lf 15772016811)) (node (lf 1468220762288046086) (lf 1130533258909286422) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16577781927) (lf 10066788374) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750796) (lf 13087473688) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477615) (lf 7822338316140471222316) (lf 4362477615) (lf 4362477615)) (node (lf 1071971074081079438) (lf 1130512369932877872) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129722695729) (lf 129756331606096) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615582834835) (lf 963886881576763476) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098981675319459988) (lf 8265060184905422045248) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311441649815) (lf 1130537661385048152) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 9445777892120896274470) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 94568200896536) (lf 125906229502117) (lf 125906229502117)) (node (lf 516143) (lf 1130511268005314572) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 6494001588452941152268) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743109) (lf 3195245) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 7822338307344378200092) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564335815) (lf 16846028880) (lf 14564335815) (lf 14564335815)) (node (lf 16040943787) (lf 11006312484) (lf 16040943787) (lf 16040943787))) (node (node (lf 936845489248256136) (lf 864777994370547742) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783085) (lf 7527136368864564609070) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843409) (lf 114359611818040) (lf 1843409) (lf 1843409)) (node (lf 141303419363537) (lf 135256305746036) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7895918115861830975622) (lf 16107044931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 117661435084876) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054346977304) (lf 76974940848136) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 140753999036632) (lf 8707800048277673082928) (lf 140753999036632) (lf 140753999036632)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 4764917767) (lf 4764917767)) (node (lf 3288653861) (lf 7896071238244798824472) (lf 3288653861) (lf 3288653861)) (node (lf 11806492703664571351088) (lf 747682759824424974) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7047258149) (lf 130851414065166) (lf 7047258149) (lf 7047258149))) (node (node (lf 17043571204107) (lf 3309943) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189316623) (lf 98966650126366) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874766020804) (lf 1130500274499485732) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1080994218402152652) (lf 129753513033766) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 83418980840614172431630340) (lf 1080971124496269356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 8264961099116549947444) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 1130517868833275972) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464106941382832) (lf 972867685371543588) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10330428896601853558792) (lf 7526974222785304559632) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 1130481580922486792) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 135249057988616) (lf 15101272217) (lf 15101272217)) (node (lf 17248821441) (lf 1153051255569743928) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 84122371432583) (lf 3260741) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825606665) (lf 6420241642551826022428) (lf 3825606665) (lf 3825606665)) (node (lf 11953940565911115702338) (lf 1130494775867523092) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449944167) (lf 129752305074196) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 864780748316999696) (lf 10671480967) (lf 10671480967)) (node (lf 96218744414351) (lf 6715398563727063498796) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1130511269750145062) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 15570108472) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283269) (lf 864791188510081078) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 7822284278442500816950) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1071965573368102982) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 7305703377987562766374) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269907) (lf 8855220860888101011472) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 1130511267736879112) (lf 1564827) (lf 1564827)) (node (lf 696397) (lf 9445480638052814864392) (lf 696397) (lf 696397)) (lf 3260681))))))
set_option maxRecDepth 524288 in
private def p33214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60a434d13511012006400807c8c5318a42504801900221a4446849f88e6127a43dc47103b621ea89fc47110f5411e117904691bf1e7c1e548a18082023243dc56b007616f444e88a111ca228c43d88df090a18b43ca513d8f32195289dc42105a144e63cf85aca26f128489ac0e31012221a899c5ed0bce169a892c87b11ca0184892513187ea0c220a2c03b0ad60514242819b10f2204e4718812a25f0b74379512d89d61482895c6b70d9544a617a9078a24f191c324802a8b47168c2fb48b18d0e1bca440c68709410f0602b84a087770eec1e0840e8c6f239445886368fdf1fbc44050a3a14601f2892c8852161447e88f807ca2470a7c20750a3a14621ea890c0310b5d096e117825aa23f2004434888d2161447623986890b1a128a88dc2f720f10b1e16382bd081d44668248884a22f222c88b86a68b3b192c381459b8b3a166c2fb5117914622ea2d7c4710cca15a424245ad8b5a17942d751158b92444e2ac85aaa22315ac24243cd8d12164c25143cb87960fec1e6510f807e04947e0480991b62022886c013001e06f2885c00f037d0e7e2a3909087370e7c1f9839aa2131104883c7cb220b402c10b51038c16129c2d351018c0a1882823c075208d43fe0b88584a1fb151487dc6070c4943e65b390f78826105458850f5807e023400c80d4838b071473d81d91df907160eb81dd1cf907060e2801b038143ce87990f51d9209e477f50f584fa0a1475f50f39bb6375413d8dcea1e308b40248242a1df0f841e983dd14a143b6275851c839b43b473e8efd039a3a8a876d0ed1cf6075473a50ed83b6073c74f50eb828e060286dc5dd21b5408e2aa85dd0fb6189a374c0210172408a372c6e90c761b92422c8d5108943a6291851b01360412873c29105d5092e33d824a8af315e42fb50e581260342112c3f707e2182411250e381f200aa12ec44b089a0972870c4490789437e0a381bea1bb18e431d8702a1b71f7c31350d98ce613fc37450cf8bd2147280dd01b05d521068678840a1af051c0c350d582fa0e62869c0930209434630585f69f83024c06a4fbf9f7e3f043838fbca19f239c476502d83fa40b42fb50cd82d21172865c22f0d3e0972433c8f507de21dc43350c98c1a169a863c3b1218b23bc42dc8e110b541562269054841b07ec10650c3888a1c0a860c6090c4142fe04980d2a17b156c3b850bb910a235e47288d6a17308c414c802aa16f111423250b581de04fa859c01d0ca942c634684a188e61282857c2fb0e0542b62398061094542ae1b2840ea15308bc34d8654a14f1a6c0338258a14b018c84750a391ca1ff2850d09b111d220e44188e30ff51dae32a87c30ed617da419c229106608ea84fc43108ad427620b8458890711c4241449d88e6127284dc8e31105426684c909b1dba097c764509b84ee09ac75d50999d7a3bb41328ed4a12f17d428147698f861da284ac4710cba120a849c4eb0a05424630386208ed31da42fb508f852e026408240db828e060a06bc0d70022036a08fc52b023d4076225901ca11b1224281508b887242260c88216a10f1ad42a68760a10b116c841c8a9115621ca111c1fd044542062cb87e98fe620a2237cbb303171f545eb4185830a004c0c5446d88de0fc423647e7801a1fa43f3507f867e40e240bc8e1102d41f61178258a0f708bc35082588aef15dc2fb5079845e1a5412c507781320bfc082507586da103a839c7870f7941c61b283c6913f013c0c347ed8fda227c2de4255845e095246cc47511b141be23a822d00a200aa63cc5590bed236629b8498918f238c46347ef8fde236263bcc7918ee17da418c831116920d645188809063239441847f18fe220d204ec201013941b617982ef081d41ae466889ea0d31f4c599505b8a1a142c1874825a0b62092833c6eb061d419634f825aa0c708bc12e5061829a06f282fc14703794176214820aa0b723ac452505982f605a4015505782ca05d401550558c1e07f40818224a0a708bc350825ca0a3108c235504f884211a2826c6c30565412e43e880591b62012821c1fb2085204646688109183236c460504991ca21ea823c6a104b5411646088db10f9225647588949133239c4204897915622623f9c7f3112d217644c88ab10b9410e211820c906722044518832a08316f481fc87b11ca227281ec87b11ca22d2467c6b90dc11cb6467872ca0770a5c18548e9846e3afa467c8e911d6233a469c17f092e16223fac7f511a540e62108464a06f0f3c2018312a06b032c1065033846208cc2075031852e0b5a810c42f204140be3fa880d023d2076436880f91ce20723fbc7f7101d40b60a7822290a7239c429502b88f211ec2fb502986ca409e14b8425081d4096213816f08b9408e1068209084e061a810c3610761407e0bb81f8a03b07f40d28222915f40041f2487591ea115c3fcc7f910e91f963f288af0c6d406e80b87cca03306a40fb501791e2213e46a884e909323ac4245015828e00aa809c1fd044940462ac85848e5f0a14397500f90d640364758824a01723cc416c8ab1059402647588e8a00f0fcc1e35005883e1192801c45b200323a4475886a9fff07ec06788238852083222fc7f71045082e0fd8171041511760fd820a87cb117c1f2845c9ffb10cc10b4ffb89da14027fcc3d9085e11727fbc6c1081217da7fac4f10a35) (ReplayFast.packedGroup 6 0x66e0cd8005093600cc762806711d646720cdc033000a126c76280670b66066c23e84df0d2a096c83e805d045e3afc30988cb1da2419445c8e990116075429a48cb9d7e16cc8cb81c903aa468c8b68e988a6b147c84886ff123214d245cc51f21221bfc48285358d6644f20cdc19b1d821354764419b8b660014762849b00661a9426f868100ba128484d88b32352222483580450b66019c0cd8107233a45ec0468ecb09fe0b2406b81c90ce612640b8856703e616f4832858d1da1066e0cd868100ba128484d88b32352221c465886300ce22e438886a70a6614d4315865709ea18544588ecb1d7a3b4c16e874b20fa190c36f48b980ce3b344738ebc902719fc8c543bb812a0a82177c7330dc900168c2800503370a0475f4005800a00cc033819b11d63d520cdc4c71d8d001601980671d8a40fc083919d22f632946538ec311ce233426484bd0d42411c76681c91d923b0483e83a10cfe1c4432e82dd05de1a9c45a88b3116e22e482488c710c641ac88886f31cee1adc0f48ecb1d320b2402c80050a6216fc27a859101ae3b4410383ba800b14ac32e88b511664124409909508fe00142da819aa07f3af481f91850066019c4668ec50066019c473904aa317223c43188c7116e1bcc31586a6a0973b0c25e8ecd1d8238943888203a2e213e4101503f8066019c473903f2096147a8c2cec320971324764503f8066019c473903f2096016476184bd1d9a3b0474c867f0cba07a473b911122fb40f4353504b9d8a00cc03388e7207e02240458067045e3b0c23b84bd0d423b34760907d0cfe197416e86a7116a22cc45b9049100e218c8b8911101c614cc7128e77011e13d4015816101a540fe7628ecf8e223b32742c44708d529c63c3858080673aec0198ebd04ce3afa2e0c661012200dc15680af2096120a115d0950407462c29940338066393a0a1c5c1207e1202019cebb234e00cc8d8405b8ad61202019c4dd1d8e3b14115805b2162222483591b31d0a2214401904908e6132426e8a711d9e021c0978e250066024401b84f9015a1f9c24082030286159c0c14a71a2f623340328e99230a29c48be85be94e318542978ed30ea229c48bec1d51d7d3b3e76291b31d0a132426e917d1d32461475f81d5139d3a1626e8e851d8d3a1e16e83569d0b42c4444906b110a41240e48e8503d23a642c785bd0b7e15a430a8ecf0f5e3b4a742d1b50b8216fc2b4856b0b1a3a143d28e86a36b185473b8ed3007616bc3d78ece806739dc0198e24a3671354760517d80ca45f28d8d1a709923b0a8d7c65d0d4d465e88e858d232d46b61fa820ca357196c35351a98cb21c7435351a7a34e3aea8bed17d0119469e764826f1d7d469630887e2a34739dc75f81db1d8d46860b58150a2e300dc8b8519f8cca1212006c00d01c546760898ebc9ed31a0c3468f68a337108c22e5199888e087a8cbc88920d616fa8cac44b043d464e1b38150a32308bc015518f86d60542006c809001946362c185ed0a05429e17b90a6a317218c43e51898c1208828c3c8b30d4d46167618ec70b1e3a628c1c67322a933a6277809c99cf339c67485f6a06f112481b51818c1e08828bfc4f9090518a63148482a2fb004c46e517b9c9e0434712517990d611628bbc4f30a4145d685085349ee71c9c38c8f72a2e7419475d517189f242528b7c7c10ece1efa1c8c3910b0100ce019856b09f212028b6c14711b9459e2f285ed0a39457e22483c68d8f22fc3635141816200aa880c7df08d9408630490129fef109c10648eb8a3e239e17b88e58d3641f2470c7dd08d923760df81c311b7112c3079012828b073c0a248d58f8a3fda466c03f22cd22ae031915e91531c348a043cd88e60f32451c741215d08ee114823a88ff11c423f448188e21202243c471090d21de1e89020894b11cc252482f90ee20ba40cc8771031224e45588a89117228c445483d91aa20f2406c8d51019215647088549077238441d47eb91ce1faa42bc8eb10ad219646688dc90c7236c449480391ca200a1f7c86307dd218643283ee8fd721841f7400d8fd60032440c05d1101170e2e1910084bb08bc12e424b845a092a853c22f214d42f63e190bca1630184858507f888a41fa83bc06d20ed208e0fd882282a307fc0a847718f861dc2150c2310541095e1178256841307ec104420f83f6083a124c22d049109161168244848f08b4123449988ea1262360c7c50d810dc611983708acb11ec2b24243845a090a110c1fd0441089e0fe8226843f07f410f506580e24192894c06d2251414e03a9052a2d7100c1fe83c684b300ac3238258a2d306740155167825e02328b2c0e50055458e3b387a085b7019c11782f504b10b5616a83f505b5458637e875aa2bf04ac046515d8e0e1a9a888c03b2221456e0c0802101a1456607a813ca2af011426f5029889240a28aac4eb0a09419611783c320c9454e2f685b0a2a30b74071514f8c1e13ac28d511188e2197488844a388e6128a86cc2c921b14536164835c890b11c4242514b8d0212828a4c0fb0055128e2c784a2a28f025c2fb51458d7617da2d2c6b90dbd168e2d285a28aeb15d42fb51438a2e17da45fc8e5117d148e27585f68a3f147c2f3852291c719942b78778900f238c40348cb91b6232a8a0c2ad0cc213f4895485f91d6217c1f7415f8ad600ec0af488d819e)) (q (ReplayFast.packedGroup 6 0x256c27d84fd1a42346c96fc475005608bc67a84cf1acf098c5fa4d0987ee102416b92da982330c46128c2f05be0aac4a7495d87ee102416b8d6725c60ffc6088309182217d40ff820125c20ab44a7832325b63424972802b12ba1cec28292dea5cb17d42f5847712be1cec28e52db83fe080496d52e39ace0fdc20482d7182217d4287850525be4b86618825f04d630bc8e08c4ca5bf07fc10082ad12b6369427d906f1a064b7612f8ec4a5b7091c116863f00554b5e219845892b707fc100895912b600aa6d2cda509f613dc61e4da5988a13f46ae4d8b9b16097c13a8bf09b17336c1348bec9a13342413b826b19b53426675825f1a11359e1fb840905ae30440ff82011a1a362c015822d1acd362e1fb840905ae304468692d71acf097c6764c118bea07fc100822f005611d431f850725b63144608824719d9304623a8d670552256c27c8d8b04ee369413a84db18214b6e2fa84750a0e4b6c1558964a5b718fc23a92db055a256c27e824719c94b6e1238c2e929f07fc100894f129a00aa96cc2ab185d4b5e31f82468fdb16343f6911ca5ab1b4436b8654a5a719cc3388580a5a318343cf81b90b554b3e42d886e8d7b1f1435e85f68137026c04985f707f208328ddc17f23754b362a6848d09d14b2e0d881b700554b262ac85c50b054b1e14e830ea58b11d423c8500a5870cb403d8122a583112c30681b904454afe22581a5043d4af630681a704414aee30681a704454ae622581b5043d20964128616a56f1aac25684de8573032c10742b585720fa415a52b58b924a9a8a9c60b22a61492959c5590c16129c2e291030b521e2c0c69108a56314ec89652af813e037409e52a9882a0c6495443118a7a424a186c31107fa0c32956c17104114a1e2139286a55703d437e8349061d4aa614882b6a54f05c42c152a5835607da951c0c504114a861ca878523d14a7e34f8256a53b15840a8529b888a0d5a94cc41f08d14a5e0368254a52b0c7414886c501560ada949c291049e0ba2948d0470a3d4a3e376928d88821f32945c4f301394a26222834508c94a1e0b7820ea50b14a439652838cea091a2cec6450b394a0618e9220a0cf0374833527f90be20fc159527d90a20baa93dc44508d149e60388254a4ef19d41224851905a214293ac24f05cd49ce21191f2a4e31f748f9526f884611a2936c0c5208549ae222834708d549a6148831d056d499e27585008713152409f42a587da0a941c4525189e64942932c24d0f160f2a931c25121c1498636c86d30ca9497e21a87caa4bb0f7484f525b8886119292cc8970b2d494e1a6846c817f02fc929525787ba0ce422b52558dda1f32929c0b300554946074809ca49f0d941cc524d8bce1412925c78b031a0f2a924c85d0761491e1d890c5a18a1f2a922c1770b09490e411845d008e02dc0b0802aa483216c414523f8d36095a310c5450c4148062149200a47b15740a8523b84a203b418452398186083c16b82d102da48de33a8248a46b05bc1cc520988420cfc90452338ab216a2918c4b10ca948be12783aea45b030c107522b869a2382914c54721f5489e0bb8398a44b054c1cc522380da00aa910c6ed0e59487e3ef921d8bc2181c311521b8db6031c16b472d8e5a1f3287ec7e121f94866304901c90c30d841278861109e0ba2906c79306c2483290bc4410f9648568058218a427100c169521187fa0b4a907c17d08b9483643387cea4170d14904c44508d5481e222830e8ae715cc2fb52058f261f2a901c69504ad225e44b88f2a403030c10651ff85a20a6c36f51fd888640128fdc04d048547e60c6878b079147de3378244a3eb09141218639001e41f28f9c44308d1047e05380e10636086408f91f1901a20aa8f7c1e921bd41060ed856b0076410424251ed8cde010c123501580d640528f5c14b005505260a4837085430a84207503f80da40fa8f0c52d23c1467e2b7919e91cb01b447251e98092091a8f3c86b08b5479633c8244a3c7118420751e1a24a120a8efc60d20254776026838f048610a487551db809a19e41c982488d7f19ec028849885431afc15051cf85ea473a8ecd03d0905475e02891b6a287144c8a151d58cce120a8bfc66722fd474e27686c0a3a30d941e451cf825a0d5a099c1330ea60d728e6c071236d220e0298881110601f28e5c679049147261b284490791471e2129030a38b06840a851c38086019c8db51c18cde091a868c55921a146fe2b58484a37b019404651bb8f0e16228dcc1e9011946de34a866f04b641f41249029048d46d633d8248a3670ff416b51b18cf6091a8d3c2c3048d468e251858f0fdb1fb4444519d8086090a8cbc0670119462e30585a6a30b0f2c0ea83a314ad45ee3078222a2db018c0465165884e117289ec8590761016e01d805aa12b1a8407a907ca0971b6c3ad503f860a1a6c8314ecf828e459486f48e5860a2392761c02b035e0412251c05f094516be3b285af0f2a219443f4005800a393a760c44308cd3a6601b84f90c51246642288608c5314cc448888f2092426c314490580ba2204171913491d70d941ca48cb8d3e41f245cc29f0ca9184e2f285ed0a41066e45a86a6806717ac2fa851c800b066c002805d1d8a00cc0338ebf1d8e13742698ec91d821a0432e84a10502426c75e88b311ce3b3c353457f8bc6023229ac57f0931) (ReplayFast.packedGroup 6 0x42c656845304d209fc51c495f9ad6257c6344a398bea17ac28d851d11ca33e24afc8e519f9257638c853289031ae439886e082ab41243f381550901235660681ff040209d446a8cea88a72414662810b010e114c38bc6690d721cc42fa84bb0a061b7a229c6b5195a042c38b84c50bea12ec28183f70bd60ffc4ae84670c3e114c13f8d3f1a9a34e46aa8d4309f21c6430a8bc088a717ac30f8c4518aa30e46248c5b0e32114c30a8bb092bb1c5c656895d04fe30e24aec717021632b44ae827f1a7d2576656810b0e2e13142fa84bb0a06257413f8d3892bb32b44ae84f9195a257c38c827f1a99257e65685f10f5e160413f8bb90ad2353a38bc5f5021612ec2818717195a2f646028c1517fa046438c84f90d6a284c84a813a8e6b1e7c1e447178b822fc4656826717f117062e08cac8b5f1cc436f45a584fe351a085c905198a1cd4656808708120fdc3a28a3905a22c345ec85a50982300460a8687040207fc8378bfd006e10241fb83ff09ae042c6048bdd184a0c2c12d83a10b5e307483287a90f3e2f94610846717f2163c38b8453175916be2c685af1832476c5fc887b17c1169660a820103fe41bc20483ff0d2a1a4c34885a517e20c2c02682e1163e1ed44af4b1f97c230746008bfd0bd617c460485a70b0615ac2c68b50961b32b413f8cb08fdb15ac3f64a0f8bea17ac29249ff93fe27d44f7831d141d27d618c832713e927fe4f589ff066627e2581c27504fe338251cc0870e8a14dc372495f97f20fdc1ff8c2108ce1c5c2298b44929f0fdc20291f725b601341cc4735810e1ae439a894f12be19a4370495f920a33124aec27f1a85255e0489136929f021c35c873507ee102416886750a6e1b7a482ccad05062fa246ad06f09c5231632586e6918717d42f5851a821702440858904917b017489b44a580ae1292458c6b9215120ce2a181408ec711d423b84e48cc71d0c36f45a583fe0804893456f8e621692043c0871959143623e86631066120a243c11909f227c2043ccc9129e0fdc20482d70bea121c286856f055a1d8c0228507010e22c44ad88bd1aba369408c89f0917b136c13b8d6291630ab427e89f106420cec58186fd164522a6048810b015d1d8e4a7850d07ee102416b856f0ec617d4458847d09fa141c45448b192b62ff42668277181922a64a784870a1a0fdc20482d70ade1d8c156850f17ba042c09b89f08ec70ab41fb840905ae17d42828c0509f604643b1456f8bea2f6402280430082141c6318c2f04ee31342b784db1b4a1ecc6148c3d0be231242c1856b163d15be6148c2f187a0fdc20285f118b20e742c3856e8a1b143461647f189fa120a3b1c14113e1143613a850c8cc707ec54285f102ba055c58f8a390bb2160a286c50d0b8309fc1348cf88a1b09fc243811503fe08044728ce120de319469c84fd0b81121e243827f187235342fa894f0bd617c446a840907fe198c185848704ea0a0c13f87f10a0e0c3c0168015002e0fdc16b81150ec622a427e850c91530ab407a89f08ec71d8c4af8d628ec71a1c23982ad0d6e1a546708d390cde198445484fd0caa22f44ab87630fc91fc60288ce0890f253c24387f108fa256c41ac27317f11fc62438bd9055a0fdc20482d707fe198c1878ccd0e1a1adc16e85f50a0e2ff445484fd117a231c07a89f111622572243c40907fe198c18780f5129e0114666848712b609cc69c448788120ffc331894f0086318c2fa80450a0e010438686b705ba00b41fb82d70bd617c42438c2f115213f445e89f1118e04643798ec50d0e416c67344878e1a09cc24384fd187115be2b783851619121e33086b703f62a1436588c3118a20d43f8848704760574641495d88120ffc5ec8c010232416c602495b92b601440228bec92b72ff40218ce48a1b35642868da48cc7256c331895d17da362c141907d0d2a33aa4aec66312b6362c13a827720fa1a546064663985a17d44a780450a0e0fdc20482d712b6333463180450e1a198c67284fd16062c8c170832119b625744f84663808a09dc12f866309fa358c83c8cfc8cc7097c33180410e1a1adc01681fb16062a143658b23064223144f887f1010a257411d8a3902ae31f24adcccd040207fc837894f008600b44ad8bd904d230c483e8695050631324adc95b12bf13f433088a9118620d4241495da0fa1a542a4875a92b72ff41348cfd20fa1a541418d62929f0fdc20482d725b625741fb840905ae07fc1ff8201186a3044631894f061608bc4b2802a929f318c4ad81ff0402253c4af8c5f1b620b846868259845e096262fc94f12b617d40ff85eb040213ec62f8c251b1e146c17084772322340a62fc5f503fe17ac1008c5f045e00ac628c4770a49309610081fd0a8604124afc94f03fe08040fe8c5118aa1c3417082e3186230941178105005611d44af85491b49318e67692d918a1304661a895d07ee102416b85f503fe0ffc10085050a0e11d4015822f0616318c62f894f19da30446284ced85520ab46764c5f98be0b8c16f8d1098bf17d42f585f118be0b8463b4c63840207f46844c3592ba0fdc20482d70bea07fc1ff820103fa34ac61a8d2f19ba346c15785050a0e11d4015822f061633d44a782e518c6342629e810492bb0fdc20482d70bea07fc100895d1a5630d46848cdd1a36141496f85069a37337415781ff0402))) (q (q (ReplayFast.packedGroup 6 0x345a057cd8b19ea359c66e402d999200b41ff80af18520b145e0887b00921d1c3728537212d02be2fa85eb025a02bc345856f09891a2e057895b07fe1e943458bc1058a003c4a744c592b602bc26283ff0fda1a2a057c69511ce0bdc00f8071015e095a3f6c12d0bea17ac2f88bc1009a21ec007911b18ee366c6bf8db9192235ac6a6805303ba1fb24adc5eb0dd604b42fa856f025a17d42f586eb0a491a2e67882791a990ffe3458453025a0ffc5f2807122362eb42fa85eb0adf130429043ff8d161a5409685f50bd60ffc1d0856e87ff1a2c34a8453025a13142fa85eb12b60ffc2b7d04704ae0bdc29243ff88a6230c5f6818d17f2131460481ff07ee07ec1ff840507921e9460c8397070215bc0c4804f17fa15a45b8456f8d1613143a385f50bd617c42c084bb099a43642b7851a92b72fe460481d5031a0fdc1ff84050be22f840fa895b07921e9460c8585073215b41c18a4a92b7063460485eb0be2411c60085a90b1e295a345c453098a30241ff84050be22fc43458be514d22f840e78bf918620f140fa826107462f0443d895b0b0615ac52a4a6988a629a2345c4530d1629a661888c3809a2f02345c4530d1630c443dc05117811a2e2298be1098a30245fe88c318622f0400787a517f22fc40ff83ff080a07f41e38c1d038e0e94345858b10f5230e22983f7080a30c41cc82c523ed00b60168cc8825b230c036812c947301b4534412d825a29a2016c453005a28e458f8c2094732fe46028c0c805b114c28684c517820b140268049001e00b402888e714721d348e78be908a6143461a8c3d00a630946ca8d47189a0774048810900fa220c3fd8d79100e45442404c2580a60a146418c391a72350c0ec91110212428a51cc50d001e239c61744c588a60fdc2028c25098a19d45e082c5009a09141cc87b30a1a230c2fa8c25098a2f0400785eb147130f66a682851b5130d6638828518c9131661284530bea17ac61888c3186a2fe460284c5181930d661284531862230c2fa85eb186a13146104c35984a114c61888c30bea17ac58f84c5898a1472618cc2917da2fc41308bf8985f17ac2fa88c30a41238e02381388fdf1fbc4714c2d88a62fa2612c45317d2309433a8bc1058a013412283f7080a0e643d98cb1050a3312612c4d7184930a6614827904da336a614ccf904c63382612cca504fa3312610cd4704fa338258fc285163d301613d828517d92c7e606827919d529a610081fd05ea0412482c675059a091a229c453184a29a403281ff03fa308411790650d2a429c4828cd304b6333465a8685074213742648c05198232e40df91ef0b1a072489f8c7a94d330942298a69163e30866108ca8963f304402081ff07ee07ec1ff84050be208bc0338695120a096c1e487a50f5a0e5c2c0818894d30ffc2028c25192a3084654822f00ce1a54482825b07921eb426481f314d1114e6108ca900ce32b40438453163d3086658826704c23082612ccb1198a09ec1408c21994a30446564453859a114a60ac12b0a3930460218bc0980b17ac2f884c909ba169a534c5eb0be206342d48583197229a46604bdd995209946624bd98c861b82534cc7b14d232d25e0c2c5250529a62c7856b039e29a25d8c40907ee07ec10080d301ae01241694bad8bea17ac894911b0a4928e6473852092bf037428e49578bae139a461c2f500da239c2fa85eb0902146a38bc6a7207a45c2286cbe9198a09c46544487a01e1162240c07520f5080e43684548217211443840af8d720ffc202866921521e641e44087810e32b41408cb0810f331404384db015d021e04384810216080c243856f1b0d121e1018cad050234fa101c8c30a1a1204085869b20fa0b74656848702321bac057822f120a09341018d5912be1a0402e8956840708040ff8481045e080c0158cad0216239424381190bea02bc482850309f204f44804203995a14343938087090202bc1178905021615bc243811904061c5a461ccad0a1a1204057822f03fe080423b802b008609dc6524717808628e2286c087090217d4057822f120a140c085856f11ca32b4243840903fe0fdc1008d6309f200dc01984770056010c02082d119d6322c15486670a1915be47285f50bd615ba243c4810216021c2fa85eb11ca121c626856f8e2e1472243ccad0902042c47280af045e17d40ff85eb0402121c021802b08ee1472243c277185d042e5d880af090208bc65681ff0402042c6c388c308ee00ac02182771d89042e0578481045e17d40ff85eb0402042c021856e821732b405784811762042c2fa822f120a140c20483f707fe0b44461907b061e2f0451c80f5090d28e66b1827719c915be015822b88ee146a085c2a308a62eb411789050ade07fc100810b147211dc015802d1782046415484f919d63dcc1154bc1985e09dc6264bb18bea02bc2f584c90a352eb662282a91d8915be2b78c3c800f13e40034b1f994a09cc6584b0d808207ca51cc5f50bd617c462082a919cd24160ff820108ea011401548d58c9e1b9a2b7c2a919c912066568ca904ce32c2229c04325b5042e24d88c2815f021c65689050216114c46a86690bea07fc1008a3909022fb483785030ade230a003c0370a663a644488007100602ba240c453021617d42f5851b07ee102411a82d1195a021c482810b08a6235433484809473) (ReplayFast.packedGroup 6 0xd9c0a3839494470f9422d841714454ce61ec8b989447288c1ec8ab0a61b4c345cc527d8dda49f299bcad31b0e2c1299ac5d10f814c2e1fd83670d9f438c80946cd8dd64c2a315c6cf0c561b32999c5ff17994cc635a8760a65f0d9481484490f8a331298dd02526354cb635a85e30f8146463c385db23214cae3c3817707354ca60519329056208d4992839aa65320fc42f835f26510ed696f83b507354ca69928398a64f178c0fc531b959e4c64567860326362f0a660c42519820e52992c787262d4c8e35a84e6a6430674871531f87ae115298ec6db05a94c6e3008bcd0f0e34fa98cc177262f18045e65315853e1b02364c8bf0d9140f681e85a8a627143c79152a982164aa2988c4a709c14c3e11a83969653054c0bb82050c02028c594530d849e2d62985c0dd25614c26352828ca60f018c03581f09a4f349c47a5305894e147a981c4af0b5930661fd840318314c0661891f9042d4bde30786fd25ed4bfe2f68506a5fb05dc1b392c8a5f70ac497cc23507354bde08192b0a5eb08cc8595067a51a419c10c52f3834e3092656ccaf19594bc666b8cd9205132b66569028a5df32e4976c7c50536103a975c425047e1e141cb52e98c164ac28b4c1a322d14b9e42782eca5cb06340a992e380f207ba970c09f250d4b7e11f8785073540be817882aa5b71fdc42352d986a61d72964c19d2479438e07f90e2a56b066422a900f042d43fe2e4855921fd45260809148a54f07fc1b39026a503173c0fb525585ce0fb41db513f81fa44fa922c23d02e60e6a15cc179057139a673492971ef9490e070843d043148d672a92971dad488e1278ed6a4372114410520f8a9a1b6c3ab52058a9a412a8f7c23d217d475624492c8a3a70b643a582d0a39f109436c823f05b146fe038907ca36312ac0825045a08a1b2a8d3c16702f200aa8cfc1a518494656807845aa3230e6c6208588a1ab109c86a5183a01e08628bfc43108662b628aed2cb0445322e2e68c8a911b011c4464a6f851e103a516ca6f033228b28a8c40307ea0e5a89fc0f70055314623c8c50a26f088c81681c2a24f29645c9819315c543661b487708fdf1fbc62d50cb872e0e6402682468d8313c436050b386ce00aa851c7850f71425635a8756a10305dc69f507b82ce00aa81ec5ed0a3540d678e8ec504ca3b6272dce511c9e099472d4f73809613a26d2c45d1b4a083245cd0331172103a6dcc32506622c126d8c049238136a6036825a9b4b011c06a4d9b841a11740238fc09b2b0a3c16c4117822e38a26c7c369081d362e23a847709bd361e0708218873b33041ce422b88f208aa6bfc23f05a935e6243908a9ad722cc84d88809acf403c22a4d63809612626aec0210385356603382549aab04341754d4f87da0ba26a6c3591de9351e24485009a870d7477a4d3f891234e62ec85889a5f05f41074d2b8536474a693c7f908b134862ec92a69a3710cc10c4d178a6e4232688c429019e0b5a686c35b1de9084e070819104253426225840e9a0701248d34cfd8912499a67cc427241d33d60cc821699e310940be8ced819e083a675c1770b1133762eb817d19b9339e1a18ee699cb0a1c11a839b072e054c1af81e7075e16cc3c587bc99c33104123804309d13376244858899b70f8c1f24cc58caa32e412983c69983100c16c4cb98f321e7432a4cb58dea1be432a4c958c161482648c425068608fc14b82d29917129c2d64c838dee1bec32a411f887a047a63ec43f25011cb63ea872c813707ec04d42a588320a92434c05d10d11ba600886e8986b1e1c61a4c7b887e4952610c4eb1841253e33f894e93eb0c944fa4c778ab24ad2638c427246931a61a7921a806b00d48bf4c65807646fa631c43b2409187e303861e98bf00f48ea412d8d2e04b262dc03b233d316603291ee98ab19bc12443cd80be0f32626c447204131260fd9034988b108c1054c258c1e309229ac6770a69310602891b08497014412545ab8882403480485aa987b111c95d45ab9862085c3c5818d0b5530e622e820d0126416261ac36521a930c622087ca985f1e643ce92d4985b10541988454985340348048217074e1f2a612c44d0206089a610d1830a053076214924298330d9c52b4c0d81864a1a604c0c5255930166258c490bed30060dc91948c3f14e430f4bfda102085a5fcd0090f992fd61eb83e497e308648f8812097db064c10b4be581e604e25f0c5b90c2d2f063078bad81e6404a58fc5b50b2d1cb621a86ed064e1cb2581c787248929a60d2844b0789295e185830f0126488a525c42524260e5a507c4eb0a7214124ecc06d2195270e4e18520939314ec8aa49c3a1a601bc28d43b58efe19521d9c3b507d60eca12ec25d0445256e33a82cb048d14d60278534929f19648ae4905807a199c242483589d643423f6c065028e07a40e1445383fe080422947458a6e43b2345c0c70dbd17d636d80d28bd71d1436f45c18e621c0a2d2c01f216515be2b789c902b227622b7c15d02b6270a229c22d009200aa096c6b90e661c0a016ccc9005a30b40968453050a0a0c68b44538b4a349a096c4530bea17ac334812d07fe021c5f485c100ea01b42b786b90e621b7c29b851c8adf04b41ff808708a62fa42e0806d00ea283a262c4ab09c10ffe0248904825b114c0968bf5106a2fb2096c12d16063372096c27904ea)) (q (ReplayFast.packedGroup 6 0x4e7a9d6c60f20394eae12682e6a7530ca418d8b2ea437486c15853a780722cc29d2c54126454e8e59880a3159d48d63a68ff49bc737d46f1827b1bf139ae13d8e6a9bb7376c77f923504e237529d0c5ef0b054e7e20f87dd08d1476627e91d8a73b038457d539b8522211415853999bb6375476b82711dfd4e5e0fc81ef0ba2071a9cac321065a2c129c9c69f0f71207640e8458a723068c8c0538f918222da9c6c2651dad4e2e2589362a7131c0412d8308a70f0cdc1908b42a70b126435f804b05a14e0e00b802903054e062238468a6ff1a6c381537da47e3c0a883c44106ca0f1c9ae878b031a441a9bdcacd0dda2a529bcc32106762d5a9bbc5e726eb02dc04e537384fe0a0c1348f8ea6e31e1c46c536fa1c646029b6c4a90a3d4dae35487bea6d314ec3ae53678abe1e5c9b2c77f21b14d8e93086c10ca94d863e8846ca20b1104882928ca6bf17442d6428d88820a329aec36507894d6e30793588beb17d41685359844601ac8095357811a4d4c020820ea6ab3b5472982e51de14d4e01f808ca6a3438c10f534fa69a2fec1408c0ea69b2fdc68c82851a514d2e03281bca693346467b826d17ed4d1e84790d305ad40f62538dc78c16146a6e2c60b2079370e6e18dc504f6371a611cd571b5e0a1461153458d3e01b483e532191da318a977c063011a004408252e787b6064474f8dd5241f44348de51f98aca17da8f0c44118c606648824dd19ba209e41368eba9ba337441308dce9bb74784137826d1bb5478676e82851ba1461e1c6840ea01717446864e6b8d6a3b72600c1a5180229a2673cf971bfe09e47a84cad8c1e088c9909012992309ec75d4c0187921a7c83e806d043d251603281c28de31e2c3e7403980722ecc21289450fa247cc4a287d100722ecc23686f115f62e6421c803917660c5419f834d16b24c34537cbd701c2361c37692e7105525164a28039176647f401c8bb30de22bec19f834d16b22f5c1d7c43d075d26a603888e6928b1bc457d894500722ecc83f89a8851b0a5c184903b01ba1bac146821893532e6421c8b59261a038419089a90fba21324d4cf89252e39aa4a2c6f115f62e6421c803917660cfc1a68b59109b0ebc5eb46f180722ecc21284470de220de3e884689063004c0e146f180721bc45d98425102b111c23246f1884a07f401c8bb3088e1bc41b292ed137226d418a833f069a2d645eb843f0dda4bac65c8c7b07920f1c47881b5049a239c42782e9199e29ba378c0391766111c21286f108c91e46033825a8de32e645d98447062a0cfc1a6930d0de2095494b8071043d1bc65eb8b590dda10dc2238ed707b629dc3078c3d20262f4c06e8c63202e0bb21d7c6ed1b0e0a36805928c807b199c01e91e08073114401c846f05190a3e42b8814851b114498d8a7707c600e4114c7e31e0d00e698d8a7700720cdc1f18ce6844f1b64648403996b210c4192931b14ee0a3c212810700f60f8c11487d100720d9461a8bcd044e202c40a8837051a09341d78afb1ffe37540708bf11786047472a84f900c63bdc022808c875f112c1e2818d037207942db8bd2851b0d9414682870d4a08d41ca815303ce16cc2db87bf0f3e2f4a113c425186a2f341b292eb086226e44da81fb201a361c57d844b044e093497783c6844f10c48068d8715f6112c44a884906ca0f8c03d8325137226d430783af08aa0fa417382e901ba1f1c600822717a606342cbc5b70b2d0ebe307887110de20f440b8287046a0e540a9817902ce077c871818d044d00e65ac8325086229dc1f1930d173226a422a83e907ce00e499f8afb047720ac070884f05cd00e653b81070072213442d8944807329dc03d83af106e0a1c14688150e0a0a8c1b9810705d21bc43c8865f032a077c01c823b10621a9a1d7c84910ae0ba43e383ae93532e649868a7707c62d64218810710d6403442b933f128b35543c8d20f17a508a698d8a7707c601ec5ac8431064a0a3c212810707ca21ac438886f201a40244248857107a205c6c38afb04520d9461a844b179a1e445e987c98f3e06e41e447918b6e1f2c8fc81e484532d641148b9886c706341114295a47e32b2114c70518c6093c14682870452197c14a8363128a483c4d443638f221f2491786f106c61bba3c8c78f0f221bbe3f29186852b0a5437782e8a68301c48a9532f819e4552672c24f19c9483e30686b50b9a150425384e709be0114046806501fe42268b385a89a1b4a7c829825500e216b2656d053252e147a511c36525d640a43e1932e851f0cdc083828f08de1f8c66b8cd91dea288c814835a94474c6c147846f086a288c435900d195a29dc5cc905521122bea656c28f08de041c3f18d0c851f4c6c1478343195a29dc5cc83d91dcd36566c38afa9aab06543c983b299630b9c1f683ac851f4c6c212934106ca36545ac8a77159e105c21a83e319663b9c658845510d6403442486b51b0e180c57d8bc30896483c2a682c7081e1bac77d8e2b051e35529a1c3e31e0d36569a08365086a041c98d84250fa226d44dc8acf16b2105c22d886b201a40244248d870c062bec5e192c108961b6c3e5878b07920f1c0da81af11ba093406e80f91d860b9c11e80cd1b294d0698d8a7717320f64986807b1dae35646ea533ba676070a99cd33907ae296299fca7716b22bec109c21317314cf61f18a76a677) (q (ReplayFast.packedGroup 6 0x464486a922503f64d5c9de522580722cc49d18acf083a4c5c102878724494646973841f06ca00e48c893b9159d4b9e9df8b9915f6041c53b90d525cd4efe8c89025159d4ef65f5906c8e6b063439a53b982de361c9435339a6722e041ed8a60a76f1bf495853a984de37fa9d3c5370a414e7614e80b919d14e4e04f9392a72b129c844c60b21112bd60ca819115e94e4e0a9820ea7131bac06e830ca5234a44186533f902e20a299ec4890b054cde1968b30a66b19c4370424182f209041cd53298d524e4a991cd270f994c6614e928a8feb08c4117830a8e571fd4395530fa4820eb290ad28d08824852985c39518e2091a984c6750dc14c062f19322a5f31e4c3e752a986ca1e143bf8cc4a2471f1489152a18dfe1c0432a50e5a2fe439293ec5590b8a48c62448580a3e31bac946519180724c5c98c9190a3d306d40d7802aa26f44dc0388308875310ec61883a9042d363e3e18d8ea2ff011c024839aa2db0cb419d8b2ea26f4e2418750d580f629da83dd353007e00640684fe1a552342215cc42705713f4e2b085f68d9f183c81586ce9a13105422d4cb19052205c0f1423599f2109c0fd902518921ba47e9412196b208d409087d1196234243f18447084e119418a93a70522183c80980dd17ae10fc37682eb109e23c463d4fd3a0f64592761c22d04660e5a684ccb1046a109c0fd89b51372183c98d8cf9179a17fc5e1853b18921ba48b28d0902ce438c015807321d936e6290851f09e248c23e4c44b0f9136563c390d485db1e1c1764d8798e247a41ca4d0982ce438c1104cb182421f44658884d96b210fc4268afa996304843e880391962230c684917f1662105422d886b201a36545ac4d0999622eca672c441201a40249804cb18fba0482638c3950cf20e625dec6e51ddd2ede3c585b082430484083803911862edc98d933d06a63b9a5dbc12117652e26307930a9643109c0bc839b0092083a577d28b00552b661b28d08918736e46728b428243048411a8427270200e411dcb3116b22bec5eb831b052210fc070823a85db05f46ed423ba4fa361a109c3970cea432a090c2350242084c53b823b046a109c9c0803908d22b641fd844321962b8c31c824f07b6095c76b423b846a109c23488c3046a109c9c0843f05da0a44090821300724e54221823a95a7027c82148c3846a04841098a77046a109c03d846907f6110c1cc8b3902a6064484583db03bf20a440b81de85db00e411a8121042628ec582842727022b4c21e80e1266e20ac414884f10b60bb4984843d19622c4c1b28443072e0e64461846685db00e411a8427270204841098a3b272a00e45828ad3087a4cdc414885b1056213c0708235084e47c404f807b19622fc4589852706ca0e5c8658c410cde14243ab8b210dd613ec27c82ed1fa609bc7f0421398e20fec94c4121846a109c9c08afb046a109c9c08b5902424e9c01c913714ee084c04f8d2f014e0384148831b087e19c457783650886361c4158829109e1fcc173824d078e4d743c58767031a1e7c3ce8b890da2083c2d290de97132edc2cb8bbc95df0a4418d930e84270c6c8b64121846a109c950809f27024e9c053812113922bba090d2a1274e029c5ac8291261208d497c80e1087e084c1b284431b0e20ac406884f05ce0bac12686eb078e1e943ab852700f60482109c0e1042620ac414884f10b60bac3758ec317114c962a68756971332c45c4530f887e08ea658c191049e0f6c658530980724e5297cc039226e29da950c46d062a00e411a913716b2109c9c08a7722db10fc57d8d8701c245b211dcafb267e4c3411d51f1887e2b4c070933722db01ec8515137884e05bc943929907f64a82851d1f102393b0e29d909499cb0c9418d8b18846b08d4567481f849a0f1a11ac039020e207c2288db927724c9401c93a3103e36e45ac931b0862105c01c8b310522339480689b9136a041c6c3885f15f60d7c0fe860f046a0fc41fc901326b2088c06e80f9276e180c98b8205178620d40a984eb0a7644dc1cd902d1d8641bc0249092903f207c5d9501180d606f2672c41d103620fc10290a3056108d620e8397073208d40a98ce4965305ac1cc481f96522d6420f93250072207c9d4901106ca0e5c1cc823502a62cc49d1841d22d9486e14882b0a02300e45948b59103e4ea420f9325274e0a445cc8437014610749948153040a206c410885f108a0d7c98782b09bb7171c808481f96b2107c99287dd1bb6111c2338315103e0d941cb8399046a054c9d3841d014645b61488ce5a436081240fc7dd083e2d646ed844708ce0c54992803916624e8c9868b9914ee1074148843700f6207c10281532651207e1ed84371036208440f8857107a205c9848ce4a147054c97c4ddb8fba107c9928039020e11a48f983fb17320e5c1cc90cb049e013431c86af273a095c6ed916d1ca12ca65d990a3083e4c9401c8b5927522ca49d352fb8d6a1f02594c41d05224cd41af843f10be028c20e8039103620fc59492faa66b028c20e8039072e0e6411a921b1651428e20f932500721f748f9846907f60e5c865863d0c7219bc85193350f414c969928acea777434c00790e4a7730d643f1846f1de94ede21f82910636206c4108849101a2114173811d04c60ac29dac44720254ece3c2877f19694ec6240851ea75f183c958539f888e) (ReplayFast.packedGroup 6 0xd145eb8afb08822d6459886ed046e3d94a0a853d1c263b14390871d18f63dd447688f12832213c1bc92e50f4a3dea7b2c291056649fc44c941a9c27310493b8855a1e2142240dc5db20ae07e2122c46d287a0d2c1a2881b17ae0914783463b846e2cc2122cb5916621bb411b8855048a47dc12186390c76003c042907d0e06384c7c982711fb521567b293f51ec61c84a0a853d1d89206e5678a77287a2eb418a834b068a2f5c57d84410886106c5ac8b3105221bb411b881b10aa5004301941b013e2f0c44c853d209a45529e5c36102ae4f2ca1f826328554f2e1b0841b02ae422c9e58386a87f11040c8943e975b183c2238baca87f4c3c845481b887e206c407941b10bd50f60c58a1ca8770d84a0c5439835209441e55437a1e247ec107512782e2083a516ca2d224d399ea068e670ca94046038906295eb50c48084a2d95ea28b2150c02106d60a82a1ac0c9077b05b4107414d877a05329ecc42f27b150ce021808ca863008400d81049ccf169401281049b87370c1428e669ce33994738827d1b851db628c850f09bd19de33b8788829b05343b68370a85f0d84920c439248150b606e92bea84f19c43c4542382da508a43ac87518c50d8e3078362a8231e1c91353f98332211a97cc1ab00c607da8aec60d22b933b601f81ee94df10a4676418b80722de4537818b1e0e41861ee8bb2909b01c4830418b83164824537884d27f2062a911c44722f529be5eb8a6f08dd45b621d92f894df0cec0c5842114de3b045cc83d31dcd29be0c58421067e47cc9c08a6e9a870f4c911428b8c1a444a0c5c28b22da062c08384511a854f9622493e4a74708dc5974587a3ca49dc878824b23f6161a0c5c18b05170a2ca08529ba53611a2145c28b27462ecc5988039046e2b4ca1353a385162cc411b80392746509e71b90f11da50a2e145846f284e1114937542b887606440efc1df042d50a63cf81bea84f108c08383571d0a3b04537515b846e3af2145c03916f20a2c01c8b3127462e6411b83d306eb38ac8788ebe85170dd45eb8039020e2b3c5d993a323e611b41f9915b14d20a2c57d4a6994d20bd495f515b959e29dc0ab83e122b50dd601c8b7922da041c1ab8374a84b1bb499bc29110c10dd601c8acf16622d64148843f06ea4cda2d5c60b0b55508e0658208961f104c20a8b0ea843415457d53fda7fa2de2a0ec7972839507e3cb855f0b4d50763cd92d4a723438c9c8802a8ed71a743b5541b91da212c3e7878b25c9506614884190fd53a162118e849a231b6c68853b98c164ee21bec8990fd60df415953f5919e1ae49fa481f904e20ac3f5884f06be207c17354178dca3ce4a0acbc316621b145eb54138a1e45529ecc3d127b1504601c8b78a81f19d436f540d80460074082540b80f207c21d8c3d5076121560ab841b10aa0e1a3b7c76f0ac20dc2a04c7d124114c8e2208d788ee310d499145638ac61dc2863c43b25f21e4c0ca90c6a80f38ac77d81191dcd50163d59404a2c71efc8b187c0a80b1ec43b8436f8f860dbc2075403a01a40248335401883608140ab8a76a7ff1d842878758a7fb0f445cc53fb8ba21e7c3df53f9888e413a972c3ed06be4b929fbc03f01a54fd631c8702a7e7065442353f186d60f229f4d3e910d521de3c9887686ef40348048121251a03741bb53ef80460054068437581460dd21bbc6eb06250dd61ba8376a7db1a4c32a53eb87e60f221bbc0a3083a0ddc1024919a01231ea1bbc37f06ee2464158437588320dd242ac85507dd4f8e21f843b16710dee1bd82b0a2b738ac73d8845808e456a1bac81b1042217c4228374a5cb0f1c12682e886eb0fb41ba82b0a5c7175c3e0484788761e4c8638c6290870b4441dc67527cd1fde12883088e4b0ee4184471586da117e3be90bc851700e45bc8b31046e0cec14592e505690a2e220833b00722de420d883f1086211c80690091076117c3fb8217040a06340a992e302461c9438a828b049a4f8a972c44100722de4598823706761c2439086c517864b943e7878b0bc614dc3dd91e51d894b96220803916f2106c47688f111e6203c406882d040a048c9728216a7d3403409053d181464f429f3c04304914f96806900919ca100c83353e38de20f2a9f0c79f035a237c240935e9ccf09e473353dfa67a17b484653dd8c1644529edc6db13914f669eb8876a6d31bf49b453d7a59e11529eac7830f814f4e2178458a66f2de499b8b3127464f4611b8e4321e23d4a833c44120cd4f3e020818099eb10e467a53cd8d221e828dac051236949060cc83b12482085a9e5c85510514f269e48b5f07ba2e029e4c3d307ae2d929e3c013003602329bcc7830ca929be5ac843f26f22d649868a6f15f54f16011801501a54e369c68efea78732e43d593c188f611d42c053bf8092011c1ca459b8b363baa3bdc1111ba51dde3bd862d0eed4ef620a82b290634b9c41880d4a773129c292531b801e060a98bc399009a0e5a973c019001e0352912c025002e03428c8c441042d30a62208c288243110410c40398242415401c45878a0e17b42c350d5884e4ee239ac5e309d100e609092e708920d9486a8bb3263629dc57d843300722cc439a886b07c630b239acbb3086640345f682170e6a2f4a883d30b00860e5286ac41f0242111497384690fa247f41b28afb020e441c67282511036))))) (q (q (q (ReplayFast.packedGroup 6 0x113c6f980988ae317a42f9851a822f15044f3895b04261e1c0bf89e7020203ec67c90e501ba045c043920509d6140c610850508ea125c36892f526e6204c2ed85c70afa15c40e0839b234241ba409c74309ea0b743e88705203e41cc3c58813138a507441a84010fe9204e4098eeaa6e711243fa93c3217a3312902c21319f24e8a4f3c7dd06a6279a04cc4e7095201bc3d081050132363a4f3c17f0fba484c3a19204938b485c4e285b913cd484e35a875aa16f107c85b4b298bfa279212ec9e914324784505417f8426183c08180ff0f0e09740bf864704561d3c9b9417f884a2ca41cb839b046605fc5c44b29884a03fc07c822d047a438c97a8b2884bb1504109878719f2439412e84eb2119097610987dd02061ad42eb84e709d212a4248835302061d6c46a825d1f1d34be2138d2ea3a708b411891d281a7034c11e9213277d4d76273876300de12a48478d8f26b92b660fe8ad8a6f303341ce8508a6e741f49cc534fa69e09fc1418d48a1d3469c22e4df38c1608ac212908f21d2363c9c5436786ce37ca99bc42501f60a5c8e382d30092034a941c23105a52e762fd85f917393c9e2fc89a492bb19d437348139e3637647938f250236204c4ae5205a30627ac9419378a3f31b0c01651c58ac24712862c6a125a919ae335866f072d383e2fc8ba8876f10ec86283b69bf337e452e85b9174537e62dd85b514bd36a66d48a6d0b722f226d4c5bb0b6a29ca12ec51708ee01b408190e304ba06bc829488d8bfa17ec2fc8abe8427150410993a50d6a178c3d884e31bf21094707874b06860e746d484eb0a0a146c161860f073650c44464da98d7e12641cb863906ca36a46f1439d80a20e72707c4250eb6412c33993850d7e45426fcc2130a821ad42718dbf988243ca4c9c5fb0c9717e44c942138426192c1a188c5890223124adc2f5118b1d449cc464b8fba084c3a8835305ea4e62109c5170a26150410985e30d6a13a43ad86730d8600b43258499240a091c87941179b7e045a1b3d37306ce09ac1408df486cf4dcc6fc82671c1d0c0e1b391f884274f8c25485170a2611dc2a086b50eb61b0c016864b060613a43d587b1118a084c1f8895b21320e6c82380db07912316119836925aa4e8a109c213072e0e6497586d3045a060c2b186548607150435a875b0d8600b4254851708ee19cc24c92050da2091c84c822f0902411c181914925aa4cdc1b292a90ac5192e25385410026192c25c87b122fe500498b83f9084a424c2fb85650c7a2312a00c01323f1192e00986b509d24b34339940107f2109432585f6a803004c0278051072a47e6203836923f14f8e213806f08ee4f8ca0087b12836024c106541b884e4bd41cc8397045a469aa00d3e3084e150435a875b09d219cc24c84ff04194f8e9f187b116414f8e15c8179084e150435a875b09d2358c10753dda77e03629e5c0c1005546861b391a091ab190446a51c586ce47126ebc77b021e044c6eb53a38bfa4e362fd8ac0a6f717ec50a4781a71a3afa2bcc22b09d212a42bc93630f020e629bccebd1dda09f46e951838022003c0824f9b85aa27ac75e8ed504c6374a7c7c9eb1be5071e0fc81f702c6071a7c0c5fd1edb17e45634d638ce6358a325c6e70c961592729c417082a2a323bdce530ef63ba27a5c433230537ae620943309d1378e6f58f6d1e96099413e8de29edb37ac142826f1bc53d2e6f382711e8d37ae6f58f4b04c209e46f14f4b9f1e098c7074deb9ec23d2c1368dea9c3305cc0b190e29c0b381470c826504fa37da70ccde904e23d22702cf6d1c32098c7cd439d884a012c027839c9b7f36fc71781151bad36fe08c811b1b7d045e77481171ba537ce7028f7d1f020a146f94e05a6f238141378e00a6f309c41368faaa6bb19543fa8e66a66f144c3b55293834e173c2d4527f80d601b49ae526989be499633986e6a46f098475e522f8bf62bc24f7c41512c127ae4f589eea16717ec5d049f9884e07ec81990b3081d0b8e17182df1dc127be4f78b01065a27e24f5c33713d5419e36d853b265d4136062820c9f27121c10c4f7b886e48ba746c5fb0bf22eea292c5ed0a49380e7378e0303ae3a327b2c8930c2d27ae18f832b13d539be7d48e0103b23a2a723c41513ed35767378e0d0212391a6a7c0191ab927be190831713dd2f46804900d052e0d042249066979703cc95e4b9781e64afa10dc19904352d5e3be9378965f13ac063853d0a092106934884118f50ba680690091092085c3e782e9031a4992566c44b17812a2621e8bec94370c5c5444245848a2de2395c72b11e1091612284230316286c5978a1c94372b3450d8245084650f49058b5917322cc457cc43b065e1064a124acda4e6091250dc2450846062c50d8bad24da2be4905844116ae49cc5cb8361159a2cbe061834b041e41441fe82d105ae013491b4acda7462cbc20c83170522505493f4ab1a11620ac42786ed0646093c6a7943e848b09145bc4a95865e1bb49494a8985220ba2122c46d287a091418a834b068a4f8c5668ab115122a549bd8419266d2b36a1e834516b250f45d68245062a0d2c1a28acd27c62cc4376841b052221845cc4acda7c62b3457c8b2f16ae2e5c1e983612796506453a882710b233d410b922f0c022f440c6878b27ba2f2a122cb79088650f45d6824523e611b42088421062a) (ReplayFast.packedGroup 6 0x31ea590c06d20f12bbe6e18e7094af1e1c66e421b8872086a462c423270121860b292c89027109c61a47f581f64c6237fc6ff26291d8e204802d0d860fdc16b415588e20552374c43710c119f63fa8a568ac710ec906436f885248e2166c06b1d9d05162388144847f10ec59b416b83fe0dba04ac23f012a0d3c2a490b5012a08fc1a782cd0e721be437e816a89ff03cc09f42cd8d6a08fc04a8549069e05043ad82cd21e508fe11f87410e7202542a4813f11ca0d9a11fc23f012a13fc09387510e96158c7fb93a28ac715246df85088a6b1e1c9e091bb14e247ac2c444ff812a152428f823f0692231211fc0950a9204fc07480ef0282158c23b823f084e02f4062941b25ea1ebc3ad85351b0d08fe04a8549027e03a40a0823f24261d0c7b980d909fe13a22b1c23f274914d646a91a727b9144623b822f218909762fe8938847f08fc3a180950a9205041ff90f2847f02542a487b50eb5071e0d69138830705cc11e839482d741f41b3409982c6471204ac099038e05ac3a0874b0eaa147c04a84b924cd025604c816b0e821d5430981c70e96147c3ee87ab0f62436423b895b0ea24e8c0fd8427041a45945908ec30952306425c80d5012a1b0432a867d071a103c1a982f3273105ae0e38099047e1ccc39f816b084e1ec4761818309d61404962848b097232d48b38f8e83071d3c0b5c535047e1bd437e873f0e721ccc0e3816b01321f443d887ab274613ac12e83650a2210949bc92eb07321ba40c180db2706158c85483ca8dd315f4280451186ca1cfc3998f8109d6140485e89c9258a125424b881301a1097628893a304ba182c876905306cd08fe0e380990f6214d411f81fb19f22c843b1853b0dd2147c23b84ab28351d8e11f874f99f23a3211fc1c70f561ec411f80990a82147c309875b21b24e8c36d84eb08ee12a425c92d527de140a369c43317d91a4e03890de8a6b178c0e343b58866427211fc7b5038f1f740e3823f06861d0404c87550ea2147c2409398847f08fc39c80990ec61bf42408366847f150404c816b038e14d43ad823f20960ed428f423f8eb61b0c01686d90da6147c23b904b084a1e1c8398ec3197208fc948844e876b071c369847709520ed42744535884a1d3c3a185350c2615e423b86930d5e1ea43d78df292b717a42f985208a6b1d3c29a47638a82139c29ac7390a3d0e4e30585a8847f147c23b842526da13a493083691b1e0afc1ca853522a1071e2a087dd12b607e40b7816b15de1d0437a86fd0e661ad40fb901f09ce1d8c27484a7095608fc0e3848b18a21ef43bf83932152378a628c3c306cd2bbe04c86b512b605ac0fb851f00e611dc30981f902de058c0b9901f26da13a425381c718a21d2c6e086bf0932035c29a864122a22bba6e0c4eb091614140688023012a1b0432a8cb926c931463ad8673093231446b1c22d21e5314696a8c2f26c914962f285249497006400780d08d431a8432a495b94961ce439f895b2749292e2a080990a3e1ad44adc4ab1bd643ca409c02319691dee27f8d628e9341942d345118ef6375c6e0811b1cad08fe06b86bf09023e6a0b5c5110bae14440b587410e7e1ce439987490c1e02643d887ab0bc608fc8768812847f292c11e823f084a15e423b84ab12b632d41c68563030600ac85c80b705ad256e212857914960e6411f895a8a2305ac3a48741084a1ccc2bc86f50e72183c0fe93a50ec614449d987bd149608fc3b5416b8e921094307809918a205ac3d887b50f563b0c841874b0eaa14842f690d91833147c9b684b918322e22841c74902d6183c04c90829ad735ac4a75083884a1ec476187b518a215049b685210eb649842f68f8f86d250120b5c09902d530663c28c189be743645c44c19847e19f25c4c65505364d8a0b5c60f256231442a0936d0d6a4e9429084e9094e12ac2788df30f0e05ac5c443b58db210946b186bf0932474c02783b4971317b42c2416b82ee05ac46e91808e93026460c87330c1e1d2429084f125621d0c93284e90f621b9c33a8b88983302643078c19276a38be82a83529be71afc6f9877f0f0a195400a84989be7183c5c44c198a82306267ec4f30a39306604c86b50eb6458437c89c506cd2e2680989e787f60fc41cb49c5a47e4ae483e495b86d232d21cec16f03f1084e30b908307c905fe27e8e2e813302640bf85190e7e1ce44ab417f81321ccc3a0817f084a15e437a86f90a321bf439f873912b6084ca189183268e007c9d98a4b047e399c1b483990a26060a109c0990e821ce40bf87330dea1be428c873f084a15e427384e310261eac3d88475073a084c5c4856321c5256e04c87410e7205fc39985190e7e4cbc409c4e709c61ec435f8a4a8af308b49414517884a0b4c8f782d68a27178c273421389c611d4245865482ff02643a086fd0e721f744728f8e822f4d3c9a640998a82084c08b8787013233e440986db0a26175c0bf4513a2fe42fa0bfc213022e02640bf8cf910261d0c1a186c3005a1b4c1138297084a474c21284e726ba144c28b83fb080215e2409c227052e0d0c3c391c722c2292c99b80cd0d521ea411692c526c6306485e4099842602643a1874b0bae41cc9a283668133084c67e8213013201bc2eb93a48133084c08b817f0fba484c3a885d7211e1b048c18cf9217e473c0828201004a503421290731972)) (q (ReplayFast.packedGroup 6 0x4a46a28da1050a09bc1408c0b1a0e349434f874d214e0b6c6cc8d9d1ad631ba094c50f09b204a4319865b0d021dcc25087b91846045c3a686ef0e361a9c459909b07822fec1378bf30b4248145f343c1878218ca287c63300161eac6a9828509b2307a094c00b094204a46cb8dab0f4e36b2094c00b025219746b78d610f4e35c2094c691116a4124094850f19a10f0634083c08a1f002c3d38cd4825335846a28d9f0cf2476c644803b090604a42f985e90bde1d3428746918d02002c3488d451b42367c3d186a71b461c14387878d1b391a46348800b0f661e9c6a947b3850a13643d38c1e8d23354414286908f5b35bc34091168e13449462d4657a78e061a287cd991a061c22005c5410cae136400584a10f5a143c66747ad8cae136425093988caf002c25086571b2d1e36140826f1a4a034c68346579b3a195c69282811a89195e0698d0704de3512287c0d3022d0e0e685826d1a91034e3e282f726fd002e250800b01a61f1c26c8c2281a71e2c3df400b8c66002c6a280d30e9a04a61408d2481a7002c3c584a10f7a002c3198d99129e22cc84d888118de22d48248d610cba0e0c31c87c307f2101c8ed8c89274200ec3c4848309ea13f46258d87012604a4161845d01a5002e319861d0f621f8c28786570d1235bc35388b308e6136437786b70f1a0a140058d508f1b1adc3448d6f0d4e22cc2398c1b00171d9400587e48ddf352c1428c128caf1c1c66546338942331a287c3f90802489a1c1c4a10f8a1f0c11686330706195432b850f0f621f1c6d7450f8d1211cc37786590a1d1bbe25084d9022e1bbc3a682851a95195e11687c30f8a195434484a108e6331c6b7850f0cae1364377cc130e9a045a32bc4730d1235bc32b850f8b9a143a32bc4a100f2045c252c74d19950e0e25086750706332c3838cc68707128431986790cea18fc32b868907f208b41c18da71ad236d435388b51166412484d8c5b079a22046478c9f18ea01340f5814700d600ac0498c53006e12142b3820d01b50e0e31985cd0d6e19e431f86570c661a243c584a108e608b42528dab0eca35241c1804d0dde22144dd86368ddf1e2c2008407079a220464e8c7300d607ac0a390df038644fc83e83c6894b1adc34484730d4e22cc84d800b0fca1d943c684a50d23136460d400b8d121a9c459909b0016452a319c6890f16128424d84730bd217bc6cb8d610b4e18cc33c87bc8c6719743e285f30f8617a42f7822d0caa143c6cc83ff0e9a1b7c6028d2509ea00dc389917d0905143e38386b711ee26ac3c686ee8943150c26b86910942143c2f4849b0bde1e2c2d3866f0f8a1f0c11686b50d5a19542d28025002e315429a86331a3a34942c6899f0ad615a464091db1a6518ce2f4849b0bde1e2c2d386330b1a09fc6a2463393560cec481450f8942135c348866f0f8a1f0c11686ad0caa005c62a850f1a3a09fc69d450f86e601e428787a50c6641949a4875384fe09a467d46338ea609fc6928d33192e077433285690c651d4e6a88d45193219942b481d30c65143e69a827f1aa5128693287530e9a135c348866f0f8a1f0c11686ad0caa16940128017048e31541618535138212843d6890b133a143c62b8c3b11ce09b4619450f89fa04246b6850f18d51eb63e28db318a6239c28787031a1e31d416e868d0122042445e470989fa3012250c68709ae015c37684a1110a41243d687a90f4a1ecc3848d691b3244846da47b39ae6368c8908dba8f5b135c24d85e90bde169c3a984d70a7e26944d9896d137216d419f87d30fc6368a348c66f0d2217ae29b85ea8d23136c6098bff0cc21ecc60d8bff0cde1f143e185ef045a2f8c60f86910f5a19542c08c0b0ad226925f1cc1b17fe19bc24d87c50f8617a42f7822d0f162f8c3da85811816169c2b4858d133e1ab432a4be38f16135c3dd47b397fe476c3d98be318161e945fd8c1f0b1a41022f5c7c50bd5499691c85f30e9a423c28352398be6140c1ff8500a44f1d342325213991a08b433d86a11a1609a469445058be621ec8568504a41b1d3468e51eb97e609ac5fb4c8d845a19bc8f543839b5635946d68c8d0eca0e0a350c7c50f8611dc35051ef8b1a12722d0c5a123dd481602f914aa3df1f0c34f83c30f4147ae3e287c308ee4fb28e9c049058647160938fc08e9b1d348e251cf88ee1daa8e3c26f1a1d47163e282c5261146ee383862aa3431e6c2d3517f83b616f28b0c5cd0b4d45763e287c3045a11d433d86549adf197432d8d6ea2a31f5c92f51458fba49aa872ca1f0d8a2852471c423041d1e562c686890f291fbe1c68148800313dc33084a10002120a1c1c3830fdd1c9602088e28807100c39250d988420d3423550c588620c9c22d83e905d537c63048447044522760c8908b07aa32c2319d1a30b1e18cc2de877911ae2272673cce704da09846f850bf8db62cba85ec2611f1142b61618c40a13b074c2c785bca11f0b0c6d850838d1a42b2825c7a91e0d3fde6e88f9b9d7e3b5c1318dd49f1f3ec42b48fa29c2b0f7422b4e0b9c1615a470a4ecf8bda1602761d38108da10841ab4e7180ce41f272bc01b263537ce223915c9bd71f749964dd78022003c044881a9b874b4c36f87c5228937061b093f29b7f14fc8484cdda7d20f92628c3331a1130d61b2922698330ccc22b4b37846e3b12433c29110ce) (q (ReplayFast.packedGroup 6 0xc543758401045a1a846708d0b20760b845a64009800200240cd825905b612946bd42db991a136c60142598336002400084bf1af61ab40008d3d05b608b43e187c50cde195400b91c1005200942d280011ab609fc1368d1f1a0249948948d0304b231b4621834109fa042448044bf991a331c0cdc19b097e0022285c065237112fe0008cbb0a16333a0cdc0090d4a16bc3648117001216bc28786c90cfe0b6c383819b0bd6412431484bf050a1bbe69d8d451aa244448ed8c848c53002416d85af0a1e1c1c33f86c9033617ac8248629050a34ec8908d448c53002425f850e8bd719fc38386b7119209c414286ef19f5066e16d865903362ffc16d86592092235c1e08bdb0586340c87886790bd60dcc3148c1a8ddf44bc24046c985b6196400084c31ab6347c26c8d77129e22d482488d7078244446218c870586476c8788d8306e618a62b487768b5f002428784c30b5d17ae25f8c0a8b5f0c542d0c6a5022d143e0008cba85b7000416d8d7d0e9a347c2878d7b050234f2287c6750bd50b6e1168c8d05b6369c33a874d0d4234a46858269094b130c60742db894a102c20089bb20b61202004c001045a48e46ba8c8d1b1200246c686750dce1a84691826b1a09002600482a31abe00046ba8c8d1b12197416d8d41000235d464685af1b110b6e6c886b70e0e253c36488b4801300046ba8c8d1b1248e416d8c470b42363428780091b25143e6af84fd0a1e35022d7c281050a09bc6918c07214e3412287c50f050a131c60345a18f8a2572287c7731abe17bc6c284a18b0215a45dd42db800235d46468d892472012412390f107f2101c6a08c71050a0a046038d230b4204bc28740d3a08a0f02000c0010941002633c8247008635041428c0680030b6c004923909361f142f987c30bd208b43d980010cde1a3c32a80172382034c35a87030a3a239417e81030b5e34b468782671a9516be20084f7132e2504390828c81a71f142d7400185b6000427b84f901a6369c1ff8c4e81a718a43d982db000213dc27c80d30e0a002491c86e71b4e314c68191d30cf231d43d6870e81a7002491c849b0be617a428b8da718a6204460240018f660b6c00492390002145c3778da701a634a43918bc481a7145c6d3866101a6342c3c691d3133e313a377c009093618a426f84e300861e9c031812b0afd18a60048be70f6500063d9800924721c6c00083ff0dce313c4af8be3184d000638287b305b61bbc3a08c131b4e34a400088f6800721fc68540018cc2017408985330c5222444478003117e412484d88070002038c31883170d95304e3d986ef0e8230160048be7893617cc2f4851d17c723944ddc9bb19ee0a0467d49bb84d609bc68c49ab986e09ac61946ef8e361ecc0049239093617cc2f487610dde26ac4af89bb23a630cc1378c3a937731841378c6692bf126c2f985e912bd26ae24d85f30bd2313c408c0490586471428e471b8e0a1ecc16d8009093617cc2f4871b0dde20446d38d0b0cc2267e89283c09023204416d471b85b61c1438d87b3001248e437388111a5223de43f8c7311ca342a43fc2671a91204634087f18cba1c5a38dc05d021a3a6228bc7c5281d0b6e004923909361f1438d8d650cde145c16d8d688a2f1c6c6b280091abe126c3e285f30bd2145c382870b0e4635b468e87e58d1e1c0c17e851c8a2f145c3d9c49b001215c228bc7a70d861c6c6b2866f0012357c91c87c508161f0c1fc822d0d1e195400b82470a2e30fc16b84fb0e7a265a28bc71b1aca19bc11687c30f8a1a3c32a80170492091c4728cff0b4a002491c840b1a0634741348bff024a50cc81285168f4f00243c6c49b0be6433a38dc0091abe48e4340871b18d61c3c44588bb0f1a347437391a91ad11b9e3e28675058a1b9a3c6c2811a751c6e004849b1a7609bc67f88e50ae11c3e02e914a8ddf239428e46918d1e15c2319d0a90ae11686161812f21e9143e0b780d68943002465f43c1806e1fc216dc6df0e6215c20afc8b51166412484d800080171ad46c54009801616cc250849b09ca128402182db0cf2476c1238cc702be19740048c8504de0a0463f8c810e9a429c1618c8f192630ac4a7803723b1057e250800b198e1a0469d863304de0a0467f8d1d214e35b44a788b32136128c64d906523de35c2004c4a100160b6c66386810cba444443c9049213622d425186a70012057c1e087a319f6355c135871b0b4234620afd1ef1aa50026250800b00860b6c8e58373198e444443c909b10fe20440ed815f0012452a16dc4a1198e143c00586810d22128c65180431aa209bc1408d151a6641943a68135214e36d48cb82db1b6d1a4644588bb1aa209bc1408d151a661d348538db5129e36da2d0c74d1a95143e2878cab04de32ca287c00b0b6617bc2c08d6f0a1e12843de42db9ade010c1fc8407129e1c1c44086b7116a22fc2d081e907320924121863905460b0c16d86cb184e13f463545a18802101c1e48c5d05ea3562287c68100161a7c832850f094632641408c97214e0b6c650888118b9143e2f7849b0bd2002c2d990650b521a0444588bb0d4e0f042d086330ad2143a319cd3b1ad20a0490645a18d021c1c38f85a10ad235b48538d1c8b4304a465943c1a0ca326414083c1192e1c1c8538ca08a1f163c5e443c1992e1d3464f412983aa468a005c00b0c66) (ReplayFast.packedGroup 6 0x10e40cc8bfc8d9317f42fc89308d8f11e423a873b0e621402350c2370009010e1958d088007010c001469f8bf6267234ec5fd0bf624b2348c44b034a4742341c7870bb633aa314c1710bb618a2330c43108a9196e11b832b1ea518d623c84750aa618ce06285028c630314697462b818a083a314c47508f6160a311c41f249d18767ab8f4f04d237ba30dc60d2525186604581f88bd70d9422183c48bd30d4423545a5831a1e2c2d6450f8a6e169428041c78c22191c23b801f08ea26442f489a50b7616d448f89b3038e096c4c483d70a1e24e40b785eb1d2e3a447498e890fc61a3484187050d6a222c74a88bb235d17ae23b85bb123e16d44d981c713120f5c23a856b1ded143e2da89b308ee16ec48f81c713120f5c20b93d310d640248a8878b0a1d17a623a847b14e116be94688fa8b4b3ffc37045a1822e3a8a1e0c3c11f6d164e22391de8ae30d44470453386a211b228bc9c10fa626e2287c47708f6462a282c9c10a5e242a115c607045513f630385f6897f107c8a244a5894a32f465f84bf1e45132e1a291fc897f186c81544b788ee11e430780f30a3912b627d8f0c894b187466b861d0c32336481544a18a9a362a23fc03f1ee50f067e285931d650e0e211926a85b7182431142ad9dd637640878e5884d7108c61c4117822e3a842c88f16822f163c2c68ea6808709dc02140d381a63bb413d8ee681a709dc1398efe8087000c13d8fa680073f541398fbc8003000c65f8001236a010c33d805126e1010e000804300a219ec46c404381a600048ae91b506e6159c26784cd096e045c5fd8d491a8a354469e865b00ae010c6a9869f04e233ea08bc001099a133c8ae81170d3e331c142826f17e5045e00084cd236a41cc069c0d3000632fa069c4cb0001002632c86a7271e18aa001c0010006134c000915d00121a7429381168013034c00486a5000241cc8da419b895a169a069c0030a4e000433d84750f8a1f0c25e86330002149c35f850513760022021c765223a42ec3bc40098006000426a8cc680070024000867b045a000c0218c03191a0ab2021c0030012000402192131a3e09fc69e40438b42000e0048003000219ec116887b1afa352c64686a1238e369a004c0d30936149c3e2800108ea1f0c33d8633269200048ae80090ea6126c2938691181d0026352804323d5000e293800122ba19ec2f985e9045a0024069826b0006303c5fb82ad0a361a6c0cd42ad97ee303c350819a8007000462086c308160fe406982d70a4e000c156800122ba46d402884750be617a420385ef045a14743808063024a024c082808d20de38648b481508007000c156c4bd000109ae000852704d64572069c52700024574069826b991a1a42069c0010a4e141435f85f30bd2034c13585d7182a139a135c0d3000246d429385050d7e01441fc84070bae139ca08919704b332cc663826f1955045e34b857081a7000429385050d7e46d433d84750f8a17cc20685e9045a1dac25c907280130024000852701a6457433d822d022e32343478002822f01e427386a10705034e352800900f2149c000915d0952139a004c0790a4e000426884b9001214144ab86be8013000426880428007149c2b840018012149c2878003090201d416d850f191a0004021c079022d000e2878c8d00020e0c0008271050a33ea000c0090a4e48e4000822d000619bc6468d5b0086034c6be84f70ae21f143e1868f0caa1ad44cb40d38012149c91c86b50a2d010e0008003191a010c68f80090a4e48e438287230a2e35f2021c0030002323460191ed0546356c33780090a4e48e43e285f30bd208b43738d031afa310c33084f7078221f446080430e0a1c2c3f28d8080871f143e1912b1b021a3c39e89970ca9000e0008cbb0086034c001419b84d62fca069c0d3199611dc004852724721f143e1822d0cea1b9c35086550d320ab2069c0090a4e48e411680d31ad219d437386a11a3a09ac67f40d38cfe0024388865d0d4e22d482491710a4e48e41168ccb07fe19d437386a11355000e02180090a4e48e41168da70cea1b9c35080031a51010e02180d3198e32dc00480690a4e066c24084c704b20b6e47382f512b509660cd8259045a1a8433c8cd084b308b40cd86a10cf217bc2c0800909ee1c74361852724720b6c3ad82591b390b6e16d856919850b6e24086fd17710ab6689826b1a61066e00484f70e3a1964655868304de131c8be847f1a8a15a437740d3808611dc00487c50f8608b46078c1717fe196438e869909ee195433c8c1b01a62f6c0cd91a9116a22dc46b88630d8e18d41568bf304d62fdc16190f106e61dd2156c07511ce23945fb8bdf022614ca0cdcc0f0d062fcc03a88e7022d034e27b871d0cb245c443e9049118222d435386310d061b2c5f982ad00ea239c5fb40438012010c6078bff0cfe066c5fb82db17b6034c8b842db80121bac293923923a6256a0cdc00900862ffc27b870b0dd61b0c2939239062a1d6c5e24043996e010c0cd800881a74124069419b89ee196438586b7129e1b1c45a40d3916a46a2021c04300121c2c35b86c31aca198427b819b1a520b6c1238d030546034c62742db8cf2131c6d580091aca13dc29392390bde12846cb419b9aca1bac0048527247217bc18a875b098e365c0cd86791b56160412cc5691771066e00485272472)))) (q (q (ReplayFast.packedGroup 6 0x288e35c86990ca91da63b485770f1127e67908e610222377a4e0c48d0196140a4ddc5390bba4302203c40707f200041ca87889373067c0d485d48007000c80a426b800609aa4d9c0031be526ae0018dd6934b000c874499f8006506a4cec0031711265e0018e189037000c40d4995800627e24c9c003234d26460018b569313000c8f4497b80064e424b6c00322d12596001941c92bf000c9b7495d80064aa24adc003254108d600182349297000c6dc4941800632d249ec00326a124e60018cac9267000c8a449318006438a496c003227d22e600188b8923f000c5114915800630e233ec0030cf9242e0018c2e9207000c60e49018006498247dc003198923e60018c8291ef000c65c48e780064b2a46cc00320ad235e00192d49197000c82c40bf800602fa166c0030599230600190b88cab000c32a402b800600aa458c747229922461a4830c8e1f45d4387488f809a46da10ec071043a0efc82f486991960f2412a482587a24f4a3fbcb6916221b145bd478d80021e345fd827317dd1e36000827504fe338a398c7af072d1ca61ec93228b87010403281470386170c0c347258d2a1e420a5c14b205a1c6e1f8845c8d930f7c373469f8006112414b836520524a9c1008763277e00ac93f87f68ca702444344629846e0ad22eac003016a4f2a2d2c003017a450229ace9f1baa072c73d44a580061c9401580b1030111ee1958339164511ae6fc846a88a7000c33a88b0810f000c229808688ef004c885446b974a2eac2db8a6084bb150c274422b87ba0cac1f24213866e0f920e3c41324ad002e1988d088007000c0e3800b137217546df400b84ba002c0e3c7211e4e26e2014c0f1257d007e1b28ce4801718a4001c46b00061c8438d89b88007002c4dc8dbf094a002c4dc80030455002e00f800b0b6611ac0e3401f923e007c00585b308ee11ec2dc897b1366104c1ef843508b221ac804802922a2252c3c590c8802f14bc19e8212801711ac4c88017121610d429a89650662342443988930c2e149c29789c100163c9a29ac3370bfa24e448f8cdb10e6224c30b87310d3d145e297861688eb0a5c1a0830e804b104c0124029a01a40247fe85a522a100961ef8458803f11ac4c840178e52194c014801f002e11d423d80250d92175c29a85830302145c34f46c993261b2428bc54f0a2d08ae293822a85c7037417144a188822fb42dc882488d712842358fff0f1921fe194843f24411cc6293873090cf110c8e842e385c64d52408c44721b11ece06182d08d3b155c3bb446b8f1a1ecc211846b0a861a72403c44117d91f9603d832d17e11ece29b846a8f5b1f7435a87be8f4f0984782477585ea1dd23c6c72104ba26e23bcd29b08d91a760128da48c9b10fc433463f99ce3c1a23cc0f5061911ae2508475212611e4250864d000611dc23a84a124ce147c8a787211372007c00b802501a2041421184450c7e1a7423547778d6a1d7a34ec5f90bae2692326c4770006147c23a8721137249b409284e30d6a17f4499447989421c1423c463f894211e6326863f08f211d434e4775a7d6496a3b5c42324b51d363628c7c89431c843a6446b89421d0c3a3846a8ea7102c3a9400380061ca64dc87218bba36fa363cf471ea609a46f3457f82560012001c0030d3d0e0e3ee83828017175c00544b79ace1b4a01ec41f1d81000e01e853b0d8e1f4425b803d08ee007c00b84750e361ad400584e30afe0d443b086db002e18fc12380031d891b1e25b803d08f211d436387210a02140c39987371f863fac13b83ff1d891c8629d803c896f11e423a8527096e1402323c0dd242918d61a686338842205225bc4b7007a1cdc3998632896f12dc2fe803d127218d401e864711e620b44a5890b24861bf44b64647807a1bac94687cd087e1bf449e44b78a4e12dc2fe803d0e6e1ccc49c8e850c8e1c6e3eb89908c8f149c23a8479007a1b0c36d85fd1272140c04f87330e6e3a144b2890b0dfa25b44c8843506623f82319c7d708da26422d7c4f909ee38ca28bc47908ea18ca282c43318a10c1e218845a82ff3c2c0bf8f1e807b27043b586470c9a1c0c28b87210c7e11dc23c85af0a0a181c962851d0d860c1c18282fd005a40ac370871b007a1ca44a5403d800211dc23a8d1f19be347401e8cf68e531ca4146471b8002341496e8d228a0b16bc323864d0e06145c39085050b661bac4dc852f0fa61c6a2d7c76b0c9a145c31f847908ea16bc2818501018e1b822d7c6eb0a0a193432387030a2e1c8447d84410bba26e43e985af11e620b42f188f917da1734481476b8a0a17743a6475380020b4a3a6c69f13711cee045813e8a2f14fc323864d0e0641544dc85270a0a16cc37585170e37185c45290090e351cc623c8475019e140a390c47708f2183c081851c8c9740bc10c45059b7e145c282450f88464a22282c6eb0c9a191c381850520aa36fc4dc850f0e3623cc41685fb1b7e26e423b847508f625042208217031a0e4c4ca8bed122a3484325471ba51a252a287c64d0c7e11e423a850e8d3b1b8428045058c9a191c381869d1b7e26e423b847508f614dc270850501161c6c2c186c88a0b145c39089b90e6214147914731a0fe1f8a390c64d0c7e11d491286e10a111a766df869d13711c6e014801708ea11ec9c18a7103011bbe21184648dcf1b4c80792d68d97) (ReplayFast.packedGroup 6 0x10164a0899c860710141814a95886e2a52581c41327b127be2ed8b02930714f441a8033040207fc25985d50056125c84b497389d614f464a49538ab217145f1494d8c164eda49dd3e510d523f60b88a6e8f6710cc0054733852e3442341c31b18d517d69958c410d050c26063931c85c70fc45e042df91fa0c2449d8421062a15e4118822d05a217d406180cf0c9e190436f8969045e0c543d98447281a0b7c39982e318e90b7e77282df1cc517d64b4894d0bea241c19489bc929b0c54210922b0d1524ee1848925931a0c7c4b447b38d8600b4819822f19563364170873318990c26184898d20fe23f2184c8fd066e241c118822d062a1ecc184841712690c2618a89250612251a3d9c4290f650c2619c822f045a0c54184864707e211241eb826704e615e484c89830e863d4247ec22f062a0aac4aa8c6d063e23f44a68925127627bc184864708920f5c4a9464792e64b5a184c22f04620c2c18486eb0c8d32061178ee5045a3b4c17082e51dea398c09582631bc131fe63f822d1d9a08bc77082611e0531fe6408c6718fd32063278649218531fe63f8c2f985e2632345c64f0c8208c411682d10d1615e263fc64f0c9242bc1168ed3045e3b9412f8ef49147193c324822f1dca228c7704c7d86c24fe263ace5f05c23942639c22f045a1b1c12f82751be930fe61f82aa915f0c9c457928e932b08bc1168e251c4e0994718496f932a25c41eb896e98df08bc1168e391c7e09847214c6d866e0cb44aa4b89894e2e22635d24301c240ba633c7210fc53186117822d1dc23b341328f2e98bb1bb48824c5ba302007401381390a3e129c04581c28e571cac9464c57884208bc118823319523b9465591e2989b08c41198ccd199e103a621c34f027925ce435900d201225ca5d2c31908a925ce0909389251924be24d818d0b2924961178231089a313248bc0a304092436492890d122d2496492892f12e50aae23682ab07e2310c119822d072e08bc3d790988747315c1d18ba51d5d0e8e1d583a31ef9315e7d983a31d69314e117822d1eb242f47da4c438556111c4a382ab088a25a4621822f055623b4216882704324d8421687cd0dd60b8a621c2ab088610b44bb89612876261248dc54d1a8d1fde62989608557258448784650846107c621846d0fba11b4116822f21321b0c00a80270466008c3d484d509b60f1c4c287f70a1203440458181123608b44bb82ab12691fde11687f7046e0f4c4de832f1ea5314e4de86c51331313e1278eac9897312c6f242ab82ae39e41558e76921f08bc1168ff68c3b18744878f8504c6381a626c0f10611312e1368f44988f38041318f7c988708b411790990c9e19046238c4b18863bba625c64f0c8208bc12f8c431dbd311e116822f2132193c3208ecb18871ad43704c3f846208cc210857923f2103a487c27504be37f2486c90f02ba243230fc5dd0c3e193c3208231045a4f1436f82d88beb108400a8231045a008c1a685f50af124be0ab892e98731f4490e4c378c9e19047ff84290dbe15e2619c22f0466457a617c7d51379309e3c99240964715543bb43b18f260ec2492c15902b62492165c193059526561e983dd12f9080e3f5820292eb169c2d4878b031a491a4a8cefd1e0e185477d48b1845e00740138233186d0d4e11782330f3e0f1a099c107184e0d4c1178015045a008c61d80d101aa254465987811f3630cc4ca813309aa22c49334951802a008c068822f003a08b46e8897526a6255481283dd12a126560fd8c3892eb07ec1178015046608b4221842323360f14819850b194e09e45f54353984e041c1178015046608b4011832d187603440fd874706a6110c211919b078a40cc2858dd119651d1e6178c3286a7005401180d5045e08cc116835306ba112487083c712ea3afc6e88b231d92153426a874724cd25d61ae801500460344117823712ea09847354975845e0054118801d045a008c65987811f3626540998751119a07b477d86271e0e3bf430a8974987708bc1168e251c4e09847154c37878a50a41e34c27986e309c4b080a7133130e62218423206530de61989610c9e1904117822d1d7e1e041578f010e8e1b82619c22f045a30ae75f8ed704be3b9a613c22d045e374404f8c2b045a08bc6e8809f04c209ec6138edc985f08bc11692371da930ae75d826f1d92309e26a84db21250ec61b083b098470f44a174c1f88260ce41ee8454983b43944fb47458c16129c3a24487890e085a601c019001e300a60dc433064a46549214c17889a408260ac53d22a9304e0799180981f1134078821e98171bac28f4c078fc63bd21d3c44d074d3016844851f031a1bac8824c038c1225b4075822097ff149c87d46078b9a440a29cc6070a7218925f9c423041a2fcc22e4bfb8c1e2fde80993591229267e010801b133d2fce6f88a6118992fbe1ef82ca97cf1f5c0124be3894e0e4a229c297061240c422982d097bf0a5c05b80fb25152f6e2ac9102874f1824810800304450b2e2198cb1042d0afe15f82cb081d0e8e1d383a31f0d2e9675a83a51d5519a626a866909b61ae45d24bab8112020c0154ba58dbe1b8416490929713459c8814b578c2a3b1a5a6c79f035a4d7a242c681235d00de01b8484964709bc8b94a718a6242848a54a618126011c00148fba0260fc410646438c860d94322863911f5)) (q (ReplayFast.packedGroup 6 0xc40178ed0806300c40038ddf19a600d47798115021e38d4730804900da322201ac031000e377c894908f1cc2042471a403180aa00d40038ddf00123c3c0188e810076017c8948e6100a601f43ff906b09ae13047948f170ad642744418ea713523cea02fcef3000e377c13f8f0480ab001c6ef8f05099a00c474080091e1e001c6ef8f2100aa3c1413c8ed1006a00ec894908f1cc238d4029809109f201f43fe90491006120c056862f02a901567908ddf023627e48948ef2806b001c6ef80311d02075c782400780123c3c0188e810076334c64180671da241e416e80551c6a001c73084db1e42043401a8ef3214e3cec26486531e2d00d67308e351e42002478784f9055222a4402887d0069001e02a8e3519a6320c768912911ca3bcc79d865d0552002478781190e32001c071405580123c3c6698c831da2199c03390790d2a1e4422483a100623a0401f80552252239417f81250cfa13240468f1709ba067c7948ea700be01da02ace6100aa036c071c4c91e2d036e753805900123c3c6698c831da2199c34a8791074200c4740849b00ee023e26e8f2880ef045c0a2405580123c3c6698c831da2199c03380311d023c142648f1700ee07b4794805518c901de46680e280ab21e4139909b1de622048538f3a80631a54117800919a6335403b858b043a00c46ef84dd00ce1e4402084c91e5241e42248117028e07a42858c59077200ac1669013053a17942f3840f013a081c252839101b500c610e8f2100123c3c66980790062023c7538055005e3b4444791db1e0a01b479f81d113f2199403e87fd2092120c27b84f91e6e0ffc71a408f8d2a023a10ec0770d2a136c6ef84d709823ca408b808f843a46fa03bc0771bbe3c141238f17011e1202123c0091e1e01dc6ef80311e0a1a5424d8057048e2c8483c91bf04ae398475392b903a2200426b81f70b5a290c51580e10a86273a123c0771bbe0876782808f99a6335413c827f1da23bcc02691c118aa0bcc1c6902680ef08bc033804120f20b7403b81470a161324015810701ce3c5c0478e6100ba44d424f407780ce41e416e86950f2211246698c831da2137479480411e0a08bc75383c903aa0dac015808f09b613247908f1700be01dc730912901c709cc779407780123c3c24f8885110e2224824880920d6317c071852b0b7d002603b8ddf00121354798400980123b4403b8ddf04ee3bcc132815f1dc50026004821d23b63cfa10ec4d11e2e1a0403b8ddf09a63ca410e8ea70946222c45d84cf1e4246ac8d487271e6e21ec779421d8cf601dc6ef84d11e2e1a04004804f19a633540a3806503d241bc04786b71dc60234123824923ba041c460838d081e0efc10e8d591cc20b7445e44d180ee12f46ef4077801201dc798802f1da23c14669804f09a23a9c646867f84da3b8a268c00900ee3cc42688f29005e3b4478281dd00f2334c0c681f704da3b8c447806d117e133613f8ef2805f09e478240098012377c0178f3100ef0a14782400980123b440178f3104f63c12004c707099a3bcc6088f370cf6340c71a8077008a091c151802f1e62133c790871d0d02002203bc4fb00ed13360178f3105030a047824077899e3c82017c67f116a22cc730805d00ee3bcc74081130936334c26a84d11bbe3ca4017826903b23b8c03e87fb2136127c08b8071191e3c141398ed080ef134403b84d51bbd01de79488b31d0200bc0ec8077099a398403c89f90cfe014c03e87fb213642c44418ee322363cea03bce811e52076401788b31cc2014c03c80771d4e01cc0388f171dc613344fc911e80ef3a0479481d9005e22cc0c680791e52231c25d8076918f3984029807900ea133478b8117100327e440048bf80f23ca4730908f1c6a042425d85ad022e273c2668138916722cc031806d1bbe22fc77148b399a622cc7688c8f1dc613546ef88bf84da3c12459c8b31dc644a477984d504ea377a45ac4cd1e4122ce1328f3109aa098c6ef4707897a3c5a33fc4bb1e2d197626d8f20890b0a146ef415fa14e3cec33f8f0504f63b446088f370e0e197426984c709b23c3c78b8f2102be121232ec27b1da2304479b90a71e76197426790ad1882253c7908e35054622d427d88bf2375197679486a51e1e197478b84df0d0204d435b8ee3214e3cec782827b1da2304479b894f116a22cc824909b2222128c740850b1d4d19762618f210cba1c5e77186b784de3c1232ec65d214e120479d82dd0e2219fc38b86a71c6a22cc46386f30d6e3cdc78283ff04f63b42653c79906da0f22651c55b0a45328635993d4993f0d0c8184c9d8026003c0e14c9b8fae298a64cd1b50a11325e4c48c2498e71bac4b949a5863226921b7cc0d06dd2c8e18a8c728e6f1f6c59144078f86101a15fc001057d19a639b86688d93104c364488f8002223a64ac41f2701100e1fd840299270f546e0469b91ca1a6a3c6c78d2691323e00091d6991b00048e64c89800246da184c34f0611321e3e98c7a8a170104285499f8026267a642c44320e1320e00091c28cdf19bc9f3475387f21d4a63ac6d51a5531b60008cee98d7000467942e9887e0ba21bec41906f92ac621b8ab087d70fac97246cf83fa1b3a4e2c43724a9055601d8154854307fc15048319a9e20c24aec44912b9252e305894a934b10c47f0499d884e269234dc69b1389) (q (ReplayFast.packedGroup 6 0x344011800d045e08b484c807d12e21ebc045800d045e08b405780530f1a1874819896f070211244928c4a82870344006822f045a426403e82330e6103461f8800d07f230fc4c6402380462634006822f045a426403e82ab084230dc3a18578804701f43e8802305460b7c0a14023801a005401182ab12aa034447f8929065a028c63741d5923617b499e415f86560b7a03ec00d08da1c840af898d065601f416f415f801a08bc116815e828700343a341338266050c4be415f98a6426435a8c2e82ab0034117822d1eaa3dfc1308fa482870f6c4894129887e406a08bc00d046208b489d82aa821f109c82640e3a116403c7fc400d8e42038c087835100fa003208ac5af1c59043e00687d101c648a408a89b481b7031430780f311f5009e29e80c522a9003606d80e30c9e1904117800d121e04bc013834b08c611843708c150fee33240879032815b05fc2d784ac804f036c633800d81c608bc116802702be0032013c54301c50036117822d0c7e0034275814309aa140a006c0db0c9e190436f822f045a00340ea84d50251003600680ad045a08c416c8425121e038c117822d025604a400a80270116132426e818122ce3a0c2c1890c801b036c071864f0c82007401381d5026a04ac09781ed02aa022c26484dd09aa424c371811704c2412c5c488dd0fee3fbc7268fe31fca3cdc0068eb882ab07b40aa864f0c821b848aa41558c9e1904371815483db08b476941d5845a08bc31f41d1a0aa2eb41aa415f825e18fa0aac11704ca3fac72581d11fe5045e11781d481b7038c1a4896901b6038c117822d1dca3b4c64082651e7a1cf479940db822e057c071854906a20d3c1a4822f045a1d043a5875102aa04bc60a899518c240d472d81ed0426087406d82e509f63aec1578958843b180c4b3421381c60d24495892309f6036a0f6c22f045a083410483f1084e084c45881ec842708bc119822d03d20f140f6c96f0f0105563a88d62822f038c5668bc102be15241168155025e316c37587410e7a045c45141d59f423e6472081d1855e13ec4ac415f81c604ac0aac22f045a18fc3a88de2828b183c896413387ae0f8c488407d80fa26d208ac7d31379023e804900d011e085a071c0e3022a1f7448380e3022a04cc32886410c9e0d1c3248e67028a25a40708946828b08bc1168e511c9e098472a4133822a2314483811501c60d1c1a6801500460344099822f12d2258449a89850146093c7134115822a038c48389b5028a1d443a5875502aa14ac4cc84eb123617e44d04155845e08b481a4145931a04544da80e30fae1ad40a1c22f045a04a677281179da609947994115a046038e4de80e30c9e19246178115128e41544b487030dda319c79e411581c6263421a8c2f120e0c541178231046608b41d78969022a2614224837710d6084c22d8c1f1ba210444bb83c50a160e5208ac315045e08c41eb8bf523c2337443589af01ba403480483770c16129c8c8925f05f614940c68bb681c7241c07189b5022a0d5c08b9055128d045e3e98133130a47842fc89af2566268208ac421067e0452071c02301c6108c08a833f1b4a152c86d41158c9e19244b487030dda31fc62640e381c61f4449a8907002a008c08a896101a2028c61d41158842187a071c9070fbe335c66c81150842038c8194115926a0054011896101a2028c71b410f98da343c1308d4a821b177c6df40e388c21de462b822d1e0e098476940db845e08b47658edf1cba09941728f2d0e7a3cd2056c231045a10a416c4091a01a40248c8808fa49630c203ec7d71319014e117822d0d8e2c8c623403783aa07446ec40358d6a1bf401a80370b8e182c9db834300aa1e5c0298ca10a821d5c46a894a80a71d549824037806a0d0c1a390550dfa0bd408082f105f200dc02986b504b1014e35a822d00a62f746524053804e08cc41a840f0a82014c1a984a70ab2171c30585a724661e8c0de89ef21fe10aa029c8d50ead00de2538036807731040268588806f040407d80350b8e415403b85590c16507c2d392330f3e00dc01d89910caa123c2c4403b8dfa48d437f403791b2417a01ac6fd00ee182c01d803501ea00da01ac5590b8e0c340299047006a48ca029c5c70f3e1124889830f08060fd4204840b00a501de2ac85c70c1612c48d0405f811207e202ac5c717b5014e14f845f1172264435787bc806f150437e803680771bf4117830d01ea150401bc5590b8e182c25391030d6a255c919875f0a161e8c6ed4035a08e1d22018c75f0d721d82017c3bf0772103a006c4f918be44641e6400980b202440064007800e3cc400482811de500260038f310e2e001c7988f0502be1212003c0071dc600243d38ed0801300bc6ef808f006216cc0178ddf09923c5c8f6822d000e3b8c0048f0f1e0a00d42c585ad21062214444904920d600ec74091db028e142c79f80bf0cca15a401b8e34807715ac8bf4035805e377c26d80071dc6132478b80091e1e00d4740803b0e123cfa01dcf0503b63c840038ee30076099c779403b80123c3c2b5803b005e377c8478c110b5e050c30a87af1e8500d678280071dc600bc6ef84c91e2e1a348f6866f084a00247878cd523b63cfc2b481291d4e1fb462c916b15b100c60178ddf0b6613240038ee300ca020c75381170b5a4614782402f9e0a19fc003c0071bbe) (ReplayFast.packedGroup 6 0x2bc00a84af0ab51b7e306855903f6088480988fb015e10048a346cfa83e137c24582308cbb0a44094414b81f2052a1bfc4292459078e38d92ba80db01b44d8837f123a24dc0f184230cf61b3c4a486df0fa2117432e8153113a17e44bc82ed13451b7e95985e68d9f18341c685e683c70dfc33d8937131e24740f185c98bf6266a0f1c4350fae17e44d191d502a605f44bc8be707be21ac4379009102e45440f1878b031a4acc4a485c505150dfe33d893700da26c436785e70b9231dc67c905d1cfa092c4bc8ec706fe3bf2367c1710bcd1b1e41a84eb0a761f0c48d80610b8a122495b46bb880a088a35bc1a70ba205bc0f9469f8ac206c40b39192881303d420446538fb2145a036c93700da194a33fc5e30f59194e390899b0bf626da2b5c19f03520c3a036c06d0e4215ac60485e7136d166610683f101d6087c47d81a30cfe09da075c0eb0b31194695f81110b33039400a456b80da15ac328867b121216644c388fd12c631144c78331082a10cc3eb8c1b08b625ac43588730bb611249f28893011e339430b82f505ee09441b58527273a184c329456b8ca225240b8820b284615aa333c4470459194633d85e78bf2268a2ccc4730ca115ae95683f30172218413b801507e2176c238d307043d0d8e226815f043d08561ae93e480db01b448e41158222112c10f9013035e179c18781150d19044607592b880db04440c9806d12420654493844b06c501b633d81110cce064c0ca806d0b32063410a89430ad6260210ac7d70326252410a85fb03f6063434f821f1336195423889088d3f065422589868b33063449f897f0ad7112c8bd447187be005c4df8471086a009443988930c2e149c24485d70d6a424c6b0847f0c1e087c291c69f0a4501b6211845d00da108c023820c80db06340c9819500da46644a4406d831a01b41359223128501b60c6801b00de01b42b581870bd626022b5c47108e63c242be8f148223199c088856b126e1f444d1865d19f216644bc456b822219ec3eb898e8223199c33d8937022215ac4d189490cfa263a34fc55d03d915ae33389a308e6165449b889b0ff210d4012821599f225e2088c4730b2a1fcc453889b103220bc2b58937042e10f421682150222263c377896b068a2422088c98f2336108c0a981e1022220dc30b468d80a60822117c15302f605a40f1818d045d1a2e3f1818a8b3310ec3c981950b320f541b092488cff179c08a465581d6195233ec423088e00321c6c423088e0e3233dc721136d199e39085f9136d19963eb84588cc70d4482843b3849e0eca32ec93724e6261a32ac0e500a64a8a329c07d002a125c2c14651833233d43f485948c9f164461843a78852208c05b845d01920e9a2b5c56b0fd21b4a324c1610501190e0ca8b028c830d943e4462f894e0e4c6e290890abe158439c876d0462124c0f646258c12189230fc4f30c3b137c2738045015d166623987930b31177e25391332079175603480148b7f1b0c6a345af811604e22d3c4ef00f916962538c048af308dc143456b88e6064c2ca455b8c1a48ca0f3c07b07c2079a2a5c36518e202fc8e844f986422d1a27bc0391439080e21a8291082a080a26bcfdd1c3a09b47cf4049852e0fcc1b582d3193e012400a44d18826055c40e8204899f12242ec81711a4207548c6855d0ab6018405c83ff0d5613a2266c6b50a9a13a208ac30f235a0272056c0ad022913060b0830e895b182414f8222894b105460c414b8c1e13ac0f6814b08020fe4111800308b9052e0fd814b0bed128e704826d1f11098e2518e0d04c63d7a251c26104da37a2242cf4904f23e32241c0b704190b6e2f082da885704949a944118ce21aec00e400d801a2fea205c00d192d10260068982880b00345304403801a300a1ffc00d17550f3600689b8877f003451143a7801a0e9a1c8c00d0c850e360068bf686ef00345f94353801a1a7a187c00d0b490c2e00685d480070034001426b801a09aa17fc00d13650bee00689aa85f300344ce42f3801a1012178c00d132d0b7e006881a859b00344c942ab801a2642154c00d239d0a7e0068988850300344bd4277801a25b212cc00d12c90926006895e848f00344ae4235801a256a119c00d046908c60068940845f003449e422d801a24e210ec00d0d9d084e006893283db0034498415f801a24b20aac00d123d050e0068914826700344854117801a2402068c00d11f102fe00688f6815f0034473407d801a2362030c00d11ad014e00688ca8057003405f4023801a240a00ec00d0ca90056015800d804601f43e8800d045e08b484c80150e720074030813300a60b7c0af832f1315018603e800d045e08b484c80150e720344327864904660f1c2248702803b01f4006822f045a426400a87390c9e1924155907f0e050056068802300fa0034117801504620074119806106160f1c057805302660aac61f87dd08421e34345808c80c3003408b80af0e8d014e006822f045a426403e87af0f6a03440298fa91ea63df47d984d509923e3c7d18155120a018488c911c822f0034117822d213201f43d789e701a230cc222896f18550346006822f045a42643d4807c815f01f43e8800d05be249415182aa8047003403e87d10046057c3a34023801a08bc116909900fa193c320802301a202bc15581170af2031c33140af8286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113414b8429111e0a241b1815f04ee4ddc809428982c2117202cc879021a016211cc447032f1f74937405997a6114c02c887917a6311406fc5f9179102863628eca80b32f4c4588b2d10f228645d788b30bfa17ec5658bbf0ffa2f4c3eb84351a1221ac806847115ee048406e90090f9a1bac2fd8bbf0a76147c9db80df1ffa01640c682dd10da17f4565925f0d0a21c441e88990e0a10544d6819701422e520cbc449011e329c40c85112499028661481970f1e0ea41d582930de6232431b87e7014208e415a8659051111c62fd8bbf0bfa2b2c22685f908e22f223fec54b0ff922ce4588b2d175e10545e98a1910f22f5429787d9086a1e9c2298c510bf22d54435887317924154806889302e22bdc7fe8653031a16cc5ea8baf11622cb421a8c5110e2203443c8a191166027ca058122916722c45968baf17aa415457b843518a221ac10783f107ea0d74a0148b19162043443c48b197a622c47ff845291631f945e948a98892007a451c88f0852008c22e80190c9122760ba81f291370d8c2f28161231d223e214943488e3176c1058171255a0fcc4308470911708b429b848d011213a2443c09b20851e361a388e084af095c322c6450c721e24994454b8c1e508c0a591810f1a23ea178c42503fa0d940d2844b257e4bb4178854a91070a149d44881888e08b443ec16d0192238a43dc337175d21e639080ca90bf1b144d241c3838620c40a3820880db1f0c83a400980da002231bc06d0c6d1f9e03687e6906f10a4256482f8db64da2402c34d10091d262ee92fa82ff10843a440ad815a05fa2aac555266120263bf878504612006309855d042511fe23f80d51f8245da399c4270959133624485d70999032e0658bd2801b10a400642b786861cca081c15f2739032e2298809056e28645398baf0196040c5ea431389e64dd2081c7d90c1e20045aa844d020630944178b2d052e2f7c2fc85fb17922efc5378cf100a62ddc038841307be0c4c3758770905f10d43ec833d1a1221ac2fd9009177e1f3427586eb274d20063ec87a70bf217ec209841517922efc5bb8cf11659032e5d780cb16aa4bdc3f240cb886a1f5c192860f10022cb4684886b20121f342fd85f90dd62efc5e492b101fe03e40a580cb0d1920761b08f7a901320245e9481ba086312486680b9053e0d8a119d35b0465202615b85fd0bf2183c565838d17911d3e3ee8e84856f0adc5e9457987b235e215bcaf7056e2ebc50c88090fae15e43f18bd5067a17f477a8acb06ba3ffc3f24579975e1f5c5398579165a0d0c3a7829708661ca45ca844928060cdc8f34579975e1f5c2198a73082a0cc43948d09172a21ac438900d201220f48c8812122a24a342fe85f9031a03743c586eb15962f2481b8cf9049a2ddc03d83e30af11d3e20b841315962ddc7ff874e901328643fecaf7175e2d543eb8c1b0ffa105c20a8acb165a200683387e58bf62efa15bcbd314e6286415b8809088a114c3f2833f10011f9650c82b715ee1f942294819a01230c43c5900d232206341e5825119ca0dac04d47e5884620245ea8b2d0a5e1f4c22087e501ba2064405900d20124644845928d186217ec2fc818d172a1bac3c58bbf179231249ce90cd206e094400a481995a64b0a404c38308a50ade50c880914322bdc2298b552486209c44c85fb0bf22efc5e48fff208613ac67c8b2d013e2ddc18d829108320adc361891a88a717f456542bfa0620b44229836d057d20265398af716aa2f542978802900b1b6c843480381c210f403d832117e1200614b87fb15ee2f54a01852f114a17ec30b8bbf1b52033e06787068fff108c33d47fd95ee2d541d78bd48ff71f4c5ea47f7898e147a3f4c4412486038414892170f16207a3e4d29704aa01c48cc47bd90ce1a4c64244ad841a11740238093889612b404990208093045c02447a7886a0c9c8018c7a8f2f1f6c16d478d817209da1d4c441201a40241d4885e8077090c8f2803a8ef30a5c2249029051a363c3a98253022d1da60b4933c8ea30cfc85b4749869a19ee3ee8ec080db01b42fe867a8e8f1e1c93e46b18d621d823a1c7870c451cc615587b90d5e1c5400e471b8f361e5c00e4717813e1b0c60a47098c1e03cc29e912c8b5715642d5470789d6345a37fc4a709d614dc6e346bb8a9e07ec275860b0e8a27042fb80e901de158400a45938c1a07ec29b84eb0e8a17dc4e0856103d9156e223860d0d76164a036c72100da26da238d4230172026c13b84708a0713ac99e84890a6e157428189c1013607b4255916680df081c0bd86df080a050c037855a8dc714dc6a346e18f0e42022f3c5590e8a13ac99e84052119177e6f18367069e3102036c93700da179a2e4c4b3013702e4065801480db026c03644738912153c76785028137026c4a485c9123a16e44d884732566129c3e986151e2615044df45c981362524622898f0fae4ab40b885b3256626c48f089870bf6266c0f981f90172067c1ff409b813626c42dc891d04160fcc43083f907e20874a1185c8813716cc04d42e385c6082a267c54d099d166695180c5284605842cc458389520182257c09303e24c1c01f801483c7078c95e816d02c203aa248c7cb0f9a1e2c37585de8137183467c855903f6026c6ed845d0b0608243c183f107f212443b48223012e02ba04dc60d0ab205a40bd86df0136) (ReplayFast.packedGroup 6 0x15602a87d1009e11b402a87d1009e108418a833f0966149c2e684a723e6343403b80dd029a1bcc43e887924de10b45f8807911ce3fda0a6c4a70b9a182c0a68af5072648cc0c3414d894e173430581fb0842111c07c8223071a0bfc46481b1113e238a03bc04f0b9a0c4c03b887d107901de027860b276a17343e8842123e6129c0fd8077080205342ac90d10906440a0a6c187072644340a4d0d708b901de30593b5094e1734a0f833f03f610840a4855900ee433482186bd06e20b1a0a4c4a70b9a182c0fd818702920e4c8d09103057a053420792ed0be61c0c9dc42c7a77217cc16341498c16129c2e6941f03f6083c342814920be4bb41c988cd0e061492259c04f067e243c06480b705fe243486985cd00d612cc305839324664be40c3490d8b9a243c05b80c9121a20f641e87fc921b013c19f81fb121a182c253851f23421af635e87029227099c6ff4911a1a601ac98140559ffe0152487c04f0842083202ac05511730bb474640559ffe22e4027920900a919d616b867505a1015645c804f084247cc02a4483994213c438d4055809e108402a85d110fa20f424187fc80ab182c45c81fb121e15642e380551b86328438d829b0d7a1b02487c8b9009e108478381870b9a2f8c6868ee504da37840329356921b15640c348b99ffe22e2484c59d0e061b74484490184a206ec46f476f8bde1dbc20748cb8be640f245cc04f1d1a1084866904308e2171c45c805500e201943d49398918317ec5a7431385320c4a444c00108420aec8f1488589021ed434a91bf2271219682987b50f521a5480885ac905f173c5f146cd88362af2027c04f01761b3485947958dfa15043bb46cf88661b3a3c4c179041d1b3e19286ce8ecb1f5c3b2404f8d9a013c3b2c7d317691b3e6b392428d9b1f5c02746898b8e16aa343d00d232119de26f804509cd18fe1a1882e8c5f1d7c3ae86a9022d18b611a86fe842707fc109461b846212c408c448b8f0a1abc3e0405d8a82455c02e406f99b2335c41a404f80de122c9d18747009d17b619b845a8b7b14bc43f45818a5e2f3a245c06f1f010c1e1928306833718340fe85cd1f024e8c2ac927d1196122c0cd82aa8adf15642e392d0893f17f455e449d8b8e0a2c245c5c70f3616020c4c497019a142208cc4eb0a76146a027c04f017601bc9d140bb8b9a14ec30584a70d6a1b3c37f405d8a82129c305862f015e03e467e405ba01a402409086cd2519013e02785590ace01bc2c585c7234a129c8818be30f3e016c7958f1900ba222483585bd0392443405d90eb1d05017624f90b1093a017477286871cc640fc79e40bb911241ac2de81db1e0d016e2ac85c722061e7c5f184a700ee159c2c5861b036206dc79590551e32418c77290b1111241ac2de8f0703b6077474193cf1bc1013e037805b0ba218b405d804f00b6129c5a6806f13d2063450889010866121c20b89e48177016c2538b4d0ba2182c8d2804f25e6069c30d8c8b0ade17b42b085270a3a284407c83ff0a262404825404f80b6174405d848b00b6182c03788cd094e507c2d486dd0ac2013c0c481f2809f033402792fe81f707b446040bba34a016c0d581a1091618fc43d88c1017603ec71b85371e460d6c08c8ef48c7f016c24584a70a6e123404484e083ff07fc7e9404f808a013c0f8462d97c615840fb81f3011206222b7c56f26264af22b7cbe30be217bc64584a70a4a276446b808903ea013431f448b80de223202dc06f0c2206142b785cd00de184402d84a7030a182c2c5879f283e243400383a1234a3cac78c8689093a2214444904910ca18b43ca405b894e182c308806f283e06143f18f2b1d063c6474684f50dfe1d1429b903f1e463b9429790b1110a412402d8f1109161e247a0856d179d18b6316876518ca3d0433b8f108adf15bc486c7e31d05242e86994129183230405d80148adf15bc50b466d8cda1262484c29b05ad0ef6214801508e20ef2480c3dd07ae280a44fd41f113e0dc44804907837606cc00a4665886a22944568c290ff21992482c4a71699240e7ff937a8dbb1b7436a801c9183230400a4901a5da235247fc5f9142d23e621a8be691ef13bc02948e798aa46d427248839106135a472c7a3073123660009186847f10d421f823e919302dc46448d783da15848a18392913f227c02084e491ab1ab4359801c919b12c43cd85ac91971af463a45818ab20aac38d84950b0123064608ce89193032405748c78bde458245fc525072520962098824917315645f1487b835621ea238c0b708e101be03792b31171061e2148561104611740648186917b402494686eb18621e2c8069191031a048406e84a722a501be0378fff245d22d67ff88b4917717e45b8406f80de22e67ff8e8c8923173424848b58bf217ec57548b3849e0eb2458c55913dd21ee0d0801490f31f4c57e483d834205840f947fd8b9e00541ff92a48fcf1f4c50f478f8fa629e2037c4290b8e208c037845c8923150424847698fae2842379c88f0c934aec1fd92bd034e03e41408649253918be2a0862e8d0b006c00781868cb3490c07090a28caf010432b46379392246c0ea8a4b0b4d0dee44c841308620a441bd941888e3032400a43ab8aba1da21d4c07b07c2079202cca1900b20ea44588b2d06362d5419a878d17a90ea602c887b14310ad618a88e08527)) (q (ReplayFast.packedGroup 6 0x1b145684033871a1f4c0198bc5057600cc1c687d3178a0e34110835126c100ce1c68221030e00cc02587d30fce2ccc08f88790fa61f441ab8e850c062b42019c187071a1f4c1108a790b9a1f4c3e88543006603bc3018ad1084609ac8f98bcf173605342dd81da8627167c46f42bb8442173435c80450575061e0228221071a1f440c383130906191415dc4a70b9a15049d2920f05751916221879f23e60fcc20f83c7079219148df44838fa20d442a48482830f1f442c585f30696061a1d9c3db07651af621f943a871b088430593a309e20e3474640458a82011235cc79f0f591ab6210834b24b5120e25385cd0d6a120c01892688d57150c9ca468f8db235fa342c6ab0ebd19e606e93b48bcf2214432412d89d604b22e2c5c50bcd005e3ec80168b3b1f543d344d18faa22ba247c3df09a10c4e2e3848e857b0c4c08382bc80bb167402e42d58e460b521c7c38f11b119de3ee88048ce71f6c3a446698f86328a2dec7d30b790ec621d83b088df1d9423743b98772213230fc4130d9917ce02580588857018c215439188920e422f8c43b12e9121e21984868b8707a42e145c187b62ac21d8c19507610d4e212835285f303a407782f880ab0f645c640458b9a129c35a93a5091e170402a84df0cee22ac022867327fd16c622084a70c1640348048219042e03740c6930522ce1bac37885b08b83183425385cd0d6a147430f9394844308842bbc7d7216506de0c681b68ad317ec2fc8bb8891f156430584a70a821ad4881941f09be123c38d82311fe9149619c8cda8a1b17f42fd8a9084430884278d22f25663a32272c8ad0ff2128a26bc543260906de3cf8c8a836306c40db830e86e30d3c0c3422184420dc49bd422181e64e8c1108e8c892340242484371a5820dc2251c31f19b5121621883191a11120e2ab9330885b1b1439643938056310a019c0330f362e22110c60d0dbe02f447d40af8c1a1a7c1c980bd016203ac05782208727183434f8393081f03ac47d43b78a8640f21c9c4270f110dc62fd8ba1066e17ec02593a3164a299c5c68b4f07b23a3410182ed06c22da21b6ca130dda27ea189c313168a0cd4580431386520c6c58d42d9a6ce1e1400e42bd867a27d41988b0685774bbc9ca405da1ba0efa02ac5cd0d6a01749d24049852e0122016c02d00aa1d8a14dc29b1f6a3e5c1348e168537128c13f891284c7093c1db4123a7c2402a022c0450931012e02581231651076e1278eda8247012c4814033894e00cc253860b260a459c35e41099bc23c1c1368ee4810f21ec417406b8d721a3c2e0404984a20124043840e80ab1b0c5d8404986da094c0244051a14e4ec2027c5fd1531012e027804b24121734025804f08da01542ac806b22061e9493e805080ef01dc1318484820b357470581050ad239cc0848e48820b39140848e6c80ab01547c0406b8c1601ac02587bf0f821e7c3cd8d0d094e076c3c382ab24661f1427882bb241e02248e584a70c16076c02587c10f7e1e6c15584f10f8a48cc027879f1a1a0d3408282bb00d6483c044842108d210b443d807905361e2c18a87810626185409180dd17e221e2091d28b2772027c3758123101640243e742bb89ca14342bb41db820a012c3df879f1a1a01ac15d853712a2076c30a83128577129c02587bf0f361e7c8b787c10c16013c1a6819b00020b1415d82c30cf2476c35f801d09ca13c436081ff0eda4a2c1ff934b039a1e3a0cdc781033609bc648419b9d92098476e412d8a6e1b746a3410580961efc3cf8d0d00a214dc4a88f3304de3b92046c4d71106385c1388f9680d7013c223904f00971734027907f009e1f743e8805508421494082804b2306182c253941f00d6018c9a3808d27c234349d186ff0a6e1b5436e86eb11aa23340c681db0a5e0dc2035c5250096129c082804f0fba108402886ff0a6e139c3d486ad12222422028c0552745012e0278c3d0c1a041429287dd0842129c07f941f009610aca19808d05a2011414d88d509be14dc15e863920fa4262025c44700d6129c61e81fd0fba10842418393191617bc3d488d709ca014402541058a4a0414031804f00aa066c61e90d327461bfc29b812d09aa19a4284412d809e01542928105033630f403190d327461bfc09682c5282504b6027819b27c2343402a87d10fba14940828c3d00c64e8c29b842121a61bfc37581db0a5e429416c812d191606341b8d10515f9076e78e8efb04de3b620cdc525020a018c02a808d0336460a082c04f0a4a182c253941f03b630f49f092f903f234340828ff704021fbc444406b894e182ca0f86ff0a6e4c44273848d0f521ab48818c8b118e1b742b0806b043a242a0edc4a70c16013c292842103b60dc451c8d0d268a41dc89c88c7005d076e02784a70c16507c2308525084207f49608223036234340f693990f522354881829b0ede08f47fb41c5838a37246ea81db1bb1124e7018e6f03ba076c6e5404b8096124c15e452580aa1d149d144b38be21dba241c46524b6111c57a4371a3064e647fb87a918aa16b46428af486273c941378eda85ff3efc16a8fe70e263fb216ac70d0e3e3fa2163c0af0b590af68ff82d484ab17ec5334055809e01541a687dd030f182c2e686b50a82129c3af8761283e1be408b414da0a64a5c91f8255253e4d0202acfff1172015203bc2631bed) (ReplayFast.packedGroup 6 0x17344a844e38fa20d3c2ab87571bc6092c878892109c5254621a90f708aa21ac8068afb100e2f4a4a7cb79129e10d487b8b3112932d644a48b98929f2c6420c894e82a30fcc0a8494f96322d0c5b2894b970210fc4a4c29107dd09ee4a4827b04c23e724a4cf7104de3d32138c271129209bc1428dfa92933e741368e1a84fb252413e827904f6386a13ece1104fa3f624a4cf631ee20a146f64947825604d400240ad89aa02b2138cfd91c2209c47c841d39cfa39d40e98dc8928711dc1e549418e1e3b1249fc3e107c62d92387cf610e1e3d72434c115112e45b23f6c7ed18250f1643483c4803b1a5c00e493d8d7e02b20c0c00f030124e607a8235061920ce03881f681d7022c4194099a57a02640754937810a09da49ad10703dd2156125885492670dac0b2923c8aff46742bf45078aa6112c088821f0a0e04f2498d0f1233a04da495ca95202e4a3a3fac6bd11d91c5e20e92948a0f06bc185448d8fa2091202ec0f30c1e14f4896805d21d9102e612853d036a06bc18587f521261234205400997da2dcc4d38219042e1f54004848e8717092c93b850685634ef438b82b0870f10d422b437d90d612121bdc0dd18e50abe407837b04090a9e429880f040a0e1c1c582af054e0df2428c85121cd042e148848502164ef2491c927010a248a488c08b25011ba649d845887df0d8437483ef0f8e216c7bd490d8896300227dcec509f63d8a0e3cbb3038e5084486447b86820a5c23d490d97ae071c2378889121a480419c8afb159e105c5668bcb12222e6443a8bd2838f071c5eb87e308de24ac1a083391de924ae3f1846f282d071e4448bd708de24344958c0d086a2d645bc928f2002071a496c0ef002924363f1846f0dca5054486492b959e105c2ce8b589253150c09f473b8a861cea493cbc118260ff40ce81a304ee00ac9284875886a21d2492c56b03ed248e60980f3033a068c01581369243146409c491f8bb64ab40b8856b03e511ee014844d08f524762ed8618922b0f7477349138532005407785ae92230f5c5cc490f80fe00521cec08b0bc60e72486c35506723f3a485c5db0116407a1c8c54307212426413821a8d57022c99344c58bc613120b1c16302e600522d7c5430b5d0a6614c92508b9f173c35545638522158a312c7db0c49210606e90e6815702ac420490394b61e4c53947cf866e4c7a3bcc3d707ba291a3b0c7cf19e91b6621287788d5f1abc36c87608c5f08c431748e786c2309a46cc42722ca059c187820c91af2b3451a48d58f26308a466c48101ba302a464c31907a20d8410148c79a4e497a459c0a70d8a2102457cacd144122ae199833d138d227e2a3889181e604f2444c72114ed1bc63788a668f0b28c4539867da3c2296a1d9c3d9063e4f5c1d9405580aa2e82331c19503262b82278c5b90e9911fe2fd847f015200cc2788bc5177e16e433190b311123a349d180e519f24dec3c28b688cc73a349d1867d09e317ec23f80a9006648bc5e28bbf0326201c2dc91051052403437586ed0fe622945a785950c2e126c293852f0a3e03d49bd447f806617ec5df85b91d1a4e8c2788af10cc62e843eb847f16d2204c444cb8d0e9b318c0ca874c88ff1f5c01985fb177e16e447c83df0826324c43788730ee22e3440b88930dd6112c07286170a4e1ad42eb860f001a08bc23f82088cc717ec9d18e8d09e219f457844f1806617ec5df85b90326201c220900d17fa21ac3c98b8d10262da447c8ba10fba00cc2fd8bbf0b722da444484470e5a198c5c68a15032a0ec4147c28f09e122262fd8b6900662efc2dc8af10a66064c4038a15110b20a440b83a8910717f4560487d87be104c22a4865882a10c45d2484d8846482a41ec41f23e520be1b087628d1b0b341074597862e4e6a0a1c317243504560ca87930b2d0396088811501ca050c346805307e602f4187829f2479202e11b824f1d7520161ed8c4e8fdf205c3a747cf905a23cc8b647c38f0e4b8a3d6c327064a287a3d3c2bd13fd1e961938a8a8ec710dc3b147898bfa2b423c2c3df002d1e0621a80248edf0c7c773400d889600323b6c19303c91d8e1ed88b28e9f0654278474d8f2649623a4c867190a11dc03890df26151cbe19f876a8e5b108c9384723865e1cba38fc32f0c511bce1a2925a890733e45d4447b81e244dc607440d810204ea1c8c0ef0de500ce2fd803314cd063e0aa840d06a500ce3918033031e18443f1848300961c7c0c785fb06ba11ec77a40339d1a00d401942418f3e11240fd842707220d949b391c91202448c00e81b3048e31c41208015072e0a741c74529853a0fd4107852901da014a391c7d70e3d120e38f818f090618443f193428e3f17ec0c78ba08dab10cc20a857889e301ec1ed81e4831f00cc82a86d50bf613c4054c7d3178900260c780a900111c6e197915a8e1b1b145da46fb868e1d3a379c081027d1bc63018a248dab1e3401946cd8fae2c72360c7d317351ae63e88685868e11b2322c4492155167e37d868485771bf41a480f5057505ee0bd816908eb039c0768014857f11240fd8429052e030c1a082bf08e9012600080488a5311241a48891258e094402944d78fae2ba2241c221006511e62fe87d315a10e362fe8a7c85771524948426b8dd611e2110c0f50dfa135a0c3c5290e9900ce019838d030e076e3e98b5a829b))) (q (q (ReplayFast.packedGroup 6 0x16140258425204a1c14228870f8c221f8c1798f808b0b1c1422887a706b21f643088c0681f712dc07d8523966a17f48128a9881f712dc07d8490896b1e6438a44918bfa1c3c55442f38bb61e1ca088c350f821eec1b493cc82ef176c3c39411186a1eec3e083690d521e8207dc4b70922409407d8ad11f02180c3c39081178903ee9d18f810a76183c0fe817726564bf42ed878711a6161433492df000203ec2919167096a0bca248c491140a124425b9025165112462488691096e1c3e2fd86b78a962da2348c5fd1551124625b832508a2184424887650c830d646034491892201643eb90251ca60c1c435900918c645443c58691204a17f455944918fae10c435b8e53060e124443544b7896e19045228a4f0e1e09542fe85f9144a33c4536470f8b3a105451f4641896e1f6423f870f140a2cd429786410be62f8448c88a48c831904502470f896e11fc387873d14011d3606e87448e7b167420b8e4713ca17e46788a168e1f12dc38786110e0a11443f1833d0fb23532387c5f30b720f8c00b46418c221c1422887e3067a14bc3ec83590a6e3f0a25bc4b7149e172431dc5f914d9172667c84e58bfa289225bc4b709ca2814594881311fd139625b84e516f617f4568881309f717e45e744e58fae11fc2728b350a7613ac2fc85fd16e22aa43838d47019e027c36189a51621139623f86110c82032c27285f90bfa2d4c52b8a9889cb139427d457f85ce03749d744fb886216e422585f917c217f4293860f09d613ec4358307090a15fc4099067165515fe7298ac70db6351a27dd009112a1f348a886eb0f16146c49791d0896f12dc50f845114161da423f83d903fa13c402c85f30c1a391c3b886eb0a7613ac2fc88cb18f2285a25bc4b709f5147627487cc89f71144308847f17362d6c2378325085e3fe4435900909e21f3402c84e98dd61bfa25bc7d7096e2cd459e847f09e217e402c874716a512de3eb84e885531ad42eb87870912351c3db84df0da21b5c15443bf8a7607b425b92b121da1b5c1df44e988fe13a427185b90e9a2d8a274c32509c616e42fc85fd09d23fe43f7886e89d32acc52b8b9089c702ec02c44b78c1a13ac0f689c90b921472184c553018e1b6c64c8308808f43ac0238041026d123621984b688c3403c369445786c210dca0c913c8813154c062813c87db155c39a438b884650da0e3c5531c25015e93b91f70eb100265bc8009175a00241a58b3100120d4402b838b07da0914230853d068a0d2c18a841916b22bec2748291046e1bb457c928f02522e6447688f101ba2264427814307d6027c3cf81c687db00241a88bd6871700241a8848c870f027c0a1400980122eca1bccb2f0cd21b72153c19f27e109ee1b0824f19ea066498741c78afe04e2093c5d7091209ec846400996f20f7400490550826071c18a8b59213e21ac804812718f62f5a004c05700120a9c5e6860124022b3a153c0c70e0d002618a81c708262bec219845710d640240938bd700ae2cc400480c5054e2d6411b87e3251a1bac29e84eb01ea424c28f838b09763b143888f74854f4a3c5eb42438a7a4944496813880132cc418a81c708262bec219845710da2264435900d024e2f5c02b8107159e18045e6824316b208dc3f18c6b2322063429e8409056215fc00483ed14ee0a9c0a983138bb607d213dc4ed0a124cd42394243882610cc22b886d0c022f3459882af013e1c1a0e3c46f024f2de45d9834f16620d3c87b834900ae0c540938b5907ba08dc148838710da22641584127869e43dc0938349062a2b345ac829108620f74121412797660d3c87b834900ae0c541ee8127070e21b444c8b3116b208dc14882b0824f0f741a78057166208dc13d873d0176015c2a9834f16620c541a48b59024e215457d843521ee2f4c2bf8955038d09ee02b8553069e2cc41a48b59024e1f4484a4127852243dc18a86c3024d071e25b8a76824f0acc44c886d10c9015e13d805706962cc202bcb7904f6015c1a08b3080af015c0e3893f024e0c545d98413070e21ac5eb891916b109ee093805705461b94a0a8313068a138c5bc83450546505437282371ef23d8c1f0888904f61ebc7bb8379083213a65eb864d16b109ee13d827d0246251a271d19d23ea47dc13843138546505437281c70fc624fc7ef412780ae1f44122846e80af0d3c0938b3116f2015c566831506a20d2420c8bb307ba0e1c4368b590d7a2e62093c35116f241841a8834f16622de402b8349062a049a121c3ef1731049e5668419024e252c5a14127883210d44a44057869e015c8fb835116f22cc411b90611d7d015e1a8812700ae04d4097834f233a0c4c5bc863b1ece38ec3a584fb1785015e1a88057024f2ecc1ee8b7880af0c4c1a4834f16f218ec02b8755011a47d47b34057869e0d241898b790c76015c125824323f647d4093808d0e6a13a43d585cd1285049e0078013272e2224886853480af0d246f184810e0a041c7b38f611bce3b144a08f5d0e962bbc02b81271c7613ec538431386920d441a78705062a041c3e88b79166208dc4a7906109c646740958135000a3b14732879f0e1e1efc240831289c715241a78349124249dc8fa84e292430d3c1a489571112378c240892092af2554125873492ab378c2408512929f4f244a749518aae144a490c351069e0c542a48bb309ce) (ReplayFast.packedGroup 6 0x18225cc4f305da0e32208c0611ff50eee2fd83bb08222efa239c47f14c9104629083bb877611ca18bc291062e49d21ddc0bb0eca0eec5ea83bb05e212e42298059175e14546069287013e104228ac47f14e512e61dd847380b2114c31880de87770bc403b8473176a0eec57e85690a2a17cc18f84b88a2b01dc178847307762ed42b48afd1ca6306c28a8699097300cc21884b910d6403410c8ffd0ad703740c685ce8a2b27d428a456985da15a21ddc3bb0fb11596435900d0e9a0862291c8b11f0112e6218845b082e2b421ddc2f108e62ed41dd804b13ea12e2280cbcf0b7629e225cc04b06b232bc280447385e201dc25c84730a4322e49d1451580960d64284cc1d177911ce23985088a03184435d87e30a01142619386110fc614041dd838c8a03012c6a644f38bf22bca25cd0b300ee0bc4574843d0e8a037410c882d11e6321a1ddd367004e1aec1dd86dd0bde1e6c30344b78dda1caa249c6ed0cb911ce21e87450dfe0374375821910564034427886b21891046596885f177d0eee29e86bb004e4fd44654395818e03aa1c7c365282105be1b2842702de4a1c2b58934865319b427343038d6a2542178c23d16690b263eb8b46847b013c67c80fa83db1e9c320416981ba25ca07dc5f916a5039653f8333152d033659d850515fd01de03b8523019a01dc3aa814b009d033603b80fb168d01de03b8bad01990256072865502d2087c4a2813880ef07b403b80fb012a08f4164866705f63e02164c07703da03ec04a8881047b08cc2fe8a9c84673ffc82e8b9c83db0254502809501f607b43e882331d862d9a119c233012a1a42119c239019907b6066809503da1a441ab823283db03342238095032e1f740f680d7155238dc05280a3161507b63078077019a111c8098223033a199c07c85e30d6a0ffc96640cd812a03ec5b34077812a07b403b80cd0a0213ac29b8a4f0be62ca42dc8b7b0a5e0ca47c082c90bae3eea066cfff0a0101de0f6809500ee032e3e98b7a80ef025407d8b6703da01dc280814b149e183c2238611276a088c07c8537019a2dec11e85b90196129c30e423d9e3614bc59440cd8bae3e0203bc2f10f6a02540f680fb16ce14040a58a4f03fa0d5c8fb80cd047a14dc03b84c909aa41ec8a793f50a1101de308934900ee124c2dc8185106a032a178c09503da0d5c0668ef48297183c2118c4902964ed2154d099233a0d9a11ec7a90f6a179c240907900b201c42dc83c08467111c37741ed81f602545b38635012a140429d8e13030607ae35a819a8307183c240869b0231033618b832113d902662d98472812b03ec0f680cd175a025430887e301321be42d78b9c81b30c743d24095a04a03cc3078bc10a92304c0c185af07f60fc43db93bf01b2361c27981e903d6148404a848b1012432a066c1ed01f617f41199025088e4a6461e841f03fa0aa417887c9019a199c3078011002605cc922823d20264b7c3bf87870f461ec43d7839503f2101c2b293f70606450c66085150d461042066d39f0cce05cc11e80cd19821b0c4f285bd15a10aa69cf844706ae4012119d025157907b607d85fd03da2eb41198c9b096e08ce23f810f157907b62fe80fb04661f4464a80fb0bfa08cc64d80fb0bfa08cc55e847f0eca1f441548cf90a76419c275860f00b20ae421381fd17521f0418186eb0dea20244348b830896493c4cf839703da0e3c87683bb25f612e484942a985720aa43b243cfa7560f3a119c2330d3e298a3f7c7b92382279a3e0c2b902964eba34fc233157a184434f80cb05da383a34fc4f10bf22e0c4098ba8890707b49d743bf8bf2120a154d3670d3e18341df4233883e08cc512855b0f82111c377841f0c1e4ed4111935901f20b3447191d311d64cea119c44708fe08cc154847f0fb312447c042a993ca11fc3ec87dd05523e023ecc0590b721eec4529009190e2b423e0c44704651eee30b87598a5e2b422add19b0ab608322e2cc6314a105162a981fd0c1e12540a242c99a8e0b2484642a98a7613ac30781fd05511476804851c892314dc2e289528727180450b41f18dd61c2207dc1f101f62cd20a2c0f3028903ee07d875903e20e4c3eb84911552068e079860f182606740d1830f11f512465cb8bcb082e16745ba849116c10e4e3eb875903e203ec2fe845101e62f2c5cb8c130a9206740d187b707260c3c87c8aa309222a6a3dbcbc107fa304c5f29251126d1d660f887590a011e9637686c525091d662fe81f101f6036c554450188fe293a0f8c1f10a021d54812850c8eab11fc52246f98bea1094179450181f607c42fe810f1531125637c84eb0cd208c403084950a011cf618c87a48d330c641938b3286f3321c5cd8c63159107c63eb81f101f60de40c1c4251782249c1fd818286f307c407d85fd06f2043c23f84b686f3289423f81fd01e6183c29e912d21da1a641bc8f6c8b5f03cc609819d034616ba25bca25015e33e45368a73159a304c52d8903031a12da0f8c7d703e102662e8809883e31cf481280fb0eaa1cf204cc09902e602640d3808503e11d560798c13033a068c9d185af861616ba39ec0fb0e7a109c67c904d1d191cf607d85fd0eaa03cc307853d0e7a44b23aac47f14491cf654686eb086212145fc886a8e2b11fc53345858f2612de6318897163d124618f83d710e903ee07d84b70922)) (q (ReplayFast.packedGroup 6 0x1cf4072456582e6017a277d05500ed036606c8ac0897f06642c2449998f62ee2243c31b0fd1119e5d7819917051036219840c86d30dcc00085f506d1103662887b3143d0efe5728c6315ed0da61b9800105db40947c042cd8bf22caa15cd3e51629094635a808b094e2542021c9dd0866010a123c199090d06fe2338498800305f40008099037e1d4464d41bf80020dcc0be80b50682063c05a800106e605f412381bf052e1094634803301321e12123c099037e091c0198784848f00041b9817d016a0d0430882470fc602640df8ef504a20ae4206837302fa000414b8425016a0d04063867526ce18b215cc33914f109465178339144d091e00083730ea205f205ac0b5013200041b9817d2812326a05ac00106e605f43088751016a05540c78cd706861f8a05ac0990002012c123409988fe000404c87d106e605f431f80990eca02643e8800106e648240be409988fe0004212837302fa0a5c0df875101320d0c63482b7031e17cc02581c1016a064c24f83e31d3d02d6000837302fa0a5c23f8425013231a42f98343031e06fc351409980020dcc0be87510c221f8c978861106e605f400087510fc606fc12880990b16064c0e08ea8813318441b9817d00021d4423f87e30be6031c05a8cf90f0e026479585c708a502d6000847f06e605f41a080b51f0109460df86a3000217cc128837302fa00041a086110ea21f8c77a83390c810946000837302fa1d440df8ae8848f06fc3c240ed985221aa000c0010b92000431d40b5813a459406282cd01da02d2120c7d7175100060008241048e1f5c1b9817d097e0efa123c00104821f447c086b50f85090615c8251048e0dcc0be836919f217e41768b2b048210545e483e30dcd0da621985fd1ca61ca4559844906ca33941f191788573091c1df8247093d0a76030932484a306fc32e84ee848f00041b984bf02f9039e24886308003000405fc47f04a9023623f8a30800300043b280010af21f44213837324f605f200fc5650f6500062bc8cf90c76039c2bc801f22ca059c67c866d0572109c0fd82ed037e0dcc0be861108920d94891824700020a7400a825124c641c462c87e3017e1acc04642ed8bf2383c59586d51721007e33685790d0e0bb4318926d06e605f4222801f114a0da452b8da8803f403467a801f14b50bb6343857905da18ea343c5790d0e295c27d46878af2039c318926d0cda295c0c985b911fe14bc30b86871149039e2bc866d06e605f417682410bf2039c5c8466d8af206fc32e457986e605f42bc87d10eca107c93d45798af21e22320c1bf15f915e627284ef0c820dcc0be84410bfa2af45468e530af2141455988a910d519ae2488e0e8c83190427246458bfa2a32320c64109de06fc33586450f1617f48848193159519ae2fe86dd08a5190620f837302fa111417e846489df06fc1c644e988fe00cc3208472881b1a4c52f40e7832213a488240b58a9e103204ec29d01ce13bc05a809c8c8b0d9420f87488c7b03d43a2463589d61b8a311c49100b10bf63a282fd0dfd084e30584eb042500061b2864500020e5a303c7d71579101e2eb9230850709fc1418efe86f319ac86541bf86e641540bec3bb05e201dc336841f02fa0de43e891f30f1e15c45188a5b0332162c0df882b1052213c42d9361062a093c48189d301c227121bcc17d0cda0eec03b84070fba107c2c5846d23e611a41a6837907f61e1c98b90cb0fde119e31e86390f410de62fc8378880f01dc17883bb0cda05f420384e524da0952203ca3108ce17e4354840688cf19f4518440794d60ebc4e6436986d2185a1bcc63514510da653c852f13a506fe67a9243139505f6336841f02fa1f448f980770cda11fc17883bb02fa06fc2c581c106d214ec14a81931d363a7c35a826f1d490da623f81bf0b16070457281950a762b9414a8804837f11fc0df82a1a4da11e20dfc879087a2fb441488170b721f9c401874f0d3d05f61dd85b90cda107c2c582f100ee11fc1b4843d03262fb4414900d0fe622945fe85950c2e1e2c24d852702fa110c1b2860710ce32143a1862318e201c47c08407037e49b423394310542147a0bec43d17da20b447985f90bfa162c35d8379245605f436ec4f115650de62c58cf906f11aee8f08b9086d301dc1b484f310260e32233c36525d6110c20f81fb14de4bb405f87bc86d301dc35183ba82fb1e1c3ee841f1a5e05f46ca839b07f60da42338d031b6218e43d087b88d4713c4572469f973614bc505466d8d3e1f5c33683bb0d4618ec8f08a5b0d53204c27246a38cda01dc518469f8cda298a349d1e114a119b61dd82f100ee1a4c3eb866c8d371ad43dc46938cda10c43498bed201a21ac251469389e633e41c6466d877e127a32eccf909e5195663d8ba68c8347845294635a3c22952303c43d0b16064c5fe878b23a21a4c83843bb8bf60eec1758607177d18c693680588c0f17f402c926d1595148e8128478897304fc09e807f06150bae17590250a450bae25c82eb0c0e0eea30ec2310a29181e0198747006649b47c042eb85e2173c17545ef89d614ec3058119138612c42f3c0611391096612c87568b9f02ec01942eb809600cc21e85cf0fce490c070906910560a4418d884f09d20baa2e7c033092213ec1d788fe8ad302144874521880a07da25cc077097114563ae875f0d52) (q (ReplayFast.packedGroup 6 0x7d491784330f6621ac806821901ba3ff40c68873112640240b8836d251a185c37585270626184c28f84bd1a4107b60f6801f26f507b60fa801f0fca07b4021891f003e17ec8f08b8c83db010c008836903d9087e1a480f5043907d600f8e8c83db247c1df88f50ff2105456f843506563852047c23715bd007e021808f099e007c707408f803e2ed40fa81ed011e007c021852f0c2e16cc70783af02e22d1c2758537267a270469f863510021e0c46741f583da023c4528243003e40348c89243168e0854335846683db004400f8ae8811f007c1218a10803f007c1b490f7043e10cc588808f10d608b2047c01f03ea023c0f6821f06d243dc60d8243081a188a0fac01f059907b6047801f002222948068ad5248610cc45687f9114a0da487b8b0908b6199418a82b8811f007c12189f6803f090c047805903da10cc00f81f4811f07b40fa87b310d621cc44984151836023c206d00d19ea4024121804306c6194c2678b5b042a2e6a047c1ed03ea1ecc2fc886b201a33d42198ffd031a105460d824300862d4c5c88449011e2064653821504a6179a123c247141507d6121804303ea124402c81ed06d2281409484cf082a103450f886b0b3a08545004459917a21aa0fac24311fd07b62fc801103da124457941ed8bf207b40fa82430086004402c8459099e2bca22cc415086a19740058afd15e62b94435859d01ca402456d91510f1650e404d870683eb07d4121c04301fb41341fa92a302c2508c062925107fe090a021c5fd00862af2072c19f1265010e2fe80e501ba0da407e820b08660864806886b0086275454084130bd9010e3d9804281fb039410580dd08660864806886b01ea2a342428a9881cb17f455e85fd27462a34249820b08b2039419887b310d640348048ffd00b6454430580590b223e042ed8f2b1dd61d2c07e4493951a039422c820b0bf21ecc435900d1ffa21cc449900915a22b1c32991510bb616442d5805888b303944f241f5802227a2072c1f501ca022c2a483690d6a0fb4980824b095212ac83e8de287a312a4255907d0bbd07d60728349043903962fe80e4835306a40fa40e581ca2af2144c4130b3903962fe8ad10bfa0f440728f81151a16cc282886b201a40247fe85ab22a21644565421f80222b52072d3a306d20a241e88433043e17f40728a9715162a9c14884151a1221b444c82370561087e21985fd01ca087c209845b10d640249478a98843f17f410f42899f020f443c486450bfa087c14486170866314443585272012027494686eb0c26147c2ec933d095601f21e8c01107190e262408e0486db403480483638c9e464216fc3dd0dd10aa61ee865a848f0f44123422b90d608aa144c8ad0ff208aa116c3dd08b1087e1b48aa8843b022c1c4420b802229f20f6c01106d22b7a0ced43908920a9c00a401180220a240ce8059034e254a0bac5db03fa18340d385590b52445424e87c509da168a02fc36107a2211a008c05f033a05d414492ad25ce082c1f9886107f20fc410e8011007e0b7a0bac54b00bf4e8c2fe8a8d00be05d40ce85db088e18fa0bac05f02ea149c144819d03fa183c2758669092a146c2c180fc830f4bdc03b417580be05d41b48691033a17f41448abd086a19740058ab310d621cc0d2844b2012224c65391510c2e1e2c2c685910796153407e85111d6d05d60ba828913ed04a60948a1082eb017c0ba8447051223843ee8347270201dc1f98c0114161614500417585122844144805f0c1e4bdc80e80770253197450540fd8bb218da02fc19d01fa082c1f88171045a176402f40fd8bfa2b4407e817520aa183c80e85fb00ee2a145488aad066a1bb4148865d025219e455a41758c1e03f41449055203a01dc0ba841b0bf627c41b689fb0ac628220bac9e313aa277c0c389d681fb152c2fe80fd051205d407e860f20aa407403b8a8317362aac54784190b3905d6223860f20aa4eb480989db15062e6c54780dd066a124a07ed05507420674144836903da199c0ba83570f923b0c3d782a881ef088c10f85e501fa03dc03e933c83db18440f642e386c605940f9417582ea125c69c4289851217f4171402980521722171c19d0bb60b8c82a85c915650a262fe8289033a0b8c5e58aca85130674171828905ba01dc63188f50ff214344128bad1639143663188ed033a0b8c14482dd0d7a01da257c57115790a2682a85af0a19098e2098640833b098c7464013802605b4257820882a3069428e816d19da0822081d42302a20674081827682a311341b1822302c20a242f2815084c7152c131451da03a069444d42638bfa17e42bc8a8713c2098c61e8ab7111a10d4005851d10d5098e2fc836915422b0c2bf8ab7088e4154549860f275a088c557818d06c21e4c131457f8bf22b0c2bc89e1150e0da4550888d086a0cc432e800b155e21ac0d29009109245443e6878b0dd60f2c126919f152631ec148857f158919463ba83ca8b93112c2e44579959a194482a85f9175a2f2c03b85af0af22e3c5938b5111922e8a2bcc5790cba180c5c2465d98c640044124651a0aa01dc2fc8acd155e19445e58ac28ca3318c47a87f9104a19422bcd055159a2d045bf8579264119465d68ab68c830f4443a463f8d6a222a316cad10a5e27922e4c1a503ee3004042836b0ca1161635e93208af32c5c35e8b7e81cb) (ReplayFast.packedGroup 6 0xd141f686e502463fdc0cd8135025e02b210cc0011d8a18547638e770b8e061210bc0270ff6078e2b880f18eca03c401382b103c6009c15880f10fa20aec35a93fa83c700cc07a894c81e30acc2e787d70fa20acc1b882b3004e035c2e886cd03c607c40e380f1046e2d5a0f1cba103c6180c30341e38d9a009c06b81f105664f8411f81e309ae08ac41382170ad60862159c02705631f5c5d7410b868a11b2013c10b004e11e2118c3d30461042e2b8810a84f7296c5188a4f07a6239a118c43d04f507c63eb8b668217009c07ec5fd0c0d03c62a981c7166d01ce54682371551009e308802700e649b4237409583262d6c5da8b7b012a0f7c2098153091a29bc34c4095976a2fbc5bd407380e6009c053878e80e7009c07887d10eca076c211926f23e601cc1fd844721aa21e43e98b9b16f62ccc3c9819907a6115a013c7d701e203f406c810b24da2d9c3e883090d9a106464d8553018a162c0f8809509ae11045f688271132009c61086c3045604cc5a3829128320d7c22f82310a2a0c5411b82b284572d1c35e8b8283e3042c9368e0e821703c407e80d90fa2029c64d8351084648ac760838b0aae1ad414a909881fb03f4078839d0aae1ad404585e30e6a144c085905d123e092c8298de2821715c412086bf0b6a0e22078c7d1109a03c464d821f0ec903c63e8884d014e1d9429e83490dfa1dda047c2cf01b60b5a02fc05f011e0264167810b24da2d9c085805f011e03c404c85b9059e154c56f81930da64414414900d0dd61fcc435859520ce126c58884850a3e03d4178410b80be023c04c869081e30b3c0478186812b41341f892a3018a0252047c2cf0216023c078926d018a017c27881f117062ba42248193220a383c3758529255507c602f82cf0216023c07882b706920dcc364831715a9023e167810b24da031404787071c1d023e02f81f1059e042c1b984130d9223e456d886d20ce226456a83190522023c15841f185e6042e2fe84af00be17f416783df08261b2453e81f10ee1017e00f82cf00be49b4272405f803e0004527801f14c6017c16b82cf02160adc1a4801f146228fc115867c862f071c154410b859e007c522802720ce1b0c51f823702150b5e00f84e485a3007c512405f85e6017a078c34901e2102202fc01f059e162c168834901e2303c283805e85a30b441a78317003e000416781c7046e3b4c3a0870885a30b4418b801f06de290456682d686df007c32e85fd115d0c5e00f8a370cba235a168c2cf0aa60b42179c0db059d0b5e52887f50b890b46063889084574f9411542cf803e02fa02fc18d00bd0b0682a8a3080bf296c531805f14e5090e1a5818f8bc61cec1df80ea81234034804809102422334946401f8bfa007a0b5c7271e6501be209831f24b9007e037857100220d3c4918549031e022c00f821d01d600ac2f186b509ce12a428c875b059e0b043bd811702d60394227418f8a920d3c14b86fd01ea4aac224929080df00449008ad1002248040374073869641441fe836e80df17ec008806f0d5a2acc008806f00e60d2c121818f0d5a2b0419183d3049e14f414a8f7c8487063c54c40738bf6004403786ad156601bc0c7807300de0044210834b08ca0fec1218a9f01ae504425f8abe84870044037834b084211941fe83fb0d5a031c29e82d705a2050441d817d2822090a039c01100e60d2c1ca8a7a831f004403784212511021e2b0808680df01bc00880c30852083c0b0888f12260042037cabd15a201bc209818f0b3a2a620c7c011031e4e8a037caa9062e01bc0be8011084a1c3a0c7c0c70a7a0baa037c011068218440c787e305e63e049d1806f08a50bce00884250b160bcc1214317802201cc53e402b81d60e4401542eb86824562085c31902150a6629d849484a310cc22a40458176011211ac03308e5082e21b831683074bdc0c141c78612071a101c54709fd05be606816e82fb162c17541658846156a0a6c255111102660e4809881b30dcc0be400186e6000206bc373077502ce0598298814f072423f40a18632080a039c47b00ed00462fe8073002202846228a8c80e717f400880a10416311406c80731bd619fc3c1877d0f161f7490b80e1153217ec2a08235068e1454560407386d201cc00880a1188a036455485d90c5a00ec11b8ec50a6e1b9406b8ac1029a029c71e40d980e600440508c4513c901ce05080110ae2176404581f7123a059403982fb04163114568844101b2094454c40738a9e122409384e100e60c2a233c3f52805082e2fe8011014231141054251868a11d4494401587fe406400a40a181420b32123c251251102862fc801106d23e0421180a10fba50dc769823716e1028612385f900223e04211836916e22f3c2979437046e3b1429b86e501422eea123c5f9048e285a206c6c5014e1c7a1f6d1fb233a07e21dfc08b0a42186215cd19d23ee4e62128c3f501ea481a123cf81002249b4746424395962acc25f8ac6845b2d8c8f08b7683eb150476240118bf60042066c47d0087022c00fc6b507d90046008801f174100462fd8011003e2c92008c5fb008607d40668011003e2bc450a87b310d640347fe818d12a503360218251003e010c0088af1045a17442a185a50b62129c07a886b169a121441280cc845b0da45b441ed848e2812021c1ed0022010c00f810700b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6c04a81f5019e016424880fa819f08bc297809503ea02d40678a450462013a067c09501f502d600384a0812b08bc0fa8007075e13ec31181f5045e001c1d785fd09f608fc8f08b9b046602d45688a79019e025459984430832121a11fc23115a108ce2dc8a78845f08bc5004231800e23f4008422f83ea08bc50c849111fd08be0fa8007143e1bb488281930bf2274c50b801111fa2ca20fad37b1182001c2fd83af1789002e2198b11149e118400541f1800e007c52741ed8196298a0edc4911595005e00380a70b72005c599833107ca21bc40b81da83d707b44f441278a9e049a0edc22f0bae140a0c3c007114600420bec0071ffe00420bdc8ab13a20cc451e404b800e00cc025801082ef0dfc0bd82be81fb12445d740cba166383c47e849e8177001c0088369149d02d60039243201a229428b8b7a807716e40734027800e49b41674007804e032c00384ef09ad009e065876501fa05f42958177004e02d430a80cb0fa20a1c35a80bb0bc64cb43df805922de20243c5829d0f3a1b2c01d41778196001c0f840fd819615dc0be80fd0196001c0f88027016a1f440bb805926ce174424580d10d6a153412c87be82ef162c01380cb000e07c405a87d10bfa181c213817681fb032c0c386cd1ffe03f20c3c0cb000e07c41788027016a17f434192e10c0d05f606580270ed1032e01380cb02fa148c05a40cb82fa001c065417d830e009c05a80070fa2107c935817d02ef05dc1764187800e07ac52780a703b6061c0fa41db800e07ac52780a703b619dc58841db800e1f440ed868505e107862dc876c83b7001c0f58a4f014e076c013831b0bfa2aa4211807b09c6064c2dc92431052205c0f041f5800e2b7a0f5c00703d648ac58841eb800e1f4415185fd1552108c0cb8c45228a110c12b943703d5076e00380271409001e00381db0ec9078632c939303c10796a1b82370a6e3b120edc007004e1f440f2842324de11b446291f3088a21e436081db03ea41a411885f283eb0a8c1ab41e5800e11e208fc29108320f4c1f740078466001c2fc824080771f5c5c140078466001c64d81e5047d001e003811f04661b3411b83730bb600ec11f80270ed204cc143852b03e90a1e3eb8ba0823f0d0c08f423f81fa08ce35c8006823f1f443ca40078466001c08f8c9b014e17f4833860684671f5c003811f0466047c303823f0c062e8211fc11f0c0e08fc300824083ab133448d81d50106169a11fc007042f1b6c31a4007823e0b2408f86cd0fae001c10b811f193608e60f28e0e84571bfc02c41e5814e04ce35a854d099a12242eb83ab09be01a404d908d11ee4f7a003c7d7023e001c8594013a57a19240d38012800f085c08f80070a96135a003c1e50636047c01387d1248608fc41386eb0f8e08ac29d92d90266001a10bc11f01f906e62cb8820823f047c0dc88c0823f085c11c811e842f06e408f80a705721bc208fc7d124a606e405383730fa20a1c08f8a3f24de31142218257051d047e0dc80a703ca085c533811f1461085e143842303ca06e41b987d124de3114221943704ae085c4058ae4850f06e49d14217a486047c41386bd171906e61438217161206e411c8287042e0dcc0dc8423286e079401382a1148a02ec10c42a1850e08dc1b981b9084650dc3e88c4523e6466c8218ebf04ae058405c83ff1ba10a1e7ff81b8842f06e40a58027042e138a13dc443103d085e1b981b9084650dc0f287d1042e09ec51f82b115a909ee2c581e5004e086414881e50636106421f8373146209ec92180e1046e110c40f8827026622641c389c8842f0dcc2119437188a466c82191f304ae058410b809a843308dc03d8dcf25de1534002421781063fda0dcc5fd15320864013821700b217f42f981e5187a28941b9807307c20c8403d81b91566093c14382a11071085e2fe8a9904320ae42fe8a250b72079416b817f042d0b5e10c82b90bfa28942dc853b0e0a0dcc01380730306384c1f08ec50d6a378c7af8f471ec2134c263907b1ed23d6c3f88e3a842f085c55942b986e61f44408938107e624343e485fd00e62acc1e982b91d7d0ace11b8374851f350c58a421983ca009c14782b300b217cc16b8a9906e62c24522823702ae14ec709821885af0dcc2fe8a2514fa01cc40185270c2a384c2e68ec68567013c0f285fd144a29f4158c5b90326221492142a18d7a2a32147c04f03ca17f453e9243104e19dc3e88a8d063608fc35e867f0d6a15343758ab302661d5a0f2c1e505ae0a3a0dcc1b90306237a147c2a1004e1da4053814b1651079601388ff06120acc15080a703f6009c0f280590c1619a418b41e586120acc1508027051e27a421e819317da20a440b82b1014e0f840f2807909990dbe368813326d61cc218bc2990bdd0c260138b2885630ac405342d7804e1da4223828f0fa24e041f98c010f92350c50542b1804e16cc2dd85b9056201642a6927d09124adc3be841105550ace14780270ed20dcc3e8926f188a110c50582571a850ac60138a168543009c4e9428f804e280211fd24301c210f4428421786c20654147876283c7104c1ef86ce825f0d0c81d40f188260f7419b8454815b104c1ee8660815343c48fd8208804f03c43e8846d01e202a40f18027068a035c06540a986e6078c07882a103c6085c07887d1006602a423685d10696) (ReplayFast.packedGroup 6 0x442149127016e176c0b880e5077a020c0d4405d86861b6202dc09f0e3d00ce00b86fd03f6012c50c8033009f182c974810101b1012e0038011003e17ca00bc04f002e016c30781fd00fa029c02e80d6802f013c05080a709d6016c307807706e607f40038611011a052c06580d70096016464985b90fc6005c15e83591a6e3f1c2ba85731d1e3f441c285871eb1005e02d8017001a2cf206bc01701f5032e02d808d002e2802050c07d009f005c027407d802e016c0c38a44802f01f4053805b03fa183c00b80a100bb19a4065401780ba041c03e80a70142124400b85b900b1005e003805d00fa035c053805b002e052c30b85fd0eb1035e03e80a700b6005c0a588a52012321c3c440a180b601f4053801702963e0200bc05b0c1e0174083807d014e01dc0fe801701be19a424880590bfa16e4050853b0532035c8a740a1800e02843dd40df802e3e02050c8a5115a40243fc8c870bfa23e455d401780b6183c03e80a703fa0284334801701970a6406f401780b6028403e80a7000e032c02e8107092201642dc86170a5e01dc6498b9b176a112c00683df002d028603e80a700b603fc833853b000e17e402e84eb0c1e10fc03b82cd1c1e0a4420c831b090a23241ef89c110d62e443b880a12012212422586eb06be1f2c89684830f1603740d783ce81ff01f405384eb00ba041c02d80ff0b6616e402c85370b2640f43a289c1094e1f14381869701f20b1a07fc007019617e402e80cf8b02185a065c07d014e016c307843f00ee07f400388a5115a40243fc87cd11f21bac06786690196037e08c80d78b0618d2067c43f000e229480487cd0dd6016c03b807d115a1fe447c80a70c1e07240fe8611019e4ac407f80d908d6035a06cc1190a7613ac46581ff096217dc04d855f0bcd035e03e805b00ee22b43fc88f9114e205c02e8ba902b6079a067c8a52012016c03b807d115a1fe447c80cb990e2ed202ec05b00fa029c065805d00fa029c21f805b00ee001c06780d70e12051437587cd11ea1fe42fe85f911f22ada06bcb29019f01f4053805b00ba036c09988fe80bb01f4053805b00ba032e0a58bad165101762fe80cb00b601f4053843f00ee001c067870900ba1bac3e688f50ff217e447c8635156d033e4ee828913c5032e02d807d014e036c03b8a110512287a03ec0cb00fa016c33382fb019e3e0203ec07d0197033c272407d80fa033c0838007002217cc02d843f00ee4e8c27580cb0826167406b865d10d640243e585f90f16036429d86db0306037c6a38b9081bf06941e540d9979e17f411f40cb800e032c008407d819e01f402d8007011e274a03ec007003e00442f9805b00ee036409492bf034a039407f80f900fa0ffc18940d9800e007c1c989e4819f016c067818702960532067c0cf00b6061c03b80df01b2104c2ce813314f1037e02d81870c7503660c38a62819f016c0c3814c811b001c179405b80b62b6c046805b071902360468007003e036402d8adf019e016c003808d059e124406f805f15ed037e06f84130b3a2bf206fc02715d1033e279805b8bfa016c07d817f1531016e2fe805b000e023416780cf00be076c7b640cf800e016c04682cf1f02076c00380cf032644143768ad0819f001c168405b811a033c003808d03aa007c06c81e303e2037c16790670c16016c43584850f022c4206fc007011a017c06f41f1800e007c0ea81e300be0b3c53990670c1628fc02d837c83ab001c013801f01b207540f181f104020864003801f01b222ea10cc007087a0b3c20983df0ee20dec7c94201840217e45b54201882616742fc8bc683e3001c00f8a79051207c20f1c0271c1d0756003801f03aa078c36481930bf244143768b6e83c7001c00f81e30826293a0f1c59d0bf229aa0eac00703aa2a242fc882d11e619520eac5f914b905fe04680cf800e0b3c04ac0c50e0d023604680cf0719023606781d5011a08043118201012a033c0bf81d5011a078c06c858b14622b7c56a85870431080606784f283c73ffc04641d5819e0754118922e83ab001c45a801082ff27a4067c17f009e078c0ea80cf012a001c21e92430bf620b447987cd0dd608ac02c82350d8e13ac29d92e91b8e08048d8422b8bfa07540f185fb0e2a0254067817f01c228942dc84eb0a76175c6a3908d1cb21b6c9dd41d582fe033c04a85fb000e004444186db0bb607520f1cb2902ff033c04a817f03c604cc3aa41f59ffe029a0f1c231118105fe06781e3019e02540bf8133000e17ec008871482ff033c04a800703ea31140bf85fb20ce13a20fac0cf1ffe029c12a8007085210f4893809f26f6490c2fd80e11056478442781f5064a306c66e865907d209b417341f58852449c05b85db02e22df4072847107fe06a20f1c0590097124402540cf9f0203ec04a88ff08823a340039243105a23cc3e686eb02fa03642fc822b000e038490b878b08820384921800716e229b435d906703c62cac5d4841906360a4413d4095819e025457e40cf845e07d4067809515b616f43618634845f025427941f5812a48ba06bc413060d033e4f48095800e0254000823d01ae033c11792430bf620b447985f923c207d437084fa83eb001c1b4842517160e3c24c40cf812a08f400383af01ae001c1b488ff23c217ec0678cf11651033e1b48001084a0e3c5044095812a)) (q (ReplayFast.packedGroup 6 0x3ffc11d8a1c804f007c90f8001003e31149998bc2803f043400bc0011765004600082448017176c02d400787e2088a000c01720aa17f4005802714fa001c0088369002e0d0c000804b0016478400f86db0ea60d4c559401f800e0044000804b23c20da400b8343003e002c016805d1565009e0058a7d000e00441b48001002e1d440058611009647843f192f1156500462fe801100162aa2008c5fd0022009c00382cf003e002c51285b90b7600ec56540118bfa00cc0088027001628942dc85bb00b200ee2488ac6806702fc008c5fd009e00ec00380110096002c00b89e5042e18b45688033088a0cfc210881514fa0a348f08ab304a612d409640338096002c00b80070c3e2af40198435067a116c046919f14f9013e005938c804f013c0038027059e002c2fe80531f022acc27881da80a717f4003801f00162892027c5fd004e013c0298bad001629f2029c027009e001c167800b00a63e04248845280a7005c1a28007003e002c02f93e5114a185c2728f810f12064c1f091050e32175c7d4404f8076014c003804f004d014e029800b08a5014e0298007004e0b3c00b800b00da102c005838c80db001c364849e80a7001c013801f00161392027c491059d00ce55e865d1565009e2fe803b0066009c0058a25014e013c0398587019d013e83f8016804f009c019c5fd00a6002c30f803b002e001c02780bf00da10d401984e515a24bdc2488a7d0d92114a029c5fd002e001c008800b0c3e00ec02985db00da10d4019807706860f7419b8fa880ef002c568406d80162af202dc1a5113a0b8a019c0070a5e00cc30b405380162792027c00b165100ee0058f8080670cf48424027800e020c00b400b80da029c0278095011e009c036809915be01b40e48053009e00cc00b80a70076009c04c8007056e07ec363800b00b1014e027803b004e01b404c80a703f6005c0038b6708460d1c363867b0459013e0368099004e22ea01dc03b004e01b404c80a700662dec56f852f016a12445bb403b8066009c036809916f62b7c5b8852f0b7602d405d8b768067009c03680991409009e019806d014e04cc0134033802e01b4053802725ee00ca013c007004e01b41ef84510c2208a2019c5f915e6009c209806d07be029c00b800708664b5c7c9886b01ba4e74019803b009e03141a485530276191c03380530c560fc4233403b802e01b40538033056e001c01383df082617e42198f9301ba1b2404c804f018a0d242a9813b0076154c59381c70d41013e013800700da005c05380330d92013c02c403380da029c02d80c50e0e00ca02dc033000e01b401386c90c46029a019c06d014e00cc003802707be104c3b886eb0bf210cc7c980dd0d9225cc5e4403b800e009c03683df08261dc437580a7086605a47c94033800e009c03683df08264b5c43585f90e521b2422880170be608545c84027802e00ec03680a7009e00cc03b806d0076009c00b800700b2324c02d86fb15c9016e03b801700fa00ea019c03300ee01b401d80a703f6016c05086c70c6102862dc80a080b701dc036803b002e029c211805b0c62013e0fd86fd009d016e00b8347000e17e433d86ba806701b403b8027084600ec00b8007068e00cc649867b141500ee03b806d014e032c01d80cb00ee01b4053800701ae016c5cd84f101cd016e06b80cb00b601dc013806d014e005c06c8afd07c201ec2488059100e4cfc0f040d780b614bc0038617114e205c03b806d2336054c0f340cf87c23afa065c05b00da0724065850100ee01b405385b90c62009c2f985bb002e14bc59584eb0a6e0bf43a283351a46270410940cb802e4154279805b00ee01b405380a10c6202ee00380bb114a17e406740bb800e22f2050c8070326221202dc0bb00ee009c03680a7002e001c02d816501b201646498a0a80b702ec03b8027143e27a40508077004e27dc03680a7000e13ac2488059016a201c0c98527104e441484688990e16016a05dc077004e23fa050c1f500d901de036823900ee041c03680a71c1e188c03b806d002e001c2dc8bb50a5e02d430b8ae9114e205c612818d075101de03b806d014e03f4707407780da001c6498b831c1e005c508817700da029c062812680db01b431d806d0bf6299c099807680fb0d1c3ff407780da01dc08380a10176032c0bd8a79000e01b4000843500fa21cc449886b2012403403b8107002e194c31d849100b20d8c16040bb819602ec03b806d01ae14bc53c40d780da032c53180d701410366211881a81af01b451f842300020792065cfff014301b40a6407d9a1201f422d408fa0aa005a036c06d02fa005c0038011052648ba036c17d0096001c2fd91e1171a01dc22085fb002e001c008829703f61124036808f06860174a01886b01e22da2047c0070022005c22085fb009607ec5e2852f011a03c40aa8b68811b001c435887306da3d92036c017000e004439781ec809310a40fd8bdf0dfa0d0c14b844900da04bc1298049022e0b4a041d07f002101de0418077000e007c16780170c7a29ca041c00700ee007c0478a31000e01dc02f82cf003e031400b80830cfa05dc0934083800e01dc00f863a80fb104c519407793a6005c0038011052627a4025800723c2005c0fd801120fe01dc5028155141501de003801700220a4c0258a1108260dcc47f81eb000e) (q (ReplayFast.packedGroup 6 0x4b40518603025e13ac29b89050bc60164763836d107e180431485bf022d057e22292bf034a29a4328836b0f56057c58681f680cf0d1400a8059233605844808886806f41541a2834702ba05f4231807700f605f4108806717d200da033c17d00f608440d581650b9a1f4403387a90992136c2d69133031a44143758dc680cf07242e6821103360bdc17a8067232e22840e6910d0786129c89993b882cb00e4108807b02fa01640c981650f6a066c87982f705ea13643fb41658392059423b90eb237a07120b2c1c91b9a05940e641ab839207ec01b935700ce01a4032819b0f521ed41e585ad02fe168402c403783922fac8798ff71baa1ed48368037077237320d4c1a9013105761a3833f035606a40be8463286e06b4039919d23f647dc878804f02f604b42c380a3022e05747118e21050a36f20d6c33f035649dc8ce91f71bba3c041428f2c83570d1402941a9868a00b20d0cff720f243ca0cbce7b1baa05969e393ce829718e45ec400382ca2eb402c80150342488c6a781970352108c0a5860f1062000c1074197a446108c8cd8147032e08320d4c1a1175a016400a8423193a31246cd91988343111c8bd8bad00b200540d781b511ba2eb402c8015035e06d4443818706ee06844718471221e1cb40bd86e51e0237740eb8e7e8343108c202820c8007111c9da80030445065e223935b08e105ce225829f22f502ce192841701460abc0274085838205fc75282651d35020e0968417085e4ad403b402b848600ac90080830116065c059890b0a861aac2f1816302e612ac19484c4805724445e580b3035606b443d81a1010a00ac0008173272d00ae0d0802a833b0b5417f87190e4e3fc20cbc3950116031c000853d016604e4077c0ef02c61aaa0c5c07f20f90026301812e800300040044187800222220c1c0010d1505fe0008a2c82fb00040c5417b800250520bbc001267105c6000938682d30004986415580022e4a0a8c0011475053600089fc82770004582412f80022f0a096c001159d04a60008a0c824f000459c411f80022d7a08cc0011731045e0008bcc821b00045e9410580022b8a081c00115b904060008b9e81ff000452640fd80022db207dc00116c9039e0008a5881cb000453a40df800229da06cc0011631035e0008ab8819f000455240cb800214c205fc001168502ee20e8916817310cc1ec81910e52422c1f3930e816b00045d985dd00020e7c5d940ab882e1232053c3e307b6281a050c3f1236502660008b58812b00041d78afa811f00045eb4083802e01f600080830e0a01f4004846f16f22f4c5678413086a023c57d859d011a0b7c5ac408f8002104c38285af124641545e19415166202ac5ac408d80022de400f88e71731020e03e800100122de45eb821f16b20f743b7407d8bc20e7a036c00100be2872019c01500b24af401992ba80bf004c00a80590ba201b402f801680db0004086868a8027043400a80590ba2004c00c801500b200040398331086a1a2c03685d100ee241400f845510d640348c88121031a037403e924316b101f637e84a7117d01de0008afa80e70004598406f80022c6411b8b648047008c00088c280db00045874023800228344f9831913f9006600a8059111e008c00c801b0ff9017e302862080bb0004345802c809700040708b58803f00049fe4015a04a04340008b79003e012c22281970002012c00f842300be50dc00a844524de28745cc87d106c20f4c21d805d27f2040c57d405f803e41fc02540158002012c00f842320fe47cc3b58347005a1f44a1b815115f6110402e9043284602e48cd819d02c21eac00a405d80022cc411b8bd717861b94a0a852d081a3d8c762883f1132402446885e30f961c8c7b78ded0b1a130c7b5404b8002007c00b8a1d0d16012c5cc88d52841012e000843502a22bec0248b3107ba03c4435900d1a3603744748001049647ec8ce91e521e234e45e685e30209007e812801f166a017490f806d00ba409400f804b05b61e5c45190f916221f445bd88b30d6d012e036805d204a007c2c5804b00de2b7c5b3805f0fa208b2025c06d00ba409400f8adf16ce43e4025406f8bc2008c411888f016e006c00a406da04a007c502405f80ba208c04f8325086203845ff864a80bb007c02dc04f00a7000427b404f80022de201cc001007100ee8c4822300670fc46cd401f803e00cc01d921906ee0b6c3cb88a3167a2d1c3e887a704c500ee0008b59006700cc00f803b24320ddc16d85e10f2e1f448608527009e228c2a5832504c62e6c58a842d1719013e5da887f009e152c5d0404f8e1a228c58e403b800200cc00f803b064a228c5988431275a2e6408f8262807700045d98c45179a17fc2a58bc28067280400f802d0f2e00cc016801f24320b6c50587ad0fa2098a019c01f005a0ddc508402d80022872013c0010059007e013902300022d6400f9023004d007e000801f0862287457d9243201a21ac07840278002009c0868b58804f007c21a8413004e00ec0258afd0dda1f5401987cc809730e460d403b803e27a450f86ed0faa4a34019c8f50ff201ba013c001143a2bec000818b0fa2306a00fc001003e009c01990fd16b100ce00f802721fa00042118a1d15f603849158b310fba47cc5cc86bd121100b611b8b12804f009c0168539003e1f7c016c001004e) (ReplayFast.packedGroup 6 0x15c4047408d8216023408c801700ee04540168053009e056c3c983370c8504560858017011e04e40b5810d022a04b408c8793082e065421782bb0766026208ac10d0232005c1ec8197069200040b48cf9022e045442e8d54832f0464086819719f2045c34e86eb10d1065e0868119002e0f640278361218e1bac9008057055201ca0b5c08d008a01da09cc10b011a01dc3e88119002e0f64022810d0f264fcc1f381aa8217023408587d1023201dc5d68053009e324c0ad410b811a023c03b81190272013c40880730216026435e88590762056e022810c8217204403981c90272013c001812d068e042c016832d01c904e620f8053088e17a2046c08f0272023408c8533005a00e402783d5032210e4473810d02d601ec0ef815b006b00d408b416b8232064421c8533005a00e4027836107aa422c068c82910b605a41d6408d8272023c0a7808d0232064405a83d9085e422c414900d10b621ac068845507ce105c20a8c27075a04b4039810d049a030c02893670d1e24e40b440d1816a0344195807281a302d408c8315063e0264113869d0dd603443b09367021902360a780b5009e104c08c836103220f64217908b011a209c414900d021a214c3f5885b10d60eb4128816b04d2077a0b5c15302ae056c09681171bb60dfc3b982a500e5053e08c8017005a014c02784132116403443581ac8273053c09c81190fa2005c029804f08261ca209cc14f0fa2023c05a8119032202e488280e305c204e20a7c7dd011d03de20980f6826f0f8403d819681ef028c15740e582ae028c73c88451c51034e2ed844d01ed00161a291010996013c22283450de60fd42108073000a1c6c955808e800b1bcc21084cb009e00141a291f723f646741b383c303de037c1f08534808f3c8c0b58ef4807f3f243858fca800b0d14123834508da0d140db81cb08921bbc265928907e60fdc1fc8421078e0f241828931039a02740a78137008e001401f804f07c23afc73d823702ae2a3201fc0ff02a21c6c072400592621cfc39c813f027a00fc48380d3000904de1e682a70ad204da0a7c551027a0c2c0a784eb09f907363ef83452512108417787dd02f6132c22483f3078e0c144988ecb1dde09cc78041cb889248ea0dbc30122d506d6084807682bf005c0af810d011e017403b843303690176047810900b906d65f6900d10d611bc292415f802e0f8c0228077011e057c268809882bf005c0228077011e0ce41f1818308de00b41f280e310d604645e8815f002e01cc20a808f06720f8c02e810900ee09444358849091a043421984eb076e18f43a286eb108202620d8c017086a00e402781af01be03c4435900d066e0f7c2098107091a46440db8058835f00e40278183002e06bc1a18337122906be00b81070072017c0968073014601cc02783dd056503ce01c804e808b011407940bf886a10fc05f40f38336000c0c180f280c31b5c30d80608337066c09641a7a7b604ba0cdc14d025e12440804159825e0536301812c808b01040224135864a0262079c135005a04240798001011e15240a6812d0e8a00220a6c0f3182606c409e41398576026209ac053015e04240478129825a180c300812f028a045a043c17102520c7c0a64041a57a069c2e881f703e6010407c8087050102b640e92cf015904ae357862e821341545d680170e0a04240d487d5180d0426028870503a102ae0289038810b064c88240558ef243bc5244051839a0d2c1a7846f00a201543f1810880ab0144000842500aa06bc1a0808501860b0c0e5408586960d3c237834100a2150c09c8b210fc63c1c6f082851e6501460da834f06820d2c09a812b00a21f8c2378f071dca09bc26e8f3280ab06d41a080ab00aa150c14a81591fee13740d781b5039e073405583410a860a5402a81591fee04ac2e68085000905662eb82c3058a24f2055c3410a7a0a5406381b501563ffc06381b5000204b40808b2f058a0c442be857b073504063008116815714e450782c50f6a066a02ac12f036a172c1a581af030e01540e78341062a0704080812f2402151c14a8159170e2ab40558ae082b306bc0e781c1020206d41a0834b2402061c0ea81c100aa16cc74d81d3049e2b5c5488b4b02b20b2a0eac66303222bb20e9ce9b049e174c5a44101835e061c0e783410696040459f8b7d15ce151c0c8824f052a3a6a0e7c341159a304c93c834f0696073c0e6c5dd036b0e7c0da834f06820d2c0e68acd1ab2073a0e6c34f069611bc1a080990696005c0da9201039a074c251886b201204ac09a807703aa47c428f41d5894e04320e9c3e3025a105c3738076839b06bc06f41b58a8606d48488000836b36fc2128543035e0d3c1a0834b036a030c16181cc839f1f8c23781691dc907360e582951fed072e1b288eb072e06843c38e56836b150c09c81b50fc611bc08441c783a6071c0e581d91d45071e6ec81cf1b9906be0d78dbf005506d62408b2109cd06be2f0802a805f00bc93c41ad885e1f3a0d5c435118d036619c832f01b106a600b8327013105b63d789e682cb100c30484c102da103a0afc6e50fc605ec79c415d8b6e0f7c0ad82ca80cf1e44419825a806f02640d4833f00e600e401b834702fa05741a2833f062a013c06f82371d7e0f4c08c815f00ee0594033817b0dca3b2a0b2c7d10072013c1e98119046e)))) (q (q (ReplayFast.packedGroup 6 0x3952041cefb0236375202ac05521de020a066c7db0bba1cdc35a86730b3e155437b916322de0b641559426819711b40b69004810b032c042808f066a0332065c2b5010902ee00b833d0025021e2f08087062a238419d808e802b005402c40a38072017a043c5e1010b041c0d7808680b7032c45b405186a2014401685450fc2189c1a880510bba00b2028d0fd00870d4402d834d00e6106411b803706a2010c0288143107e403438280132486053a028c09f0146410c096404380e600dc18a80df00f6010c001807701c2014c027823708322b4c08e92db0285010e06f812d014610740798157046e06e405d400180020484042805108a204bc021812901df05bc0a64043824204bc0428001008603bc0a6404380a202640d08121025e0214021800100ee180c242812d10d605bc80681870da622f4086405180a201cc0288121033a05ec372808f02120004042836500860c540978077016a107c01b843d022204b40b7883d0dda4a3c25b88f10d4a213c50d824d0bd6321413888e500ca051a088c1110e2d06760838351030105d60da8012810b02b40ce8195024202142b3817483430144039419d8086014401b8351011e042403b819900e50446088883e833324ac08c41218002043c090412986920652090c10301090446804928e810b000402880850222107c08b87870bea171c09083650f3e0de48394121806e0d44047810903310446042800100a204a408b804500ee010c18a868910d6061c66d8016810b00040288111024200dc0008111011e04240218051022e17d40424199823201dc2e080de810b043403b80df0dda0212090c1170bea0652088c04300020144083831506a20d240568111159a060409081298bea045a090ce53017e116c435900d021a01dc40380de8223000467c8116808705ac07d80010026010c09480ef82222362021c00102d61f441a880b502420f8c06f8199008603a4077419990124cb2021c5490692147c240808b008612ec2ef412180ee05ac1a480fb00260264028807305220d4405a8431082a0c5422a886b0a92403417481210dd60b9406e851f09023b5a0cbcff7240643ca00ec7670039032e43180ca81430ff442180a082cb06bc04c413589aa162208ac11502690186305806082c305840b2407d88a201f202fc10700bd060605a8a108037006c0c0415188ee43aa07fc0ff0552054209dc32b063e04ea0cac15f01bd05f61aa805106b505d604581750d6a010c181834907a105d602885e301161b940bd817504fa1afc12e417582d60144000817b0dca022c3f18e1f1fbe09e47bc80510bc615948e0416b81f6023a0b4c3c10b1e163475a415b9d620f042c88fb8828f051c0de879f21bd053e9d68076807f067417f803f05fe1c4438e8fcc82730cdc19d8321168904d67ed8fd50e323eaa08ac135022a3e9a09ac7270e263f5a093c55d0baa459a091ceef1e3e1c9c796407f80fe42d208fcacd0fda080a08ac7111f5d042e38287e281f71c1423787d108da1c143e8817d005a000420f803708d21f44382801108860fec0be802d26c2014407d80df0bea4354082c1170207180409640fb8e0a05f401681190212170403b40d78dfa1cda069c6ed251e193418e88f1109e0faa068c4270d19033e01c804f046e0f8406f80cd801e01ca056c7050025023611b804e81130d6c1d3835c81070f6c5ae404d87c60f8407d4041809a11440838040809b04d4079843310fa21ac025d00d00960482020c1b1029d00669008018801f020c3e8802b005a0234007804d008200dc1a6833f011e02241d7810481130ebc08183d31a861bb49be404181061f440268041001e00ac046844500ee0a5c08c842123c2013c146805907a60d8482385d10966182c2f8404180560134007802d01061f443ee808f008204141d7812680830264015802d01060234007804d0fba023c19d87d1049e0ebc02086ed247e3bc2026c02b005a003c210925b069a023c01b80830fa20252007d3ad0c660cfc04187c90cce02249cc87b503f2003c02681a081130224333408d8056014a041c083005600b2041d22b02f9010608183d31ef900d6358853b0c3900be01780fb082e033a017c4130836035a013c027023d004e08c808d01be00bc0478039009e0f4c020801307061f742228347025a4364039832d27a1004e08c80ad0072013c1e98107002e004c19b8083025a04343008034815b00e402781070f1a005c0098413035a04b4435860110ae045c301812f02ea043443b818d01a50106047802f011a037c04c81690082046401c804f07a602b403b87c91dad02b604c816900820c8408c84370072013c1e9836101c239a41a680732832212c10540418642046421b8039009e0f4c1b08107002e004c209812d0c0206b4056811710d6176c8068857075a0634020924300ed01063c5828b0f260432017c10b005a023406f808f01a20aec1ce8099002e0464017816907ae0c7c041810d02463b5a017c02f005617d2017c1fd0232005c5e080410b5e304c2a483fb07e20ff4200810d0f6e00bc3c9816907ae03347c58f95277e06fa068c10b005a023404780d101be043415d8017000202640158073063205a40918ed481a3046402783610216005c00f802d000210bc04680df011e162c03e81a300ee066410f80d10436037410e410b805a) (ReplayFast.packedGroup 6 0x1cc1998c5101da3ed200bc01301f6000c08c800700ee00b405a8001010e038c05c91050352093413540158006037c027800700ee10d4016800102124abc247400d800600b405a80df000600b4000832b07c63b9a003c003027200b2001c003003a005c0018705002600e4006805f005e001c027807702ca0f74367400d8742037c020800c8007000c06f818301e60dcc2f1800f010a0fb400a8ebd0306003c00a8085019e3b9a006c00d00ed000e0c1800301e6041c014805902d601dc649800d800e0462001c0390006035c083802900b20724047816b0422064c006803700650036011810708860724001812d001a023a019ce9d02a239e2011c107005201640b591e10231000e01481c9011e000c011803302fe070419d8e9c805301140148076806f0ebc01b400d862a0032019c0230ed500a60c1819b011e05ac1d78037013211143774023804617746df802380a200dc047816b0006025200cc16b0fc6036403f4015800200dc0288e86801701cc195808d1d79001e0038bad00150036029804f005a11942108073066a0392005c00700a6013c0168003275a061c06b8136800f002c00381588017017497b800d00e6005401680bf002e002c0298019185a21b4011804f013203dc003812c8033013c1ef80de802b01740a28018801b017400c844b001a1b6c30788db0a76088c07c8189053d003600c800d02b1002e8cf800b0032176c014856f002a04b4016805d0066027c05281a6806702fc00c85db0052014c2b78015005e04b40168085034a013c00b803310da21c4407880d040a054c1898079285a0472019c0190bb600a4078802c801700642ed80290ade00540968009001600642b785db00520054096802d00a601740fe8073002e0264059886d090a1f44307853b05320dbc96c400b80160066019801900b900ce08b80030205006606e81070032007602188e08033045c081800700a6041400b802d00be01dc016804101bd001e0038019003a043c029401d800e036c00e403182d2056a00ec0070a6e001c7ff80a9000600640168031003a13d401d835d0e0a015402686b5026643cc9e386570412026c034803280ab0064094403b9dce3af402680ff00dd00ce75f8efb1df23bfc32f868100b61a9a00ec0030b3201b200cc9bb000f007401d80190c1200cc0b0820908ba02f40588277000d00ee00e80030146068c016401d80aa007409c8052803b01548b2809300aa45940bc81670e66109c1068187011200ec238824900c6000c2028071012e00740538ed704d2375204bc0631dce374c09081dd0bba0ab201dc08900c601548b281790e66109c1068187000607ec0a0803b01aa20c47738caf1ba6025c0ee859a8113408c0444093800202bc08f407b8826005a02ac187000604040498107006201ec02a902301123b9c0ee85dd1dd50226001808880ab041c031800300aa12b4103814880f7061c001804d012600c403d8ee7015a034203dc093020201ec0018107018602dc71740c3820e000c0648e2e80f7040403d80c9016f02dc0b9407b830e000c0498031020e040487a807a812704040c380030186024c0008143028d024e0618101000600b404980c9204605b20a4c5dd0389024e0168063018604040c3809302424b9c01d8fc10386089436f8148824300b400183a7014e065c1618ee68187040409080c2828327ac7e08c168243027c13a827f024203241ba412184fe09d41418c551d7d030e0808141018641540a1813b0241050e06190f1017a41540498143032d05060c38003005a018c0a0883700ab37541f180548283000c0a04101800604044118141029e05344118101000605b40b185270c4905b61ae850882c7058c2a28ee882c7208c0018e2e829f0534411810100c6061c001803120460d7403dc07b1ba505364118003020238bc0018101005a00c40c38147809a3b9a080c1870006000482a810124020134090813b1dcd050e2158131044a46242e1845c828341544f5403b8c1200ea031c06300ca142c9a9820880c718248c4822300c60fc49ab413984222b340ba4129800600b405181868243000c05a40d781ae04b208dc26704e63d3206cc0d9011d044e1f892108203000444f40e988261232000c7210001034682a817c818f1e7c2a18c8b0b9a06ec0d98b89061e03a40684091820210d4025812d00e601dc0298001082e0244195893b08b50246029841701321674242808f10d61524048404b818e012a080cacd00a50376566802c818f04b40048acd005a060c36d86350201012e0968159022601dc025802d000200ac063853d027a0374084c04f01be0f7c084404b80ee10d40968417066e116c43581b10095044e096841700a6031c29e82eb0132167485f808e82230c7c04c41099e960ed2070c0770dce043206bc15701e501fe372817b1f9d008629e807f01ae008407484b881af058c06b819f079a15a40a040d786ca24d41f883c480c30b7401b90b6806b018401a40cd80a2238205dc109010f01dc0c8811881070fc48984031a0aa0cdc27c401d803a14fc05d401d810e0c5400e81771df60384041401d8062041c18a8171027227ac2ee801c80630c540668030810f00c4042831501ae0214043853f020e0c5400e89ea80630cdc19d8bb4803b1ad439b87db0ce61efc357803100390386a0381130856)) (q (ReplayFast.packedGroup 5 0x54001802d000241fc05580a1022604c4092806b0992147a011c021000600b400080ca8043002c001802d005600340ca401f800600b400083a300620552005c01523da00340b58003005a0004005801f0042412c0118ebd004a1ed43d78fa91f6200a4065802f004e0e8c0f48e8b070a15b409a80fc805f110c803925a8053000c0168029000a0f2c0c6801880530054006808f000600b400080291d5e0e8c05d80e68053001c032905f026a0412012c003005a0004011800d02d600847da4023801a023c197807280430084139801523da099c75d4021802a47b4001802d00023af4005800d02d609847c487af1f0a0e04027841f13ce119200fc00b002a47b40068003005a0004936842302f61b9492d801f08da1bbc3d787a913ce3cdc08d8ebd1f060e94013401f80060034005802d24da1b940bd801523da007c7b1825f1f21007e001802d00023eb2005c00d01b205ac3f1800a803300340b5808f000e006403b401d801a05ac047800700ee037c043801998ba026200ac00d02d63fdc001802d00020a6c00a808f0646000c0168001002e006485b8098803347dc83f8098802f0034085808e802b3b54773826d1ba5004e000813e801b0334004400b800600b40008ef48013001c001802d000202d403b8435001a013c03d80090026046400f870501f60d8463e8729021a037c0158073094a19344358099201203d400c8c7325190026001802d0012002c000808b0bc62494075400b81be0054001800d009e00b405a800700ee10d400584590049002e001802d016a10d4006804f002e15240048015003a00043e881110dfa012402b800a803b001c03b887d0b6221aa00ac003001a013c01680b507be005c2a4807b000e01dc000810d01c203a40ae87d1022e008c25a812b02750026001802d002e1524006804f016a001c03b812d003a037c1ef80150fa200240868023022203a2004c003009e04b406f8157005a152400082210042061425a803500110086001802d0002044473c401d800600b4482807c802f000c01680b50002023c0b587e3003a012c00b401d8fc600340b5808f0006013c03d802d016a00042ce809901ea0afc00bc07306663bd2006c01d032a000c00e80df000e00b405a801700ee152400687d10122031c409810d022e201c0c985b7105244143f986eb0b2a126c17c851e801b000c0168549003a005c000802102560032010c7990efe1a6a006c00d00e5007600b8003005a02d40b780910fa205ac001802d0056008c00080210039008e0008794803b000c09780ef0059005e001802d016a10d400380770002004c08c870501f61f8c00b80df0056) (q (ReplayFast.packedGroup 4 0x1d4026800504b5004e00a800d000600b406281050182006429e800f013a03d446780130ce2049c2034019802a000c016853d0041004e001802d01ea004a00ac00f001600340478003005a00043728015007e1c0400480f50032007a010c00b001a023c001802d0002048a00fc00f000600b494480088037441403b4019801e000c01680050002020c3c8813e802b000c2a1802c801f00540018181013200340478073002207240b5801b025a1074007801d0032110c0c980d30f3e043200dc099001e000c0168001001a05ac04780730846496c0cc401588a20022008c0df000600b4000818e801f001c03b400b801e002c34a800d000600b40008009003e110c002907d237e1bbc010801b00221a548df8e71002a061a010c03d0f52219a00fc0090016000c016800124061114287900500161a5412d80710e4a003c006816b011e000c016801b01be005405d8ea8802b1ed40e3400f80161a54001802d001e062c34a85e3237e07da007c00f000600b40028008801f002c34a800f0f6a019a007c003005a0024000846c8017002c00a80230cde0084001802d000200348028445011e0c8c04c400b802a008c3378021000600b4000900507f6002c212846d0f5e0e643d487b523fa003c26480070102417c2d6801e8047008c00580210842) (ReplayFast.packedGroup 3 0xe42001c03b8009000600b40098005088a003c0058011001a05ac000804f02320a341b083d5049a50fa009c0990012003c0058011001a05ac0478007000600b403b804f251e23bc42d86ad0232021c417400f801a003c0af8010801f000c016800123fa003c00881c90039003e03080088017002c006808f000600b400080130d8605ec29e803f0dd6003c00b801102d6001c05d801a8027000c01680150a7a003c07a8001027a000c0168001001e004c85b8008802f002c006816b011e000c0168001000a005c0234013800600b400a800d0032052c29e8001001e03d4008800b011e004c18681150a3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33214 : (runProg 6 (evenMask 217) (s33214,get4 s33214 0) p33214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h46 h62 h63 h80 h84 h92 h100 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4824 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z5994,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z6818 u92 92),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩⟩,⟨⟨(R u100 Z174 100),Z3639,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z1007 20),Z5089,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1734 u36 36),Z6188,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2578 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4016,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨(R Z1971 u110 110),Z6416,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u103 Z2832 103),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z506,Z4487,Z506,Z506⟩,⟨Z1322,Z5658,Z1322,Z1322⟩,⟨(R Z2183 u110 110),Z6588,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2982,Z7572,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z772 u80 80),Z4909,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),Z6026,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6906 u92 92),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z259,Z3730,Z259,Z259⟩,⟨Z1091,Z5120,Z1091,Z1091⟩,⟨(R (R Z1788 u36 36) u39 39),Z6280,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4123,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u20 Z1207 20),Z5476,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2027 103),Z6462,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2854,(R (R Z7466 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z542,(R (R Z4666 u62 62) u126 126),Z542,Z542⟩,⟨Z1360,(R (R Z5723 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2225,Z6648,Z2225,Z2225⟩,⟨(R Z3051 u127 127),Z7626,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,Z4968,Z929,Z929⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6066,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2510 113),Z6970,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,⟨Z1131,(R (R Z5163 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u100 Z1850 100),(R (R Z6322 u16 16) u80 80),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2731,(R (R Z7401 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z405 u80 80),Z4220,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1230,Z5535,Z1230,Z1230⟩,⟨(R u103 (R u100 Z2062 100) 103),(R Z6504 u92 92),(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨Z2875,(R (R Z7487 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z561,(R (R Z4716 u62 62) u126 126),Z561,Z561⟩,⟨Z1404,Z5807,Z1404,Z1404⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z6733 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7663,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z991 20),Z5007,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1641,Z6120,Z1641,Z1641⟩,⟨(R u49 Z2528 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z308,Z3861,Z308,Z308⟩,⟨Z1155,Z5249,Z1155,Z1155⟩,⟨(R u100 Z1866 100),(R Z6358 u92 92),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2782 u126 126),(R (R Z7419 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z486,(R (R Z4362 u62 62) u126 126),Z486,Z486⟩,⟨(R u29 Z1255 29),Z5594,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6544,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2892,(R Z7516 u92 92),Z2892,Z2892⟩⟩,⟨⟨(R Z587 u16 16),Z4761,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u20 Z1427 20),Z5962,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2287 124),(R (R Z6792 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3310,Z7754,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z4840,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1496 93),Z6002,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6828,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3647,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z1011 20),Z5097,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u100 Z1749 100),Z6208,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2589 49),(R Z7216 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z354,(R (R Z4043 u62 62) u126 126),Z354,Z354⟩,⟨Z1195,(R (R Z5429 u62 62) u126 126),Z1195,Z1195⟩,⟨(R Z1976 u110 110),Z6426,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2842,(R (R Z7444 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z510,(R (R Z4508 u62 62) u126 126),Z510,Z510⟩,⟨Z1329,Z5675,Z1329,Z1329⟩,⟨(R Z2188 u110 110),Z6608,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z2997 u126 126),Z7577,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4930,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z6034,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z264,Z3762,Z264,Z264⟩,⟨Z1107,(R (R Z5125 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z6298 u16 16) u80 80),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u124 Z2659 124),(R (R Z7306 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z383,Z4146,Z383,Z383⟩,⟨Z1211,Z5489,Z1211,Z1211⟩,⟨Z2044,Z6472,Z2044,Z2044⟩,⟨Z2860,(R (R Z7472 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z546,Z4675,Z546,Z546⟩,⟨Z1376,(R (R Z5736 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2237,Z6658,Z2237,Z2237⟩,⟨(R u124 Z3083 124),(R Z7636 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),Z4980,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),Z6074,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z6989 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,Z3820,Z290,Z290⟩,⟨Z1137,Z5179,Z1137,Z1137⟩,⟨(R u100 Z1854 100),(R (R Z6330 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2756 u62 62),(R (R Z7405 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4247 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1237,Z5552,Z1237,Z1237⟩,⟨(R u103 Z2066 103),(R Z6512 u92 92),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2880,Z7494,Z2880,Z2880⟩⟩,⟨⟨Z565,Z4738,Z565,Z565⟩,⟨(R Z1409 u92 92),(R (R Z5841 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2272,(R (R Z6749 u16 16) u80 80),Z2272,Z2272⟩,⟨(R u63 (R Z3233 u61 61) 63),Z7673,(R u63 (R Z3233 u61 61) 63),(R u63 (R Z3233 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z995 20),Z5036,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6130,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2549 113),(R Z7107 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3880,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1170,(R (R Z5266 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u100 Z1870 100),Z6368,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2786 u126 126),(R (R Z7426 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z492,(R (R Z4414 u62 62) u126 126),Z492,Z492⟩,⟨(R u93 Z1287 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z6552,Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z7533,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z593,(R (R Z4782 u62 62) u126 126),Z593,Z593⟩,⟨(R u29 Z1470 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6799,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,Z7804,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,(R (R Z4857 u62 62) u126 126),Z724,Z724⟩,⟨Z1500,Z6010,Z1500,Z1500⟩,⟨Z2435,(R Z6834 u92 92),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3690,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z5106,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1753 100),Z6218,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2603 113),(R Z7238 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z360,Z4074,Z360,Z360⟩,⟨Z1199,(R (R Z5441 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u103 Z2015 103),Z6434,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2846,(R (R Z7452 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z518,(R (R Z4548 u62 62) u126 126),Z518,Z518⟩,⟨Z1352,(R (R Z5691 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2199,Z6616,Z2199,Z2199⟩,⟨(R u63 Z3017 63),(R Z7583 u92 92),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4935 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z6050,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z275,Z3767,Z275,Z275⟩,⟨Z1116,Z5133,Z1116,Z1116⟩,⟨(R u103 Z1808 103),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u100 Z2666 100),Z7334,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z392,Z4164,Z392,Z392⟩,⟨Z1215,(R (R Z5501 u62 62) u126 126),Z1215,Z1215⟩,⟨(R (R Z2051 u36 36) u39 39),Z6480,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨Z2867,(R (R Z7477 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z551,(R (R Z4687 u62 62) u126 126),Z551,Z551⟩,⟨Z1383,Z5743,Z1383,Z1383⟩,⟨Z2241,Z6674,Z2241,Z2241⟩,⟨(R u124 Z3090 124),(R Z7640 u92 92),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,Z4991,Z979,Z979⟩,⟨Z1606,Z6082,Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z294,Z3827,Z294,Z294⟩,⟨Z1142,(R (R Z5188 u62 62) u126 126),Z1142,Z1142⟩,⟨(R u100 Z1858 100),(R (R Z6340 u16 16) u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2763,(R (R Z7409 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨Z1247,Z5566,Z1247,Z1247⟩,⟨Z2071,(R Z6524 u92 92),Z2071,Z2071⟩,⟨Z2884,Z7500,Z2884,Z2884⟩⟩,⟨⟨Z573,Z4747,Z573,Z573⟩,⟨Z1414,Z5853,Z1414,Z1414⟩,⟨(R u124 Z2278 124),(R (R Z6780 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3264,Z7686,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z999 20),Z5043,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6146,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7122 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨Z1177,(R (R Z5283 u62 62) u126 126),Z1177,Z1177⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6386,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u63 Z2805 63),(R (R Z7430 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z498,Z4426,Z498,Z498⟩,⟨Z1304,(R (R Z5636 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2164,Z6564,Z2164,Z2164⟩,⟨Z2942,Z7552,Z2942,Z2942⟩⟩,⟨⟨(R Z613 u80 80),Z4804,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),Z5978,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6805,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,Z7833,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z4892 u62 62) u126 126),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1505 29),Z6018,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2466,Z6863,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z6252 u92 92),Z1763,Z1763⟩,⟨(R u113 Z2613 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z369,Z4104,Z369,Z369⟩,⟨Z1203,Z5459,Z1203,Z1203⟩,⟨(R u103 Z2022 103),(R Z6452 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2850,(R (R Z7460 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z531,(R (R Z4614 u62 62) u126 126),Z531,Z531⟩,⟨(R Z1356 u92 92),(R (R Z5700 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2215 u41 41) u47 47),Z6636,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨(R u124 Z3029 124),Z7611,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3509,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z902,Z4957,Z902,Z902⟩,⟨(R u29 Z1565 29),(R Z6058 u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z6947,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3797,Z282,Z282⟩,⟨Z1121,Z5143,Z1121,Z1121⟩,⟨(R u100 Z1846 100),(R (R Z6314 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2708 113),Z7391,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4184 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1219 20),Z5527,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2058 103),(R Z6494 u92 92),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2871,(R (R Z7482 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z557,(R (R Z4704 u62 62) u126 126),Z557,Z557⟩,⟨Z1400,Z5798,Z1400,Z1400⟩,⟨Z2249,Z6694,Z2249,Z2249⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7658,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z985 u84 84),Z4997,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1629 u16 16),Z6090,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2523 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z298,Z3848,Z298,Z298⟩,⟨Z1146,Z5230,Z1146,Z1146⟩,⟨(R u100 Z1862 100),(R (R Z6348 u16 16) u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2773,(R (R Z7415 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z472,Z4334,Z472,Z472⟩,⟨Z1251,(R (R Z5579 u62 62) u126 126),Z1251,Z1251⟩,⟨(R u109 Z2110 109),Z6534,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2888,Z7511,Z2888,Z2888⟩⟩,⟨⟨Z580,Z4755,Z580,Z580⟩,⟨Z1419,Z5954,Z1419,Z1419⟩,⟨(R u100 Z2283 100),(R (R Z6786 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3284,(R Z7718 u92 92),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨(R u20 Z1003 20),(R (R Z5052 u62 62) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6156,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3976,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1182,Z5303,Z1182,Z1182⟩,⟨Z1937,(R Z6406 u92 92),Z1937,Z1937⟩,⟨(R u103 Z2819 103),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z502,(R (R Z4463 u62 62) u126 126),Z502,Z502⟩,⟨Z1311,(R (R Z5645 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2171,Z6578,Z2171,Z2171⟩,⟨(R Z2970 u60 60),Z7560,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4815,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1488 93),(R Z5986 u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6812,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z671,Z4826,Z671,Z671⟩,⟨(R u93 Z1493 93),Z5996,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6822,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩⟩,⟨⟨(R u100 Z176 100),Z3642,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u20 Z1008 20),Z5090,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1735 u36 36),(R Z6190 u92 92),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),(R (R Z7201 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4028,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1191,Z5422,Z1191,Z1191⟩,⟨(R Z1972 u110 110),Z6418,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2835 u127 127),(R (R (R Z7440 u16 16) u80 80) u92 92),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z507,Z4498,Z507,Z507⟩,⟨Z1323,(R (R Z5661 u62 62) u126 126),Z1323,Z1323⟩,⟨(R Z2184 u110 110),Z6592,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z2986 124),Z7573,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z773 u80 80),Z4916,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),Z6028,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6911,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨Z1095,Z5121,Z1095,Z1095⟩,⟨(R Z1789 u36 36),Z6284,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2626,(R (R Z7300 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z379 u16 16),Z4134,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u20 Z1208 20),Z5477,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2028 103),Z6464,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2856,(R (R Z7467 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z543,(R (R Z4667 u62 62) u126 126),Z543,Z543⟩,⟨Z1368,Z5732,Z1368,Z1368⟩,⟨Z2229,Z6652,Z2229,Z2229⟩,⟨(R u124 Z3079 124),(R Z7633 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),Z4973,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),Z6068,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R Z6971 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,⟨Z1133,Z5172,Z1133,Z1133⟩,⟨(R u100 Z1851 100),(R (R Z6324 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2734,(R (R Z7402 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z406,Z4227,Z406,Z406⟩,⟨Z1231,Z5537,Z1231,Z1231⟩,⟨(R u103 (R u100 Z2063 100) 103),(R Z6506 u92 92),(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨Z2877,(R (R Z7488 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z562,Z4733,Z562,Z562⟩,⟨Z1406,(R (R Z5809 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2269,Z6734,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7666,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z992 20),(R (R Z5010 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1647,Z6122,Z1647,Z1647⟩,⟨(R u49 Z2529 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3866,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1158,Z5253,Z1158,Z1158⟩,⟨(R u100 Z1867 100),(R Z6360 u92 92),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2783,(R (R Z7421 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z488,(R (R Z4363 u62 62) u126 126),Z488,Z488⟩,⟨(R u29 Z1267 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2128 109),Z6546,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z7517 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),Z4764,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1430 20),Z5964,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6793,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7762,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3392,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z720 u80 80) u110 110),(R (R Z4847 u62 62) u126 126),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1497 93),Z6004,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6829 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3649,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z1012 20),Z5098,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R u100 Z1750 100),Z6210,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2590 49),(R Z7227 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z356,(R (R Z4044 u62 62) u126 126),Z356,Z356⟩,⟨Z1196,Z5434,Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z6428,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2843,(R (R Z7445 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z511,Z4538,Z511,Z511⟩,⟨Z1330,Z5676,Z1330,Z1330⟩,⟨Z2189,Z6610,Z2189,Z2189⟩,⟨Z2999,(R Z7578 u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4931,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u126 126),Z6036,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2491 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,Z3763,Z267,Z267⟩,⟨Z1108,Z5127,Z1108,Z1108⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z6300 u16 16) u80 80),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u100 Z2660 100),Z7320,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z385,Z4154,Z385,Z385⟩,⟨(R u20 Z1212 20),(R (R Z5492 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2045,Z6474,Z2045,Z2045⟩,⟨Z2862,(R (R Z7473 u16 16) u80 80),Z2862,Z2862⟩⟩,⟨⟨Z547,Z4680,Z547,Z547⟩,⟨Z1380,Z5738,Z1380,Z1380⟩,⟨Z2238,Z6664,Z2238,Z2238⟩,⟨(R u124 Z3084 124),(R Z7637 u92 92),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4984,Z934,Z934⟩,⟨(R u93 Z1591 93),Z6076,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z7026,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z291,Z3821,Z291,Z291⟩,⟨Z1139,(R (R Z5181 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u100 Z1855 100),(R (R Z6332 u16 16) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2757,(R (R Z7406 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4248 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1241,Z5553,Z1241,Z1241⟩,⟨(R u100 Z2067 100),(R Z6516 u92 92),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2881,Z7495,Z2881,Z2881⟩⟩,⟨⟨Z567,Z4739,Z567,Z567⟩,⟨(R Z1410 u92 92),Z5843,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u124 Z2274 124),Z6752,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 (R (R Z3234 u47 47) u61 61) 63),Z7674,(R u63 (R (R Z3234 u47 47) u61 61) 63),(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z996 20),Z5038,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1656 u80 80),Z6132,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2550 113),Z7117,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨Z1172,Z5278,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6378,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,(R (R Z7427 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z495,(R (R Z4415 u62 62) u126 126),Z495,Z495⟩,⟨(R u93 Z1292 93),Z5632,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z6554,Z2151,Z2151⟩,⟨(R u113 Z2933 113),Z7534,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z595,Z4799,Z595,Z595⟩,⟨(R u29 Z1473 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6800,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3321,Z7807,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4872,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z6012,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u46 Z2446 46),(R Z6835 u92 92),(R u46 Z2446 46),(R u46 Z2446 46)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1051 29),Z5108,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u100 Z1754 100),Z6220,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2604 113),(R Z7239 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z363,Z4078,Z363,Z363⟩,⟨Z1200,Z5449,Z1200,Z1200⟩,⟨(R u103 Z2016 103),Z6436,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2847,(R (R Z7453 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z519,Z4596,Z519,Z519⟩,⟨Z1353,Z5693,Z1353,Z1353⟩,⟨Z2209,Z6620,Z2209,Z2209⟩,⟨(R u63 Z3018 63),(R Z7584 u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4953,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z6052,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3793,Z276,Z276⟩,⟨Z1117,(R (R Z5136 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u103 Z1809 103),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z7336,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z395,Z4176,Z395,Z395⟩,⟨Z1216,(R (R Z5504 u62 62) u126 126),Z1216,Z1216⟩,⟨(R (R Z2053 u36 36) u39 39),Z6484,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2868,(R (R Z7478 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z554,(R (R Z4688 u62 62) u126 126),Z554,Z554⟩,⟨Z1384,(R (R Z5745 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2242,Z6676,Z2242,Z2242⟩,⟨(R u124 Z3092 124),(R Z7641 u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,Z4993,Z980,Z980⟩,⟨Z1624,Z6084,Z1624,Z1624⟩,⟨(R u113 Z2520 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z295,Z3829,Z295,Z295⟩,⟨Z1143,Z5217,Z1143,Z1143⟩,⟨(R u100 Z1859 100),(R (R Z6342 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2764,(R (R Z7410 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨(R Z1248 u84 84),(R (R Z5570 u62 62) u126 126),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2072,(R Z6528 u92 92),Z2072,Z2072⟩,⟨Z2885,(R Z7501 u92 92),Z2885,Z2885⟩⟩,⟨⟨Z574,(R (R Z4749 u62 62) u126 126),Z574,Z574⟩,⟨(R u20 Z1415 20),(R (R Z5855 u62 62) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 Z2280 124),(R (R Z6781 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u63 Z3272 63),(R Z7692 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1000 20),(R (R Z5045 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6148,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7125 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3885,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1179,(R (R Z5296 u62 62) u126 126),Z1179,Z1179⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6400,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),(R (R Z7432 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z499,Z4442,Z499,Z499⟩,⟨Z1307,Z5638,Z1307,Z1307⟩,⟨Z2165,Z6568,Z2165,Z2165⟩,⟨Z2946,Z7553,Z2946,Z2946⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4808,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1485 93),Z5980,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6806,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,Z7836,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z750 u13 13) u47 47),Z4894,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u29 Z1506 29),Z6020,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,Z6869,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z233 65),Z3724,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z5115,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z6256,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z372,(R (R Z4114 u62 62) u126 126),Z372,Z372⟩,⟨Z1204,Z5460,Z1204,Z1204⟩,⟨(R u103 Z2024 103),Z6454,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2851,(R (R Z7461 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z536,(R (R Z4615 u62 62) u126 126),Z536,Z536⟩,⟨(R Z1357 u92 92),(R (R Z5703 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2219,Z6638,Z2219,Z2219⟩,⟨(R u124 Z3033 124),Z7612,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z4961,Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6060 u92 92),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2507 113),(R Z6948 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3799,Z283,Z283⟩,⟨Z1122,Z5144,Z1122,Z1122⟩,⟨(R u100 Z1847 100),(R (R Z6316 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2713 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z402,Z4194,Z402,Z402⟩,⟨(R u20 Z1220 20),Z5528,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2059 103),(R Z6496 u92 92),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2872,(R (R Z7484 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z558,(R (R Z4713 u62 62) u126 126),Z558,Z558⟩,⟨Z1401,(R (R Z5800 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2255,Z6708,Z2255,Z2255⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7660,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u84 84),(R (R Z5000 u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1630 u16 16),Z6098,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2524 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z299,Z3854,Z299,Z299⟩,⟨Z1147,(R (R Z5233 u62 62) u126 126),Z1147,Z1147⟩,⟨(R u100 Z1863 100),Z6350,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2776,(R (R Z7416 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z475,Z4336,Z475,Z475⟩,⟨(R Z1252 u84 84),(R (R Z5582 u62 62) u126 126),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u109 Z2115 109),Z6536,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2889,(R Z7512 u92 92),Z2889,Z2889⟩⟩,⟨⟨Z581,Z4756,Z581,Z581⟩,⟨(R u20 Z1421 20),Z5956,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 Z2284 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3307 124),(R Z7719 u92 92),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3633,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1004 20),Z5064,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6174 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3984,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1183,(R (R Z5305 u62 62) u126 126),Z1183,Z1183⟩,⟨Z1940,(R Z6408 u92 92),Z1940,Z1940⟩,⟨Z2820,(R (R (R Z7436 u16 16) u80 80) u92 92),Z2820,Z2820⟩⟩,⟨⟨Z503,(R (R Z4464 u62 62) u126 126),Z503,Z503⟩,⟨Z1315,(R (R Z5648 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2176,Z6580,Z2176,Z2176⟩,⟨(R (R Z2972 u60 60) u62 62),Z7565,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4817,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5988 u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6813,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z4836 u62 62) u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1494 93),Z5998,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6823,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z178,Z3644,Z178,Z178⟩,⟨(R u20 Z1009 20),Z5093,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1736 u36 36),(R Z6192 u92 92),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2586 49),Z7212,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z347,Z4032,Z347,Z347⟩,⟨Z1193,Z5426,Z1193,Z1193⟩,⟨(R Z1974 u110 110),Z6420,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2840,(R (R (R Z7442 u16 16) u80 80) u92 92),Z2840,Z2840⟩⟩,⟨⟨Z508,(R (R Z4506 u62 62) u126 126),Z508,Z508⟩,⟨Z1327,Z5673,Z1327,Z1327⟩,⟨(R Z2185 u110 110),Z6604,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z2987 124),Z7575,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z774 u80 80),(R (R Z4919 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z6030,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z6932 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨Z1096,Z5122,Z1096,Z1096⟩,⟨(R Z1791 u39 39),(R (R Z6294 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,(R (R Z7301 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z380,Z4138,Z380,Z380⟩,⟨Z1209,(R (R Z5479 u62 62) u126 126),Z1209,Z1209⟩,⟨(R u103 Z2029 103),Z6468,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2857,(R (R Z7468 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z544,(R (R Z4668 u62 62) u126 126),Z544,Z544⟩,⟨Z1369,Z5733,Z1369,Z1369⟩,⟨Z2232,Z6654,Z2232,Z2232⟩,⟨(R u124 Z3080 124),(R Z7634 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),(R (R Z4977 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z6070,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z6982 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z288,Z3817,Z288,Z288⟩,⟨Z1134,Z5174,Z1134,Z1134⟩,⟨(R u100 Z1852 100),(R (R Z6326 u16 16) u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2750,(R (R Z7403 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),Z4235,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,Z5538,Z1235,Z1235⟩,⟨(R u103 Z2064 103),(R Z6508 u92 92),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2878,Z7489,Z2878,Z2878⟩⟩,⟨⟨Z563,Z4734,Z563,Z563⟩,⟨(R Z1407 u92 92),(R (R Z5812 u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u100 Z2270 100),(R Z6737 u92 92),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7671,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z993 20),Z5023,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z6126 u92 92),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2530 49),(R Z7084 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨Z1167,(R (R Z5256 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u100 Z1868 100),Z6362,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2784 u126 126),(R (R Z7422 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z489,(R (R Z4364 u62 62) u126 126),Z489,Z489⟩,⟨(R u93 Z1281 93),Z5603,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6548,Z2133,Z2133⟩,⟨(R u49 Z2895 49),(R Z7518 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4766 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1468 29),Z5966,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6794,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,Z7790,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z721 u80 80) u110 110),Z4854,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1498 93),Z6006,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),(R Z6832 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3651,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1014 20),(R (R Z5100 u62 62) u126 126),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u100 Z1751 100),Z6212,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2591 49),Z7231,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z357,Z4050,Z357,Z357⟩,⟨Z1197,Z5436,Z1197,Z1197⟩,⟨(R u103 Z2010 103),Z6430,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2844,(R (R Z7448 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z512,(R (R Z4546 u62 62) u126 126),Z512,Z512⟩,⟨Z1341,(R (R Z5678 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2197,Z6612,Z2197,Z2197⟩,⟨(R u63 Z3011 63),(R Z7581 u92 92),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4932,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R (R Z6042 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2492 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z269,Z3764,Z269,Z269⟩,⟨Z1111,Z5129,Z1111,Z1111⟩,⟨(R u100 Z1799 100),(R (R Z6302 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),(R Z7321 u92 92),(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z389,Z4156,Z389,Z389⟩,⟨(R u20 Z1213 20),(R (R Z5497 u62 62) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2046,Z6476,Z2046,Z2046⟩,⟨Z2864,(R (R Z7474 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z548,(R (R Z4685 u62 62) u126 126),Z548,Z548⟩,⟨Z1381,Z5739,Z1381,Z1381⟩,⟨Z2239,Z6668,Z2239,Z2239⟩,⟨(R u124 Z3086 124),(R Z7638 u92 92),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3539,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z4986,Z936,Z936⟩,⟨(R u93 Z1593 93),Z6078,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z7030,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1140,Z5183,Z1140,Z1140⟩,⟨(R u100 Z1856 100),(R (R Z6334 u16 16) u80 80),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2758 u62 62),(R (R Z7407 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1242,Z5555,Z1242,Z1242⟩,⟨(R u100 Z2068 100),(R Z6518 u92 92),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2882,Z7496,Z2882,Z2882⟩⟩,⟨⟨Z568,Z4744,Z568,Z568⟩,⟨(R Z1411 u92 92),(R (R Z5845 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u63 (R (R Z3235 u47 47) u61 61) 63),Z7678,(R u63 (R (R Z3235 u47 47) u61 61) 63),(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z997 20),(R (R Z5040 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6136,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2551 113),(R Z7118 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,⟨Z1173,Z5279,Z1173,Z1173⟩,⟨(R u109 Z1905 109),Z6382,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2796 63),(R (R Z7428 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z496,(R (R Z4416 u62 62) u126 126),Z496,Z496⟩,⟨(R u93 Z1293 93),Z5633,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6556,Z2152,Z2152⟩,⟨(R u113 Z2934 113),Z7546,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z600,Z4800,Z600,Z600⟩,⟨(R u29 Z1477 29),Z5974,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6801,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,Z7808,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z4874 u62 62) u126 126),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1502 29),Z6014,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2452,(R Z6836 u92 92),Z2452,Z2452⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),Z5110,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1755,(R (R Z6234 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z7242 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z365,Z4088,Z365,Z365⟩,⟨Z1201,(R (R Z5452 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u103 Z2019 103),Z6440,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2848,(R (R Z7454 u16 16) u80 80),Z2848,Z2848⟩⟩,⟨⟨Z522,Z4600,Z522,Z522⟩,⟨(R Z1354 u92 92),(R (R Z5696 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2211 u41 41) u47 47),Z6630,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R Z3023 u60 60),(R Z7586 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z4954,Z883,Z883⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6054,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2499 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨Z1118,Z5139,Z1118,Z1118⟩,⟨(R u103 Z1810 103),(R (R Z6310 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z7341,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z398,(R (R Z4182 u62 62) u126 126),Z398,Z398⟩,⟨Z1217,(R (R Z5519 u62 62) u126 126),Z1217,Z1217⟩,⟨(R (R Z2055 u36 36) u39 39),Z6488,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2869,(R (R Z7479 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z555,(R (R Z4702 u62 62) u126 126),Z555,Z555⟩,⟨Z1385,(R (R Z5748 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2243,Z6680,Z2243,Z2243⟩,⟨(R u124 Z3095 124),(R Z7642 u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z983 u84 84),Z4995,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1627 u16 16),Z6086,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2521 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨Z1144,(R (R Z5220 u62 62) u126 126),Z1144,Z1144⟩,⟨(R u100 Z1860 100),(R (R Z6344 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2770,(R (R Z7411 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z466,Z4326,Z466,Z466⟩,⟨(R Z1249 u84 84),(R (R Z5575 u62 62) u126 126),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u100 Z2073 100),(R Z6530 u92 92),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2886,Z7503,Z2886,Z2886⟩⟩,⟨⟨Z575,Z4753,Z575,Z575⟩,⟨Z1416,(R (R Z5858 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2281,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2281,Z2281⟩,⟨(R u63 Z3273 63),(R Z7706 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1001 20),Z5047,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6152,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3886,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1180,Z5298,Z1180,Z1180⟩,⟨Z1924,Z6402,Z1924,Z1924⟩,⟨(R u103 Z2816 103),(R (R Z7433 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z500,Z4450,Z500,Z500⟩,⟨Z1309,Z5639,Z1309,Z1309⟩,⟨Z2166,Z6572,Z2166,Z2166⟩,⟨(R (R Z2968 u60 60) u62 62),Z7556,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z615 u92 92),Z4809,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1486 93),Z5982,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R Z6807 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z767,(R (R Z4896 u62 62) u126 126),Z767,Z767⟩,⟨(R u29 Z1508 29),Z6022,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2478,Z6873,Z2478,Z2478⟩⟩,⟨⟨Z244,Z3726,Z244,Z244⟩,⟨(R u93 Z1082 93),Z5116,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6272,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4115 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1205,(R (R Z5462 u62 62) u126 126),Z1205,Z1205⟩,⟨(R u103 Z2025 103),Z6456,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2852,(R (R Z7462 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z539,(R (R Z4616 u62 62) u126 126),Z539,Z539⟩,⟨Z1358,Z5718,Z1358,Z1358⟩,⟨Z2222,Z6640,Z2222,Z2222⟩,⟨(R u124 Z3034 124),Z7618,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z4962,Z926,Z926⟩,⟨(R u29 Z1567 29),Z6062,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6954,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z284,Z3810,Z284,Z284⟩,⟨Z1124,(R (R Z5146 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u100 Z1848 100),(R (R Z6318 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2719 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4200,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1221,(R (R Z5530 u62 62) u126 126),Z1221,Z1221⟩,⟨(R u103 Z2060 103),(R Z6500 u92 92),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2873,(R (R Z7485 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z559,(R (R Z4714 u62 62) u126 126),Z559,Z559⟩,⟨Z1402,Z5802,Z1402,Z1402⟩,⟨(R (R Z2266 u36 36) u60 60),Z6714,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7661,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,Z5005,Z988,Z988⟩,⟨(R Z1631 u16 16),Z6108,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2525 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3855,Z300,Z300⟩,⟨Z1148,Z5242,Z1148,Z1148⟩,⟨(R u100 Z1864 100),Z6354,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2779,(R (R Z7417 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z478,Z4354,Z478,Z478⟩,⟨(R Z1253 u84 84),Z5587,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2116 109),Z6538,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2890,(R Z7513 u92 92),Z2890,Z2890⟩⟩,⟨⟨Z585,Z4757,Z585,Z585⟩,⟨(R u20 Z1424 20),Z5958,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z6788 u16 16) u80 80),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 Z3308 124),(R Z7722 u92 92),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3635,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z1005 20),(R (R Z5071 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1712,Z6182,Z1712,Z1712⟩,⟨Z2574,(R (R Z7195 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z343,Z3990,Z343,Z343⟩,⟨Z1184,(R (R Z5308 u62 62) u126 126),Z1184,Z1184⟩,⟨Z1943,Z6410,Z1943,Z1943⟩,⟨(R u103 Z2823 103),(R (R (R Z7437 u16 16) u80 80) u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z504,Z4470,Z504,Z504⟩,⟨Z1316,Z5654,Z1316,Z1316⟩,⟨Z2177,Z6584,Z2177,Z2177⟩,⟨(R u124 Z2975 124),(R Z7567 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4821,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5990,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6815,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z714,Z4838,Z714,Z714⟩,⟨(R u93 Z1495 93),Z6000,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6826,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3645,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z1010 20),Z5095,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1737,Z6200,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z7213,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,(R (R Z4042 u62 62) u126 126),Z353,Z353⟩,⟨Z1194,Z5427,Z1194,Z1194⟩,⟨(R Z1975 u110 110),Z6424,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2841,(R (R (R Z7443 u16 16) u80 80) u92 92),Z2841,Z2841⟩⟩,⟨⟨Z509,(R (R Z4507 u62 62) u126 126),Z509,Z509⟩,⟨Z1328,Z5674,Z1328,Z1328⟩,⟨(R Z2187 u110 110),Z6606,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z2988 124),Z7576,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z776,Z4926,Z776,Z776⟩,⟨(R u93 Z1532 93),Z6032,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u110 110),(R (R Z6933 u16 16) u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z263,Z3760,Z263,Z263⟩,⟨Z1101,Z5123,Z1101,Z1101⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z6296 u16 16) u80 80),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z7305 u16 16) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z382,Z4143,Z382,Z382⟩,⟨Z1210,Z5488,Z1210,Z1210⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨Z2859,(R (R Z7470 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z545,Z4673,Z545,Z545⟩,⟨Z1370,Z5734,Z1370,Z1370⟩,⟨Z2236,Z6656,Z2236,Z2236⟩,⟨(R u124 Z3081 124),(R Z7635 u92 92),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4979,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),Z6072,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R Z6985 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,⟨Z1135,(R (R Z5176 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u100 Z1853 100),(R (R Z6328 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2755 u62 62),(R (R Z7404 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4246 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1236,(R (R Z5540 u62 62) u126 126),Z1236,Z1236⟩,⟨(R u103 Z2065 103),(R Z6510 u92 92),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2879,(R Z7490 u92 92),Z2879,Z2879⟩⟩,⟨⟨Z564,Z4736,Z564,Z564⟩,⟨(R Z1408 u92 92),Z5839,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 Z2271 124),Z6742,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u63 Z3216 63),Z7672,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z994 20),(R (R Z5027 u62 62) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1654 u92 92),(R Z6128 u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2532 49),Z7089,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z329,Z3875,Z329,Z329⟩,⟨Z1169,Z5259,Z1169,Z1169⟩,⟨(R u100 Z1869 100),Z6366,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2785 u126 126),(R (R (R Z7423 u16 16) u80 80) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z491,Z4386,Z491,Z491⟩,⟨(R u93 Z1286 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6550,Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R Z7521 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4778,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1469 29),Z5968,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R Z6795 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,Z7803,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z722 u110 110),Z4855,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1499 93),Z6008,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6833 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z194,Z3689,Z194,Z194⟩,⟨Z1042,Z5103,Z1042,Z1042⟩,⟨(R u100 Z1752 100),Z6216,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2602 113),Z7237,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z359,Z4070,Z359,Z359⟩,⟨Z1198,Z5438,Z1198,Z1198⟩,⟨(R u103 Z2013 103),Z6432,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2845,(R (R Z7451 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z513,(R (R Z4547 u62 62) u126 126),Z513,Z513⟩,⟨Z1350,Z5687,Z1350,Z1350⟩,⟨Z2198,Z6614,Z2198,Z2198⟩,⟨(R u63 Z3012 63),(R Z7582 u92 92),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4933,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z6046,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z270,Z3765,Z270,Z270⟩,⟨Z1114,Z5131,Z1114,Z1114⟩,⟨(R u100 Z1800 100),(R (R Z6304 u16 16) u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u124 Z2665 124),(R Z7332 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z391,Z4162,Z391,Z391⟩,⟨(R u20 Z1214 20),Z5499,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2050,Z6478,Z2050,Z2050⟩,⟨Z2866,(R (R Z7475 u16 16) u80 80),Z2866,Z2866⟩⟩,⟨⟨Z550,(R (R Z4686 u62 62) u126 126),Z550,Z550⟩,⟨Z1382,(R (R Z5741 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2240,Z6672,Z2240,Z2240⟩,⟨(R u124 Z3089 124),(R Z7639 u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z941 20),(R (R Z4989 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1604 u127 127),Z6080,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2517 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,⟨Z1141,(R (R Z5185 u62 62) u126 126),Z1141,Z1141⟩,⟨(R u100 Z1857 100),(R (R Z6336 u16 16) u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2760 u62 62),(R (R Z7408 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4316,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1243,(R (R Z5557 u62 62) u126 126),Z1243,Z1243⟩,⟨(R u100 Z2069 100),(R Z6522 u92 92),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2883,Z7498,Z2883,Z2883⟩⟩,⟨⟨Z569,Z4745,Z569,Z569⟩,⟨Z1412,(R (R Z5848 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u100 Z2277 100),(R (R Z6779 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7681,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z998 20),Z5042,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6144,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2552 113),(R Z7121 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3883,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1175,Z5280,Z1175,Z1175⟩,⟨(R u109 Z1906 109),Z6384,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2802 63),(R (R Z7429 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z497,Z4422,Z497,Z497⟩,⟨(R u93 Z1299 93),Z5634,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z6560,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z7547,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4802,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5976,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2323 109),Z6803,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,Z7811,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z4887 u62 62) u126 126),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1503 29),Z6016,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2460 u16 16) u47 47),(R Z6838 u92 92),(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z5111,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,Z6248,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z7247 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z366,Z4094,Z366,Z366⟩,⟨(R u20 Z1202 20),Z5457,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2021 103),(R Z6450 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2849,(R (R Z7459 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z524,Z4608,Z524,Z524⟩,⟨(R Z1355 u92 92),Z5698,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2212 u41 41) u47 47),Z6632,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u124 Z3028 124),(R Z7587 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3508,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z894 20),Z4955,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1564 29),Z6056,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3795,Z281,Z281⟩,⟨Z1119,Z5141,Z1119,Z1119⟩,⟨(R u100 Z1845 100),(R (R Z6312 u16 16) u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2682 49),Z7362,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4183 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u20 Z1218 20),Z5521,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6492,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨Z2870,(R (R Z7481 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z556,(R (R Z4703 u62 62) u126 126),Z556,Z556⟩,⟨Z1386,Z5797,Z1386,Z1386⟩,⟨Z2246,Z6692,Z2246,Z2246⟩,⟨(R u124 Z3099 124),Z7653,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z984 u84 84),Z4996,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1628,Z6088,Z1628,Z1628⟩,⟨Z2522,(R (R Z7074 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z297,Z3843,Z297,Z297⟩,⟨Z1145,Z5226,Z1145,Z1145⟩,⟨(R u100 Z1861 100),(R (R Z6346 u16 16) u80 80),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2772,(R (R (R Z7412 u16 16) u80 80) u92 92),Z2772,Z2772⟩⟩,⟨⟨Z471,Z4333,Z471,Z471⟩,⟨(R Z1250 u84 84),Z5577,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u100 Z2075 100),(R Z6532 u92 92),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2887,Z7509,Z2887,Z2887⟩⟩,⟨⟨Z579,Z4754,Z579,Z579⟩,⟨(R u20 Z1418 20),(R (R Z5864 u62 62) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u63 Z3274 63),(R Z7708 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨(R u20 Z1002 20),(R (R Z5049 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6154,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z3958,Z340,Z340⟩,⟨Z1181,(R (R Z5301 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1936,Z6404,Z1936,Z1936⟩,⟨Z2817,(R (R (R Z7434 u16 16) u80 80) u92 92),Z2817,Z2817⟩⟩,⟨⟨Z501,(R (R Z4462 u62 62) u126 126),Z501,Z501⟩,⟨Z1310,(R (R Z5641 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2170,Z6576,Z2170,Z2170⟩,⟨(R (R Z2969 u60 60) u62 62),Z7558,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4811 u62 62) u126 126),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1487 93),Z5984,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6811,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),(R (R Z4899 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z6024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u110 110),Z6877,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z247,Z3729,Z247,Z247⟩,⟨(R u93 Z1083 93),Z5118,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6276,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2616 113),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4116 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1206 20),Z5474,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2026 103),Z6460,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2853,(R (R Z7463 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z541,Z4652,Z541,Z541⟩,⟨(R Z1359 u92 92),Z5720,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2224,Z6644,Z2224,Z2224⟩,⟨(R u124 Z3035 124),Z7622,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,(R (R Z4964 u62 62) u126 126),Z927,Z927⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6064,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2509 113),Z6959,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z285,Z3811,Z285,Z285⟩,⟨Z1128,Z5158,Z1128,Z1128⟩,⟨(R u100 Z1849 100),(R (R Z6320 u16 16) u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2720 113),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4211,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1229,Z5533,Z1229,Z1229⟩,⟨(R u103 (R u100 Z2061 100) 103),(R Z6502 u92 92),(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨Z2874,(R (R Z7486 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z560,(R (R Z4715 u62 62) u126 126),Z560,Z560⟩,⟨Z1403,(R (R Z5805 u62 62) u126 126),Z1403,Z1403⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z6716 u16 16) u80 80),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7662,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z990 20),Z5006,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1632 u16 16),Z6118,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2526 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z302,Z3856,Z302,Z302⟩,⟨Z1154,(R (R Z5245 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u100 Z1865 100),Z6356,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2781 u126 126),(R (R Z7418 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z483,Z4356,Z483,Z483⟩,⟨Z1254,Z5593,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6540,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2891,(R Z7515 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R Z586 u16 16),Z4759,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,Z5960,Z1425,Z1425⟩,⟨(R u100 Z2286 100),(R (R Z6791 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u124 Z3309 124),(R Z7726 u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z172,Z3637,Z172,Z172⟩,⟨(R u20 Z1006 20),Z5088,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1733 u36 36),Z6184,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2576 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4006,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1186,Z5419,Z1186,Z1186⟩,⟨Z1969,Z6412,Z1969,Z1969⟩,⟨(R u103 Z2829 103),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z505,Z4471,Z505,Z505⟩,⟨Z1321,Z5656,Z1321,Z1321⟩,⟨Z2182,Z6586,Z2182,Z2182⟩,⟨(R u124 Z2976 124),Z7569,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4822,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5992,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6817,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3355⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33214 ok33214)
