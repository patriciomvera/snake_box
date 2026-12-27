import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s24412 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135014320159031342) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 7896125292435443646508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 135255768875116) (lf 57729259987013) (lf 57729259987013)) (lf 1958123)) (node (node (lf 110511187435657) (lf 819740903752515612) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384971431) (lf 112163071557696) (lf 131403384971431) (lf 131403384971431)) (lf 15101206673) (lf 141304224555201)) (node (node (lf 114908697043081) (lf 7379481339386699038744) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968320663) (lf 1098968479434702884) (lf 135801968320663) (lf 135801968320663)) (lf 1008925627905540248) (lf 3260741)) (node (node (lf 7896026205551489900678) (lf 112160655638556) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107741) (lf 118757322850326) (lf 8389107741) (lf 8389107741)) (lf 1876069) (lf 1179715))) (node (node (node (lf 1204363) (lf 918839882200670272) (lf 1204363) (lf 1204363)) (node (lf 319497) (lf 105564793733166) (lf 319497) (lf 319497)) (node (lf 119310502125705) (lf 8560262117887677497380) (lf 119310502125705) (lf 119310502125705)) (lf 16980549875)) (node (node (lf 42333143932939) (lf 864785696119324716) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 138552827412566) (lf 3691421747) (lf 3691421747)) (lf 14832836757) (lf 3178765)) (node (node (lf 10182836931263069331474) (lf 7896107267041817853976) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953542169) (lf 1044943975603830854) (lf 35737953542169) (lf 35737953542169)) (lf 6241755165) (lf 3490135)) (node (node (lf 119307280490633) (lf 9297942726354516951070) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 108862657576996) (lf 4228309023) (lf 4228309023)) (lf 7986798663) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 963882476215304259) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 7379562419573154644020) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 8781623070961850581072) (lf 59928820162629) (lf 59928820162629)) (lf 7986913385)) (node (node (lf 112711552868493) (lf 864791193677463606) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 936833944040112140) (lf 101716973740181) (lf 101716973740181)) (lf 103367511432038939215151126) (lf 3391773)) (node (node (lf 10537312389) (lf 6420241642551826022428) (lf 10537312389) (lf 10537312389)) (node (lf 105565532897432) (lf 7969741112153366380552) (lf 105565532897432) (lf 105565532897432)) (lf 53332555800657) (lf 3309933)) (node (node (lf 10478164998020038606868) (lf 109961766567966) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115624304824) (lf 12348588088) (lf 106115624304824) (lf 106115624304824)) (lf 128108541542600) (lf 774706001822973982))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 105565330604086) (lf 103915460010125) (lf 103915460010125)) (lf 13624729743) (lf 114852565098911132447113276)) (node (node (lf 96216999387275) (lf 5829873772398985314328) (lf 96216999387275) (lf 96216999387275)) (node (lf 93694038668630720082395158) (lf 13288824902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510288983) (lf 3408183)) (node (node (lf 100615985504407) (lf 7527082315773431414812) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564843) (lf 135249326424076) (lf 1564843) (lf 1564843)) (lf 843811) (lf 3441021)) (node (node (lf 104464276209806) (lf 7896017206044386557996) (lf 104464276209806) (lf 104464276209806)) (node (lf 11953940559313576148996) (lf 127556637229126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104127639757) (lf 963864884029186092)))) (node (node (node (node (lf 548871) (lf 1008905279020490804) (lf 548871) (lf 548871)) (node (lf 30239724199943) (lf 9298122878036193493036) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453641) (lf 135256305746036) (lf 44535120453641) (lf 44535120453641)) (lf 16040911023)) (node (node (lf 900803497552822404) (lf 1134992877669023772) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 123158187999296) (lf 131403384938639) (lf 131403384938639)) (lf 123709085524113) (lf 3195139)) (node (node (lf 114358941237388) (lf 6715425574329711493144) (lf 114358941237388) (lf 114358941237388)) (node (lf 9076653868811560468630) (lf 1044926383417786406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 3211591)) (node (node (lf 48929945346069) (lf 123155772080156) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980123837) (lf 17181098006) (lf 16980123837) (lf 16980123837)) (lf 7852564517) (lf 878287699444989976))) (node (node (node (lf 7158066364012550996100) (lf 12885426211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 7896125293534955274286) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035209) (lf 1153049059096592422) (lf 128107132035209) (lf 128107132035209)) (lf 139104664461493)) (node (node (lf 9887797121270128132100) (lf 11543904300) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 738675560167014408) (lf 16308936883) (lf 16308936883)) (lf 120960776290452) (lf 3211535)) (node (node (lf 99516071190675) (lf 9298077831044803428376) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 1071984265065775208) (lf 3825639449) (lf 3825639449)) (lf 16980386013) (lf 3490139)) (node (node (lf 972878684850667668) (lf 98966650126366) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575583) (lf 130852890460196) (lf 12953575583) (lf 12953575583)) (lf 15638257863) (lf 878300893853155356))) (node (node (node (lf 738671712145571973) (lf 1008918479804039244) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15772016811) (lf 9298023803242437673012) (lf 15772016811) (lf 15772016811)) (lf 100344237589254090412032012) (lf 7986683961)) (node (node (lf 112711552966797) (lf 900825488254632000) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 1044920335231418382) (lf 101716973625493) (lf 101716973625493)) (lf 135804250415303) (lf 3359007)) (node (node (lf 1237015) (lf 7379472334386467536924) (lf 1237015) (lf 1237015)) (node (lf 499739) (lf 8560117987306438590472) (lf 499739) (lf 499739)) (lf 1585320401457315920) (lf 3482023)) (node (node (lf 990878240020267148) (lf 9298077834343338311710) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922744) (lf 127555697705016) (lf 140750441922744) (lf 140750441922744)) (lf 1925227) (lf 900827138461597726))) (node (node (node (lf 13355901063) (lf 702645114417414168) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674276) (lf 109963377180726) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 114362766901390) (lf 1153060609204125884)) (node (node (lf 9731956871) (lf 85772107743256) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 15838961772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510288969) (lf 3391803)) (node (node (lf 118209782161559) (lf 7527091322972686172188) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400987) (lf 130851414065166) (lf 1400987) (lf 1400987)) (lf 1990885) (lf 3383707)) (node (node (lf 417827) (lf 7527091331768779194412) (lf 417827) (lf 417827)) (node (lf 12027664485213765386246) (lf 118761215164496) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 139104127590573) (lf 11543273516)))) (node (node (node (node (lf 1138821) (lf 864791188510081078) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 98967723868206) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874309) (lf 7969822192339821985828) (lf 57729796874309) (lf 57729796874309)) (lf 16577896691)) (node (node (lf 9597722763) (lf 819742003264143390) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 9298122893429356281928) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1990867) (lf 3293443)) (node (node (lf 10134659219) (lf 7379517368183718068248) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 1071957876786708536) (lf 3825655861) (lf 3825655861)) (lf 1728667) (lf 3457357)) (node (node (lf 10330573028832560988180) (lf 7895981169550786134046) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12684992669) (lf 7674674279463350894614) (lf 12684992669) (lf 12684992669)) (lf 15638241445) (lf 819738698689306648))) (node (node (node (lf 1409392645) (lf 1135012667535679552) (lf 1409392645) (lf 1409392645)) (node (lf 3825508361) (lf 9298122879135705120814) (lf 3825508361) (lf 3825508361)) (node (lf 1044949476249747592) (lf 9002983986652628320312) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2023543)) (node (node (lf 95118293049483) (lf 918829991159496750) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 1044920334828765192) (lf 1482805) (lf 1482805)) (lf 134155184308372) (lf 3277077)) (node (node (lf 12147925139) (lf 138548666662936) (lf 12147925139) (lf 12147925139)) (node (lf 466969) (lf 101164197019656) (lf 466969) (lf 466969)) (lf 1810589) (lf 3408225)) (node (node (lf 237595) (lf 100066161770526) (lf 237595) (lf 237595)) (node (lf 1564855) (lf 101166210285606) (lf 1564855) (lf 1564855)) (lf 16040911015) (lf 918820090991370268))) (node (node (node (lf 1543626759) (lf 1135019269370642508) (lf 1543626759) (lf 1543626759)) (node (lf 59926403964941) (lf 112162266251316) (lf 59926403964941) (lf 59926403964941)) (lf 8707854109071898132620) (lf 7047159865)) (node (node (lf 7527046286980775231620) (lf 13422952520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 738675561106538518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804116066455) (lf 3309861)) (node (node (lf 30238650327059) (lf 9297933718055750565916) (lf 30238650327059) (lf 30238650327059)) (node (lf 1007679) (lf 7674737322161552801800) (lf 1007679) (lf 1007679)) (lf 141302345474257) (lf 3424633)) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 13959299140) (lf 614467) (lf 614467)) (lf 15906726059) (lf 963877533244899358))) (node (node (node (lf 4899151881) (lf 819738704729260056) (lf 4899151881) (lf 4899151881)) (node (lf 1062952877763625100) (lf 117659958689846) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1712209) (lf 17181884654)) (node (node (lf 10671480971) (lf 7084261376612771282968) (lf 10671480971) (lf 10671480971)) (node (lf 105015777091735) (lf 747687708499165220) (lf 105015777091735) (lf 105015777091735)) (lf 15101272279) (lf 3408193)) (node (node (lf 100615985488007) (lf 7379562406379015110684) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 90169885884436) (lf 4362575917) (lf 4362575917)) (lf 1990887) (lf 107212988088350)) (node (node (lf 1466531) (lf 7527136367765052981292) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 17181573200) (lf 118210990497927) (lf 118210990497927)) (lf 1135037413930598572) (lf 1135014320024813612)))) (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 9297978763947629002798) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 8560181053094384680996) (lf 57729259970569) (lf 57729259970569)) (lf 2007157)) (node (node (lf 13624270987) (lf 10604380190) (lf 13624270987) (lf 13624270987)) (node (lf 4362461229) (lf 9298122895628379537484) (lf 4362461229) (lf 4362461229)) (lf 16443449555) (lf 3547567)) (node (node (lf 1220629) (lf 7379562404179991855128) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 127553751547972) (lf 3825655833) (lf 3825655833)) (lf 6510321741) (lf 3244369)) (node (node (lf 101715094462613) (lf 7084333437505344225310) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 9076626829067826954262) (lf 4362592311) (lf 4362592311)) (lf 7449944167) (lf 918841536568459288))) (node (node (node (lf 4630683653) (lf 963880284506996808) (lf 4630683653) (lf 4630683653)) (node (lf 860169) (lf 7379517383576880857140) (lf 860169) (lf 860169)) (node (lf 13758980235) (lf 1044949469739221060) (lf 13758980235) (lf 13758980235)) (lf 16577781975)) (node (node (lf 95117487743109) (lf 900818891184865332) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 747682759690207244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 65426915254295) (lf 3408153)) (node (node (lf 99516071190661) (lf 7526983236581629083676) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 135249057988616) (lf 106115288703129) (lf 106115288703129)) (lf 6510338135) (lf 3539297)) (node (node (lf 1269907) (lf 105563719991326) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 130853024677926) (lf 1581121) (lf 1581121)) (lf 1908841) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 1135024762163740739) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 123157382692916) (lf 59926403915789) (lf 59926403915789)) (lf 16040730823) (lf 1024123)) (node (node (lf 25840603750407) (lf 14362476630) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857884217955877012) (lf 11141341222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108004270018969750) (lf 3375413)) (node (node (lf 87421443301523) (lf 7895990175650529263644) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548467) (lf 9395798028) (lf 1548467) (lf 1548467)) (lf 140752589652184) (lf 3219847)) (node (node (lf 10551960982613777399822) (lf 6715425585324827770924) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 16509747268) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 1134993975838007326))) (node (node (node (lf 110511187370119) (lf 10201727000) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449468943) (lf 7896107289032050409536) (lf 7449468943) (lf 7449468943)) (lf 15101206733) (lf 16510730430)) (node (node (lf 11745353871) (lf 9297870665461944008728) (lf 11745353871) (lf 11745353871)) (node (lf 100617327796375) (lf 972867689868099620) (lf 100617327796375) (lf 100617327796375)) (lf 119311441666201) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 9298023790048298139676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 1153051256911921172) (lf 4094074909) (lf 4094074909)) (lf 1925315) (lf 117657408553027)) (node (node (lf 99517413499013) (lf 7527172396562072010796) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 17181638744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1957999) (lf 963877534318641198))))) (node (node (node (node (node (lf 155653) (lf 819754092724666420) (lf 155653) (lf 155653)) (node (lf 1026919682161262724) (lf 112161729380396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 17181802604) (lf 40136939708425) (lf 40136939708425)) (lf 16040943791)) (node (node (lf 684626317392527492) (lf 864776900026302492) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971407) (lf 9298077853035035983936) (lf 131403384971407) (lf 131403384971407)) (lf 123709085556937) (lf 141304157438144)) (node (node (lf 79724123619464) (lf 7527055291976643887128) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 1107975678689460260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778333) (lf 3293509)) (node (node (lf 1253401) (lf 9298077833243826683932) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 127553416003606) (lf 12953559221) (lf 12953559221)) (lf 7047258181) (lf 1597584))) (node (node (node (lf 1335435) (lf 963875879145439267) (lf 1335435) (lf 1335435)) (node (lf 860199) (lf 9298023799943902789678) (lf 860199) (lf 860199)) (node (lf 128106595147913) (lf 1153049058962374692) (lf 128106595147913) (lf 128106595147913)) (lf 139104664576181)) (node (node (lf 24740957888517) (lf 900814493138354220) (lf 24740957888517) (lf 24740957888517)) (node (lf 3691405331) (lf 138553498501216) (lf 3691405331) (lf 3691405331)) (lf 16443449493) (lf 3195149)) (node (node (lf 10182836929063844724740) (lf 109961363914776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543157) (lf 1044949473161969744) (lf 4362543157) (lf 4362543157)) (lf 8389369885) (lf 3539287)) (node (node (lf 119309428007049) (lf 7084360459103108497438) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 114360215797796) (lf 4228243487) (lf 4228243487)) (lf 6912794663) (lf 1134990677303123992))) (node (node (node (lf 10000375941) (lf 963882483530252364) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 7527136372163099492404) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1153040265822011472) (lf 44535388872717) (lf 44535388872717)) (lf 7986913369)) (node (node (lf 95118293049477) (lf 918834389206007862) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447589) (lf 1044920335097200652) (lf 103916265447589) (lf 103916265447589)) (lf 103367511405016791359471638) (lf 3440925)) (node (node (lf 12147990677) (lf 6641602571436743295004) (lf 12147990677) (lf 12147990677)) (node (lf 105565532881048) (lf 1153012773199069192) (lf 105565532881048) (lf 105565532881048)) (lf 12986944728738600517712) (lf 3162479)) (node (node (lf 10478164998020038606860) (lf 9298059819944828796958) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151800) (lf 108863999754296) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108541542600) (lf 878297595452440606))) (node (node (node (lf 11208351879) (lf 1135030259721961539) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 9298023804341949300790) (lf 130304812884133) (lf 130304812884133)) (lf 16040681615) (lf 139104664527037)) (node (node (lf 9731956875) (lf 6715317487938654404632) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 13959913552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332287348761) (lf 3424567)) (node (node (lf 118208171548823) (lf 98966515908636) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564827) (lf 90169483231246) (lf 1564827) (lf 1564827)) (lf 106994141370981130044981282) (lf 3473789)) (node (node (lf 303139) (lf 98967589650476) (lf 303139) (lf 303139)) (node (lf 11953940561512599404548) (lf 134153707094086) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 139104127639725) (lf 1008900880973979692)))) (node (node (node (node (lf 548883) (lf 12080144436) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 123156845821996) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745223) (lf 7969741127546529169444) (lf 57730333745223) (lf 57730333745223)) (lf 16040911023)) (node (node (lf 900803498022609030) (lf 774706006990356510) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 855780147877691534) (lf 138551351017536) (lf 855780147877691534) (lf 855780147877691534)) (lf 1008921229187940496) (lf 3219847)) (node (node (lf 114358941237384) (lf 7084360455804573614104) (lf 114358941237384) (lf 114358941237384)) (node (lf 1515577) (lf 101165472186424) (lf 1515577) (lf 1515577)) (lf 1810635) (lf 3227975)) (node (node (lf 48932092846103) (lf 138548935098396) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058221) (lf 6789149499130388987926) (lf 12685058221) (lf 12685058221)) (lf 6778560549) (lf 711652308504789016))) (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (node (lf 466981) (lf 112161863598126) (lf 466981) (lf 466981)) (node (lf 128107668906121) (lf 891813885987291192) (lf 128107668906121) (lf 128107668906121)) (lf 16980549813)) (node (node (lf 86321394720907) (lf 810743600102408238) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282388627) (lf 747682759421771784) (lf 12282388627) (lf 12282388627)) (lf 1098999269854691476) (lf 3244303)) (node (node (lf 10268876947) (lf 117657945423896) (lf 10268876947) (lf 10268876947)) (node (lf 4362543129) (lf 82472499068936) (lf 4362543129) (lf 4362543129)) (lf 15101304989) (lf 3539291)) (node (node (lf 7969822186296669536392) (lf 9297969747952281223198) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581247) (lf 134151425392676) (lf 1581247) (lf 1581247)) (lf 15638257831) (lf 878301993364799516))) (node (node (node (lf 1006706695) (lf 13690830915) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 7527172400960118521908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 100344827939107644646129676) (lf 7852597337)) (node (node (lf 7526974222789667537028) (lf 918839886764146752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025317) (lf 10403086356) (lf 134702591025317) (lf 134702591025317)) (lf 119311441649815) (lf 3408159)) (node (node (lf 30238650343447) (lf 7527046286976412385308) (lf 30238650343447) (lf 30238650343447)) (node (lf 1007677) (lf 891787497708224520) (lf 1007677) (lf 1007677)) (lf 1585320401323098192) (lf 3252619)) (node (node (lf 990895282651873428) (lf 117658348077086) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441906360) (lf 135252279214136) (lf 140750441906360) (lf 140750441906360)) (lf 7449976939) (lf 918821190502998046))) (node (node (node (lf 13356032135) (lf 711652313672171544) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 7896125297933001785398) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 130855844003982) (lf 1153060608667254972)) (node (node (lf 96217938927759) (lf 9297861658262689251352) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107957927) (lf 15973179502) (lf 101717107957927) (lf 101717107957927)) (lf 53332287234073) (lf 3440955)) (node (node (lf 100615985488019) (lf 7896026204447548293148) (lf 100615985488019) (lf 100615985488019)) (node (lf 855787295240175770) (lf 135249460641806) (lf 855787295240175770) (lf 855787295240175770)) (lf 1876163) (lf 107212585435160)) (node (node (lf 1351843) (lf 100067101294636) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 127557308317776) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 130307497500845) (lf 13087637548)))) (node (node (node (node (lf 1204357) (lf 900827140072210486) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 7084369475098456277038) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 8560118002699601379364) (lf 44535120437257) (lf 44535120437257)) (lf 16577880243)) (node (node (lf 11476770955) (lf 864777999537930270) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 123158724870216) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1728659) (lf 3350935)) (node (node (lf 12013723795) (lf 7896026202248525037592) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 108862053597252) (lf 4362543159) (lf 4362543159)) (lf 1663131) (lf 3539277)) (node (node (lf 10330573028832560988168) (lf 94568603549726) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16980091053) (lf 7969822184643240591382) (lf 16980091053) (lf 16980091053)) (lf 16443613413) (lf 819738699561877528))) (node (node (node (lf 2483134469) (lf 1135014321366990912) (lf 2483134469) (lf 2483134469)) (node (lf 7046733833) (lf 123156980039726) (lf 7046733833) (lf 7046733833)) (node (lf 1044953874766045320) (lf 936857579513495620) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 7986667575)) (node (node (lf 112710479093899) (lf 11678122030) (lf 112710479093899) (lf 112710479093899)) (node (lf 29140480991253) (lf 1071941932593037320) (lf 29140480991253) (lf 29140480991253)) (lf 1761367) (lf 3162391)) (node (node (lf 86321931657349) (lf 6346391615862070296604) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719541) (lf 9127362568) (lf 106115288719541) (lf 106115288719541)) (lf 16980353229) (lf 3440993)) (node (node (lf 253979) (lf 7379562407478526738462) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 114360350015526) (lf 12819226783) (lf 12819226783)) (lf 16577781959) (lf 918841536836894748))) (node (node (node (lf 4764852231) (lf 1008923970718318659) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 9298077846437966217268) (lf 3020201997) (lf 3020201997)) (lf 1062970472097464460) (lf 1693418338862694456)) (node (node (lf 7527046286980976582788) (lf 1135017066924834888) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002857885867424759972) (lf 85222218039318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108004270019068102) (lf 3326245)) (node (node (lf 47830836371475) (lf 6641611578635998052380) (lf 47830836371475) (lf 47830836371475)) (node (lf 417835) (lf 8560181037701221892104) (lf 417835) (lf 417835)) (lf 141302345441489) (lf 3449251)) (node (node (lf 10551816850382935736334) (lf 7084333445201925619756) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 14496235588) (lf 680003) (lf 680003)) (lf 16040943819) (lf 1008893184392585246))) (node (node (node (lf 9740205143286557491204) (lf 864774701003046936) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (lf 53331750395977) (lf 140753999085758)) (node (node (lf 11745222795) (lf 7379409281792660979736) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 828752501791981604) (lf 101717107859607) (lf 101717107859607)) (lf 14564384969) (lf 3440961)) (node (node (lf 118208171532423) (lf 7527136358968959959068) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 127553281785876) (lf 4362575901) (lf 4362575901)) (lf 1892547) (lf 105562780491840)) (node (node (lf 1351717) (lf 7896071249239915102252) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 127557845188696) (lf 15503909063) (lf 15503909063)) (lf 1067481769849749676) (lf 878301994572759086)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (node (lf 319525) (lf 7379562416274619760686) (lf 319525) (lf 319525)) (node (lf 57730333810761) (lf 9002902910864219226148) (lf 57730333810761) (lf 57730333810761)) (lf 8389566579)) (node (node (lf 7453250302387237781643) (lf 1134993977180651550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532527) (lf 123158993305676) (lf 532527) (lf 532527)) (lf 14564352149) (lf 3383707)) (node (node (lf 29139004465171) (lf 7527136356769936703512) (lf 29139004465171) (lf 29139004465171)) (node (lf 466999) (lf 130852286480452) (lf 466999) (lf 466999)) (lf 8389402717) (lf 3359063)) (node (node (lf 101715094462601) (lf 7527055295275178770462) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 91270471270436) (lf 4362592303) (lf 4362592303)) (lf 7047274567) (lf 963853888912908312))) (node (node (node (lf 4630814725) (lf 1008916274136809539) (lf 4630814725) (lf 4630814725)) (node (lf 7046897673) (lf 7527091336166825705524) (lf 7046897673) (lf 7046897673)) (node (lf 1925323) (lf 140751984590916) (lf 1925323) (lf 1925323)) (lf 16577781943)) (node (node (lf 112709673787525) (lf 918833289694380084) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 828747552983023628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 65426780905495) (lf 3424537)) (node (node (lf 10268876933) (lf 7895918118056491204636) (lf 10268876933) (lf 10268876933)) (node (lf 105565532897460) (lf 17180983304) (lf 105565532897460) (lf 105565532897460)) (lf 6510338079) (lf 3162467)) (node (node (lf 1269899) (lf 9298023791147809767454) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 134151559610406) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 860233) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 1135024766928781398) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238057828838834188) (lf 138550545711156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14027382927) (lf 2072701)) (node (node (lf 1215997189164187654) (lf 15033565280) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 12349300792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1108003719927611542) (lf 3391797)) (node (node (lf 100615582834835) (lf 95667980976156) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548459) (lf 114358605185036) (lf 1548459) (lf 1548459)) (lf 140752589652176) (lf 3375485)) (node (node (lf 855771350710796430) (lf 7084360466799689891884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940561512800755778) (lf 2097220) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 68726792478797) (lf 1135014319085289502))) (node (node (node (lf 84122371432581) (lf 1134990678645768216) (lf 84122371432581) (lf 84122371432581)) (node (lf 25841409253391) (lf 109964048269376) (lf 25841409253391) (lf 25841409253391)) (lf 14027432081) (lf 17249050849)) (node (node (lf 6420178585566483398790) (lf 7527046284777389129752) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968418983) (lf 1044925283906158628) (lf 135801968418983) (lf 135801968418983)) (lf 15101272265) (lf 3178821)) (node (node (lf 7895918115861830975622) (lf 7527172387765978988572) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107765) (lf 90170020102166) (lf 8389107765) (lf 8389107765)) (lf 1990851) (lf 117660831580246)) (node (node (lf 125906229502117) (lf 7896107278036934131756) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 129757942218856) (lf 1646665) (lf 1646665)) (lf 201218077835366) (lf 11677319203))))) (node (node (node (node (node (lf 548869) (lf 864790088998453300) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 9298077842039919706156) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 135255903092846) (lf 48933703852103) (lf 48933703852103)) (lf 16040943791)) (node (node (lf 7379382255801213173892) (lf 918820095554846748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105015105872015) (lf 117660629778496) (lf 105015105872015) (lf 105015105872015)) (lf 114912724066449) (lf 3162371)) (node (node (lf 936828446616682632) (lf 95667712540696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 828753601303609382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761939) (lf 3342661)) (node (node (lf 13745439023113) (lf 117658213859356) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 129752439291926) (lf 12953559213) (lf 12953559213)) (lf 7315693637) (lf 138548129792067))) (node (node (node (lf 1597579) (lf 963875879145463872) (lf 1597579) (lf 1597579)) (node (lf 3825524745) (lf 109962840309806) (lf 3825524745) (lf 3825524745)) (node (lf 128107668971721) (lf 8560118003799113007142) (lf 128107668971721) (lf 128107668971721)) (lf 16443662517)) (node (node (lf 42333143932933) (lf 918828891647868972) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282405043) (lf 698134917183275016) (lf 12282405043) (lf 12282405043)) (lf 16443482261) (lf 3244301)) (node (node (lf 10182836931263069331460) (lf 7896125281440327368728) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825639449) (lf 1098992668690514000) (lf 3825639449) (lf 3825639449)) (lf 1843421) (lf 3359067)) (node (node (lf 828746454143238280) (lf 7379508364282998194206) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 118758262374436) (lf 12953575607) (lf 12953575607)) (lf 16040927463) (lf 1135014318682636312))) (node (node (node (lf 11074117765) (lf 1008918477656555596) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 7896071253637961613364) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 9003074076237361938520) (lf 59928820162573) (lf 59928820162573)) (lf 7986815065)) (node (node (lf 112710479093893) (lf 12214992950) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447573) (lf 1062934733606715404) (lf 103916265447573) (lf 103916265447573)) (lf 119311441748167) (lf 3490077)) (node (node (lf 12147925125) (lf 6715389547731715719196) (lf 12147925125) (lf 12147925125)) (node (lf 516157) (lf 828737102790721544) (lf 516157) (lf 516157)) (lf 1585320401457348696) (lf 3244399)) (node (node (lf 85837127663780156267462668) (lf 7896125284738862252062) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151800) (lf 114361557975096) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638249672) (lf 878301993499017246))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 7527172402059630149686) (lf 130303739076749) (lf 130303739076749)) (lf 16040648847) (lf 1153060609204256988)) (node (node (lf 87420906365063) (lf 7526974227183351070744) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407855638) (lf 14496784472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973401673) (lf 3522871)) (node (node (lf 100615582834823) (lf 9297969746852769595420) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 91268994875406) (lf 1466539) (lf 1466539)) (lf 1892581) (lf 3506557)) (node (node (lf 319523) (lf 9297969755648862617644) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 135253218738246) (lf 1630279) (lf 1630279)) (lf 130307900154029) (lf 11543085091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135006070465912884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 138550008840236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1153012775078117412) (lf 57729259986953) (lf 57729259986953)) (lf 1958063)) (node (node (lf 900803498022609028) (lf 783713206245113886) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1071961176664260774) (lf 9298077857433082495048) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1728595) (lf 3227907)) (node (node (lf 114358941221000) (lf 98966247473176) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737953558581) (lf 936849887965347896) (lf 35737953558581) (lf 35737953558581)) (lf 1810587) (lf 3342663)) (node (node (lf 31337759285257) (lf 6715389548831227346974) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058205) (lf 1153012774138593302) (lf 12685058205) (lf 12685058205)) (lf 15906709733) (lf 878297595049787416))) (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (node (lf 303113) (lf 9298077843139431333934) (lf 303113) (lf 303113)) (node (lf 1044953874766045382) (lf 1044936275599589432) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16443547829)) (node (node (lf 95117487743115) (lf 819750799357165614) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308953267) (lf 85221278515208) (lf 16308953267) (lf 16308953267)) (lf 134154915823764) (lf 3178773)) (node (node (lf 99516339626131) (lf 9298122867041077215256) (lf 99516339626131) (lf 99516339626131)) (node (lf 532537) (lf 90169080578056) (lf 532537) (lf 532537)) (lf 1810637) (lf 3318163)) (node (node (lf 972878684850667656) (lf 7379517371482252951582) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292335) (lf 135250937036836) (lf 12819292335) (lf 12819292335)) (lf 16577847527) (lf 864776894858919964))) (node (node (node (lf 1543577607) (lf 13691805772) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (lf 1062970472298815690) (lf 7852597305)) (node (node (lf 7527046280383705464964) (lf 12886081600) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025301) (lf 1044920335634071572) (lf 134702591025301) (lf 134702591025301)) (lf 135804250415255) (lf 3440927)) (node (node (lf 47830836387863) (lf 7895981168451274506268) (lf 47830836387863) (lf 47830836387863)) (node (lf 516147) (lf 936823494653018120) (lf 516147) (lf 516147)) (lf 123709890961617) (lf 3375481)) (node (node (lf 990895282651873420) (lf 9298122870339612098590) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 17181376568) (lf 565315) (lf 565315)) (lf 16040960235) (lf 918841536971112478))) (node (node (node (lf 7305658333200028598407) (lf 783709907710230552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 112162400469046) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 130855843971214) (lf 1139544861982818492)) (node (node (lf 10671497359) (lf 6420178589958019465240) (lf 10671497359) (lf 10671497359)) (node (lf 135802102669491) (lf 16510050422) (lf 135802102669491) (lf 135802102669491)) (lf 6510288921) (lf 3350935)) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 17181032462) (lf 1548349) (lf 1548349)) (lf 1876131) (lf 107212853870620)) (node (node (lf 1368227) (lf 9297978762848117375020) (lf 1368227) (lf 1368227)) (node (lf 14430052551) (lf 129756331606096) (lf 14430052551) (lf 14430052551)) (lf 139104127393965) (lf 1135001672419213347)))) (node (node (node (node (lf 1335429) (lf 963870381587324982) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 7527091332868290822190) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 9076626836764408348708) (lf 57730333745221) (lf 57730333745221)) (lf 16309182643)) (node (node (lf 13624254603) (lf 900806796556959774) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 138551887888456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16309215443) (lf 3449251)) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 114359611818052) (lf 35737953558553) (lf 35737953558553)) (lf 120960373571738) (lf 3178833)) (node (node (lf 10330573028832560971784) (lf 6641611579735509680158) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980091037) (lf 8560117995003019984918) (lf 16980091037) (lf 16980091037)) (lf 15906676901) (lf 864774695835664408))) (node (node (node (lf 4630618117) (lf 918844288233209928) (lf 4630618117) (lf 4630618117)) (node (lf 466953) (lf 138550143057966) (lf 466953) (lf 466953)) (node (lf 1679563) (lf 1044943972181000260) (lf 1679563) (lf 1679563)) (lf 16577880279)) (node (node (lf 112711552835723) (lf 1135002773273673774) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 10403020812) (lf 64325255864341) (lf 64325255864341)) (lf 65426915254343) (lf 3211543)) (node (node (lf 99516339658901) (lf 6420178592157042720796) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 108860778528776) (lf 101717107974297) (lf 101717107974297)) (lf 14832738461) (lf 3490145)) (node (node (lf 1286299) (lf 7527136360068471586846) (lf 1286299) (lf 1286299)) (node (lf 1564847) (lf 118758396592166) (lf 1564847) (lf 1564847)) (lf 16577781927) (lf 963877533110681628))) (node (node (node (lf 4764917767) (lf 14362001475) (lf 4764917767) (lf 4764917767)) (node (lf 7315234853) (lf 117659824472116) (lf 7315234853) (lf 7315234853)) (lf 1062970472298815628) (lf 1693418338057388088)) (node (node (lf 1171471) (lf 13691387980) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1044920335768289302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 972895731106496662) (lf 3326247)) (node (node (lf 47832447049751) (lf 7084333436405832597532) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 8560226073697495678984) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1153045214430691536) (lf 3539321)) (node (node (lf 10551960965571011592206) (lf 7527055302971760164908) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 15570108484) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 10603749406))) (node (node (node (lf 84122371432583) (lf 900803498022076440) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154436111) (lf 138550679928886) (lf 3154436111) (lf 3154436111)) (lf 184723389907016) (lf 17181884606)) (node (node (lf 10671480967) (lf 7895918115857467949080) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669479) (lf 90170355908644) (lf 135802102669479) (lf 135802102669479)) (lf 14564384921) (lf 3506497)) (node (node (lf 118209782210711) (lf 7896071240443822080028) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 135249863294996) (lf 8389140541) (lf 8389140541)) (lf 1892515) (lf 107215269789760)) (node (node (lf 3557138469) (lf 105564659515436) (lf 3557138469) (lf 3557138469)) (node (lf 14430036103) (lf 129756868477016) (lf 14430036103) (lf 14430036103)) (lf 1135037413930401964) (lf 878307492130979886)))) (node (node (node (node (lf 1335431) (lf 1135007169977540662) (lf 1335431) (lf 1335431)) (node (lf 7046750245) (lf 7527136368864564609070) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874249) (lf 9076689887159191650340) (lf 57729796874249) (lf 57729796874249)) (lf 8389566565)) (node (node (lf 1155085) (lf 810742500590780460) (lf 1155085) (lf 1155085)) (node (lf 532525) (lf 138552156323916) (lf 532525) (lf 532525)) (lf 16443400341) (lf 3211529)) (node (node (lf 29139004497941) (lf 7896071238244798824472) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 135250333057092) (lf 3825655833) (lf 3825655833)) (lf 6510321693) (lf 3408215)) (node (node (lf 119307280507017) (lf 7895990176750040891422) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592287) (lf 101166076067876) (lf 4362592287) (lf 4362592287)) (lf 7047274535) (lf 1008889885857701912))) (node (node (node (lf 9463472261) (lf 13423370312) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 8560226107782356140102) (lf 1663115) (lf 1663115)) (lf 16577650871)) (node (node (lf 95118293082253) (lf 12080775220) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 85221546950668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 103367511432038939215151174) (lf 3522841)) (node (node (lf 12147957909) (lf 86871887822876) (lf 12147957909) (lf 12147957909)) (node (lf 864792845495992472) (lf 7969732104954111623176) (lf 864792845495992472) (lf 864792845495992472)) (lf 6376054815) (lf 3309923)) (node (node (lf 1286173) (lf 7527172388865490616350) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 135251071254566) (lf 141300197744825) (lf 141300197744825)) (lf 128108541542600) (lf 1134992876326379548))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 7379562420672666271798) (lf 95119232770189) (lf 95119232770189)) (lf 16040730767) (lf 14020088513050675216444)) (node (node (lf 1215997190170861574) (lf 1135030261064368224) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1499191) (lf 1269828) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 3424565)) (node (node (lf 118207768879251) (lf 9297942725255005323292) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548443) (lf 127552744914956) (lf 1548443) (lf 1548443)) (lf 140752589619408) (lf 3391869)) (node (node (lf 87421510402190) (lf 7379508371979579588652) (lf 87421510402190) (lf 87421510402190)) (node (lf 11953832472922519257092) (lf 114362497499206) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 68726792233005) (lf 864785690750451747))) (node (node (node (lf 110510650499205) (lf 711654512695427100) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049777679) (lf 9298059838636526469184) (lf 61026049777679) (lf 61026049777679)) (lf 15101206729) (lf 17249050817)) (node (node (lf 79724190736521) (lf 94568200896536) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642742935) (lf 1062939682415673380) (lf 105015642742935) (lf 105015642742935)) (lf 15101272217) (lf 3195205)) (node (node (lf 7896026205551489900690) (lf 109961632350236) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094009373) (lf 91269531746326) (lf 4094009373) (lf 4094009373)) (lf 1990819) (lf 123154966773827)) (node (node (lf 810742502000967812) (lf 109962706092076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 135255500439656) (lf 44535120453701) (lf 44535120453701)) (lf 1648378493627318318) (lf 11677491246))))) (node (node (node (node (node (lf 90119) (lf 963869282075697204) (lf 90119) (lf 90119)) (node (lf 3691372583) (lf 117659287601196) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874311) (lf 17181818990) (lf 57729796874311) (lf 57729796874311)) (lf 1958119)) (node (node (lf 900799099506311300) (lf 10470162460) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131404458746023) (lf 9298122889031309770816) (lf 131404458746023) (lf 131404458746023)) (lf 123709085556881) (lf 3187075)) (node (node (lf 936828446616682632) (lf 9297942723055982067736) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 91269867536422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 104576584825608356753915930) (lf 3162439)) (node (node (lf 31337759301653) (lf 9298122869240100470812) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 135249997512726) (lf 12953559197) (lf 12953559197)) (lf 7852564549) (lf 138551552508028))) (node (node (node (lf 1597587) (lf 1008911876090257472) (lf 1597587) (lf 1597587)) (node (lf 7046897703) (lf 9298059828740921819182) (lf 7046897703) (lf 7046897703)) (node (lf 119311039013001) (lf 7969930279830390702118) (lf 119311039013001) (lf 119311039013001)) (lf 16980549861)) (node (node (lf 42334217805837) (lf 963864887921655852) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 10402988040) (lf 12148170899) (lf 12148170899)) (lf 134155184308434) (lf 3293453)) (node (node (lf 86321931657363) (lf 112160387203096) (lf 86321931657363) (lf 86321931657363)) (node (lf 466997) (lf 1107999867945271376) (lf 466997) (lf 466997)) (lf 15101305037) (lf 3391835)) (node (node (lf 972861642219094152) (lf 7527082316872943042590) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 127554355527716) (lf 12953575599) (lf 12953575599)) (lf 16577798375) (lf 878288799225069596))) (node (node (node (lf 11074183301) (lf 1008918473160097859) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 105565196386356) (lf 11745452171) (lf 11745452171)) (lf 59928551661581) (lf 7986815033)) (node (node (lf 112711552835717) (lf 1135007171320184886) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859493557) (lf 85221681168398) (lf 134702859493557) (lf 134702859493557)) (lf 135804250415315) (lf 3522845)) (node (node (lf 6641530511650192507012) (lf 7084324429206577840156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499763) (lf 7305739390291907379208) (lf 499763) (lf 499763)) (lf 1585320401457348688) (lf 3285391)) (node (node (lf 846763051944411276) (lf 112160789856286) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922748) (lf 118759604551736) (lf 140750441922748) (lf 140750441922748)) (lf 15638233288) (lf 864777994370547742))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 7896107283534492270646) (lf 846771849111306380) (lf 846771849111306380)) (lf 130855844004038) (lf 1153060609204256956)) (node (node (lf 96216999387271) (lf 7895909108658213191704) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104703966975552176150) (lf 15570526312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5973401625) (lf 3359035)) (node (node (lf 118207768879239) (lf 7084369465202851627036) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 127552879132686) (lf 1466523) (lf 1466523)) (lf 1925349) (lf 3539325)) (node (node (lf 352291) (lf 7084369473998944649260) (lf 352291) (lf 352291)) (node (lf 12027736550504451858498) (lf 17181491270) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 139104127590605) (lf 11544059948)))) (node (node (node (node (lf 1106053) (lf 864791188308672547) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 7527082325669036064814) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852101) (lf 7305739405685070168100) (lf 48933703852101) (lf 48933703852101)) (lf 1990771)) (node (node (lf 1006739467) (lf 810734804009386014) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 117661166649416) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1761491) (lf 3260675)) (node (node (lf 1543675923) (lf 7084369463003828371480) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 1044936279022436408) (lf 31339772813337) (lf 31339772813337)) (lf 1728715) (lf 3375437)) (node (node (lf 48932092846101) (lf 7084324430306089467934) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091061) (lf 828744799372115990) (lf 16980091061) (lf 16980091061)) (lf 16443580645) (lf 810731500307120152))) (node (node (node (lf 4630585349) (lf 1135012667535654947) (lf 4630585349) (lf 4630585349)) (node (lf 860197) (lf 117659421818926) (lf 860197) (lf 860197)) (node (lf 972891882211819656) (lf 8560181064089500958776) (lf 972891882211819656) (lf 972891882211819656)) (lf 1135041812513980596)) (node (node (lf 112709673787531) (lf 864786795630952494) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 936833943771676680) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 134155184259220) (lf 3195157)) (node (node (lf 10537312403) (lf 123155503644696) (lf 10537312403) (lf 10537312403)) (node (lf 4362543129) (lf 91268592222216) (lf 4362543129) (lf 4362543129)) (lf 2072797) (lf 3375457)) (node (node (lf 972878684850651272) (lf 7527091324072197799966) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292319) (lf 17181212708) (lf 12819292319) (lf 12819292319)) (lf 16040911047) (lf 900827138327379996))) (node (node (node (lf 4764803079) (lf 1135019264605519939) (lf 4764803079) (lf 4764803079)) (node (lf 3020251173) (lf 7896125296833490157620) (lf 3020251173) (lf 3020251173)) (lf 990906280989769868) (lf 7852466233)) (node (node (lf 7527046286980976582794) (lf 1135012668878323776) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702322458773) (lf 10403102742) (lf 134702322458773) (lf 134702322458773)) (lf 135804116164759) (lf 3522847)) (node (node (lf 47832447000599) (lf 94568469331996) (lf 47832447000599) (lf 47832447000599)) (node (lf 516123) (lf 1044909887320522760) (lf 516123) (lf 516123)) (lf 141302345474265) (lf 3408249)) (node (node (lf 8117414155484147122316) (lf 123155906297886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 13288128580) (lf 581699) (lf 581699)) (lf 15906726091) (lf 963857187447791646))) (node (node (node (lf 1122313) (lf 810731505474502680) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 9298077847537477845046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130855441318030) (lf 17249001711)) (node (node (lf 11745239183) (lf 6715326495137909162008) (lf 11745239183) (lf 11745239183)) (node (lf 105015777091751) (lf 2097307) (lf 105015777091751) (lf 105015777091751)) (lf 5973286937) (lf 3375425)) (node (node (lf 118209782145171) (lf 9297978754052024352796) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 7969930266636251168782) (lf 4362575925) (lf 4362575925)) (lf 1925351) (lf 86871082819614)) (node (node (lf 1400995) (lf 7379562415175108132908) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 135253889826896) (lf 15503794375) (lf 15503794375)) (lf 1135037413930598604) (lf 1135001672419401772)))) (node (node (node (node (lf 1597573) (lf 1008906378532118582) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 100067235512366) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 7969885242734605287460) (lf 48933166948361) (lf 48933166948361)) (lf 1108019665060905138)) (node (node (lf 11476787339) (lf 918821195066474526) (lf 11476787339) (lf 11476787339)) (node (lf 385069) (lf 117661435084876) (lf 385069) (lf 385069)) (lf 14430134419) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 9297978751853001097240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 118757658394692) (lf 4362543159) (lf 4362543159)) (lf 1810525) (lf 3211601)) (node (node (lf 84122774184073) (lf 6715398556030482104350) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 9002839852772854530070) (lf 1564735) (lf 1564735)) (lf 16443547813) (lf 900803493190197272))) (node (node (node (lf 2483200005) (lf 963880277192015939) (lf 2483200005) (lf 2483200005)) (node (lf 860217) (lf 7084369478396991160372) (lf 860217) (lf 860217)) (node (lf 15772262603) (lf 1062958370958917700) (lf 15772262603) (lf 15772262603)) (lf 16577880247)) (node (node (lf 86321394720901) (lf 864790094165835828) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987297813) (lf 738675560435449868) (lf 64324987297813) (lf 64324987297813)) (lf 48934106488855) (lf 3375385)) (node (node (lf 10537345173) (lf 7084261378811794538524) (lf 10537345173) (lf 10537345173)) (node (lf 106115288719513) (lf 127552476479496) (lf 106115288719513) (lf 106115288719513)) (lf 16980353181) (lf 3514795)) (node (node (lf 1302683) (lf 7896071241543333707806) (lf 1302683) (lf 1302683)) (node (lf 1564831) (lf 127554489745446) (lf 1564831) (lf 1564831)) (lf 15503777959) (lf 1008892084880957468))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 9298122882434240004148) (lf 7315234829) (lf 7315234829)) (lf 16040730827) (lf 1693417238545760312)) (node (node (lf 25840603750411) (lf 1135019265948090444) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 11007123492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108004270019068054) (lf 3457325)) (node (node (lf 84023517546404981246148614) (lf 7527055294175667142684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 1153049057083326472) (lf 1564861) (lf 1564861)) (lf 123709823844560) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 95669054717996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 15838576708) (lf 1663171) (lf 1663171)) (lf 1071986469458493610) (lf 13087522846))) (node (node (node (lf 110510650499207) (lf 918817896531591192) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449468967) (lf 7527172407557188288576) (lf 7449468967) (lf 7449468967)) (lf 14027432137) (lf 17181819070)) (node (node (lf 11745222791) (lf 86871619387416) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 891802896575283236) (lf 135802102669463) (lf 135802102669463)) (lf 123709622509721) (lf 3522881)) (node (node (lf 118209782145159) (lf 105563585773596) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 17181081620) (lf 4094074925) (lf 4094074925)) (lf 1990891) (lf 112163273441356)) (node (node (lf 88255274414894044026257412) (lf 9298023798844391161900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503777927) (lf 135254426697816) (lf 15503777927) (lf 15503777927)) (lf 1135037413527748780) (lf 900815587817930787)))) (node (node (node (node (lf 1597575) (lf 1135014320695902262) (lf 1597575) (lf 1597575)) (node (lf 466983) (lf 7896071250339426730030) (lf 466983) (lf 466983)) (node (lf 128107668906183) (lf 1153030367264423972) (lf 128107668906183) (lf 128107668906183)) (lf 8389566517)) (node (node (lf 24740957888523) (lf 819749699845537836) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (lf 16443482329) (lf 3326217)) (node (node (lf 29139004465157) (lf 105563317338136) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543157) (lf 936857584546742342) (lf 4362543157) (lf 4362543157)) (lf 8389369933) (lf 3424599)) (node (node (lf 101715094446217) (lf 95668115193886) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 11006410788) (lf 4228309039) (lf 4228309039)) (lf 7449927751) (lf 10201096216))) (node (node (node (lf 10000343173) (lf 1135017070347386952) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 9297978767246163886132) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1153040265150922822) (lf 1679437) (lf 1679437)) (lf 1112522164304265398)) (node (node (lf 112710479126669) (lf 1135006071808557108) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973740197) (lf 891797947766325260) (lf 101716973740197) (lf 101716973740197)) (lf 103366625961301253300994070) (lf 3375389)) (node (node (lf 99516339626117) (lf 9297870667660967264284) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717040857240) (lf 1153011673687425032) (lf 101717040857240) (lf 101717040857240)) (lf 1843297) (lf 3178861)) (node (node (lf 10478164980977407000588) (lf 7896107270340352737310) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197728441) (lf 17181229094) (lf 141300197728441) (lf 141300197728441)) (lf 15638249700) (lf 1135014318951071772))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 7527136373262611120182) (lf 130303739125925) (lf 130303739125925)) (lf 16040681671) (lf 14020088513050138345532)) (node (node (lf 87420906365067) (lf 16912613500) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633159703) (lf 1007684) (lf 65424633159703) (lf 65424633159703)) (lf 53332287348809) (lf 3359031)) (node (node (lf 87421443301511) (lf 7084360458003596869660) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564851) (lf 129751768203276) (lf 1564851) (lf 1564851)) (lf 843877) (lf 3416479)) (node (node (lf 104464276209814) (lf 7527082324569524437036) (lf 104464276209814) (lf 104464276209814)) (node (lf 97926681079912863791333380) (lf 118760544075846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13429720636300764741676) (lf 918828887084204067))) (node (node (node (lf 110511187370117) (lf 810733704497758236) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218744414351) (lf 7896125303430559924288) (lf 96218744414351) (lf 96218744414351)) (lf 14027399313) (lf 17248821441)) (node (node (lf 114908697059465) (lf 7084333434206809341976) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 1071946881670430756) (lf 135802505322663) (lf 135802505322663)) (lf 14564270233) (lf 3227973)) (node (node (lf 7896026202252887867526) (lf 7896125283639350624284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107757) (lf 108861718052886) (lf 8389107757) (lf 8389107757)) (lf 8929278100447367282850) (lf 123158389719136)) (node (node (lf 1026919682631049378) (lf 9298059827641410191404) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 17181769832) (lf 48933166964805) (lf 48933166964805)) (lf 201218077802542) (lf 13087653934))))))
set_option maxRecDepth 524288 in
private def p24412 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x332a362c1b50d89045e0dc8116849707bc125421583da0852109c1ed0425071e0da81c6839306d40e441cf836a073a101c1eb040507fe0f581fe840307ac100421183da08421fcc3d507f10abe0f882ae83fb07ac0fe41dd836e07720edc1b703b531861c08c608b6716cc6bd4d5180ce3542672c3b119c932ae0358caa98fb14cc63e4d8f891e134a6c6c1590051362e06f802884e310f428a426b84d60d6c1384d8180723602682c42107aa13246a14c6d8a1611a2143c3ad18d9044e089817e842f01740f68d050b620a0414382169b1301746ac46d58dda1b5210bc21705d70bac1b54d87886a11426c2c50f09b5360e0f682f50b6a084a6acc1ed1ab10f861e683e08433019c0f68301043103ce07980289b030f342c183e09aff025428a4d598b6a35626bec60d19a135ce0cf8d728937126c28a4d7b87aa01a426883f89af314c428a4d77886a14523a2c74b0e89358e12b8585088e358a6bac1a11ae700fc0444d7181de022a373c7690dce0d5222ac52d08a935be2c68d5a8abf157c1f543e9879e0fa2651c1a1007e0212258c1ed194512b6256850909611b4e2d386d29adb0fac6b5c0db0d561c2a6b4c58f1acf169c2df46b38072043c1f081570df61d5c35942c58a1e134a160c2c505820daa6b2c43508d5358e2e585de9ac3184c1b54d5f8ae615d401442ff8b3e0faa17dc2fb05fe0daa6aec1ed042d356e2e685f28bfb09dc2fe4d5985ea085a6a9c3cd1aa5355e077810a9aab1b04365402f805e35226a9c02f07c135462d58cce9a9f0edc0ef4d4d891e136a6a5c6fd0e1135261e6858707c1351e27a8ccc9a8b067402d80889a8716cc02f83f89a83163c2e14d3f8756320a355c74b0d5534f6009800f02f134ee215808a85b712042ab42d785b60d6416b4d3987da134a651c06b194534de09b8531095534d624185f4995b0ed4656418186ea0dbc1b889e482fb060400d817c9a6707ac02281fc86630cc4196890a8bef10d423445f58a4a13ec2ab45678bee159c2fa46d78e921b5a698c53103911846308862e9a5f03c40144d2d875a0c0a695c11102f507360da8531039934a60a182d49a4f024407d4115836e045428a4d25825e3462691c1ed043316d410c4d218a4e155a68fc3a71961347628584669a3714942ab46e38ea61b8a68cc5311895345e13482710486032a0f0c3b303c134560da81cc9a2707bc12180289a230e9c1e04d0f8922185a686c01d0afd342e2d183eb879e0faa684c2a506d5341e0f685b10afd34162d8805d0429340e120828a9a03183407d846899ff14fc3414cfd8b4a16fa64dc1e3193607da67dc37307751d463b086530d2b1a543a843df879a0f7a1f3c3cf07cd1c1e3ab870699f333e45db821b174d33e61178223173533de2868513089d33d602d80848933126428a4cf380b2017c2344cf195da2b943228ae699df14b46754ced879a160c20883de99d710d42274ce98c5619a2069c3b70ced033e067801101a51cee1d7873a99cf14b42274ce58c7a19d2671c1b30742052c0eb4ce18c4e18842bf4cdf86fe177432f4cdd8e6a1cdc37a41df836e077a66dc3ab0cfe19d42d683890a5219ac2e683ca99b319fc66bc3ab0ced33562608cd38e3e1b32345c5330cd50f2e334866b0c22164c2bf43c983d601042cb82cb040502361e583570791022e046800f01151a26006868b0d1106560ca87330d771d4c35d4cd1876a19e2667c1ed05e6085a666c48f09ad332e04b827f01f53326156836a998f0a941824cc5891e145265cc52d0a291abe3ac86ae8e871d5c3a147038e5a1c0a369c6110c7d1a4e34986d2813706ec04d46998d9e151c34c87388d9332e43644cc3843216c42da8678998307b410c4cbf822605e265ec11102f11b1629586c499770e440e54cb98ed21cba65bc141025e00a265ac12b027600a2659c5770c5d32c61208290839714c40e54caf8a5a12a20f0c1b701f2078264ec1b5193932b63068676995707b42db821899530e1c1e34ca7891e12ba652c6ff0d4b1d2c352474787120f1a380c1230e021ac63a386b08dfb1d6437e4ca38b6e085a38dc7690e3532863608730993f1d7439847218e6e1c8238fc6950e3d32560da8c94993b14d41c381cc99371c0c39686d0993314cc2294c97870a31fa628c53518a1325629b83950399324e30f837b0cb932462e685f0991f1a5437182e4991b090414645c78b4e16f22e2c5c50aca171a645c6970ec9322604e85d918fd321e3ae8c7a990b0e141e04c7b86f231ea641c33918a50a561b28294990307bc0f8836a98ff09041364c7d872617b43364c618cb2318263dc6590a46187c32e4c798732318a63bcc67077531d637886c18ebe1b0208ac11503bd1b6e3af86da98e70f5c1ec851498e30afc6354c6f823218642554c6d854a31ae120838b06d531a60d885230381319e3ae86f098cb0e3409a8c4a8d371a6c38d84c098c70a841724c618a46197239dc1b702c2077a37bc6990ded1a1e343873b0ac5317e088802898bb06dc0f04c5b891e12aa3aec75f0eb931663778c578ed21b2262ac09d04d9314e1c183c098a306d406486c58722073234bc6970d89313e1ca8537039706d409b81ca989b15dc2b781b703be058c0b0863e989706d40e54c49836214741b981c08a9706cc29d839d03ad15262a585030a91311e2eb83690a29) (q (ReplayFast.packedGroup 6 0x36c61d98db09b8b13842a44dc3823a07026e0c75d0e4d36fe1d5867f078d36f60a18c4a9b7717744c54db9874e0f1a6dbc3a7052136d60a782e49b670a843734db181d631726d7c4fd0a4a15626d6c67f075632a26d5c4f10ab1367e39389e29b2f165c0ff4d918ec21a5432b4d8b817a34526b5c5930c5e15dc2f74d4b874a0ccc6294d49808e07f267ac993014e24f2667c59103fd33062958d1498bf065c6954c218082080260fc4231b3d30760308c5e8513018c1444c1b8b22170260cc5910b7d128603184a0973f011c5cf43e18b160f8260bc58f19f930460338cce859f011c2cb82cf0405303e1d28c829757092c1b54ba98baa092a262c4c50a292e862308514973f16441648202973b162c6084437886e175a5cdc2a5060d2dee21285c496e316a420f85c296c716dc10a426185860982350c6a101512bde0ce8cf4937f165c1014921871631fa3b4c59108461d5e2d485c28e9304f462d471982ba045a383c04100ba1c1a130c26103f91c5624981168e1b010413547078b56164436acd5d042a080c14382008da7365c3844651808207f2324c05f0846021a1f0c03b07c10ef634183bd0cf10f7601c83dc85130a242d88cc0822304446c58d2a89430a243b4449b8942126a322c337078100060008b628bff0e941e1455f806a110c2af45a18a8a1ba4398455f88ea1c5c38a86fd0e0e157a17fc05305fe09e46b54421854a0b4213ec2ad1a1d0836287846a800300043a4827d084236245d6820d085616ac5d286431756163c2df420d80a60fec6c48bad0b420fac38486fd174e08343208ba517562e7c2c184a307c200e45b8442184fa014c1f280010e922e74210842b174a19244df4421973a01741fd8ba70b36191c1f58bad175e1c2c2da866f0e8a2ea42ff827304290d0e289846885bf352c17f42c78ade17ba13ec0010e9209f421085b90c8a2bdc21682df0346362460e86411836307c2368217058e0efc1a142df8b72303a049c093049509f613e82df174110862108c190856305a210c42108463082322cd910e9108361068ba68b3b2484221859c85bf1d242118ba684fb00042dc820d8ca219146c48bac81bb13b4270892a80032d8c5cd871904fa1d241fd8cf9173e014c02b870d0daa168c13a820d05ba1c2c35580dd01b6000438486fd1a922dec16f86d281bb1d5c06e4ca58b0a023c01a8257015232941ef47198e921c6467c4d9188422e92685c3a918b91d5e0e88757041909f65cd87491a16068c0cf827d084636426ccc5a51b2909f668581a3174a09f45cf4ced8a6a36924dfc9bf175d1b4e5d686d317551c662118ba08df333b42cec71908e909f65cd8ba70b3a19143288bad175e067c3378b7117521be413e8dab0df526fe4df846c9b2b16342df4c1587620daa533c6c1189126fe3378bac859b0b3425349ad8e4a1afa3a4c74900ba30546d64921806a36523a4cb63173626fc60a87491b322dec02b870d0daa168c029892103ba26b416e8a66924324846d7815514cf09d410649bf99f2367c5d049ad935a26fc0a58a66935b053c0a689ac9b5f07744794dad811200f4084808a8d1b1a3406d4dab8e8617fa60acc150b8a068c5ce8237174d36961c38c4a9b4300e46a44d0b843e2e7260acc151b321d246d08a8e99bf0ebc0ed4c1580be342c39a8c150346337c5ce4c1580be1cd460a46b58d5e1ad26cccba31b3236945d14da980ba021a6d3c8c502aa23626d2cba107fa2e7a6ccc05f0e6a3662346c6ab0d19368e254850f089d1c6638c86fe9b432e845d284b716f5336e5cd8cdb173919465d38651173930566858c149b3f017c39a44398872026a6c9caf70a29336e1138ba699271bf41ee4c1188860f7a2afc55f07bd1d263a4805b18221cd466d4c1198221d2602d8d9300261d22607cc93181d30466088cdb9b2600fc0ce8d909823364c009805b0e9216cc0cd819d19b630426cbc6fd07c1364e6c9805b1b2d367627084ed1241366e2d783f89b332e9c2088b9e9b2f02240cd8b9c982b2e9c5d28645175930466088c150c8a304a6cac44319d9364e02d80891a8a065c66d87351b2331b466184a89b03110c1ee4cdf974e191c5d64cdb974a19445d34cc38a1e11a2649c237183131e605580288ed316c410a475f80720f823acc5250ab51d5e16e817c8ea70edc62e474b8d6200323a4c17b02fe1cf61d78c5c8e6f16dc1fc47358b520fe2359c1890d651cb60f68cc28e57196466f466199b633620e0c1b10381074e0d981d283b306cc0ec41f78cb219820f1c1e303ed070e0d881c2838b06c40e241bf836206fa1edc3cd07b50f761e683dc87c70f341f14729861a31e20ebc1b303ad07560d981d4841b079410647278cb2324a32ec6590cb9197e32c865e8df310546c046e58df21b92367c6f90d9d1b1e37c86c68d7b1be435e46eb8e6e1baa376c7370e691a7e376869e8d231cb434846a78e5a1a9a388c7490e211b763a986dc8dd31d7c374468f8ebe1a3a392c7690e491b7e3b486de8e331d2c38c46a38eb21a8a342c7570d09158e39e85628a0f1cac28347258e4a141a375c7290a0d1ba6393850686ab1bac1aa468f8dd20d52006c68f00191a36346800c8d0b1a1400646918d220032698c1b51a610bfe02982fe9a8713c468d4d3b834634ea685c3d51a85015e02b8d0a9af70e9c6424ccb80c6) (ReplayFast.packedGroup 6 0x13d41fc4aeb8a26119a17fc08f05fd2b4e2e68d0695a311fc08644cb8a1a1444166c4a9037206d42868511059a051a0bdc1b9036e132c0bd4abb83f2099a55cc1b90376357a500c4770b8123ee28985a50b52119a453cc930d391f9e2c685bc8fbf110c4524015802a2ba239fc03f0951095604780a8802b0d741b4826d0fce005412a873f15ba1434289845304ae3a0a349cae108022b9a307c60f00fa2292307c60f13f201040da894b00561f7c47d811d07c61c1434985bb03c62bea3efc07b1149183e01f860f0b4a350239fcaa5008200fc55b822f15861694307868708563502343c50d0a2212a212acab5002a0d741b4826d04aa1a1c39f87df0472117456447df84722c6420185de8e7f116412b85130a1a114c7418b128d0f144c286845104ae01bc1ae836904da2bc408688a484ab08b412a460f8a1a1444257425584aa01bc554860f0029095611a82548c1f164467e4255802a169412b8c1904a9177e2238ca484ab12840378af31ab22c0c12a8b7b182e2be43218b0084ab0d741b4826d0a26143422881071746111445240158fce005400b835d06d209b428983630a1a0d9c2888c4715720a3412a822d047208d434385df15fe2ca43078b108d0f0d9c2888ab715862aec307c5910b56356450045df8a1a144c3f38511188e0da41b18ab9051a09541168239046a114c148802b002a005c1ae826d0c1e177c2238e868bbf095c2ef460f8c1e2c642c28d63088e100c1efc7410e060f7a307c59f079e095c2e585ab114e2bcc58585910b0a358c223857f0e7e1f7c3078686914f16ac1b385111aa235644538591140315fc73a8616914f0f9428884db15ea2b4458184470976280212ac255154a095c1ae836904da0d8c55c82910a2614342298aad088e177e07788a484ab0da41b18ab9052203bc3f3804104aa0d741b4826d06c62ae41468aeb0a22177c745822f04562c645858d891aa234ec58e8ad3162e135c25c88a68bbf0da41b18ab90fce010412a850d0a26114c01f828d00560d7413685df156e111c45245df8a1a1444117822b0bbe111c5788ac3157610a42d58d411a7612aa2efc5850b962bf42ef4e8b955a010457a4e8985e634f2743cb1308b62bc2742c53b1c912ae655c8ab49cf306ec0db8e7895731434289845306ba0da41368ab904aa3a147418af49d0b08bc10d8a03088e2c645838e818b56085255cc50d0a26114c3f3804106ba0da41368e81154a088455c82150b5608e45614e8184ae3a04741c44714053a065568221160e08542d5823916312bf63a0870307c51f9e1ae836904da39fc1ae836904da09543f34ac587aa11ba3f3c1b903761f9a12acafd04aa2b1257ec25304ae2bf23f5c1bb036e11ec07d47e78fd61f9a73fc1b9037639fa3f3c7e7005139fe10081eb0ad600a273ec39d07752bc6578844508822af2578cac1088e2c52554caa9043608b45554aa995e208845544e7b9cf608bc1118af09cf72bec10d8b089cf303fc07d425584aa2ada73bc14d03a933a6297838f19d139d616581fe9ce7029c0e14e718b26129a737c51b18ee197a2e9c5d30a2939b629880990a2939ae28e8dc29cd332540218e3c9ccf05b40b980289ccb123c27984a89cc7188c314857e9cc30ebc0ba81de9cbf0ebc0b081da9cbb058c0ef4e5b875e05c40ed4e599942151272bc0c5039d395628784d69c9307646c2c6c90a8930f627a8e48987336142374b5598722d542018c3c9ca703a41fa846c9ca30e543344e0f8a6e383a71ec5371c79393e05f8e4a9c9b11ec6754e438a6e390a149c60d051f0a4c1b0828e9c9704dc6984e23871a388a715c63d1c5528e619183171471392609b84a89c8f0ed433b4e458a563192721c1351c79390605f8c949c7f14a433d855a9c7b0e546254dc98a56372271dc0bf0391384630f8e110eb61d8437386dd049d38c61d5867f1c61084e2da82129c73146c3934e3787560f0271ac4790aad38ce1c381ca9c630e0c19c83c49c5f018c1084e2d8a52373a182c5b30e6e0c12715c169060d38a636e82b89c4f0eac712c67d0789026e21e809a9c4704d40e34dd182323742710c3a719050b6e29582da9c3f083c19f4e1d8a521a046e74e1b8cfe1d6270cc75118c1385e33f855a838b384464581c49b5714946d54d19870e346270ac47b0211384e15083110571327605f8c9c9c23177428f81f69c1f0e54335472b8a3e1caa702c4350899093e1a9824f057134b621e8e048d23083c69645638d22158a322c3a50c8938361c880bd038e049c09980751a26379a6f7c529072619ec1d8866b0cea19dc2f18dee9a43121c6904e078172381a705c24101de18341da82909c1316ac2de4e07815a00a2702c0e30135380e15282d49c0318cc3944dfd8a5637f22acc67b0ab137fe0a481a69bfb1b1462580430162049c0144dfb8542378a6fcc20505c5378e1bd8de29bef1b8c3664df5842632ac303846c9be716c41094df180c60a426f4c3911bd137be2d683ca9bdb14a46e44deb8eba19726f4c52b1b15379e05e81c704da099c0998de58b2a080a6f1c2bb0dba1d8432e4de187560e146efc67d078d37761c085230bb2197a6edc13505a937661c28db89baf123c26a4dd5817a32526e9c3f30afd374630c82d49b9f12042ad4dcd827a0b526e5c5251b9313f416d4dc780c600a23acc4810eb1))) (q (ReplayFast.packedGroup 6 0x27e629e814d03ad25ee0768c5c91f70edc33a48a799ba151a355c28d052202446e346a98a46070a351c0631a450ba6174846a8d1714d468a46898bda1a2a343c69903b10ba6693806508cd0b9e174834d05cd098e2ca8263040116762968435198908ce0dc81bb0465166e23b85f68ac30164343451395ba2b941ff8ae088eb167458f840116290fae00f8d0c846707ac022802881b718f426d402d95d200ae01586a30b3608cc054801500d600ac3518233015200542cd80630d46144c23785cd00560d9c288859b0b6211d46088239045a2c845648ad515f60f3c027859501520054561801f001e00b40478d0704060b241658acd0c2e043c6c1827301b61aa435586890e1615841f58b1888eb08e4500402b8a2636542d485a500562dec233402b9b2a16ac453858d01520054007820300562a9c23a82cb173e144428684aa88eb088423a40a9808a02a2453c02b15f920d61b483631b0637c46ac4757808e12b238bc04302091a8e0158aa684672b5c1198ae68997132c5914265832e020a054c59504ca0802015c71715b20174015801501521a8a38bc02b043e2b6a343c0fd002900ae01581a3033e1a1a054c2650151132e38b8b20805700ac007803d00290b3631582d880570b344538835059a0224041802b01fa1d5c73d842b09951d5e28981b9037607b43ab48a78a2633ca41ac2cd0a261654100826519e60052166c2cd0202005403b805d0fd717142e042cd8a1a1444045842705991f7e1b4835d036a06ec06580cf008a09a21f5c40307d51d2e080803d010d1be62c88b708d27148c1c0865e8c1f31641dd45f980d62d8a2e0cae704462b622cdc22104722c2223ac2351609107e3a58122802b11d400a81eb03da39ea00ac41f002a01043f5859a802b166c20f81b9037600a411b822f04460054041856b0bf100562cd81bb037200a411b856b0056107c00a836906ba183c21385c104ce2b6c28685110792129a307c223045e08dc04485f995722b5c56c8adb04060cd46ae45f38d262b722e0c5790ad612142f9459b95ce11d6015841f002a144c1b483630b1a10a42e085a50b5616a41468e7908dd00ae00a802b0b3611d46cc8b2288eb107c23a859b0bf208dc5868d5907922c9c3208b248bf31be42cdc60f106a166c2cec40708222c4a2cdc8350c1e11d401585b1042a09cc55a85f9040a1674589897b0b36014c57f459d837606e423a81ed0b3a00a401584a1156a144c286844f088604243bb459d8c1e005420f802b1b322ad42ce87de906b183c23a841f03da06e40dd83d5005201043f5c22f15ad1f7e02087ea8c1f005423a85130a1a107c0f6844f005636642508ab506d206e41ae81bb1632110c1a183d50052010401f826715f62b34129858b0c1d1d5e01483d508d100ae3ab841f08ea07b40dc81bb00562c8c57583d50052010437cc22f174500ae20f847503da144c0dc81bb0056010437c402b883e11d43ab802b0a261434227836906ba0d8c1338aeb16c60a4441a87eb01de1f7a3f5cb19045e2bd237cc0290abf0f54233402b849a02a401587ea8153010473f402b8abe00ac2088ac304a62bea015c1ed0abe06e40dd80a9114e0f54014802b106a094c22186f915f520d655b822f15851d5e289841f08ea00542c685ab0eae119a3f5cac104a62e8a2afc55f1579001e22180068d472b5c1158ada88eb107c00a84750d462bac73d858d11f61d5e21185c28d471fac23a87570d4620d2453c5130a1a144455f82531b2520d6289850d0a2211946c9822f16411fae1b4835d08ea099c00a85130a1a113c73d8d6f08d51d5e1f2847515d61a8c73d471787fa2c62351c01506ba0da423a8267114d157e1298af488eb2b8c0dd81b90a26143422781eb083e01040148475156a06ec0dc81eb008200a456e850d0a22110c1fe883515b2088c10f8ae715b610ac5cf84a888eb0f5457040a987ca2baa003c3fd006a11d42af8717000e1a8c054441f8eae2bcc20f87eb13f200524bdcb1b12f62b1a4fcc5131b32119a4bdc4a1160d229e67b8d6e8fd7144c0dc850d037606dc5618ab116462c840168409009e2a94453825315f607ac2278431163220d40148047159a324c34e8073044208d40c1818516121fac58748a795862ac45918b21154a013c204802d0a2606e40da850d037608b457d81eb089e10c458c897b13f220d4014804703f22b34525811d114d2a962218b18914f229c039441f95e62b9c00a858d083e16dc2df441f960616a41ea81b90a1a14440dd8aa503d600a40238b0b083e12a2552c01516062a942e687570b1a144c1b4835d0a1a099c22785f2954b2aa4555875706d20d8c1468ab304ee2abc55285130a1a113c556844314552aa600a8b030b1a14342888221046a2aa45828b9f16e212a2585c7e700292c0e5798ab104422c22500c235161d1fae7448ad48eaf2bcc573801506d20d742c6875704ce16fc55c804716f61a1a3abca01002a2c2c23b858d06d20d8c3ab8e0905191d5e5008015161611dc2c687eb0eae2c0a58ec8b3119a2c5e14c88a8962332cc2f84b0b802a16342f9856f0b7d2c0e289846e960316ac2df4afd8b1a16fc2d58aa89403005457e8b010b1a356c2d28a0096032bcc5734afd95e62bf45734aff811e35b257ec5a5002a0d741b482670b2a16fa57cc47f0f052bce11c8aa695e3) (q (ReplayFast.packedGroup 6 0x185424b82ae9dc30c347644d0f8a463b7a1b3c3671a1d2ade0a48ab69dbf0c8463a8af49dbb00f40654edb870a0f1a634c52318d13b6631e8d7c9daf05340c84e2984a21b9a1aace2906a939ce1d88e729c4b0e247124ed587421b7c62b82e103a63b4e10280d50515374e6e986c2990f321c3788df986460eea15ac38105690a0e2498491055d025e1418096962318c46fc45938b262c42768c1690c7a351a767c2ab06d53b363ad8c7a8ae3163c2df85710c5d3b2e2c8826a9d8b05a46a34c699d8a31ea15ac6c10eba31a415a8c609d930e641dd4c898702148c360875d19112c361d08b0c99131aa4644865e9d8f0eec30c8c249bef055429e82e51bee075a762c7650d2e2bd26f1c5231bc507de291838103ee1aa2761c26d04d226fe02289be843b08745e44ec187b2129a75fc62b191d0b46022804305a13af633e8cac9d77173c2374c8f871e323c3364eb98a5a114c28784ae8403080402082d098a70ed46294eb78bba2a6a75ac505098103e607c8ab7086a18346be846b1d2e11dc2d94755848e02cc21c42d78b22163c16b441f870231a420f86a88aef0fb473f456f8aee15bc31f46e58dca1d52759c5b50c7d07be0f781ed05192e7621d8cc484030b442cb82008c0b18145ce417182e205ac0144eb181f22adc305c60b1753019c145460b8c160a4258cc4351631025e04b8ba89c1f14dc0da8e0f1d4217340694db58c6636d2757c4970a2938de3668dd38d7606426c4c0690bed2126235846d0876374a422c845109200a22cbc2d10b2e0b52589c2a51625323e16985951b11158e1a38c8e841717746014209841608242b1417980c205e2612cc6718c12cc61c18e3683ef1b1c0fb4225844a3094598423b8b4a08ea267c4cf182d31d663a83ba9d5b122c5f84a4b8a7a292a754c6011d512ec61f684d4843b08745d8460b8c163574145469182ca1a42750c8fb01a616b473642bf87160afc7504eab8cee19d430086369d53181c7314ea7846a309611c822118493a961c08c689a0f18346be85b51a0d2d462008b5096af2d0c1118b569a470e046914ea387e2375a748c09d1d2107de3b381f69d43097c1b54e9f83be018462e4e9d9a5e076a74dc50b08dd3a6636581d69d2f10d42374e9599fa16fc11dc5a70cf1089e14f868e844b08ec1138225166d08ee5db823b165d15a62d3863f0ad216fa749c6df0d7d35b61228d6c9cdf077c7378c5c9d231a5c3544e8f80b605fa704c3811c1119ce6f982130ce53a36148828b0b623a2e02e8d5c9ab70ed46ad4b098a6a2c22744c3b318d52e8e2988ba29d0f147c222865e9d07019c61c4e7f9986135273dc399062a0eea691cc6918c204646914e798d062f32031c3b700c539de1b282d89ceb0dd432e4e738c7a19e26adc6090c06356a737c1591a5d175e21d86010bad2ae619a82a5157139b663983ca9ca335f468385b505190496297838f0249317e3158c5e9c5718ac63e41258c5619b2090c3ed08d9000e09280030241389e284850f08a507c60f88d5e9c1b322c3544d6f8c1a35ba704c75d0d820e2c2918abd0d52197c1b2809d1c113636122836a9ab3057c6c640c981923562704c5d904d92bee30c8afa9bfb056438a4d2f81ea34ba69bc4f5091e34da6fac5230cbd03ce07b80f29be306e41538c6a9b8f148c1c08dc70381376e34188fa9ba338bc6fa4dc7991631826e1c53118e5085603382149b7b04b409f80289b3b0e74197860f13f134a61c68d288e5b04f416b40638e5a018c62e4d99813a1aa26c9c36506b60b4a6c5c12900512b161eb8ac4822b077c08a817e8c2f0aa430b4d8985a60b54023820090bb2174430857e9adf0ed407c8cb09adb10ec2eb4d5f854e00a26adc38b18d63204154857e961714b458584a69ab314d40e74d2781520b62691c61905b118de31d86369a1b14b42264d07851a341c14840cd9896033468a4d0780c63572066c043019933ce1da8cb099bf05540e94cd58ad2159431f455f87ae157a3a1c60f19c517ee3a185fa996701741084c7184820e2c0168c7104cd329604b824a992707e41354c5f89fe12b261ec2bf06d5305e1db86789747050c0e74b9d8c1215fa137c2bf04dd18de31b857e958314c45604b638922129a594c245086d2c9e23b8454964b0e6463b4b238dee0eea590c119163f18642564b1b8a7a076258cc47719cd2c56301843696270ebc1b54b0f829206a256bc38d15ad2c360aa853d03ad2c2e287844c96130e2c0a180c9039d2c1e5588e0c95ab2b3456a4b05836a39b2265c3751cdd093e1bb824e88eb11d42654b03876238aa57fc48f18792bf629e8e7695f70e346ed4af586f2370a019c03317392bce2748d9c95930df456446a987021aa20bdc06902f52bae1c48e26805f105c0174ae780b6317a56cc3911b152b5e2988dbc8ab314a42ac4261808a098239bc5371ca101ae035873695ab034c47d873b0b5a18fa566c3a91cb92b262908e72958f14841dd8c751ce52b0e28e837909da15146508e6a9583312c68a8091196d2afe0a081ce957b0e0429186c10eba07046e88c6095730e3c09e862b05a92ade1d980f903b52ace1c88dfc956302f47114aaf8a7613840aa84c10a9614146c24aad8d0632b2555c14b0a952aa634180d2954b14e428e854482eb05d466f4a4b99aa075a500c38d0395107e0478031083d) (ReplayFast.packedGroup 6 0x213441e877705de1e642a484dd08ee07da3ccc77705de20f439886c10eba1aa4349809d0bb22c9a3bbcaf90eee1cc4360875d0d52111c3494777909a20f429185490a8e14ec29c83d507b2215c3bb84f90fad1dde27687a085df213441e85230f9a20f4397873118ae0bbc5f184ff09e61e64421877707aa11fc7ce4af9909a2f4457c883c8f9b0f541ec85490a8e3714276853b10861e6427c87cc9f3f2f445ed855115ba31ca426c84d10793e6e2a78c72909b3e6442684fb10b93e561ea83d71f3521367cc84dd0a4621347c987311f293e6e0768468909b3e64291884d0e623e6a426c6c10eba11c44264f9d9f3a31b2426c6a90d2602742ec845510993e7606a80ed15fa1f327cdc4dd1f2b13cc7ca85449f3311c47cbc3d5085a15cc2b585be90bb15e42b9856b0af621725ebc44517ad3e5629c88569f270e047c8c6c10eba3a1c35442ef8d821d7417745d1888611042e84f8399161a4a706c3d90a4a383425486190232371a706c3d91f052f8e1ec86c10eba3a9463081190c3212ba2a6c55315de15346394b7f813a1746706869283ef0f5c1ec852d094e343422786190bb202740fb42ef98c22c8475242eb85de0baa25cc5cd0ba20a4225bc05d1ae5106e20d8bf317d2101c5ef44b5896a2dfc25c8be4896b12dc25a8b868c9b19345f1441b88362fac2058bdc8837106c2028be09f1f11c42364f8d8b762a4a63bc38118ee1a4a7c5c1a30111099602d8264810f017402080869f13237c2ee88d49f0f0e1c0e34f8591520a744664717807e1c5a61ec3ad187932e618b8ec89937052c671830f1c6d162621a8cb883c7162c64d4037806e16240f149bf859626fa1efc447006a0f7c6b144538a5a114a77ccef914b13e0e29284a69f030e1c0e6450b8a1e142c2534f7f91a211cc46a4c9b99360f8a7bec4ed0a913dee0a583a11e6d316e29284f118b509be1c5836504dd3de67528d5503ad1a061c48681078d373615283351b993dde3a88e748c8b0e143224f758a3a221a78ccf1907753dce0db859c8d1319f43444f199e321bd221bc5e1086d3dc62f386270cd93dbe1b78df89edb19f46724f6b8a7213842a24f6986f2070262fc13d18bd27de1b989f699bf0e8466f4dfd825637f258ac24916293d9e2c78b009cd70de47354e1186d200b42ec835d04d91aae1bf8e1083df07bc3554de78722379a088c06102211ace1e686b2955f18cc557430580d20c1263ac37318e93d961bf865c9ec7146c28e87be9ec30df40e149f786fa27da7afcac913cd31d663a81c2854f04a41534f5d99161caa7adc39d13f134ae0338d2a9eb32af4354836518a933ee1ce8cfa985f1cac4504b479e72151a5a2cb4508022d1a616cc2d080630ba7abc37d03813d561c7866c96b7111c5ad4f538a6e19b24fbc38113ed2e8e1c68ba29ea313a427688749e9f01c40c94b13836e2c4a563c37d158d3d3655e87309e3b0dcc0e14dbd871a36f40f88f1c9e9713a43d74c0b8b1e164416948a5914a232a5a0c38f1cc619b2226c53308992cf66058b4104362cf2605c22d0442302a7a4cf3b1cf93c561d18f368afb0edc2be81de854f124c15346998a761a640ea457d876e305c72e873b0afa3c52168c2d101a129e62748a789e8f13a45484f45931e2b2449b40bb817600a2610c2a507620c0a38cc59518410a9e15387189b0b14ec6c281d49e8718e46be449f8a36147428c89828933127c24c45b3982e0edc2d981de8afb15f42ba863e9e83010467c4f3f86ae19e26c5c0431b153cf618583ba9e770dcc1b8837512a13ce636481d69e6f14ec6c281d6987b18dc33c42c3858630f260ac2a51829222e44588929cef0d941ad82d89a2f16442c78d1704d609a40218e7691630a9c094811689f3058c27c84d4914b22c414c88a49e6b146c28c89c89e67146c73a4f318a3614645414d5f9902357c1b54bb984f209d45dc4f2f8a761c9232bc5bb0cad3cb6446829b11251a2e05f868a9e571d74395488b91160a644464f298a760e743434f278d920762792c39905c53c8e30781d89e430e8c7424f1f862e263278ec1cf0052142408b4e498a760e747244f1b8a1e11ba78cc6ed0a913c5e27686549e2b058c737857b0ae618fa13dc3a3036609ea789c0ed0ea53c461d189f89db732b451983ab052e3b6c5054eb59d6a1c9a023c26d008e3792773c52f19c219a26fac3810d821d743548df5013a3b9a787c4e7029a38dc4fc4de38c3e378a786c53115b1332e1d4897a84f7315c36f86e703a609ec1704c918b1a324257fc3ab0ce90fae2988afe82f3332c17d401d803a0fac2bf4021804205e2785c5310951383e1db81b5072a32047074f09818604cc0e34f07867a2f32782c04101053c0e27c8bb08043008400d80fa87d70fac01280fa9e03116466b42af8c260aba77fc2a11bef0e846fb4efd8a5e129a0e4c5350266072276ac14b1da903261c880c8957f14c41c880c3157d3bee1d481de9df307d450541c9818a072277bc3750cbd3bd62988cc49de718c43294ef1861e0aea064c13701913ade5518eb714151a261c98688990f0e4c1b5402386f2321a00ec023003a03ea777c3b11dca180433c4eed8bc617a431b4ea1876e06dc6408ea10cd53bae1d58eda9dd30c3c1724ea18bc63a82773c5d904d536ce1cf8db29dcb15fc31b86070cf13b8e64486f08c2b)))) (q (q (ReplayFast.packedGroup 6 0x114c36087311ef9114e5648f6110a20274229483997f61eea400c3331735087666d822b043911363ff8e3308991ffe33e87f48afb00ac00b857c8ff337043b647f58056335a3f9c0ef051d1e0e23f855e8b0b19f466b454d89da15121efc58507bd1076203841d169500d601a854d0abf00ac2af4777875e077a2ffc3830bfd161e6118223181911d62c38e6a856b080c134402b856a21843bb8471005613741ea83d708ea14743c184691e26009c06a87f30756219c3a3c67d0e8d1fce3eb8e49105912ee221844116bd11d63c1877708e211d43dd83d7097511d615a88610eee11c401584dd07aa0f5c30684691e2630b406a87d71e421ffa15ac2b50f7600ac27d877708e211d43bb8471004e38fc41f44758ae615ac1ea85250b7a11d463947c98a5e1a0a229c3d708a51dde5fd87768f870e146df47af84820ed42bc856b002e0e1413682670bb217bc7128c7104051dde3c1877710c21eec01584dd0c1a1ffc3d7847f004e219c2b9856b0b7a20f401583d50be612623d7c7bb0a3a0f541eb84691f2a03546e187d68eef1ddc015478d97a22d6c5f6449b8102042a24cc3d707b2126c24c8af88ef70df412b81c2897714d4615441b8a623b020fbc387078100ae20585730ad607dc01585bd0836328c63987af0a66009c41f402b83ee11dc015441b95de19bc678402b83ee00ac20d8be8805715cc2b583d508e238d4015444d8f76009c433402b88e2102c1eb8ca30f5e009c41f8533089a00ac63941f7881607dc7cc883c83ef07dc25d845d083700d4430840b09c22fc4337841b1f2e20e225dc40b07aa0f5c3a9846909761f2423f8770897700d44308c2d03ee0f5c1ea8469081612ec270877a897718343a984bb074600d4430853b07aa0f6426a8149168d12ee01a886107aa0f643e184e109da1fe43c680db09aa1fcc0a4840483ef00d4430860d07aa2b945f48bdf18e611743a9854917f21cbc3378c5708362fdc71d87c30ff207dc25d88010cfa1fd271dc03510c215243978c570fae00d4430840b0a760e8c0eb84bb0ef720e423f877a9c6b16fc2164c599eb6316473e47f58a76152c0eb83a30fe938363d280270f1130b628b8c2d036a31ca680c4711a0119363268bda9b8714ec1d18f270a85216e013885a9b83009c3c34d0187aa007c1eb80251a02119a5a6c40d16991b2627186c91eb533761ce87db99ba0eea06dc3d507b205a406d47a78fb61e9a681cdc10e611b263648542994706d429a8c728fb7009c3ed4c99823a0642616c51d0a321eca5a4cce30d923df2593cb27185a2d22615c0bf089d2fee0da8dc297c702fc5d14bd38efe1a0a5e4c67d1db52f0633e8ce89707319c73e41cf8a6a02fc0e74b7387b23c2a5b3c395039d17fe19985fe96bb02f45d142d587060b525a8c3b71cb92d1629a8e3a964f2d14206841918552be629784ae95ef18647794ae188062cda56ec2a1062218cc6fb4ab588f6113242ec3d70bda030464c4857810206ba422c3d9106714bc254477f836a14dc63942d5854a0ccc16a470186ea39ea326c3d517ce215c2008bfe8b0f32842a4455d8f121ed40a687a68a2720cc1ea84ed09c21e9442d83eb1bae058c0b487bf02921f6c40f83730a96316465c4035806a15cc2b585130b7915462938e348a2711f468d448987ae0f6424442b5836a0ad201ac559081600d41ea847d085912260db8514806b00d441f4483874e340a205c4830a26102c24483fb0ae615ac2de8bd48a2712241ea8bce8913120c1ff841507aa215c5f044838906215c5f94483890610045e9448387aa2f7a0f1c03b03c5106e1ea83d909a5101629d83a1168d07de29880270f7500d601380350a561eea01ac0270cb600d40fb84050836120c27d84050aad120e01a87af0a563e6c2ab441b806a07dc1eb83d90aba13ec3d7852b0a29101623e80350cb6009c0fb87af056b14ac63941f78af215ac00b8025036a2b743d785f50912120c06587b30bde2ad42238ae8806b0f5401a402787aa07dc0138035806a0ad42898ae107fa1dda15ac2b507ae0f64202841b0a9e145220dc3d510ae106a202c3d707b2154428a42b5806a0f545f3885d07fe1ddc5fc40359f3e0f545ed8bcf15ba10147cd8bd2804f009c1ea8bcf03ee215c5ea840b17a6103459983fb003e005c04481a3046e2f02013c1f715f2215c326840307fe10045f58b37004e027408086a90d82161a013c1f70c9a100457c885707f60ffc5f98403166e2c9c5e4865b003e005c5ae803516a2009c6518af7010a2dcc5c18183021e0ad42c3c7310a921dfa15ac2b50e02161a013c1f710ae19342008b5d0cb615e42b58027049a095c2f88bfa804f07dc326840115f2215c2018b3717d603fc5b3865b16ba2d4401a83ff004e007c00b802504aa1a9437f85870e62152423d88448b0f1d74630858707c52d462bc856b087e111c2f78bfa964f007c00b8f8a8c9b07dc42b83fb07aa007c00b8be10832105459a8bdf0c9a3e2c5e1464d83ee0f5442b8be1082a2f7c2f983d7093207dc1ea88570c9a2f8257cc1f715f20f545938bcf080e2f52593c3fd08222f8257cc85703ed21761ea8bdb07fa2f9a42bc3fb0ae615ac2de484d88322d42421cf831d491f367ae8ac88f33079c0f4868e8eef15345718f9b17e107de41e81f709f63832177c383054a0ccc55e41f790ba) (q (ReplayFast.packedGroup 6 0xc7c50b839b05b629cc06586f10eba0c844628ac5072a0e4453a89eb09961cac2ec8a6d0a6228e623d8d86863f2314077831f06ae0d6c306829090c3392c48a431f90c20b6c53988c503c226c429d81d514c20e745a08a3d063e0dbc73e86ef18ae075c0a486f50dda03bc1198f7d14e211c451c84dd09d639fc1f68a6894730b6c53981e1136214ec0da85450a3228e25a0cac517452cbe5d18a3c960f05342718f3695ff03b40ee4af9876603ac0ed4ac5918a075453080bd13d60a6416d81d5142e2b1429b8aac958b2b140ea8a61053a27aa569c32314792b1656c88c48a8703542a142db85b6231251cc59d14d90b6e0ea8a611bd227ac1b88dc9122a0b6c56b84f1147a29c41198f1313610756719853103a920663068d1e83ab24540ea8a3913622064539853b118a327456c8a6d13d6146427685450e621d74395867d14e9206633f81d583aa38cc48a41d5870e07546df8a7283ab28e44d88387036a14ec40c8f7d0e5e315c4628c9d17e236e4536847f142e075453483a314e213ac0ec8bf904f2301c22b83ab0cea131c6bc4819918a11c451c89b10a763274536851908e629a440c8c570e5e153240cca3913620e1c6dc8a170746327453685190a7620640ec89f903ae0354538814907da39fc2368c6d1986137456c84db0a8a27ac1e587311e5629d2560c4e30a892ace1e5867494cf11e42ad4a3987520e1c40c886798ba3a7c32648618396245242ec6390c6a113242dc4e31549214630683d51af921261ca85370282395a015c241005521161208cb100570a2c63f802b04cd1b2633f8afe8a87183467941d58a3214f4364814d09c629843d7854307461cbc3988a1718ae1d7430681d50b0a035453a8d1f0e5627aa41ecccb136120e662b854a905b123c69c481f86de343a409c39d0ff338dc0eb47f5865e0dd462c47d78d821d747528c6f0cb91f4633d838f0cd11f262948675079619da3e2c6070c0211323dfccc31a71005e0488043002d1eee62e83571a291ed63158ca68b5b14a41ca8c4b198239a462e81df0122005a1e5c5ad0cd617341e547b38b9a16bc22647af8a763ce42a147ab887618042354017802e30723d4c01718791e9e00b8b4083e3005c0f847a5802e36f23d0c0171abd1e2600b8ee68f0f005c6c54783802e3bb20b8c01702e11dfe00b8d588eeb005c7724771802e3bba302c0170c091db600b8ea88ed7005c4244717802e3a72371c0171cdd1a6600b8eaa81e7005c0794689802e34ba330c0171ab518de00b86368c9b005c56041ef802e07ba317c01715a517ce00b8ab28aff005c733457d802e32d22bdc0171cc515ce00b8cb68ad7005c703455d802e37ba289c017160d044600b81108933005c6894489802e3382229c0170cc10f2e00b83ca889b005c2bf4029802e00a2205ca5b13c6177452843d980ba35d21eac1dd09a211b2119c32118b10716013826881770e0405381c4815f005c05780ba828f005c05b8c7881b7005c38b80290156051a01ac29d140500ae00b859515a5009e00b82330029007e23f8432803b007459b8221176d007611c8223165d005e00b844d0fad005e41c801f006a218400b851d1c92035440f4017806a218400e844d003e0f541ec84dd002e13843e880db07d61f1426a87a7062e14bc4228c7303322b6a00bc4dd003a102c00b8453026e2dca00bc03510c214ec00f839d00560f5428e8027002e046462486bf0d82315c39881d90a8e03547c7401789ba00d44308017108a144a229c03510c213843da440b806a218429d84dd003a007c1ea83d901b613540a4854b18ae1bbc39784530912102c7cb84710a8e317c7b1440b89ba102c01a8861003e204c07d8f4a89130fac00e4453806a218400f83d907aa13540a4854b0d9a1b8c2698631003a036c24483eb08a5122601a8861003e0f641ea84d50292152c62b872f0dde007406d853b073a102c28e83730a8e0eec2388f971471114e00f87a90e521eaa226c57d0039106e37b80fb86e632e2012c0eb1cbd007e00b882c803b009407d801d003e13b43c4401f803a137420d801d09ba007c0a18b72803f15ac2bd877f0c5d007600b882d01f61eec3bf853f003e007468085490e721bdc3d0832f089a0dd4433444d9cfa1f5a07dc017003e14fc3ba876b06e60cbc07d87711a0233747be43d794ce1cc207dc0170056034c3e4848881970dbc19083ba803f007c012c03510c1007e2b987830ad616f429f801f0816005c1ea864d0be61264341401f8f0620f200ec02b01a62f4c00bc017089a007200bc01708a600d443085170a36147428c8ad90f6621743df401d806a218400f802b004a14ec2c2801d0f4d009600f87f50cfa00743d387f50cfa009401a88610a8e1cbc62b83ab003e00ac70684ed1ef6207c06a80cb0cf218f43d240cb9c1a1a6457e885b0ab9009601583d507ae11c4233401f9996005a00ec4531e1a005e01580170912161429887f8802f114c00b801d0eda009c3448786802f0074229801f002e0094065881f0f5e03ea00ec01d0056114c3ff8d1f036a0e142b9801f1afa05e46ae4801874a200241fc333198d15e61d58678803b15e42b9856b0af6007440fc02b15891ffe1d38c8c8fe302f413347a58f56009c40f455f86662baa229c03510c220e42af8471089a1ffc28e85790ad617c401387f10f4a) (ReplayFast.packedGroup 6 0x114a041c1eb089900a60f5802880e708b45a1405d84422cfa02cc519080901561b18676809f12ec5ac404d817e14d407687ba80971e3425d8bd68083149470b403f88fa17d201dc48f09e2135a01cc57d197900de17e82f906d500ce08780510d0900be028808f0d19001e0038bfd17b200bc20c8b3908022f9402f841517ee0fec01b402f80762ce40038bfd006600e4600802f177a017401f8c05000e2ff457680a90b2a010438c8b6104061b54131825f046e16dc5e58be5057e0bac17f8cb3050a2daa01fc00717fa2bb411c8223045e08dc59c8bbd175a2f2c0208263042d00e60038bfd17b208e4111822f046e2ce45de8bad179600e45b085df07be2dac2508c0480730f246048aed04c2085c602800717fa00e401f8bef084e166201fc00717fa0f6c5ec403980722ce401dc00704722ff201cc00717fa00cc0178bbd00ba001c5fe8041046e160c5e583c9096e12b201bc22f0b0601045d64033845e2eb2017c00704462ff2003c007177a192c017803316722f642c880410ed22f9401b8bf7085600ec5ba803903460f2404485c3181201642d28da116d60b7c6024039800e00e45de403b800e2ef45cf8038806f00ec5ba8b9f006d00ee0198b3900762fbc21485c4807700cc59c876917ca00bc0038bbd17b2015c38486fd046a0f7201bcbcb059e17ea017cbd907f600dc5fb83ff17ca16a40178c1b175900e610f8bca806f001c5de864b17b216445b88be507fa2dec5f74033800e08845de402f8b96001e019800716722f6401d8b75007200fc5b5804b005e1c1434f8073045a100c20b8bad17ca1be45fb402f806e001c0178b38807f00dc019800716722f6401d8b750072116c5f28403009e01cc34e86fd1b423d9c604403797de001c01b8bcb167208c45d68591160100de0038b391aa22e1c0268bd9082600cc01d8b75007201cc34e86fd1b42302401b8b61137e0f845d640379b022f62019c007167200ec5ba818d030a2f2c6a88b86800f2f6401d8b75007216ac5768707175a00fc5b0800716d600dc5b58b6117de2f64221825304aa0424352822b0dfe2f2c0198d3b081e2fda01bc4290fce300412c8bd9088e00e412a86a70da2350401b8c08800f00fc5b08bd915da1c1c5d6858b00ba3a042d58e8b00762dd42508c05000e2fbc21487e71802111c6b187410e060f8a003c25317b2001c5f28c1f08463b146b8403f97b22bb43838bad0b16017474085ab1d160eb416e803b16ea00f40f6803f094209fc07e81ef0c9236a40418be507f610ac0ad8bf7170e015408841ed88521d2a01fcb6b007a2fbc01f81ed17ca108c2e241ed970e01445ec8aed0e0e2eb42c585ab1d160b7402e803b16ea0f941fe811117ee10ac7c58736822312d4359403f95da1c1c5d68d510df500ee2d581ed007612cc6878b3907b20174745803f183e2fdc74083ad096a065c1328ae70222317211ac441088630040548b60805f2f645bd8f6717ee00bc604403b97b208d45cf8bad0b1600ec6a88b871a1e2ce425b83fb08462f9402a86d307d1343e11a8b9f045a2eb211acbcb0e6e08d459c473795da1c1c5d686fb84562f2a325c21b175917ee3278c088b97086c5de45998c962fda2c1c2371f162f2a1edc4410b3210442c183db0b9617ec37d449189221622251ce3d0e6e128c2ac47518a36187c3a887269a0f0e547a94d018b1e16343324cf78026003c0bf44258aa610942804cf3837215ac7084cc99cd6328442d4845875a0904145820f072621142b581b91d9d21161c983ad04823844664884499e30c8c3ed418986e61bbc3788c570d82152c0c481c099c32ac46f3474989ea1d223dac52f0f6908ce1b782328177148405d4cdd836e3a221f1c03907c52136208884c84cb00fc1324ac589e2363a2d6cac50b5920fe1d2883e87b310ac1ec4b298a663dc215bc58f0c2100de15b803692db07344b642098bca2ca20f2c1e50411045674f81148d5719643554cdb876a341a3bac3b10ee9335e18e8db4996f0ecc7584cb587263a8234cc3b10d310d0e23d859d068606e41fa80af19ed32c666882db10b9328e21a847b08d5320642e867498f30e241d58ab298e7123c2798bb0956719f4559858498e306d42ce4c6f9afa183416d863698c71a0c67247db8fb615123e4c67b0f912ee61ab897a96470c2c59147f187221fc25b4c15517112d965dc8b6904ee2d9262fc52118e930f610d822f185130b61da836a8e8f0eac3a34c2b8a1e117c26947bf87da1efa323c647178930961b985210381137e26f8aa4968f18645a34c2389fa346a60ec51b17070dd41918b830e4d2fee28d8f3317bf327c7b54bd389c23cda5b9cc2507752d9e1b98b5f8a7614741dd8c750dde1bd404e8c570dda07642a380d508e2041a5adc53b09da2d2e28d8544968f046462d481389ce204a39bc67b0e6d2d0629b8b668aeb15146508f608adb109c25641eb8aea15b40f681eb0b7e33e2533c52714cd204e29e814d10252cbe1bc8ede958b06d41ca8c80855b0a8477440b18c7219c2015c3ad04820a440da839106d60aac156802b0162030c01447498c561d22430cf89115118be148862f0515166e1f6859a8d03374c752460f87521a0221bc155062218cc1d08c62863f183c0eb42db849210da0eac39b1b62285a0e6cac5165e2b1443081d5158a07320eac1d514c2))) (q (q (ReplayFast.packedGroup 6 0x8c475180288d9f123c29881b503ba1eec6bf82308d8b340c2a246bd836a3314729843d042d1ad60b585dd0fc5000600086988d67313c3ce46a789e634e234fc537194d168631e86a71ce513460a187b48003000428c884b0d3e31c43dc44c386460cbc3c7400180021ee426888650f7214dc20a869f0f72130c29b81b507a60f442fa87c7036614ec2d083511e6e052462787951ef6204431e8e73091e1454353c45f09b5130e3dc832d039e14ec261469f800221522c1c53708291346268803f10a6160c3e78f130ef1134634c85830faa0edc268838707b51346268865b007e1a0a268c3cf09a2353a34ec6830ce91a6601f885e8b170f4c1e881b30a7616822c1c53b0d31134647d84cd09a230fa224c517082900063dc80010f0105ae1e683d10b063bda000c44902d600fc71981371402313c65d81cb1c960d641ab80b701561a740008349109e14644314349807e146c28f88468003027401f83cd07a60f440008863108e1f4c3f18659036614f42ee87250e1e112a000c5390b160d2429c84b3106216ac40e869f0d4a069407e80008d4b056c0b2814680031fbc40681010ca207d4000469f8616073a2c5c58b0fb11a766fe84bb05ba076a2f9c4bb03b9162e04e80b7015602f42c582dd15fd162e1e683d10f82162c3e543498cb20d22224c16b1c9e112225dc0e501be00a2224c16b097617cc29c84490f0a1a660d983d107a6146c32c85a08d1b0b740ef444988921dba31bc3a904c116ae1e983cf0b5517ce01f877c8977313c0b5c16b0f3d12de0728e5a86930f4c1e881b30b41073e1e983d10a8a073c397834b06921c920b5c16b029a18dc3ea44538a362f7c393434f896e16220e7c3d307a21f6c1a783510b4105ae0b587b908a6073c1e783d30a7212fc38f87330a8a146c25d84c38bea1f5225dc7d90c9220c20e7c16b079e0f4c29c84bf0e3e1ccc2a2851b0a321ee422987230d7a073c43244b7892609520e7c32f032204640e785f50f95073e1ca81cf0f01114e1e783d30a7212fc39186bd0d9e06cc25b81d706a2114c28b85190a3612ec3d687b1082e1ef225dc1d7072e12ec6d2811903220c2c0fb416b807e1edc0b587d3036612dc29e814d104e1df41c383ab007e1a2c42384c31bbe218a261c6590be505ae01f83b707b60e544318649104e1d4c6a780610292130c40b816b0efa051c06f8689842e34c2326c119028204bc0c8814904c5192e1d783da8af703942bd4649870e0ea41ed46378292353a302c20705cd17d66a78c951c7a005c3a944bb897620c201fc03f0bea20aa2fdc67b195917d633f85250ab63c041e683cf179d17ce28f84528bbf3a9429189ac88a70f4c1e784528aaf0f3456f455189e2154201fc557007e212a2d9c75308ca16ca2e6c4871a85172e33d8ce88af7037c10b8b448aaf149c23c85571a8613f442a879f0af61f542e1cf130f0116de3ae86c11d4a2d1c63044a9886a331424781bb0952059c1fa8dd6895308b425445ab82aa2c3466984be889307241db8260807f00fc68d84810f0100fe01f8e3f08e2112201fc03f0f7213c442a84dd0b55112601f87b90a420f341e885b7103607b43f480a708921c4c3638f1c8b6f00fc3dc852109e216dc2e184fd0f3d170e42a86330732053c23e8ce9101516de01f84f109ba19ec42a87b90b5721941b984fd0f3e12dc1978c690faa1f3440581b7076e353c74f87e90716052434081190986206c60a82a5050e05ac24c87fd03f20e6c76382d889870f4c1e786330e0216ac261403f89fa13c426e843f007e0f341e7879f10aa12dc19787d5076e2b5c0ef8e9f18ba16b440585a510ca159c30f87e90a3e3ddc2ee8631182e366c61b41578d6a055a25bc53d096e334c7ad436386c60d741ee45ab8e421bd22d2c52b07221b1400b8c4a8b330d1c66b4591854a0cd4581444d889a1864585850b0bb22dfc673445388a61c7425f458b8e5617742c1c7630e22112a2bfcd0d0222179c5b183e28afb06cc1e983d10a0e1b3c0eb457b8a7a3d6c27386cd0e3e12da2b9c14318b515ae1ba8e7c8abb18f469c44d78102069a25dc8210ee639043d644b787a60f3c0a684be896b0e0c684448984ba0b0a1fbc1250c56349a16dc435072a2ca442481b50a5e1454248828505b6124c04180f30eaa3a5c1fb802888fb2bd474982ac88a70f441e986e8889b14b46e38c6102321d947488da2888f0c5c18e83111215110e1ba8b251ce9013e03287348097012c027444182e2077a20bc3ab071214cc20b429586be0a52214c0eb051d07ae2e68eba807307ac01c442783d62112211c1eb19e5105e0f58ab2882b07ac63c440f83d63202201c1eb19610ffe0f58c6e868707ac1a1401783d6005a1f1c1eb0f650f860f587c487bf07ac42e43cb83d60f2a1eec1eb0f9100ae0f5802a87b707ac433414783d6051a06dc1eb01b502be0f580ae87b307ac3d442ff83d61e9a17ec1eb0f490be60f5878885d707ac3c342df83d61e0a0b8c1eb02e10b760f5877e859f07ac3ba42bf83d61dc2142c1eb0c0909fe0f5876c84cb07ac3b5426383d61c5a130c1eb0dc509660f5869881e707ac079425583d61a22129c1eb0c6d08de0f58e6c846b07ac326423183d615fa116c1eb0af908ae0f5857a842f07ac2b9420383d615aa0f6c1eb0ab906360f585f2822307ac244408f83d6) (ReplayFast.packedGroup 6 0x2efc2cf8b6d0512301a206cf7f1d59095612a840d08022b82206cbe108322cd212acbcf17aa103459940b584aa02d2387c1b91d5d02d638780b500511d2e1208c2c8e870e747b7474182221a7a343c53b0d0d1cde66184da8b4305dc2d047358a7e111c19e8bc709e6122c7bf8bc48e4b14dc1c8827f0c0e341c375850b046d1c8e61c846f0c6a18e421d86eb05fd1c866728721088f111c38e44a193461c9c4dd4447888e1282390cce51e0d1286197832312110c2625083088e3b111c4878329146d1c5e276886a8e272adc0c84313862621c2184c2a50611020e2f585e501051c3e38780288e232d544268b4d18651c3e24c84388e0f13743ed470586de3b82381c7390dff1bdc7b7415d82ce057237dcdf3042615e237cc23b1b2905760ae802880e701cc60642e987c20ba2375c5e90bc6020a24ac0c709291b5636a84ac8d0b09043424613991a0bee17d86131d651ba61bc81c28dc71f3450346d59ad63b0a367c67f1b5d1ad660e8a4e84c30edc13086b387223c2234cc53b13951a163068cdb0ffd19ae28d8547193e1caa099c6c11eb1030e09980c31f0d11e629384791c0919a608b80288067094c47d4001800200ca017c001005d107e000841e83cb00040f2400d80020032332c0010d09193e1ce839b1339012e025878c80833364685845d008111061c684408c2f148c57a43db876e0f6a0bfcdf1050e05fa2efc299145d174e27683290ea1170e52a8e6b130916ae28e89868b170c543a1455d89da3dea2abc51b1a062d6a283c3b7036e0e242c2867d15aa025c6b088fa888314ac6608c4b00860ebc220809118b912a61c983dc892b14cc21a85ed1c4e1452233c67d1c1d0fc619787da85a707ec16943e38dde1cbc3ad83bb07a72d2c3278f3287a319fc65643cf8932026a1a8c1fd1b2e1d5a1a5c5230d7e1d6c3bd8692839f3d345ad40018b860002058c6bf0e5e1d6c3548e870a8d000600087d4800b18f44004001800a000434c851d0162162c32c88648163073c32c80b0839f001400081b107a20f4c34c851d0a761bac3b281cf02ae18646308864839f00040d886990a7614741e883d30a0e1b1c0028119079e3da4406813d09da1e8a0abc4dd095902c64328005800a000434c851d06a100160e7848f0a5e1374002800b1ce20024334862102ae19c4058805482af0f2c1f184d28017123c29786650cd6189c004c35706ba103c2e98676800b0fc40e7834b09ba1a6429d80010a3a06c41e983d109da001436585570dd1001634c853b00021474002854708e2073c1ce848f0a5e152c0ec814901aa333433786350c7a00240058df88013123c29780010d32147400480fb00171bc436081c1023212ac3138264801314bc40187490f2500161ce81cf0966000434c851d00160024002872f0e621ce462b86c10dee152c0e08df91972055c09143f18a5e1054415434b8d3200041b9837909da19f429787950e9220120e7c0010d3214740e7834b06a3155c2c5434b8d3213b4270879a839f1a6429d80010a3a1d1c1a5882506e60e741a881cf09d220dc3bc808116bd0d4618b8323102a2ae4403434b8e8e1a6429d80010a3a13842d58f6b0b161ce41a8834b0dee119c1f8881088cf1d1c34c84e1000214742c5835106963dac39c86f71572119c6fc882a88cf0d2c1a8880507e30cb41dd43cf800206c41e983d10bbd0f361c4867d0cd10d261b981550a7a0c7a11bc4950c2d015633b805506ae08dc28a85cf0cd5072621d85e3188d050627a80998a5a12a201fc3ed086a11dc2334001828200fc3db80010132214c273879d1c66209c0e48863079a211c1a48e4b1976027435a43cd807e05043db80010132214c273879d1c9e1df20e4c03f02821edc000809910a6139c3594099807e05043db83eb028200fc247800109ba1e74277883b0aba00fc0a080990fa606cc000879d09de20ec3db81b50a62123c28a84dd102e0e840a5831d03920e1c20a83ab10c619641e6811902862024150861f06f60aec36c86df0dce0ab411e863106d6395426983f1197d0f360a0803f1a321eda0e4c141007e1e7400084ef10761edc2988e65007e05043ce80990fa6205c18e814b000213bc41d87b7079a0f3c0a1833d0392085c1f88bc28393006465e8b8e8133050401f80010f3a13bc41d87b7036a14c424785151a9e072400880990d9d1a3623b8d0c828305043dc459b88e6151a00bc48f0b3610d4657801719cd15f605980c50051142e33783ca8987163c2c68d0688970fd426a416b890a142c227414182d600040a0844b189e138442c444b87d605020e4c53102e6085c732414189da2b5c29881b509ba1e8c3c78e3d192a13a427087970f36123c20a81410a2a1e543c5809509860dbc29d839d042e0c7c1f881491bad05ae000816b0a6213b40e484e909c21e5c732879a83932b5c28d865909ba0f4c1e8878f09d2138439387970f361d6c0a0878b03663cba0b5c00102d618640e4851b079a0f4465d81cb1c960db404e865d0ec61c4422585dd0fd105ae0e4851b09c232ec7198e4b1a6e027441287e10bba05aa0e4ce331056072c1b681370a36196426e83d307a207240d9853b073a15f439281490dde3cf40d441c987d6072c1ab8e4b0daa072405984e10d1a1f3a36ac4e110811b4e5dc81ca8da30c342214141891e04bc0a086cf160a)) (q (ReplayFast.packedGroup 6 0xbf4555839d0eaa14fc6318a1885fb14ec0b385470e721bdc483832d0ad5000e17e866712060164358839d0a7613b43a4854906e20dbc1b9872f13aa283c4ab8c570006075c0ec814901aa04b2333c2fd00b2199c14c8a028ccf016435882fd124e199c1ce8a6d1ce61d241b7837314a21c944c046678a762d2217ec4a10d620164333839d05fa1dfc4eb42fd8d62016428c853b0a8e199c3978c5715560bf41ce877912d9199e3338904825b02f4096466780b21ac414c88fd0a323ca41ce853b0a8e1cbc62b81d70292035417e80030a8e1ce437b8667017a04b422383bb06de2432096c72502591ac63b884a1133d170614c899289430a6c02c43e999fe339202cc0590ee20fa401f88930a76170446543e980b214fc631805907d23cc429d85470e5e315c48f8ce314c10036358800c87d30164798877111e226d44dd84ed0a921cc43ae872b131e26ec3ae84a107d22d7449b43e987160d0409943cf8a6e0e5464a80cd012a331202cca210ee20164739863d13720e8c29d83cf150227d448f851909da151c79b873102921b0456489771a9a06d422f8ef4879f016417ec63d07d101663b889b91502298448f814b00b104fe23f8120825b2d0429b8723027e04b41fa83cf05f91e0e22c8d4c8f0324dc57a89a28eff0dc43a4477d853223f23bcc3730e911dd65648af513b51dc63b88f1316391dce7af89668ee30edc4bd80028eab0dd43a4c4ed065e3c6239fc70112d91abe1b98ec88ccf245407d88e88b83233c33588a08b7b25e471c895e858b0e3c3148666846308c40ef417387da11fc162409b92f62bfc1b0816d02e6051c04d868885af0b5c2df45b1807e2c72237c1b51de90996132851487cf00b43aa8e10807f000c3a4803e82671d7409942f3916a38e44554199911e38e444d40798e7e007201fc0031dd6000c01f83850756123c76881410b020f0427a848f00060e1419c82f318e634e403c819907cd0bce29f85c51efe122c04540798b82007403c807f033611bc781403f807e3bac0014211842217e46c182f309b5136643c88c51ef6226201fc03f0bf2000c37d8e730c7a16c410a8d4c844713cc26c408b97d6088c5d9403f807e13cc2e2808b003900fe00183ab070a0f0424785bd1ea231cc69c82f70cde18e419f803f15ae1dc400e8cf90d5e3c123b8cd951a2e359a2decbb5081a086c11d8c191749160610885f91ce616c410a85808267377409944c3898616f23b7c239044230a23b6c33f042208923b5c15d1e051da66a684d3029213743d7475f89e61efa241cce5042100ae241820f00551d5e28d8f7a8eab17643ef47499db21a123a2cb2b04422df20b4c16918e50b0e16182668e7f3c1467c47358c7a20fa390c52f19891c2e24788328e13163476546fd86ca045c24c46eb89e62fa22f7c3ed0bdd15e61d48acd1cc20cfc1e044c9899211642bc4085891e1cfc04286af80b6017c6eb4615934238e44ca45fd92ba1c9c4a945ef88da330c2c0c66f09b513e61f68c6c858b11b4234866f058912e60e6890d1ef626a2237c49709320992206cbf307f7088c5da408388ee020c68643e79ad212b2195c6930cbe0c4e1bd8962858f159416342898a22099213fc3a704820e1464b827f097217ba109c51b0a3224a2108ccab1c5e37cc10882131d0509b613f826d03d617ba13fc26d0b2a099a132c61506d5059e28d851914590266150811d1de1000e00188cc80af034c47d863507c1008629787488007008465680028043000c02b853f1afa18d431c86830dd60492001c02115de16740014021800614fc3418e2b00ad000e00184f5000600842798166804314fc02b86830c5604942f185e907be08dc375828904c9000e01080990005086629f80c79c561a0a010c02119ca0c4a010c00300ae14fc3418c7d0c52160431185ed018e10d413f82bf0412167c1f98d4d004211ba029c399073622b2001c2190306015c15884b30656059c1fd83ed17ce123c09e8ce91bae0f9c27c8b770292014c3848f2d0d5e14ec1ce854b0006315c1b986ef07c61032195c0570a7e1722189c341179a0cac1894219891e015c29f85c902ce34e41f38bb104322efc1a0821f843e2f322e4c48f0d0618ac77e45818cde1602132c48f07d20f841f984d309b613cc010848b04c9168e29f8aac899f11dc5f840c78ea603c426780c70462353a267c7531a9e10d40db85a30a6631f428a827f099d168e1db86830d3a034c31c863508ba020c22a459f8a660bfa2c0c20907bd10ee14284028833146c28e8978881b03ec4634197867a111c5e640578966123c02b872109ea10341fd83ed1a722ec40b48be700a61c2438586fd0e8a065c5f38cad0c6a08645df85a307be0f842e485fd180d065e1fd858117b6354c3af8b3b032e2dda206c72109ea02640b343e79a722ec417b8301179a087c5df41678a7e103202bc48f0a7e1a0c297805707ce13d46a384d30132059c1f984191a723dfc2458ae319891066297843b087a044411684aa87cf14fc341805707d20f9c19e844709ba2b6c2ce873487d30e4c2978e730c02181c0e4c1110cda09f43754057872614bc24786350c7219bc37581c900ad0f9e297848f09a6129c1f986270c4204441f081c885130e4c297848f036e1d4c28a843b08c6305c31a86390dd6015e088866c80a70fa402b83e700a6) (ReplayFast.packedGroup 6 0xc7430242778a760e8c16482d104ee23a2168c4ed059714ec23885190a8a0f2c7bd873119ca3e4c4b642c988e6248c216897c84ef31cc7c981491d3101f6001805700fa04b446f87cd0e5619ac3b2853b0dda152438b86491efa21a2096c03f1151022e46f872b115101f6001812d00fa022c23f8ccb0b021baa136c9d10e56264a096c07d000604b4665822389da23da096c08b00060eac23f848f09e634e4096866f188507465088e6b12b501f6136807d09da241203ec26d00fa05be28c81d100b2241203ec51901160fb423f8223029205dc0b78d8501aa11a421e802900fa042a111c63d044509b6045826d0a3214ec2a3872f18ae0e8c34380d503ae052426e847f0aed09b628c83a3011611fc1e58bf0842b13742bb40ff87020c4a06dc4e909da23ca045c5190006022c665821501b6137407f848f029213547808bf081b7000c1d5808b042a332c02b826d01b60f1a136c2af011908560458ce481b71524398875d070a1c94391408b8a32000c06d84dd0d62171410a86fb0116052466580fe811733346eb866f0116116c5b24215891e18f473984d30bf2116404540ff89d213b447984051221036e00180ff0b8a09b4337800701b609dc5f58ad7067e191a06dc387036a085413b85311a4a33146d28d1508c612d406d426d870e0eac739867915ae09b2157cad7067d09de22b846e84db06d42988f0d1a4a11bc5ce82af0d7903fe0018ccb091e03fc2e284c3011508561d5821481ff015c07f866f0b8a123c2a487310eba1464001845d08b21e0c26182c904ee05dc0b784750b621c8c1c2820304da12647a081028593134c2e28d3d1a8a007207fc0031ce61bec2e283ab01fe0cfc10e876d07820e1432840ff8b8a000c73986fb0706123c1d583c1011600742068cf901fe132416582c91d3612ba00ac1bb05a20052392c5fd0a32152439886c11ef61a7a391c5490e621b0413c46a38e562b244c545fd91fa1cac49844758a3224142fe8475142109de1d5863d1ce6085639a83331736181c10a412d9ce619e4620812d04ee1a8c61346bd887a2eaa358c4ed09d22402355c47309da248a34fc96d159227aa2d8c3a30ed116864438ac91151160627688ec84f3264c564893c825b310413c8b6e80b3267c7bd8a1680af1d1c00140558a761742001c0030a7e318c02a805700b20bf409683d709da271c29d8f7b0ba229ba1ebc51b1539061e0c383d680b301643a944c38b02120a041c4350105005e279801686930e841a4416b8a5a05aa1fbc38f07ed062628e818880af10fc02b409986f2026225ac50f0b41117e1d284b487ab00fc46c42c39af609041d38e11070a0b0a18fc3230d5505ce1b98b7280c30e7418f405b87aa305a02cc05701da05ca001c00300ae01844938055065e13b47bf84710b621ac402c81b51dea117c231843d0a6e2e74268848f072a181c28584c302221cdc34f81490232085c0c885a100b61adc19e8b2718ae26f45558a648d630bf44e389810a761474357c37307e116c603080031e263dfa25cc39b07322852030c05700c205ce01f88a480c31dc409684ed091e13cc69c863d0a5e2b945fc872102e610f403042fd87360e744cd412d924e015e3b880570a32000c23980550b920bf44e08f7f09da0cbc29d8e851e6e1f6c2e880d502920dc41b78373152a27f4526812d12f90bf602a80030ee2015c17e86af0b9214fc2d88c63065e13b428c896d1ef6267c4e8893d0532110c4c9861f017a2e8c25c45b1865e14641b98c7507e2111429d8c7713a10bf62d880550ee20bf42e4c39b073a267a17ec05700aa0cbc27687710a32000c23882fd133e172449e85c1017a2d0435880e301d2085a358c3950a6e0484285875e8b93146429f8b2f135213cc2e48ce88d5f00fc58b88b283ab0e640ea40578a32000c239805508e21abc02b456381f6238202bc879120a23dc491839b0a761ac448a83170ac624c41ba8057063d1ac631e8ce507961374416456387da14ec482839b062e0bf426e848f18e6134c0a486310a960c7c2b186cc85fb14ec1e587db1d0a0db406a84f905f91abe78988788ba3146c2e846678a360dd43ed466386e20fc22f7c37506e6260a2e8c37507e313b41f844eb8a3a0dcc3ed44ab862a1aba02ac05509561dc42e889b5123629dc2758f310a7e3dec6318a5e8ba31dc400184ab00aa11cc4d988c908e6246453e8b5b0e621d747c9872b1c7225c44f78b5d148112ae3b884ab00aa14fc631891f1e6213364dc855d039912ae48f83ed00aa14fc2558a8312e613b42478c7309e60524269863118c6297c18e8e1916421a02255c91f00aa12ac001406198e6018401c8e64895714fc3418a8b12ee174427684f31875128608e8f78885b2d6c1c08f910e6101661ca8e53046a016217ece851e6e03540a482fc80af052463940559442015c001891f085a339448f89b91502298429d84ed08e6338c0a5831d14f61b341f686bb03220464247852f001613cc25584d30cc618e42858054885b11c44dc8a81074613b4239851914f60f2e79b8e85029203542f7405780060edc23883cb11f62a04466847314f603b41f681db00ae13e42668d0108590f2e54088cd08e629ec07684f302e50bf61f6813f19860f2c26d4059836a14dc5ce846d0d7a0fcc3a0400380b21ac429d80030942059c2a3872f18ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc43608405087b24f457a89a8880b146429c84e30a8a1cc4360800503a1091e1238699055d091e39886c10b850486123812087d31b7c66b43cf9e1a23621d6cac90d821cc415742c187360fc2132c29b133d092614d8a2e83ab22845648882831f0e44325418789c63b5a0bfca4713ea0e2c2138c89151505de5d4817e816329c46718c57154202c44c240cd95421b8c4c2407781d6182c57c405b81d201da02bc72b1c722782002c3a3160d000e0018005124d000e0bb803f030e016c0da800300ae0cbc27683ad0a6e0e5471e8c95019a091c04a83b504ca14541608bc7098e35f202bc177007e016c0da83cf00ad05de0018db1030e016c0028177065e0eb46ea818f06e20dbc26889de831f06241dd86ef18ae271c29d818e83130e641ce89ae80af015c1f4418780ae001454041759e623dec52f405b80b60014442800500b605d4001806d03c2225a0bac05700b60014465406d86e6147429d839d031215143ed81871e6d016e001800500ae01b40758175075a0924202832f087a075437a86ed01d6183402d84711ef910f61b88373129510164b984ed0a3a123c20286c10e6215242388850880b14bc4f8837d15ea070452181190c5612ba124c003049201b21d6c0030a7e015c55641d583aa0eea198c3990ba101b600180051db210144e38057000a14ec198806d0a3a25cc4b4894b073a0dc42c543318e5e315c6718a6c825b14747bd406d8a76153202bc005124e000c0f08057000a235202bc005138e000c0028057000a271c002800309da04b47bd853b066229b202bc4ed00ae146c7bd806d03990cc64c08ac305a22942192cabd15390b0e4428af511750a4e51d8e6b12d10a4649c8af5134d085610a894a849303ac0ba8241196d047e2978e710015001600181e1023e001447b407780ee042a08fc00510f2001414982c30006101408f83311db20c9428c891f1e5203543068537076a3344148863906ca09241a0822b191d0cc600182c30526146429d85470e721bdc39786df0662242c0bb890f05421c741d0868701aa18346688b11051d0cc61ce8f6f12190c9628c853b0a8e1cc4360811a823f146429d811e85270b0c29d84050e8e0a4a161c00308e60c9449142938a32047e2a387310eba17f208dc8fd159223a206dc11f023600ba00ac5dd13a1001600a800511310056002803f0a32036c29d803f0a3200542a640db8a7622a406d88cc802b1cc43ae80151eda022a13ccc2f119d04861d68d0881b70e74331400580060b0c002812101b5001639c86f70e5e1b7c002817704f2000c0778d7d0c62073414983151d9208141a38f24800b001416189b881c3038407380288587146429d854d04f205dc29d872f18ae063e67181cc83170e4412080bd157e1fc46f28c7e83130dcc0c781891cfa1afc0c58838831f31241b98189031e39f213cc005000610140bb82c304f21b04378893d027f26e407d89b081b703bc3068549027e036a161c5190a760b0c2a285470d560c96306843c858714ec00a42af8a321532107c03d011106561928330800b00140bb8003074e0abc0fb41779db2000a036c53b074e07dc185848f0a6210b46d2820f02ee039c08c844b07ea1374036854500de0652023c2410586011a22bcd4b0482011a21ec0ef027d10b61c38f811a4a051a161c0bd05850b2e57a8ac913c90056397873118ae1b04671869e800b0b2c00180051d7a2742002c2cb0a3200142168747002910b67b6898a802b15744b740058a760b2c0018519080a00142768f7b0a8a1cc4360869e800b3db429d8519079613b42a287310d822b244f28e73000a1cd41c182a50666019c1408015006d10167058002879714ec56140b187021464058433f82960e8425043138f9a264c177cc690f9a13b428c8b5b1ef61cc44f182ef13d50b461998c528597000c70584ed059615245ad812188e211cc077860d02422702165c72f0e62315c360875d0e5638e41658933128614ec6718d4b12890b2e32d86a90d2633d4205853b19c6352c34f42c982923de2023c387017a1fc40238f8684ef11cc451412d8a2e105424f4057825a14dc54e400380ae000c46a421595ea277a001c0571456000c6658057042a145c1648277082a3cd2164c517082a084a13bc51b0a06145c0018415093e0e1c7c08da508de13b456b8d250232294c0a38c9b096a29ba10ac21500ae000c66589c6842b015c10a89268447134c31a847f027e13e41f0862d094d085600180570a7613b42a28f7b1e2a1cc453681490eba3db431e8a9d100238e4528412d882a2a7203ec9a7158624e202cca0f15ea255a02bc0030a32015c03e847100b2093410a8f7f11be22cc04587cd0eb61d944438c570dda04b43248898842b016402b8003042a28d4482872b19961d944cf86ed16b5085602b8059049a159c03e847308e214640018ccb05921cac3b286ed0eb6315c2ee8ccb08e611c428c8215025a088c2798bf4842b27045ad8922825b14ec1d181d903ae151406a81490429016609680570a32000c13b8a35120a332c4cf84ed16b60164398875d1c72352c508427780fa11cc23880570a32000c665827705932a5449889d109da0e8c1e58f7b19ca29d213bcccb08e609dc78689fd11fa264c27683a3059509de2398277138223dc49e8f930dc2123c2798c731a720524318863d1362) (q (ReplayFast.packedGroup 6 0x39ec08c813101d60a1c46241318726285c31582a505da0b62075c3b7036e03aa066c047000603345508539077214fc3418cad146a14641cd86af131503360238519026214e427185450e5e1cc439c8c570dee3d6c0a2838b0e020ee429f8683195a03344cf895b142e0bb41528456828b146429c84e30a8a1cc43978c571eb61b0421e8d6f019a0742098c003008e039e46c8e0b049103361cd85d081630e2c58940798736032a033c98500da272a02bc60d0c2635f2023c0470006019c02b813109c601e42fa8519026214e40b740798a3214e427185450e621b0407389f480af146403380b1099a015c03c80b1054a050c1fb8ba2816301e40338057008e146400180b10a72138c2a2872f0e62315c3608f4503aa2c1c57e8b0d068a03543b980cd01cf2b244bb40cd854a0e3c4a381c10386046404e862b024a0b6438c8102816325d44db89f30a760eb203cc067008e000c03c84e30a3214e42a287310eba27d429f86830a321cac656824680f326dc4f980b1150d019e02b804700ce2b5c03c84e30a72000c06685190a8a1cc436085a0819b06dc1c183ab1b621d4c6a78e9f01be352c67b87a1194a025c0a240798006332c46c406780ae011c0338bc115ae146427185390a8a1cc43ae80790a32138c29c85450e621d7436086a3019901e603c831313a103364a782ef1419019e02b80471782000c56b80cc80af011c001806700ae039c09885f50a3214e4271816f8a8a1cc43ae8f1304f104c678988d881cf011c033805713721464023806700ae039c29c84e30a8a04c439986bb1c7a04640ca81868263039c023806700ae14fc556845a81cf011c033805700062a12058c53b0e561d9437682ae80af1924001805711b2160c28c853909c61514398875d0115015e1c3858300ae02c42c185190a72138c2a287310eba09b40028a1108a628d2058cd110c1a03bc1478e1f0859015e001869909da14642a287310eba015c5504067808e14640018067150a14e427185450e621b043ba897680cf011c3a38519000602c427185390a8a1cc43ae86c100ce0b2c57a840b0d2502c63a380cc80f324cc395893e80cf1d74360817f1c72258a023c0e7008e019c4668079076e06dc00180b101d70904075817703b902c600184ed00f20edc0318a850a3214e42a287330d760d04530814f0632064c0c8806f023204c203cc0031c16116c542406795ae000c03380b11ade000c03380790161044e18c82e70226064a03cc06300f105162b78c168263089411d82d680f30eac0988e9f00f104c61c5823b1b2a345c2df411384523c5a058c51911b2138c26c40679996382c001817d0a32019c27185390a8a1ccc35d83ab071605144d8814f01620f0c18581930ce608845c640b180ce146427185390a8a05144d8814f00061ccc35d853f022626c40be83190162064c23882211ba22e2a089c17d0616064c5c0806f0e8a140423f8dd081630c640c98b93172208e42128b9480cf332c0018bc10162272a023c0e70a32000c02380670722044c2718f0d11823dec1ed889282270f3c033c51903162a140b7853909c609041da85450e621b043ae81311ef61e040db80eb03ba0a2c22580670226321a0c5c8d91106332445b416f950a146429c84e30a8a1cc436081310e5e1b7c523814f0c6639ac156839f12a904c651b8e6b12cd011e0738131031605bc0238d6f09c6146426c416f831611d43a38db10a3214e427185450e621b043978c5702de2c1c7bd8afd068a035413f809d038625b20c5c003080904c607380030316160c0988f0d0a321924166418b8006039c098818b08e90b3627185390a8a1cc43ae82f28317000c0988145199605ba0bfca5b1cd6262a0b7c51909c614e42a287310d8210f20a2c51909c600140b7413191b23c346f080b11996272a058c53b0161039e29f817f02620a1c57783e7050e0b4421180e7084e1a0a098c17f15ae062c0bf82a5071614640018a850a72138c2a287310262220c457800511262c4c1768d4f0486115c0b888cf028a0b32098c1310c5611640924131871614fc22d8b1305da090c152813105b22aa4312862d07c1115e3ae86c11a450c2600289b88263051409881710be50bb61c58b1304860ec415281b71b1a07ec0fc825302e2305c18481dc848f288c00289ba83332e6c16f81248317352c0bfc5190006091c0bf8199031623320ccc4570056236406a853909c61514397873118ae1d7457e8d6f0b0606620bfc2470a32000c17684050a72138c2a287310d82128428c84e30a72151439886c10e5e315c0bf80d501d62bf43c0417f8d820934237817f12bd0bb612383851c160f9c3a58d7b05da35f2202ce0b11b1091e123819506160ec464242478a32000c1238405150a3c344578005031e224a22dc519137200145104405880a1464324800308b6138c29c85450e621d746f082f383320014179445b91b2101605e8f80848f14640018247080a14e427185450e621b0422d84750943220c57a88b688eb1d1c28c853909c6151439886c1117a39ac229888888df39ac4bb445b848e138c28c85390a8a1cc43ae873319961a54360845b089509f613e82be88b7116c30c86270c42194c31882be88b70e4c297866d08b317a42f182df04fa0b3a225c5190b7a2bd4523440591b2332c5424247848e146429c84e30a8a) (ReplayFast.packedGroup 6 0x8544bf406f806a2f0402388d500b3016456b803480b3011c0018a9700b20c740a7849f00aa1ccc34a86bb0e5e1b7c27181930c663c5c11482e680b3011c015849f00b2000c01a8a9700de0154398875d0d82138c29c8a6f14be25a477b832f09d612e43bd80eb13d101be02a872f18ae138c29c81d100de0dd40c483f080b3332c24f8003008e00ac02c80550e661a5435d872f0dbe138c0b780790c66044a03cc49f00aa1cc43ae86c114de26bc4b48693000a1aa42ec8a15013a325c12b89e880b329ac2768f7b02ed00d602c8003006a01f446c81bd0056011c03c896d14a20a841108a8080f32364233867d02fa04b202cc047006a016400188d9005614e411a807914760cc4529407982e20a84110405980fa1924001803511b200ac02384e300f2016456e817080fb00ac023800300fa062c3a38047006a000c46c849f00aa1cc436082c2806b00d406585f50329062e223818b0a72138c0e78a3b12c2290c0eac39909d5073e29c81cf05420754110c3990e0a0fa437741d5958625ca0c5c1d512fd032e01a807d0b06011c0158003088e062c271816f019628ec4d3818f82fe14147bd40cb831e062411980cb135e1bbc15083e8831f26d456e8a5e831729ac4e28a4f14fe052c29d836f00c101f60158003008e01f2096c16f171101f60c5853909c601f4096818f1936073e5618968825b28ec0968960831f047456e89688317073c4bf41758c661d4201acf13006905be0a7814d135d01e651d89a70eae294a037c175136900d601a802b000605f4023816f0a72138c02c814d00f201bc11a40798a7208cc1ce85d114a501be29881bd15b236942b38119170a102c64d896c806b00ac0238003093e00d427180550e621b041488f7b052500d654c8a6b12fe27140378a4e805700d456b8035005617d40c78047000614fc11088d9046a062c39c86f7155a08ec5298079145908ee29c84530ba20e6c50742359486114c54142218056019c01a418f8056192401a402b806a2b5c015418b87ae0152015c003008e00ac54b818b150105163108627059d00ae0158583006900ae01a8047000600ac0b781450006011c01a816f0056063c02a402b82de0f5c02a87310eba1cbc62b8059160e001457e834501aa088446b865f08a6102c0158a0e84432a7432f84531e1a102a0b7ca99138a155c52741458a363cd4798823314a501660b789a6806b011c001814500b208844c0851d152e14e411a837307e20e6c1528a2b19ba00d211aca81071e2c4c33e8585066623ec2ea863b04a608ac16285951b2508860a28059032b011c0018747130214740ea80550e621b040ca41d58a3a29fc527832f165e39ac08e84ed07361b0c51486bb0e2501660a2804700b2157c4c080470006085442d818f8e5e315c0ea4059828a011c001805912fe24e44b0823312e611244b0823312e619f40028cad12ad016602380030a3a016410a80550e5e1cc462b86c115ea063a10aca7f00da271202cc51d028a011c001867d039e015439886c1052200146568058839f271429d8ac3149d05160238981093e000c0238a9700aa073c0a28a9d0e621d743608693042a1dec5014215854a0bb41c58456828b127c0018047028a2a5c02a87310d822bd4529875d14863bdc2f781cf0a720fc41cd877b00b235bc10a41cf893e000c0238145152e01543978c5703a20e0429f8aad039d07564e38f5b150107464e48f5b1505073e02a872f18ae14e40e789b505fa0fc20e7cf5b000a28720c7ca431eb60a420a2c49f008e000c0c780550e620514152833313020e0c1924145893e000c023818f00aa1cc4360849f028a065657a8a50831f236454c897f02ee14ec5618a4f07060ccc15281ce8317271c1198a50830f14bc75f417f874218cc5254177999627120b8c45314dd05be22989c8828b260c229896082630c8464c40e7823a374a037c53b067d019e25b873d01be08d4344821706b202dc0a381710e29015e36b825a80ab14e4560404780ce01542fa804707720154789853f00ae1a0c6568b1c80af011c02a85190006019c78988d909c614e42a287390dee1cbc36f81bd1ade051414d818f0e7e286202ac067008e1464001805500ae01bc29c84e30a8a1cbc62b8f5b019b0a744c9406f8a3213b419789cb0a760e743ed8371140d015e1ca81b50a32039c29c84e30a8a1cbc62b8f5b04ca09041da80570e950156033804700aa146427185390a8a1cbc62b8f5b0e621d741dc853f0d0632b4037839b0ba2274202ac0470772000c29f80550d0632b42ef8a0680ab2364705864f154201544e5406f95ae1852033c06700de011c28c8003129e261429c84e30a8a1cbc62b8f5b053224f40f0895a80cf011c037800300ce14e442d87310d822b24066813103c2275a098c06710b61cc43608ac900da264a066c3730199019e1b988d900ce03b40ee8131140e2b2436186c10d761a543788e7b145e35f4318814901ba29c4197865506020bdc0c985b91d4d04c614c8a06819b1464160406f808e000c066806f0a32138c29c85450e5e315c7ad87390dee1cc4360816f1ade0a6c0e8813112b505be28c893d06e60fc444c8e0b0b9101be28c88d91c16261406e8a2f00ce0dcc197839b01da31d41dd874903ba0274379847102921aec0c9806f020d05161cc8599197104c60db8373184a))) (q (ReplayFast.packedGroup 6 0x146c28e893e849b2c3c2a542218a3616aa0c7c1f1031e0a6c542418f83e209340c78ad704420a6c0f88a8b12ee097c26e84ed09d2247c12e8a7a84bf0e0428d8829074614ec79b8e850a8a035439886c101d6060c1a1802a84bb0fb423f8081085d093604189cb010607c40c78ad70a7e088434189b9073624f44e8851d19ca26c418b80fb02e6132c63a86f10dea186436086ed1d4a04640ab809d0bb2152422289c70a5a28e2125c119195d08860c78021051e000a10fc5c1137107c60088a1083c7215c0408119059206b201bc119006d07461c582c51695006635281908023004469f8083002200644cf853b0a36060c50087fb1442256c1ce837507c6315c2a581d901d61b0436386f10e621d9c1e9856a81d7014407581c0831f0f5458e4019802234fc00c403786720e0c0eb81d9029203540d2819100ea01ec1b2843903e10036018800c8033020c0088037003228d40088e43144228bc4ad81d11572285a0a1c2211735024e0aa817e803326644d0899d09c2390c49a8aa50e721bdc00c8ab9132d00de51a80210021006607d8e431269004650880830022241400c806f133e327401b8b5b0e6213b428d8f7b0706050a01bcbc11469006600c803701260e0c4cf890509da28d428d8b5b1ef61cc40a1ca17054a0ccc55e895a812700dc482899f09da050c63888d900b2285c16a86190126146c51a40938a7615145838731068a1d7432e8a3480b30534276818e806f14cc31583cc8023020c01b801101260164482409397c628844cf890500da256a008c011003300ac48240118a660aac09285d90bc200b45f18011120a267c036894106e23674147895880230e3c4cc88ff12aa13b428e8f7b142630540498ca50496042408180110032121404440378a7e020c58e83d5071600fc12683130d060b2c577886d005610fc5ed81e3175e3cb40a68b8902fa0a94267847104ba00dc1b58bbf05e2087a12ec25f04ba1152189ce2b005621b2180c6c10e623daa041cf130105076e4f18a510e56296a082c68b168a02fc1ab80670af604bc0ed8e8f0209020e04188bc85df10d4346421d843a19441124083876e25ec04140978ea60edc6528097189a305a041c083076e320c17788cc81073c4c04141158a5a1b043ae8ea50d5231843498119013a18642ec84510a1e045217fc633063618143728654823706dc1a74083810621e46a5811b00561d4c6a781b719ee0d3a08dcf730055045629684ae81a7046c493408385de2c7401f80830056247a041c1b70a7e045434180d30596181c248808285e7138453c4227873e089a00bc477002e31ca177cf1305ad0bae14c894e85bf121422642dd85322832072cc651c4602dc05580e485af0a6c45942d38a3614744b242cf89c2236208ac4350a660e3c0db81250e422ca424885e1076e0b3c08a42cd8b3a2362165c53f15e614045fc42c582661cc2161c61f0ca61d343a7871b0eba3ad211dce4b026e08ea160c5230cb20d2c63b8e2918e9067e03d819f0cd1026e2bd809a83bf02e464941c983922a220eec08115a1039616e850903be07741af80e509760bac08b400180021a82149c0c10bda0a4a155c0c10bda28e20c8c201034904ae155812b0e2901f608e819100fa00d209cc13917922a22157cd330ca2040a156c435156901de0408076852714cc51c427d86660a9460585bf1602169c41f41318a0e1d4a03ec07d0d6d02661b88ec90dde1bc437986df0db61aec04c87290c8604c2134c1250c562ca4134827c852311ec1364237852217842f3843b07be188c11b42918a663d5458a859f0c521824201428f8a6610d423d827905171c3c13fc0e9015e113a13cc533086a11ec2fb870f07ea02bc675426d965214cc6b287ab0c0e142c1f0811106ce124212dc0ef04b509a62f085e704a50996197881284b7183465141599b3a0d1c6fb40ed82b201ec076424986be0d94154862e848f08b40d3424584823382012c2410049090e074802884771a940d2423581de057e23f849a82b325ec57f836102b2057c16e82031a5903b657f80ed02b2057c1018102805f315c01781d883df0e4c120826918fe0ed46f881fb03de182430186610a1a0bfa115c207176d088615283930c76094c11582d2842b09142eb407789fe06ba012c025076601da105c075005104e609c8e0b03930a6c519405b88fe016a0a2c3b10726051433b86070c020be20a2c1450c0e180433783930a5e07220a2c3b1072619e416f852f0cda35b40a24139853a282a094c129027200a208fc4f5091e047a0f6c2851c8d07a61218d2c83cf13d46c741d1862e0d22006c00d0245073e0f381e90dcd065e0fc8028832b080c386810c8317118c60b41898efa247a0bbc38f07b9013e027846a82e33b8c2b5412d87021f5a073c92f01ce023c073812d123e23f42fd8299120905be21985a9085d04b6073867b03da172c0cb40e7925e249c07387c30ace24c433f820b11f9044e0be8b6881d7043c20f40e7923e21e4073829d11f9039e705829b1209032e78988f680f318f401d403581ce2bd2015c03515ae011c4c0802b000601bc023807911b2216c39c86f70956232a015c04700f200ac461407d8a0a1a6a03ccf1300de00ac023800300f2138c0b7807d0196063c49c40cb89c6147442d8f7b0e72106c4da407d94be25a403689ae80f3) (q (ReplayFast.packedGroup 6 0x3cdc06b872f0e62055462b86c103aa0a644b381331ec2028c02841d580b2280455c89450562008401b80110746147479b815513d5027e270828e8043027c0f0802100b2280449e4021804208dc153402183c2027c15380591572008414e89911e3e2634270853903a90a9e04f81e1054d0aa64998e33131d08664b7817f130d073e3ad876518ae1a5c0e741ed8d8203aa0abca8702fe298a04fc05902ae027c50081ed15720a744a782851e760e7429d82b100b204f40c182190a8a137425686190552197416782d10eb50aa67b58a0884331ce437b832d1e91055e04f829d013e0ac402c8a0105523cec1ce81ed0a76060c1428a0d0556055c10c854b09ba0b3c15f8f6b12990afe1ce853b01d60f8a154c09f03da0164500813d0c5612b426e829d043314ec0ab85450a3a251410c894c82af1ce437b894f02470cb467d409f80b2388404f8ab90b45027e0f680591402388429d82bf021e147404f82c90a8e1514165847109ba1f342268f6b14fd043e4b3817f12e9027e02c8e210c5607b415f8a010a7604f404f81570a89027e3978c57013e259c5868974813f1cc4360872f18ae14ec158805903060df40e181c10146027c154805183b2075c028810f02461ab4332880f02aa208a168c0eb10710b3e02c813d0d8e1d9c58f8f32839f075c075cc570cb206cc0ec81cf01d50b2e7b58a8685931cbc62b8a61161a2a12162ca8702aa298a15fc9e702fe27ca155cc570dde3cec1f1895101f627b20f6c0591c42008429f868309ea04f4256862d0c4a07b2154c3a114c10a9e02c8e2113710a3e29d85450e6206cc32c83810f320a3a142c51b0a3a254213fc14111b108e66308f65126508de1dc85a284332c34366871f155d078e0aa806082530a943488129024306ec09040d3833a353a02cc0d30562011c70582b1008e034c0f1805907ce0a1a02cc0c701a60f5402c823703c62b5c11c8f6b0e5e1ce462b86f70556086458689148433158c47741e38562011c65680d30432034c158804705a21a12063c0d30562011c015853f03c60a1c16880c715dd078e15880470a7e078c556823781a60ac4342804683c7078c06941bf8b3a0a9a0d2c53904b62362099c967034a279a069c13315ae084c270802b0472084c29c85450e621b04069416f82de10cc2df858f0b1a2c2a0c3c51d1cb206fa099c1330562096c023413382660ac4656804682670ac4023853f02660b3c11b827f0d0504ce29f82850d060e3c59482b1008e0ffc29f82850d060e3c59482b1008e0ed41a0818706ca336c09942858562011c1428d4b05522b946be84910ad218fc2da840c8553352c5e082850562011c29f8501086a35f423b8d0d0ade33542f842858562011c29f82370d060ac4023827f98a60ed42ce860d1afa0da441a828c84d330f42c342398a3a146447242138056000c49541d18ede2d5a0d2c37d0a3a0702099c36505520a1414640dd84820e2c55d405985620784023c059008e037401b855f15ae04cc7b58333054a0e0c3988931157a23a2099c51b0a3a23aa02cc059008e037401b81f101062f04099821311ee0e8c56b81a502aa2f4a099c04701ba00dc0f88083193a04cc1d181a502ff2c340aa8c570e5e37147b585050a8205fa0d2c791122e238c270851b051d04ce64e825f11f223847b58115822a1cc202cc047006e020c56b88f700b2315c3978f751ed50166586887080ab14b421a827e808f00dc06e81f10106138c1c18055074605340028505149618c402c83a5054a0ccc02385970472380a02cc055000a147428d8bc115ae01644b740558266146c02a81a5054a0e0c3988333157a00ac3ae81d1161224f211cc625057d074649e82a50a3634a430c8f651325069628d80550e661a5435d84e31362053c18e86330313064c11c8654822b11ec08a41339782274206ec0370a7212cc0f88083031209a4099891f07362b5c474893101ba0742099c2c5034a04cc002806d0a36262a099c39b04be015449e813313a10b160d2841906110aae4788b0d121d09a60f882690536247a134c18903c738ac01541a598a200aa0c4c03703e2020c0d2818915ae078c110c51b05ba10620f1c005043d069656b803703e206940f1838f031209a401541e38312001428e82eb00b2259a0d2c083043e07c2023c119074614e42598005029a14143fc8a4b061618c45cd8d2b198d00de0f88083031e057401b8d3f008e2f044e582ab054e08841ea80c1074606941628e8501aa38520d2c2a711ce10d423d84ed1d0a3cdc7bd80d5029225ac23588010cde17fa01bc18f02ba00dc69f8047887e011c4954037810607c40c7815d1396069454b8339074614ec153841711b208845038985154200dc2a284dd03c613a454741a58106063c0ae81a513950a9e64e88d8834b0aac0d28417140e0a9c162c8d909ba2bcc242844d09da24b2153c8d90a3a14ec108c5450e621b047b0809d08f633ba0d2c8d9193a2612045c03f0116322c2d040af8216042403a80ae82bb063c69f8210806f1cc4360872f18ae0df47b081c1013a00da05bc2a7026a388c05580b7028e057403a81a48423063c001848f0b3a005c59882110fd5082e03d820a851711ec21a852d05160d0a155c02b12490a3e1c0853b1d0a3cdc2a28ca101d504ce1c583750e621ce4591813283a313ac18581d084bf) (ReplayFast.packedGroup 6 0x4dc03b81a70616007a095c01502a102ae09b84f5091e072c69881a9034e0d640558075033d005600a83eb000100561b8800100fe003409b81530a32043c00a88d9139614ec1ce812b14ae0c8c03087db0292137426b8f46802b043c0a98001001a005428c8371073a14e409b812b14b6059e29c81a482570e74395812b0eca13743768b4a802b043c0a980f100fe14fc2b386830029054e078807f001a043c0a981d51389054e087837101e2000403f853903c60bf4108815302ea08040b38c1d11ad059e04b813706e234c4352814700ea08ec0d3830b09ba1f6c14c816684230a644cd4201983a29ba0f1c10f0b45075635a8a98832313841ce819083830ec434e41a589c233c2095c72b0bba1d6c2658c570616093200ac015180503c6078812b1199056e19382b882a301fc4c9413388e209b2095c001036a1674095853b01e2000403f800d11b2054409988d909c204dc1ce853b0a6a06d429f85450a921414238817f1aee056c45f88c71ede0ec4377869d18ae1c6c31881d9097a03541f28cc282b706d42488435072a2d0416d8b2905d105461ce800d0e721bdc7b788bc826713845a5412b81e2035a087cc4f000103c6727800081d717145d340d3948a05fc51b400181d6034c00080d500fe043c46680ef137214ec51083a303b21b2c36080f0821f034c00080511199015623d805481eb114c46c40eb92ee034e0698f8481af01fc44c40d38002035406980ef0a760e740ec8c570dde035c7b7800d13c5035e1ce82991ede07c2069c00100fe03bc069409782b604aa028c47b0a5a0142000c0970002233204bc001053a22a2018c00d117900be60e89fe803f05240304001805e025c29d800112ee27d4540851d15921b0439885450a8e13740994001800200bc23d843505161eac2348d650c0e007c1794001887e03d404b802f01d6043c29d851d0a8a1cc4360800d0fba276c4e986e91ed20e8c0188e851e6e035c000410f812e14ec075851d0421007e21a847b0a5a020427f82ef003e15fc64840f5812e14ec01780eb0a3a03d426e89f5021e2a0456486c10e62151c099c47314f609742708a84821f13841a18a8481eb03ac28e80970a7600bc2a287310d82096c078c9f515922a02075c02f12ed028e1ae849107c2179c156409780fe26e4017c00d012e1374078853b005e028c28e80eb13c603d450184e1140e3b4412e89eb13fa1c1423988a681eb13841458a0681d7025c078802f01460e7407584e101ea0a645158a2f158e3b441868a1681d713841a185de805f03c41ce853b012e0034139825b01f20dcc07589e30fca280c2708a071da227ac186870500c2317c3778151014a00ba075c39d09ba138407a80eb09d2043c7688133152d043e538825d14d103ae1ce81b309ba0c3438280eb158e1bc454e8a970d82312408c870a81f30a744a740f180fe033204bc1a5012e147428c8980812f03c41ce853b0a8a1cc439c86c10dee025c7b7800d021e278a04bc09701f103c603f800d135203c44c989c715921b0437887310e0a2a944d88ed1139506be27a825c834b096c0d781a5073a14ec2a287390dfe03d20d7c51d0145069612d807f01a503ae1b982a101d5064629d8cf082eb0c340f14153853207c2098c39d0e0503e6006896281b71bbc3788c570d82152c0ec81c101b6070a07ac00d053a278a078c07f1279034e10f899e819f06944ce4097873a14ec1b78cf080930124667825480ff0034789809701ea38cc31b80cf01a601fc7bf80f080ff04ec03f40f19e26025c07a8e330c6e2b3446c853f001a033c3a980d301e213845f440d381ea3c4c04b81310a7e13fc2458f7f01a503d678981e1163903c607a80f1045a122c03fc07f095a365c02440d38ace21845f64097876e06dc006852d02a604c439d80f91aee124431b8097050604ec56a836b077e034c25681af0b2600f471340d382a606dc24880f915aa0edc006873b0a5a35dc141809706d60efc0318753159a034c27f8175182e33542e3822482eb14b4006845d07c238142c6821c82a73c4c07c8b1c82670c8c563410f95922942075c30d05810366270831102e9028e175895a80a30154010c1b9092635da006c05101b20ac40108083001a004414c89b90562008401b80830146003412f8f6b0e621d7402c813d09660e0c19c8133054a0e9416a8619047203ac03b8191021e270a099c2b10042020c006893d01b20df40d882b100b20ce41c18021006e020c051800d04be3dac3988011047e274432c8abd044e26c2075c2b10042020c006889881b3003415880210106264a051c2b1001a008404180111782087a006c2b1004200dc270800c80a3280402c400d80b2280400680a300a20ac401082210021003602c8a010562008401b85390a8a1cc4360801107463cdc0a9872f1d0a036406b80a300a201640c18133053225dc4fb80eb1eae3d84417800c82670e8c15880590306253c4fb80eb0382070c3f6800c81470ac4010803709c20ac402c8e3300a2008401b84b30146146c28e8c0f0431043e100830504fa0952051c2b100b20ce41c1802100220e8c09e8f37029206441af83c080a30ac401080370146138402840a3856201645008bc115720084008803709661474087829902fe2512028c2b100b228045e08ab9004200441d180370a7212cc0c18e850a8a)))) (q (q (ReplayFast.packedGroup 6 0xc8c0b386f500c21f6c79186ed0292137406a854708e22a3c3d58e7f07e6123c0888efc81b70de429d851d0fee286c1ce80db0e8503860f686f081b3004478989c08023000470580110756320c3a3806f0a3a060c27480d901c207c41d1812681c301bc00880010756036428e84e90a761514398875d0d820e141e087470c8a1ba463d809d146a0e8c74280d5020632cc0d183fb01d5036600083ab1906036400789a881b300043a3864501c2036403784e90e8e03ec30f8c7b0ec21a5408740fb93a22d4455040d980021d1c32284e9107a03644e88d4f0b76052417f40e181c2267c5a88a2e81c328d406c8a16802301bc28e818309d20384158818f002204a407d83a3051e0a6c545412980de13a428e800101f605fc1d18f3702920a6c06b8a6081f70004158800f053626e2070c4e900de060c78980e101f604a4523806f0a3a13a429d85450e621d7463d8a8a8253147429d85450e721bdc1b98e7d073a0c8c093c28f14b503ee4dc89d10b92031c4d440e189d201bc07f80e101f6291c03784e901fe038407d806f0a3a13a429d85450e661a545108a61074605fc1888f37150a052424784f51a8e2bdc77e40fb8a3a14ec2a287390dee0dcc73e80fb15a5038607f8f1300de038439c86f7027d038627480010a9211cc07040ff828a0002075ccb30b8a09d45db40e18526271a06ec39b018f3dbc6338e3881870c8c79140ad89fe091a037c00100de0e14061800100de19144b680c7070a262c32c851b0756320c4b180ff0542036430f8e39130a1d6c3b08765159a1b74376893d1c2606cc29d83a103e61b9c11e828904ce030405c80ad13021dac2cd897c8187144c05e81c70186040c093801f0485031e0008de100dd01fe24b876a80df000465d897700de3c4c49e807f183a262a03fcf13127a01bc000807f0a320a4c4c0407f873a14ec1b7832302ce1f6c4c284e9035e25f2037c001018e0e744b1838b00de262c03f802517f605fc30c8dcd12d901be4b180010526260428c806f004a13840bf8f3712da052406bc33507620662063c001001e24f2037c06f000102ae0ee805b040501be1da806f1be207bc07085d90bd209240168c6a81170a9419a859704b101fe705800080ef0cd409440218a5a0082037c0b901b90126259815c808f060c03740378306031a015c2b1008d0096158803680230ac4008401f815a07a200bc183005500561b282fa801f00940414001801e22a400084ff001e003400a89e308a60974503401582d2003c5064001800205a40078e33002a005c03f800d132614ec00f8a0d13c627f4239812a803f003c00a8a02802f147428c894a802b007c13f80ab002e0054007800d009213fc23b844d141901264ee845313fd007e2968001001e00340988141002e27744fd8453082a27fa00bc141001e281c00a851d0a5a0004007800d09be1cc43ae84151b3e283200ac00f000238cc1dc807f001a0aa44a1853b01560a144a884531c7225343b286ed0a8a13a400b8948801f05a403b800d00fe007c024800f002a23640008e330116235200ac4e1002a03ac22988d6801f01dc024851d001e005c58c88d9013a0c047b040ab8a5a035a03bc169001a003c098801f009213fc12e8077002a1f342708aa080ef294454e8453152d01260008e33110e012432d800f09fe007c0008e33001a0204098856712c6260430f8e391b761d6c3b08ae90dbe1b74055898509c210dc622896d066e025c03b81ad0276129424e816504e200a2098c08109fe12140b74049800238cc0b4898a801f05a400681310a3a0df40078a95149a07d430f872708a61d8454786dd1da2384c534400f8b8a04c40b4800d0092003c0fa85bb174d003e6998d49001d012600f851d000214ec719800d14b613a42a287310d821d747b082570655003e0fe81ff0ca20d44024800f0aca2bc2098c169000238cc0068963131625f428d83270b76187c39384e91b21035e20a8000803f035c03f80011c6624f428e800d1352007c14b899e803f07d41bb874713a2187c39383270ec21b7400f82bd1362046419b815700ee04c20b4c7470001055e07782ae826327042e285bb182504ae6818546814f029c688410f864e195a078c11919d903ae44780151175029e1ad80a68157187c1bf81f5064e007c15c896d053e0cdc58140a781de36da00ac53b0a32029c2ba4001800200544fa402f87d62362000c001002a2332000c01501e2000429f80ab189e03ac2b38683005e300a075c4e107d629fa055c00107d6003403f80f1002a0004627810f1e6204dc69880ab0a8a1cc43ae872b137629240ab80970d4a051c03a81a709fe29f469985bb03ea03aa087cf31136a290c541853b0d8902ae29c853b136d00be2ee8a8a803f0ddc0fa8e12802b02ac00f812b0a76005428c810f02a6236401781310a8e09dc0b4889e805f0dbc28c839d0a760c34383802e82a70dbc0a8c5190321043e00f8015001a2272055c01501e2280a017c519073a14ec186870500c21bbc37a814918ae1bb40ec854701aa11c42bb8276803f04ac00a80f10002003408781510156146400681810a76054c37a86ed0a8e151423984dd003e00ba0a9c743015700340c0839d0a7627941f18c57026e34c42a58149015627840bf84e113b2199c04b830b028e01d411d415193be3074502401f8102) (q (ReplayFast.packedGroup 6 0x2364018801510e6224c000817f028a2302018c0310066005429f85d30c62376c019851b006213b471c87650dda15142ab8453008e06d400b80150b3a03740674033818e00c402380170066013401983b700620ca402380150a7e236434e8631002e14d40da8d77091a0edc010806d1b8a11c467580c50afa046c6c482628067005429f8aad0062011c019836f01920e6c3a48471002e14d405c80bf19d502e6018803311b208cc05c40c9946208cc4d040c7808e00c4638801680db14e42768017030614fc39787330e361aec34a84c10c9a194c0a4861904c612b40628b190a01011e0188047002e005429f845318d2155c2e9863100da031c1cb869c80db25d47b98936808f00c406480cb008e01b4145801680db261c0368f131399032e0648031002e00544bc8cc905162a1a064c04711b200c401983210306005c15880150a7e318c024c59d067a2b6a023c127006100ce00a8a8a8063036c018804718a20042018c04700620324065804901b60044060837b0a36005429f861f1c722e0c06383230da21d841cb834d0dba0ae40f9826b0d0617ac2f2840f11ea00cc48940499e260122065c011002a114c145891c808f011c01840c98062003c023c0f501b500c606d8931008e35bc0238261001e3dd4007803f11b200c41b7810f1469011e018836f001e00fc46c80470192036462880cb1e6903661b7825f0197150c06140c9807e23641b78167073a2742023c0470a323dd406488d6808f0dbc0b3810f073a2682018c015001e233a00ac04700fe00c40238d6f0062011c01f83851afa183407b87ff07ce00543a540318062032c0f0804681970364065812511bd032e0238ebd0195036633e83891b72011a065c0d901d6000c06588d881d7000407583d481b3011c07b80d9008e000407bc241070a20646be860d01ee1ffc1048cdb07b205e42f581c48173114c4e840ab801a000443740478e8e02ac0c180470056041c64e80b9010607c44b18047193a04a408a828b14a9045608a885a82530b4c4d580050516295a05cc107199604ac05c81290156011c0838c9d0516155c49d412b815631a405cc1290156011c0838c9d0172261c14580468173011c665818307960a2c05c412988a602ac6648047020e32744ae8ccb09c614e449f83a3000a05344fc85050d9a11ec010871f00aa12fc1f285f6824f33244c54107820e02ac0c1802b1179041e055810711be06d40238453037d04962ab8898820f02ac46f810398d2221a055c0ab1996036c01f88d9020602ac04184531261040e0558083001e2b3446c80eb88a6237a055c0eb015600ac06d890d10f200440608e1108a6167449540eb926202ae71980db01d602ac0f8800f01eb00fc07a40ab81d6003c06d80ab10fa0e8c007803f11b2114c43f851b02fe13844408e8501aa040a055c00f01b600fc46c81070156223c19c851b1ed6382439840ab801e02aa083c00f01b600fc46c83a308a6027e28d809e820704f419c83850756108404b810303f2126401481bb08bd040e1528165060e0c0c152859704a617e40f5821481d7003c46f40d381a631ea06dc001001a243400080d981b2114c109892b051621e206cc0011261034e6d9875a8197114c43d40b9939a31a447a40ab88a6226a054c0150529022e1258f6880ff096c008406f9c820042024c00f0092114c47c839d01d501264708c1d11d500460078017000624ac0078059002e2434229800f002e24c43a3800f002e004448f402580b22432008c00f0006005c495800f00b2004400b890d002e054c4934011801e005c065400f802208d4008808100de00040c180b903e2003c1d1801f004a19141d587470156057c641801301aa036403f80db14ad0096037851d001e034c0128f6b0e621b0405c81f10746138479b8e8501aa060c147804900020e2c008847f0a76020429f8107013a3c740c3811901521a0c04582c48153009427080a9000103ee1d88335028502a627f8145024a37440548b3c81a7003c05c81f101a600440d78a5481a70e8c008847f00de020428e8001030612cc2708f6b051e3a1439880d50d82041c04e8f1d01a6051452440db8a7614740ec86870d9611c43608d990219036628e84e102fe0a3c51f400f8172000400780d90756320c4d440d98172000400780fb137102e6008808100de147406d853b08fe02e41d1810d0206042a05cc47f0002007c03780810a3a03640938747021a02ac04e80b90dd201fc36086c70e621d9c7b58c7b14610366037808101b1049e00081af143e05fc2298a13028a288a06cc39d01b1036e008808100de147400080db070a19141d5874707820c2c665899f09fe27444d88c7b0c3e081c150839f0eb637ec36f81191bfe0b8206dcf130022036c789806f06f214744cf89b9021f0e6c0b340dd936e03744e6410381aa02740ec8d550dd103ae1bc851d02cd036e0d789ca81b30c8c5b340118002382c00840c38a760e74061401181b201bc00880db01d60eac64185c5149a00041d58385078219145128a69152a1bec30f8207003a33e41e48bba81d7060c08181f1021e1384075410f874614741478a94820729ec60e8a9481b700046f080d90022000406d80fb1482063c0bf814514b903ee14d81f081d7009452640db80de036400880db14f603641d1806f06f214ec008851d0e86) (ReplayFast.packedGroup 6 0x145205ac4ef1e9d02b60548087870636fa040c081073a008a040c5230702002c04086c10eba1aa432f809d04ae1764454892105ad020636586f1003e02a4040853d010d020667d830b003e02a404080879b562362040c39d03ae052405485250016007c291838109663d6c6d38879039e04f427e8c61035618642aa872d0ada021c610401f815219fc466801f0de2048a00fc0a90a4619fc4668b8300160e04360875d0d52197c12b88a90b6e382446c830b1b3a007a03dc75301be0edc118838503be15e203ac67b1b5d01b608c884280d305340a789b080b72b2c5538185159d00e62818dea806708fc1aa4019854a388c09a8ab1071a0062010c32f0061007e29e801a803b01a470580c3003a360c0198645001e37cc1de401d80d2008400f80c3006600741c2808100ea01ec1058d730336068c36a84930df900ce7868032803b007403480ed003e1714036858f0e1202f4019864500b613fc2568039015901b62e2847f00d2030c2df8cfd1ace0fbc68e8ad900660ef400740698672382c00040538b8a02d45ff4021818211ec086801f0042082a012c6310d91002e00589a91e2622f2005c05300d20092004c48f0a520d8c005811f0a2a173c00483df05f219c42d781e6804b22f43ac802480a701b406289e3004a22f402989631c5a299c52d87cd14a103163e18024800300040e440c3800204e205cc00101cd02d60008f8c8167000477c40ab80023ada054c00111b5028e0008aa2813f000454f409b8002273a048c001125d022e0008a0a81070004519407f80022a6a03bc00114e501be0008a9280a7000452c852b00a619ec6e788bc80a7000452c8dad148e014c45e406d800219fc52c406980d222f45238053000219ec52c40698002291c52c896306e601a4486832f1b3a39f452a86f10b6e19ec52d4069948e004445e4053800229642958ad914b60dd40298a3d00b224341978d9d0ad6295437884f10eba34840ed40599c9604dc61184fd0d4a04040d34053800229642958ad914b60dd465c86ef0de2315c3ae8b0d03b6173452a404d820622f2024c09101fa3b72023c32900f900fe02f83f8806f11842624033802200c60008a88805f08fc069401782aa315c36f8016805700044c4402580022962008c001002200946e58aa2804b00940158dcb1e2600041918c7b0ece1bdc67d89ce805700046e58988804b00046e58a5880370e74291837319f6018407086ee802300046f68138801b00bc001ce331f0a004400684b3036a0e440c686b30e96006c00140119c66004200bccdf1da60b8200ac6331dfd0046008865b155a0032008c001189e2372006ce330019003e0008eda801b32ec58e400581360412000c005001a016400083b51be2003c120860d076a3942007c38b066a048403b82a508421a440cb400381e6000a002c00100fe0052001cd7d0c1a02a2000c00101060014007802b135200040f88003000a003c0158011002e14ec1cd85d114b5005e007890c802300140268010800b001401b8015800222f2002c001000a020c44c4005800207c4001839b01560f54002801518a2237c04f8886802b02ac1ea80151ed614641eb401583e202ac1ea88bd004a0e6c3978c57161a237c462809f17f60cd41528afb110d001600080ab000a000400a851d1c5631444b140158bda0f5401f800103e2000c1cd88bd0056138479b81491b4e085407d4005800202ac1ea80050a3a14645288927110e2ae40bf81cc800b00040f880ab07aa14ec001839b1ed61cbc62b8b0d03ae052445e887901ae2312001c00103e2020c00a853f008e003c008802b1346242c1d184ed000600147428f7b148a035451b827918c5000e0088001002a146c0268a48800300cc7898033036e01240008017059a33244434001806600c400180690001000e0018001800221e2001c03100062364023836f009200cc7ba8167028a35bc029406998fa18841c98b29076e06dc0108589092a046c1f080b504c601a478d4049806617d40184033806200cc00b8049009b11ec010804d00aa028c6b24049806200cc037806d011600540c18329002e0ac449e8cc911b20f54024888a81170dbc29d839d1eea0fc2036c01500d901be019801500de224c29d8ac3002a25da037c031002a00cc036c01718a20b6c58e40338066003c008806d011601bc059828b11e902ce191836f006214ec1ce80c301aa0044007847b04f235943d588e70c0e147463a84eb0222027426e816b15e5022e019800f11ee00cc007806d00de138429c8323073a13ac474406f806601bc018406d802a00cc007891e809b008402a829080670134036803100660c8c6288001192a02cc71e836f072a21ac29d87430186018437a80d502921bb410b81331b8a152446c84dd1d463d42036c03300062364036800106de21ac0a8887680db00c400188d909c214e4019832306de01b444b85190fb60e640a2889080db000c46c836f073a05fc0b38519028a230a026c04d00062364019836f00623dd40b3839d073221ac07f8890809b00cc026803080933b64024404d86463dd402688d907aa123c000886b10d214ec3a1839d0de213ac36084dd011501367ba836f021e059c7b5839d0e6221ac43e888d0d8200040e18393048217b462a4003800600fc0004047802a2332019c015006600fc00088728067))) (q (q (ReplayFast.packedGroup 6 0xc41ce80190046002a008c0190016000c0048011074a07dc015801b0136017404183a30186018463d80910eb61d9432280971da2315c34b808b013e2b2458d803901aa11ec05740218a3e00e200dc73b012201d439d809103c2020c00c800b00620e6c0018009103e019c01540198032000c06180208033000c004801101220064015873b0136164404f853d00f200c4158832d003501e60618061181e0242008c01100620cdc04880758006030c03040118022000a01ac3b90381004603c809b00ea01f40488035002101f603c809b0012030c185837507723164631809e80eb01e404d800906ea030c1dc83350d0602446ce807480f3353c06183b905ee376a010c0a300c200c41ba86830042003404d8c5900eb339404f406180c2352c0054073837a0132030c0a3000631a4015806101063c3414b808a80db03c434140698cfe0e9c1e3835b00c20e9c07784811d1a355a030c3d100bb01a404680691afa37641d38ca90012352c17a802b00ba1944030826880d335f4337806905ea1fca034cd7d0cde029a030c65b0b8a15c421582df095a02ac036405d83a2333c039821b00b9016e059815a80af015c388884d083901660bd805a80af1c4402b841307fa2d4a02bcb4f081230d2026cad70055011e6658002807301fc01c8a811c36000a01cc003003f00e405c807f009a007c1b984f1152e3c4c023401f809a00e405c807f003e13c454b404d80fe120468d807e808f36744e3403b837a004201cc0031b9601fa002c01f0072024401d80b9090e001400a88f6807300e46e5802b0da6026a01cc01f1b9600e201dc01f11d1005601c80151b9623a200ac0390076002c191804700b200544b640478a5602e405f8e4c807739145f180b880730ee4015809101861a0c01a8ab101160a646568082806b030c1dc86830016009606180a306ea0e740d98e4f1e1a04dc725807f0156159c0458b79013a1cac18f876306a60acc02b401f8006003400f80c301361fd4051401f801a060c25983b9003e25b40be8069062a18cc012893d15ae002c19e8b9919aa128c4e886110c3e2e5a012c633062a056200fc00d0006007c6f4852b004a312c08c8265019900961b68d9d1bd2033200fc93d065e3d6c62b86ef003e15ac4c5401f876212a407c400d9e26000a004c0c30145000e00180a90012156446f40038152000c44c84fd09e221e446c800d0292053c3bb88c4801b02a427e88790006226400488df09e2183c466832f11b2137400688c5075e16b4443867b0cea05dc318800b00fa140c01a400d8012237c0018899001a17d4443400d815213f443c80031132002446f860f119a0cbc294867b196a33a445480990015002600188990ea60edc6a78149001a231400f88d5004a002c01c88d90c662b5c443851f0012233418b839906ea000c44c81b71d92110c3e68c5f18ee1bbc30e861b1152029405085db0dbe0b9c172829f054631ac0f288b280730024466831706ea02a476486f10b6e0182012c8d50a3e052400488cd000622640db80a90e4e1d6c29286df1c021ca446c8631091e062c28a401f8012233400688c5062e000c44c8d4f029202a400f800b0c3e34d4468802511b218cc27282c30a063dda012c0031132002432d80a91a9e0034462801f001634d42d988d10c3e149c466831709e2058c0428ac510f20cf459384ef056e30c200fc0250bb2007a012c00915ae221c466800d118a0c5c1cc8c76801b000c44c80091a9e052446680a902c2398443c88d9065e139c00686190c3e002c22088870a461a0408c802511521f3446a8d3511a2007c2ec8ef70ec21aec05a402585da39dc058401f88f202a2006c0031132353c0b0887900121d4c054800d110e16947c2400d801223341978003113206dc0de804d02e60e6c45982871f090026054867f015a002c30f800d10f20ca400188990c92221c08e8523001237ec4624009815a002c30f800d10f2000c44c8649110e04741d480a91df61b2417b83c5070a22a405d8008801b1b3c054400994ce2352001c02510f202a4367800311b223341ce802510f2007c054800d110e008c46f867b0011000e05488cd073a009443c801f0006221c011807511bd009600f807911be009446c814d0076233419080388077009446c814d0a7a007c0548dad0d92221c31884e7008d0096054803b119a00946d68886804b0204462814b074200ec466807911be007c0548523004a11f2040c03b119a02a433f8ce4807702a403c88df003e0c8404088c50c7a00ec0a480388103007c190807911be052c01cc61f007101e600f807901022334190839d01263c3c46c4093815213c42ac80a88103023c05440798232047471e888680c32b5c443401f801602a400f88791c62391446688870102002c31580c0803f030430c800b0152007c4438dad119a0cbc03c80390c56237a01cc3750ad6018401c86f080f302a40a4814b029a231403c88d8803f024c060800b015218ac6d5801f11bd024e06086190016236427380bd118a0c743198093015a1414466862b1eee237a05ec0bd0015020604088de8183002c06080ad11990306054800b018a030446f40c58a521f42060c00b01520dd404088871c8a21e46ce857311b102f605483b102ee237c05688cd06ea0cbc62c808111b2221c31e848f09e239cc0da852b1856) (ReplayFast.packedGroup 6 0x25401e80291a0a04bc0054007802e004400380e9004a005c2308009174215840138013005e01ac0278cf88027016405c4009800e0094288801b0011002e0128f3f189500260128511002a03a40718029003e007405c800b00920114004400b802e003c0054007800e005c007801901c603a40868043005204bc0684007801e005c07480190026038c0148423004a006c2e280068037124c5d0401981fa002a009c0130329003e0078019002e00462e28004801f004400780028023000c00c8025002e176401680110036042a008c0e90021006e010803e8033006c00c4031801a0062000c759000100be27b80008057149400040258a9e0002007c00f058d002e22a800a804713ec000402189e20002004c009165a08bc59b401b8002120400140199a36000200bc5530001001600c800517aa005c5f04005800a006c5e7401997ba2f4400c8bea802b019400a401f89fa000200ec1471a61001620880048037101c00240198802001200bc3fd000900562d48011806e0fe2005c04b007100260388004800f10c402b8005801629ec00080410002023c0028009002225f400a861715ea14845468329023a0064000800b000e0e8c2a88f0f1521005600d80010a4a005c45c4005802a21d400a80b9000a000200dcd4b0002386c33f8a69003200546d5811311b10066000801511e60024008897d0032270c30b80871349006644a8e1d00010026000867f0011005e2408e168013011c4e080010a4a156c00b80090d7e315c0008cad090223647888a248013000433f8008802f36ac00040098002002400ac6cf00a619fc00040118022002c53d40119b5a0002005c00b05362892007c00d001d002e14e800a801f38fc000400d89020002005c0031c1627f2004ca670171001e5138a7d00d2234a002c527090e385a000c01100ee0004048800d0136052c1d081b3000a001c18782a100160eac33e80a30cb20dec00486e704f608f476a80828013001c00080910016004403b80050cfa028c1bd861f001200ac18782a10db21d6c15d872700da0082004c0010016001400380090121002e0078004801304740088077061e0a8433e8de30145001e0058005000202440088077063a001c0008091002201dc0a4814b1df6026a003c0030022005404f800701360ea477d8d0b1b6205b4717808309760a5c045807b03f21be467c40078006002400a809f002e001c31880730056148c061801b0d821d7400c8ea50d52318432f8119013a18642ec801c8037123c00080910d7202d4353806e8033000c1d5807300560e0c004801100ee1d746fa8c8918c207ec04186fb0c823a541154017800600241c0804c800f004403b800101220e84001800915ae123c015801709ba13bc03782df00721f3404580070d96074c06a83ed0445001e001800915ae00ac291848f07560e0c360875d003204b46fa86a90cbe006c2868489000d005e00180090002024456b802b0a460e0c0618e190d02186408c80170d821d74354865f013a176400c801b05b2001c00eceb90155001e1d583831c2236340fd83df000d006e2ec809d002201dc1d081b30006002432c829f04de1a3c128808a8033000c00485230eba197c36086a9002201dc1d081b30cb22af414f868f04a2007a00bc0010122004403b86b90dc21d3c0c982e70452195200ac0010122004403b863309ce011c04d83a113f21b3435d86950311001600180c300020244008807700620c5473c801106820006001801100ee000400582a10012006c0158381036200640028659002a10a404d83b507420a3411e86e71d99005600a8083002e004403b80010016002400d802b070206c432c802e8003006c00c8005002a0c2c19c803100560024000829d0852022c04d838b02e1006e00c80051c663c340e5803101160d5c1ad828d0532020a00cc60d0106005400c866f0036002c19c800080370ac400a801106760a5c775808a80330064789801100ee020c00a80c30d06002419c800b0c3e0dec150839f0cb20c2c04d81b3003a022c0598032803319d41d58000802f00740454005802e030c00a80111b0637cc002809f077a120a002c0190062005c00880630136001403b401980221bec00bc011002a005c03b8db101360e8410280c30616006431880230672002c15082e30dc21b6c3ae801a8047030c556401b8012004403b800b05420dec30f8c7b00b6091401540199e86304425883b50cea334426d8683077e0a0419c8288802f36c404d8205013e005c00480150616004403b8633000a0b9c01886e106721d740058c7b1c6600aa00bc01100ee05240aa8af90135001618b8349000900560018009002a00ac29180170016006c0188375002201dc1cc8019197231dc63a86f104ae007e704808a8033006c0188011062e01da00ac0170016006c0188183037a02dc072809f002a026a00bc01b006200241ba8659002201dc1cc82a1061a007c0158f0d011600643ad87610dba0a6404183b51b62026c0d986e7047a093c00b86191a6e027a00fc031056200ea00dc01100ee0eac57581f7014600ac1c08c851906002c1508c7b0c3e1d8436e805a803300243958e4f003d0046001801900160044018801b0136030c01180910466027c31e80348047008c01580110036026c00c800b018600c434180248047002400d809b0022)) (q (ReplayFast.packedGroup 2 0x6e400d4001803e008c0008005000e0026006810b0212017c1074005804617140068004800f119400b800708da042c02f846b0212025401e8029041a003c00480d1001602e401781a1033a0fe408b88b10dfa15941ac82b48017005c0858109007a11b402f81830111002600b800708da042c02f846b0212) (ReplayFast.packedGroup 0 0xc01880030002003400285f700a20002002c0230002007c015800900aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24412 : (runProg 6 (evenMask 217) (s24412,get4 s24412 0) p24412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h56 h60 h64 h80 h98 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24412 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4416,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z932 u84 84),Z5475,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,(R (R Z7481 u16 16) u80 80),Z1821,Z1821⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z185,(R Z4756 u8 8),Z185,Z185⟩,⟨Z1187,(R (R Z5721 u56 56) u120 120),Z1187,Z1187⟩,(R u103 Z2065 103),Z3306⟩,⟨⟨Z392,Z4969,Z392,Z392⟩,⟨Z1406,Z6390,Z1406,Z1406⟩,(R Z2293 u124 124),Z3637⟩,⟨⟨Z563,(R (R Z5161 u56 56) u120 120),Z563,Z563⟩,⟨(R u29 Z1510 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2522,(R (R (R Z4035 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R (R Z5538 u56 56) u120 120),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1853,Z7546,Z1853,Z1853⟩,(R u106 Z2978 106)⟩,⟨⟨Z256,(R Z4802 u8 8),Z256,Z256⟩,⟨(R u29 Z1255 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u106 Z2175 106),Z3372⟩,⟨⟨(R Z482 u42 42),Z5015,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1425,Z6578,Z1425,Z1425⟩,(R u45 Z2338 45),Z3722⟩,⟨⟨Z606,Z5233,Z606,Z606⟩,⟨(R u29 Z1565 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2589 49),(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z5598,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z7799,Z1936,Z1936⟩,(R u60 Z3054 60)⟩,⟨⟨Z289,(R Z4838 u8 8),Z289,Z289⟩,⟨Z1336,Z6070,Z1336,Z1336⟩,Z2212,Z3452⟩,⟨⟨(R u106 Z503 106),Z5088,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6811,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,Z2446,Z3816⟩,⟨⟨(R Z694 u16 16),(R (R Z5273 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z7434 u16 16) u80 80) u98 98),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R (R Z2677 u84 84) u120 120),Z4195⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4696 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,(R (R Z5659 u56 56) u120 120),Z1138,Z1138⟩,(R u103 Z2016 103),Z3183⟩,⟨⟨Z329,Z4904,Z329,Z329⟩,⟨Z1381,(R (R Z6314 u16 16) u80 80),Z1381,Z1381⟩,(R u60 Z2248 60),Z3574⟩,⟨⟨Z544,Z5118,Z544,Z544⟩,⟨(R u93 Z1490 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2498 49),Z3876⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5437,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1736 u42 42),(R (R Z7455 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2768,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4451,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z953,Z5497,Z953,Z953⟩,⟨Z1825,(R (R Z7486 u16 16) u80 80),Z1825,Z1825⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z191 u84 84),(R Z4766 u8 8),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1193,(R (R Z5743 u56 56) u120 120),Z1193,Z1193⟩,Z2074,Z3319⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4979,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1412,Z6426,Z1412,Z1412⟩,(R u109 Z2314 109),Z3644⟩,⟨⟨Z569,(R (R Z5183 u56 56) u120 120),Z569,Z569⟩,⟨(R u93 Z1530 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2531 49),Z4052⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4537 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z999 20),Z5553,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1863,(R Z7622 u64 64),Z1863,Z1863⟩,Z2990⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4809 u8 8) u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),Z5974,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u106 (R Z2184 u98 98) 106),Z3384⟩,⟨⟨Z488,Z5027,Z488,Z488⟩,⟨(R u60 Z1429 60),Z6658,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2358 109),Z3739⟩,⟨⟨(R Z614 u80 80),(R (R Z5243 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z7407 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2604 113),Z4140⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4604,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1083 93),Z5606,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1946,(R u60 Z3062 60)⟩,⟨⟨Z293,(R Z4849 u8 8),Z293,Z293⟩,⟨Z1347,Z6146,Z1347,Z1347⟩,Z2223,Z3460⟩,⟨⟨Z512,Z5092,Z512,Z512⟩,⟨(R u29 Z1471 29),Z6833,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2460 u16 16) u64 64),Z3830⟩,⟨⟨(R Z719 u80 80),Z5283,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7438 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2681,Z4216⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4733 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),(R (R Z5668 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R (R u103 Z2025 103) u111 111),(R Z3207 u125 125)⟩,⟨⟨(R u103 Z333 103),(R (R Z4917 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1385,(R (R Z6330 u16 16) u80 80),Z1385,Z1385⟩,(R u60 Z2259 60),Z3591⟩,⟨⟨Z548,Z5129,Z548,Z548⟩,⟨(R u93 Z1496 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2508 113),Z3881⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5445,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1787 u39 39),(R (R Z7461 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2778,(R (R Z4355 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4471,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z983 u84 84),(R (R Z5517 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1830,Z7515,Z1830,Z1830⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z221 65),(R Z4772 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z5777,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 (R u106 Z2115 106) 109),Z3325⟩,⟨⟨(R u65 Z434 65),Z4992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),Z6518,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2324 109),Z3675⟩,⟨⟨(R Z588 u16 16),Z5216,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1534 93),Z7345,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2552 113),Z4073⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1003 20),Z5575,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1867 u98 98),Z7715,(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2999⟩,⟨⟨Z281,(R Z4817 u8 8),Z281,Z281⟩,⟨Z1307,Z6006,Z1307,Z1307⟩,(R u106 (R Z2188 u98 98) 106),Z3417⟩,⟨⟨(R u106 Z495 106),(R (R Z5052 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z6782 u16 16) u80 80),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u109 (R u106 Z2362 106) 109),Z3759⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5254 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7412 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2614 113),Z4155⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1105,(R (R Z5621 u56 56) u120 120),Z1105,Z1105⟩,Z1974,(R u60 Z3072 60)⟩,⟨⟨Z298,(R (R (R Z4864 u8 8) u56 56) u120 120),Z298,Z298⟩,⟨Z1354,Z6238,Z1354,Z1354⟩,Z2235,Z3495⟩,⟨⟨Z524,Z5100,Z524,Z524⟩,⟨(R u29 Z1476 29),Z6848,(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2475,Z3860⟩,⟨⟨Z724,(R (R Z5308 u56 56) u120 120),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7445 u16 16) u80 80) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2714 113),Z4232⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4739 u8 8),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1147 u88 88),(R (R Z5694 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2030,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z341 103),Z4926,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1392,Z6350,Z1392,Z1392⟩,(R u106 Z2269 106),Z3615⟩,⟨⟨Z555,Z5138,Z555,Z555⟩,⟨(R u29 Z1502 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2512 113),(R Z3984 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5455,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1800,Z1800⟩,(R Z2782 u120 120),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4498 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z5530,Z988,Z988⟩,⟨Z1834,Z7533,Z1834,Z1834⟩,Z2946⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1203 24),Z5805,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u106 Z2165 106),Z3339⟩,⟨⟨Z459,Z5002,Z459,Z459⟩,⟨(R u20 Z1421 20),(R Z6546 u98 98),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u45 Z2331 45),Z3691⟩,⟨⟨Z594,Z5224,Z594,Z594⟩,⟨(R u29 Z1554 29),Z7351,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2576 49),Z4088⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4568,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z5588,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u109 Z1906 109),(R Z7742 u98 98),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u127 Z3042 127)⟩,⟨⟨Z285,(R Z4828 u8 8),Z285,Z285⟩,⟨Z1329,Z6050,Z1329,Z1329⟩,Z2199,Z3433⟩,⟨⟨Z499,Z5064,Z499,Z499⟩,⟨Z1451,(R (R Z6791 u16 16) u80 80),Z1451,Z1451⟩,(R u45 Z2383 45),Z3764⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5264 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z7419 u16 16) u80 80),Z1606,Z1606⟩,Z2628,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4687,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z5643 u56 56) u120 120),Z1114,Z1114⟩,(R u103 Z2009 103),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z317,(R (R (R Z4890 u8 8) u56 56) u120 120),Z317,Z317⟩,⟨Z1358,(R (R Z6298 u16 16) u80 80),Z1358,Z1358⟩,(R Z2240 u111 111),Z3563⟩,⟨⟨Z539,Z5109,Z539,Z539⟩,⟨(R u93 Z1485 93),(R (R (R Z6936 u16 16) u80 80) u98 98),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2484 u80 80) u111 111),Z3868⟩,⟨⟨(R Z748 u16 16),Z5431,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7451 u16 16) u80 80) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734,Z4247⟩⟩,⟨⟨⟨Z176,(R (R (R Z4747 u8 8) u56 56) u120 120),Z176,Z176⟩,⟨(R u24 Z1158 24),Z5711,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u103 Z2058 103),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z346 103),Z4935,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1400,Z6374,Z1400,Z1400⟩,Z2277,Z3620⟩,⟨⟨Z559,Z5146,Z559,Z559⟩,⟨(R u29 Z1506 29),(R Z7286 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2516 113),(R Z4027 u8 8)⟩,⟨⟨Z926,Z5464,Z926,Z926⟩,⟨Z1815,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1815,Z1815⟩,Z2787,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4423,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z933 u84 84),(R (R Z5477 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1822,Z1822⟩,(R u127 Z2828 127)⟩,⟨⟨(R Z188 u84 84),(R Z4757 u8 8),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1190,Z5723,Z1190,Z1190⟩,Z2067,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4970,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1407,Z6394,Z1407,Z1407⟩,(R u45 Z2297 45),Z3639⟩,⟨⟨Z565,Z5163,Z565,Z565⟩,⟨(R u93 Z1527 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2525 49),(R (R (R Z4036 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4529,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z5540,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1854,(R Z7556 u64 64),Z1854,Z1854⟩,Z2979⟩,⟨⟨Z264,(R Z4803 u8 8),Z264,Z264⟩,⟨(R u29 Z1266 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u106 Z2178 106),Z3373⟩,⟨⟨(R Z483 u42 42),(R (R Z5017 u56 56) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u60 Z1426 60),Z6606,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2339 45),Z3724⟩,⟨⟨Z611,Z5236,Z611,Z611⟩,⟨(R u29 Z1567 29),(R (R Z7403 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2591 49),Z4115⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4600,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z5599,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,(R Z7802 u64 64),Z1937,Z1937⟩,(R u60 Z3055 60)⟩,⟨⟨Z290,(R Z4840 u8 8),Z290,Z290⟩,⟨Z1344,Z6078,Z1344,Z1344⟩,Z2213,Z3454⟩,⟨⟨(R u106 Z504 106),Z5089,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6817 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R Z2457 u16 16),Z3818⟩,⟨⟨(R Z695 u16 16),Z5275,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1654 u88 88),(R (R Z7435 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2678 u84 84) u124 124),Z4200⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4703,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5661,Z1139,Z1139⟩,(R u103 Z2019 103),Z3202⟩,⟨⟨(R u103 Z330 103),Z4909,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1382,(R (R Z6318 u16 16) u80 80),Z1382,Z1382⟩,Z2249,Z3575⟩,⟨⟨Z545,(R (R Z5123 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1491 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2505 49),Z3877⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5439 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1737 u42 42),(R (R Z7458 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2769,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4455 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,(R (R Z5499 u56 56) u120 120),Z954,Z954⟩,⟨Z1826,Z7494,Z1826,Z1826⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z192 u84 84),(R Z4769 u8 8),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1195 u88 88),(R (R Z5748 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2082 u120 120),Z3320⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4980,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1413,(R Z6494 u98 98),Z1413,Z1413⟩,(R u109 Z2315 109),Z3645⟩,⟨⟨Z575,(R (R Z5188 u56 56) u120 120),Z575,Z575⟩,⟨(R u93 Z1531 93),Z7321,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2532 49),Z4055⟩⟩,⟨⟨⟨Z35,(R (R Z4539 u56 56) u120 120),Z35,Z35⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z5555 u56 56) u120 120),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1864,(R Z7688 u98 98),Z1864,Z1864⟩,(R u106 Z2991 106)⟩,⟨⟨Z275,(R Z4813 u8 8),Z275,Z275⟩,⟨(R u93 Z1292 93),Z5978,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u106 Z2185 106),Z3385⟩,⟨⟨(R u106 Z489 106),(R (R Z5043 u56 56) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u20 Z1430 20),(R (R Z6764 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u109 Z2359 109),Z3741⟩,⟨⟨Z615,Z5245,Z615,Z615⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7408 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2605 113),Z4144⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4607 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,Z5608,Z1091,Z1091⟩,Z1949,(R u60 Z3066 60)⟩,⟨⟨Z295,(R Z4850 u8 8),Z295,Z295⟩,⟨Z1348,(R (R Z6174 u16 16) u80 80),Z1348,Z1348⟩,Z2224,Z3462⟩,⟨⟨Z518,Z5093,Z518,Z518⟩,⟨(R u29 Z1472 29),(R Z6839 u98 98),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R (R Z2461 u16 16) u64 64),Z3854⟩,⟨⟨(R Z720 u80 80),(R (R Z5299 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7442 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2682 49),Z4219⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4734 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),Z5674,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R u103 Z2027 103) u111 111),(R Z3208 u125 125)⟩,⟨⟨Z334,Z4919,Z334,Z334⟩,⟨Z1388,(R (R Z6334 u16 16) u80 80),Z1388,Z1388⟩,Z2260,Z3593⟩,⟨⟨Z550,Z5132,Z550,Z550⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7080 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2509 113),(R Z3976 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5450 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z7462 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2779,(R (R Z4356 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4476,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u84 84),Z5521,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1831,Z7516,Z1831,Z1831⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z226 65),(R Z4773 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R (R Z5779 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 (R u106 Z2116 106) 109),Z3328⟩,⟨⟨(R u65 Z446 65),Z4996,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1418 20),(R Z6534 u98 98),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2326 109),Z3679⟩,⟨⟨(R Z590 u16 16),(R (R Z5218 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1535 93),Z7346,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2553 113),Z4075⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4548,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1005 20),(R (R Z5577 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1870 u98 98),(R Z7733 u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u60 Z3009 60)⟩,⟨⟨Z282,(R (R (R Z4822 u8 8) u56 56) u120 120),Z282,Z282⟩,⟨Z1315,Z6014,Z1315,Z1315⟩,Z2189,Z3422⟩,⟨⟨Z496,Z5058,Z496,Z496⟩,⟨Z1440,(R (R (R Z6783 u16 16) u80 80) u98 98),Z1440,Z1440⟩,(R u109 Z2363 109),Z3760⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5258,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z7415 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2615 113),Z4156⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1107 24),Z5623,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R Z1975 u98 98),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z299,(R Z4866 u8 8),Z299,Z299⟩,⟨Z1355,(R Z6254 u98 98),Z1355,Z1355⟩,(R Z2236 u111 111),Z3496⟩,⟨⟨Z525,Z5102,Z525,Z525⟩,⟨(R u29 Z1477 29),Z6850,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2478,Z3861⟩,⟨⟨(R Z745 u16 16),Z5420,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7446 u16 16) u80 80) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2719 113),Z4235⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4740 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1148,(R (R Z5698 u56 56) u120 120),Z1148,Z1148⟩,Z2041,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u103 Z342 103),Z4927,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,Z6358,Z1394,Z1394⟩,(R u106 Z2270 106),Z3616⟩,⟨⟨Z556,Z5139,Z556,Z556⟩,⟨(R u29 Z1503 29),(R (R Z7196 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2513 113),(R Z4007 u8 8)⟩,⟨⟨Z883,Z5458,Z883,Z883⟩,⟨(R u103 Z1808 103),(R (R Z7468 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2783 u120 120),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4499 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z990 20) 24),Z5532,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1835,Z7536,Z1835,Z1835⟩,(R u60 Z2947 60)⟩,⟨⟨Z244,(R Z4782 u8 8),Z244,Z244⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z5807 u56 56) u120 120),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,(R u106 Z2166 106),Z3341⟩,⟨⟨Z465,Z5003,Z465,Z465⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z6554 u98 98),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u45 Z2332 45),Z3716⟩,⟨⟨Z599,Z5226,Z599,Z599⟩,⟨(R u29 Z1555 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2578 49),Z4099⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4571,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1009 20),Z5589,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7753 u64 64) u98 98),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u127 Z3043 127)⟩,⟨⟨Z286,(R Z4829 u8 8),Z286,Z286⟩,⟨Z1330,Z6058,Z1330,Z1330⟩,Z2209,Z3434⟩,⟨⟨(R u106 Z500 106),Z5067,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u45 Z2386 45),Z3765⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5266,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7420 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u60 (R u20 Z2648 20) 60),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1120,(R (R Z5648 u56 56) u120 120),Z1120,Z1120⟩,(R u103 Z2010 103),Z3158⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z4894 u8 8) u56 56) u120 120),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1359,(R (R Z6306 u16 16) u80 80),Z1359,Z1359⟩,(R Z2241 u111 111),Z3564⟩,⟨⟨Z541,(R (R Z5111 u56 56) u120 120),Z541,Z541⟩,⟨(R u93 Z1486 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2485 u80 80) u111 111),Z3873⟩,⟨⟨(R Z771 u80 80),Z5432,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1733 u42 42),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2742,Z4248⟩⟩,⟨⟨⟨Z178,(R Z4749 u8 8),Z178,Z178⟩,⟨Z1160,(R (R Z5713 u56 56) u120 120),Z1160,Z1160⟩,(R u103 Z2060 103),(R u127 Z3293 127)⟩,⟨⟨Z347,Z4957,Z347,Z347⟩,⟨Z1401,Z6378,Z1401,Z1401⟩,(R u106 Z2279 106),Z3632⟩,⟨⟨Z560,Z5148,Z560,Z560⟩,⟨(R u29 Z1507 29),(R (R Z7293 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2518 113),(R Z4028 u8 8)⟩,⟨⟨Z927,Z5467,Z927,Z927⟩,⟨Z1818,(R (R Z7474 u16 16) u80 80),Z1818,Z1818⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R Z4405 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4427,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,Z5479,Z936,Z936⟩,⟨Z1823,(R (R Z7484 u16 16) u80 80),Z1823,Z1823⟩,(R u103 Z2829 103)⟩,⟨⟨Z189,(R Z4759 u8 8),Z189,Z189⟩,⟨Z1191,(R (R Z5739 u56 56) u120 120),Z1191,Z1191⟩,Z2069,Z3317⟩,⟨⟨(R Z401 u80 80),(R (R Z4975 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1408,Z6406,Z1408,Z1408⟩,(R u45 Z2298 45),Z3641⟩,⟨⟨Z567,(R (R Z5179 u56 56) u120 120),Z567,Z567⟩,⟨(R u93 Z1528 93),(R (R Z7302 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2528 49),(R Z4043 u8 8)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z997 20),(R (R Z5547 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1861,Z7582,Z1861,Z1861⟩,(R u106 Z2982 106)⟩,⟨⟨Z265,(R Z4804 u8 8),Z265,Z265⟩,⟨(R u93 Z1281 93),Z5954,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u106 Z2181 106),Z3375⟩,⟨⟨(R Z485 u42 42),Z5023,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u20 Z1427 20),Z6618,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 (R u106 Z2356 106) 109),Z3733⟩,⟨⟨(R Z612 u80 80),Z5237,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2602 113),Z4116⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z5602,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z7824,Z1940,Z1940⟩,(R u60 Z3060 60)⟩,⟨⟨Z291,(R (R (R Z4845 u8 8) u56 56) u120 120),Z291,Z291⟩,⟨Z1345,Z6082,Z1345,Z1345⟩,Z2217,Z3456⟩,⟨⟨(R u106 Z505 106),Z5090,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1468 29),(R Z6829 u98 98),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2458 u16 16) u64 64),Z3821⟩,⟨⟨Z696,Z5279,Z696,Z696⟩,⟨(R Z1655 u80 80),(R (R Z7436 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z4208⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4715 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5663,Z1140,Z1140⟩,(R u103 Z2022 103),(R Z3205 u125 125)⟩,⟨⟨Z331,Z4912,Z331,Z331⟩,⟨Z1383,(R (R Z6322 u16 16) u80 80),Z1383,Z1383⟩,(R u60 Z2250 60),Z3579⟩,⟨⟨Z546,Z5125,Z546,Z546⟩,⟨(R u93 Z1493 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2506 113),Z3878⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5441,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R (R Z7459 u16 16) u80 80),Z1765,Z1765⟩,Z2770,(R (R Z4353 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,(R (R Z5504 u56 56) u120 120),Z962,Z962⟩,⟨Z1828,(R Z7500 u64 64),Z1828,Z1828⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R Z193 u84 84),(R Z4770 u8 8),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1196 u88 88),Z5759,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2083,Z3321⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4987 u56 56) u120 120),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1414,Z6502,Z1414,Z1414⟩,(R u109 Z2317 109),Z3651⟩,⟨⟨Z579,Z5210,Z579,Z579⟩,⟨(R u93 Z1532 93),(R Z7331 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2549 113),Z4068⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4540 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5557,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1865 u98 98),(R Z7691 u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u106 Z2992 106)⟩,⟨⟨Z276,(R Z4814 u8 8),Z276,Z276⟩,⟨(R u93 Z1293 93),(R Z5990 u98 98),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u106 (R Z2186 u98 98) 106),Z3412⟩,⟨⟨Z491,Z5045,Z491,Z491⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z6779 u16 16) u80 80),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u109 (R u106 Z2360 106) 109),Z3756⟩,⟨⟨(R Z616 u80 80),Z5248,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2612 113),Z4147⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4608 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R (R Z5613 u56 56) u120 120),Z1095,Z1095⟩,(R Z1971 u98 98),(R u60 Z3067 60)⟩,⟨⟨Z296,(R (R (R Z4855 u8 8) u56 56) u120 120),Z296,Z296⟩,⟨Z1349,Z6210,Z1349,Z1349⟩,Z2225,Z3463⟩,⟨⟨Z519,Z5096,Z519,Z519⟩,⟨(R u29 Z1473 29),(R Z6840 u98 98),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2472,Z3858⟩,⟨⟨(R Z721 u80 80),Z5301,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2708 113),Z4220⟩⟩,⟨⟨⟨Z139,(R Z4737 u8 8),Z139,Z139⟩,⟨(R Z1145 u88 88),(R (R Z5676 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R (R u103 Z2028 103) u111 111),(R Z3209 u125 125)⟩,⟨⟨(R u103 Z335 103),Z4923,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1390,(R (R Z6342 u16 16) u80 80),Z1390,Z1390⟩,(R u60 Z2261 60),Z3613⟩,⟨⟨Z551,(R (R Z5134 u56 56) u120 120),Z551,Z551⟩,⟨Z1500,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1500,Z1500⟩,(R u113 Z2510 113),(R Z3980 u8 8)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1796 103),(R (R Z7463 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2780,Z4361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z985 u84 84),Z5523,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1832,Z7520,Z1832,Z1832⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z227 65),(R Z4774 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R (R Z5784 u56 56) u120 120),Z1200,Z1200⟩,(R u109 Z2121 109),Z3333⟩,⟨⟨(R u65 Z447 65),(R (R Z4998 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1419,(R Z6538 u98 98),Z1419,Z1419⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3689⟩,⟨⟨(R Z591 u16 16),Z5222,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1536 93),Z7347,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2555 113),Z4079⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4556,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5582 u56 56) u120 120),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7735 u98 98),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u127 Z3037 127)⟩,⟨⟨Z283,(R Z4824 u8 8),Z283,Z283⟩,⟨Z1323,(R (R Z6042 u16 16) u80 80),Z1323,Z1323⟩,Z2197,Z3424⟩,⟨⟨Z497,Z5059,Z497,Z497⟩,⟨Z1442,(R (R Z6784 u16 16) u80 80),Z1442,Z1442⟩,(R u109 Z2364 109),Z3762⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5259,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7416 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2616 113),Z4168⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4679 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),(R (R Z5639 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R Z1976 u98 98),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z300,(R (R (R Z4872 u8 8) u56 56) u120 120),Z300,Z300⟩,⟨Z1356,Z6270,Z1356,Z1356⟩,(R Z2237 u111 111),Z3506⟩,⟨⟨Z531,Z5104,Z531,Z531⟩,⟨(R u29 Z1483 29),Z6857,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R Z2482 u111 111),Z3864⟩,⟨⟨(R Z746 u16 16),Z5422,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7447 u16 16) u80 80) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2720 113),(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,(R Z4741 u8 8),Z172,Z172⟩,⟨(R u24 Z1154 24),(R (R Z5703 u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R (R (R Z2053 u8 8) u39 39) u56 56),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z344 103),Z4931,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1395,(R Z6362 u98 98),Z1395,Z1395⟩,(R u106 Z2272 106),Z3618⟩,⟨⟨Z557,Z5142,Z557,Z557⟩,⟨(R u29 Z1504 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2514 113),(R Z4008 u8 8)⟩,⟨⟨(R u20 Z894 20),(R (R Z5460 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z1809 103),(R (R Z7469 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2784 u120 120),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4507,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z993 20),Z5533,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1837,Z7537,Z1837,Z1837⟩,(R u60 Z2957 60)⟩,⟨⟨Z247,(R Z4800 u8 8),Z247,Z247⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5812 u56 56) u120 120),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,(R u106 Z2172 106),Z3352⟩,⟨⟨Z471,Z5006,Z471,Z471⟩,⟨(R u60 Z1423 60),(R Z6562 u98 98),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2333 45),Z3718⟩,⟨⟨Z600,Z5229,Z600,Z600⟩,⟨(R u29 Z1556 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2579 49),Z4103⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4576 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,(R (R Z5594 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7770,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u127 Z3044 127)⟩,⟨⟨Z287,(R (R (R Z4834 u8 8) u56 56) u120 120),Z287,Z287⟩,⟨Z1333,(R Z6062 u98 98),Z1333,Z1333⟩,Z2210,Z3439⟩,⟨⟨(R u106 Z501 106),(R (R Z5069 u56 56) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1462 u124 124),Z6799,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2395 45),Z3773⟩,⟨⟨Z671,Z5268,Z671,Z671⟩,⟨Z1639,(R (R Z7421 u16 16) u80 80),Z1639,Z1639⟩,(R (R Z2675 u120 120) u124 124),Z4183⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4694 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,Z5653,Z1127,Z1127⟩,(R u103 Z2013 103),(R Z3181 u64 64)⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4896 u8 8),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1360,(R (R (R Z6310 u16 16) u80 80) u98 98),Z1360,Z1360⟩,Z2242,Z3566⟩,⟨⟨Z542,Z5113,Z542,Z542⟩,⟨(R u93 Z1487 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2486 u80 80) u111 111),Z3874⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5433,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1734 u42 42),(R (R Z7453 u16 16) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2754,Z4325⟩⟩,⟨⟨⟨Z180,(R Z4751 u8 8),Z180,Z180⟩,⟨Z1167,Z5715,Z1167,Z1167⟩,(R u103 Z2061 103),(R u127 Z3294 127)⟩,⟨⟨Z380,(R (R Z4962 u56 56) u120 120),Z380,Z380⟩,⟨Z1403,Z6382,Z1403,Z1403⟩,(R u106 Z2281 106),Z3633⟩,⟨⟨Z561,(R (R Z5153 u56 56) u120 120),Z561,Z561⟩,⟨(R u29 Z1508 29),(R (R Z7294 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2519 113),(R Z4031 u8 8)⟩,⟨⟨(R Z930 u84 84),(R (R Z5469 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,(R (R Z7477 u16 16) u80 80),Z1819,Z1819⟩,(R (R Z2810 u39 39) u56 56),(R (R Z4407 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4447,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z941 20),(R (R Z5495 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1824,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1824,Z1824⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4764 u8 8) u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1192,Z5741,Z1192,Z1192⟩,Z2071,Z3318⟩,⟨⟨(R Z402 u88 88),Z4977,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1409,(R Z6410 u98 98),Z1409,Z1409⟩,(R u45 Z2312 45),Z3642⟩,⟨⟨Z568,Z5181,Z568,Z568⟩,⟨(R u93 Z1529 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2530 49),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4535,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z998 20),Z5549,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1862,Z7605,Z1862,Z1862⟩,(R u106 Z2989 106)⟩,⟨⟨Z267,(R Z4807 u8 8),Z267,Z267⟩,⟨(R u93 Z1286 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 (R Z2183 u98 98) 106),Z3378⟩,⟨⟨Z486,(R (R Z5025 u56 56) u120 120),Z486,Z486⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6622,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u109 Z2357 109),Z3735⟩,⟨⟨(R Z613 u80 80),Z5238,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2603 113),Z4124⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4603,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1943,(R u60 Z3061 60)⟩,⟨⟨Z292,(R Z4847 u8 8),Z292,Z292⟩,⟨Z1346,(R Z6130 u98 98),Z1346,Z1346⟩,Z2218,Z3458⟩,⟨⟨Z506,Z5091,Z506,Z506⟩,⟨(R u29 Z1469 29),Z6830,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2459 u16 16) u64 64),Z3823⟩,⟨⟨(R Z718 u80 80),(R (R Z5281 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7437 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4211⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4716 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z5666,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R u103 Z2024 103) u111 111),(R Z3206 u125 125)⟩,⟨⟨Z332,Z4915,Z332,Z332⟩,⟨Z1384,(R (R Z6326 u16 16) u80 80),Z1384,Z1384⟩,(R u60 Z2252 60),Z3589⟩,⟨⟨Z547,Z5127,Z547,Z547⟩,⟨(R u93 Z1494 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2507 113),Z3879⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5443,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1786 u39 39),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2777,(R (R Z4354 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5512,Z979,Z979⟩,⟨Z1829,Z7513,Z1829,Z1829⟩,Z2893⟩,⟨⟨(R u1 Z195 1),(R Z4771 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R (R Z5775 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 (R u106 Z2110 106) 109),Z3323⟩,⟨⟨(R u1 Z408 1),Z4991,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1416,Z6510,Z1416,Z1416⟩,(R u109 Z2322 109),Z3671⟩,⟨⟨Z581,Z5211,Z581,Z581⟩,⟨(R u93 Z1533 93),(R Z7343 u98 98),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2550 113),Z4071⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4545,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z5573 u56 56) u120 120),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z1866 u98 98),Z7699,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R Z2994 u124 124)⟩,⟨⟨Z277,(R Z4815 u8 8),Z277,Z277⟩,⟨Z1304,Z5998,Z1304,Z1304⟩,(R u106 (R Z2187 u98 98) 106),Z3413⟩,⟨⟨(R u106 Z492 106),(R (R Z5047 u56 56) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u60 Z1432 60),(R (R Z6780 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 (R u106 Z2361 106) 109),Z3758⟩,⟨⟨(R Z617 u80 80),Z5249,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2613 113),Z4152⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1096 24),Z5619,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R Z1972 u98 98),(R u60 Z3068 60)⟩,⟨⟨Z297,(R Z4857 u8 8),Z297,Z297⟩,⟨Z1353,(R (R Z6234 u16 16) u80 80),Z1353,Z1353⟩,Z2231,Z3467⟩,⟨⟨Z522,(R (R Z5098 u56 56) u120 120),Z522,Z522⟩,⟨(R u29 Z1475 29),(R Z6842 u98 98),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2473,Z3859⟩,⟨⟨Z722,(R (R Z5303 u56 56) u120 120),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7444 u16 16) u80 80) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2713 113),Z4231⟩⟩,⟨⟨⟨Z141,(R Z4738 u8 8),Z141,Z141⟩,⟨Z1146,Z5678,Z1146,Z1146⟩,(R (R u103 Z2029 103) u111 111),(R u127 Z3242 127)⟩,⟨⟨(R u103 Z336 103),Z4925,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1391,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1391,Z1391⟩,(R u60 Z2262 60),Z3614⟩,⟨⟨Z554,Z5136,Z554,Z554⟩,⟨(R u29 Z1501 29),Z7145,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2511 113),(R Z3983 u8 8)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5454,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1797 103),(R (R Z7466 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R Z2781 u120 120),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u84 84),(R (R Z5528 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1833,Z7532,Z1833,Z1833⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z232 65),(R Z4775 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R Z5803 u56 56) u120 120),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,(R u109 Z2122 109),Z3337⟩,⟨⟨Z455,Z5000,Z455,Z455⟩,⟨(R u60 Z1420 60),(R Z6542 u98 98),(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2329,Z3690⟩,⟨⟨Z593,Z5223,Z593,Z593⟩,⟨Z1553,Z7350,Z1553,Z1553⟩,(R u113 Z2557 113),Z4083⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4567,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5587,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u109 Z1905 109),(R Z7736 u98 98),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 Z3038 127)⟩,⟨⟨Z284,(R Z4827 u8 8),Z284,Z284⟩,⟨Z1327,Z6046,Z1327,Z1327⟩,Z2198,Z3432⟩,⟨⟨(R u106 Z498 106),Z5062,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1445,(R (R Z6787 u16 16) u80 80),Z1445,Z1445⟩,(R u109 Z2365 109),Z3763⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5262,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7417 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2617 113),Z4171⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4680 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1111 24),Z5641,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u103 Z2006 103),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z314,(R Z4874 u8 8),Z314,Z314⟩,⟨Z1357,(R (R Z6294 u16 16) u80 80),Z1357,Z1357⟩,(R Z2238 u111 111),Z3531⟩,⟨⟨Z536,Z5106,Z536,Z536⟩,⟨(R u93 Z1484 93),(R Z6873 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2483 u80 80) u111 111),Z3866⟩,⟨⟨(R Z747 u16 16),(R (R Z5427 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7448 u16 16) u80 80) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2731 u125 125),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨Z174,(R Z4742 u8 8),Z174,Z174⟩,⟨(R u24 Z1155 24),Z5708,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u103 Z2057 103),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z345 103),(R (R Z4933 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1396,Z6366,Z1396,Z1396⟩,Z2275,Z3619⟩,⟨⟨Z558,(R (R Z5144 u56 56) u120 120),Z558,Z558⟩,⟨(R u29 Z1505 29),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2515 113),(R Z4016 u8 8)⟩,⟨⟨Z908,Z5462,Z908,Z908⟩,⟨(R u103 Z1810 103),(R (R Z7472 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R Z2786 u120 120),Z4381⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z5536,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1852,(R Z7538 u64 64),Z1852,Z1852⟩,(R u60 Z2959 60)⟩,⟨⟨Z255,(R Z4801 u8 8),Z255,Z255⟩,⟨Z1254,(R (R Z5853 u56 56) u120 120),Z1254,Z1254⟩,(R u106 Z2174 106),Z3359⟩,⟨⟨Z476,(R (R Z5008 u56 56) u120 120),Z476,Z476⟩,⟨(R u20 Z1424 20),Z6570,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2337 45),Z3719⟩,⟨⟨Z605,(R (R Z5231 u56 56) u120 120),Z605,Z605⟩,⟨(R u29 Z1564 29),(R (R (R Z7401 u16 16) u80 80) u98 98),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2587 49),(R (R Z4107 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4584,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),Z5596,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z7781 u64 64),Z1924,Z1924⟩,(R Z3049 u124 124)⟩,⟨⟨Z288,(R Z4836 u8 8),Z288,Z288⟩,⟨Z1335,Z6066,Z1335,Z1335⟩,Z2211,Z3451⟩,⟨⟨Z502,Z5071,Z502,Z502⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6805 u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,Z2435,Z3810⟩,⟨⟨(R Z693 u16 16),Z5271,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1645,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1645,Z1645⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4184⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4695 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,Z5654,Z1128,Z1128⟩,(R u103 Z2015 103),(R Z3182 u64 64)⟩,⟨⟨Z328,(R (R (R Z4899 u8 8) u56 56) u120 120),Z328,Z328⟩,⟨Z1380,(R (R (R Z6311 u16 16) u80 80) u98 98),Z1380,Z1380⟩,Z2247,Z3572⟩,⟨⟨Z543,Z5116,Z543,Z543⟩,⟨(R u93 Z1489 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2490 49),Z3875⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5434,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1735,(R (R Z7454 u16 16) u80 80),Z1735,Z1735⟩,(R Z2757 u56 56),Z4333⟩⟩,⟨⟨⟨Z182,(R Z4755 u8 8),Z182,Z182⟩,⟨Z1186,Z5719,Z1186,Z1186⟩,(R u103 Z2063 103),(R u127 Z3300 127)⟩,⟨⟨Z386,Z4968,Z386,Z386⟩,⟨Z1404,Z6386,Z1404,Z1404⟩,(R u106 Z2283 106),Z3635⟩,⟨⟨Z562,Z5159,Z562,Z562⟩,⟨(R u29 Z1509 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2521 113),(R Z4032 u8 8)⟩,⟨⟨(R Z931 u84 84),Z5471,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1820,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1820,Z1820⟩,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R Z4408 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24412 ok24412)
