import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s30874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 1098959680724140052) (lf 57349)) (node (lf 7181033515) (lf 112160789856286) (lf 1099005860212703312) (lf 7181033515)) (node (lf 1062970472097464516) (lf 131949851967566) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574799) (lf 1130522267014070342) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7305658333200028598407) (lf 13087653934) (lf 9076770944255903072278) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 100067235512366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 1130504670935449612) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041811574325428) (lf 8781325793804024987656) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626131) (lf 1008918479804039244) (lf 1108004263508508704) (lf 99516339626131)) (node (lf 516157) (lf 1135001672419491884) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 747682760361295894) (lf 8523620447) (lf 8523620447)) (node (lf 925761) (lf 882782497342226444) (lf 925761) (lf 925761))) (node (node (lf 85837127537679366701088780) (lf 131951865233436) (lf 882806686598234160) (lf 85837127537679366701088780)) (node (lf 106115624304824) (lf 7896125297933001785398) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 1130531060959739942) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8560117990604973473806) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 878288799225069596) (lf 1071939182068498454) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 783713201815928862) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 1135039055949430896) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 135250333057104) (lf 1974385) (lf 1974385))) (node (node (lf 42334217805837) (lf 1597566) (lf 1071946878649925664) (lf 42334217805837)) (node (lf 134702322458773) (lf 112163071557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 1130537656284774412) (lf 123709622509781) (lf 123709622509781)) (node (lf 974965) (lf 738665108900970504) (lf 974965) (lf 974965))) (node (node (lf 5838921751) (lf 963886874261880899) (lf 828752495148138532) (lf 5838921751)) (node (lf 1400987) (lf 819750798149206062) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 107762541953056) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391755) (lf 1098955282677366796) (lf 3391755) (lf 3391755))) (node (node (lf 86441664369572614550798358) (lf 8264925057125391384604) (lf 134148203872304) (lf 86441664369572614550798358)) (node (lf 11953940561512599404548) (lf 1080963974583681078) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 16844980272) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 675621313334919188) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 1008892084880957468) (lf 8560036930209727168534) (lf 9463472261)) (node (lf 61026184060943) (lf 9297978755151535980574) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610181) (lf 1130504670667014152) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722499121) (lf 1130538761970434152) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43433863667727) (lf 95668451393582) (lf 129749620228128) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 14362001486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 1071941932995690510) (lf 2056415) (lf 2056415)) (node (lf 860217) (lf 828737103596027912) (lf 860217) (lf 860217))) (node (node (lf 2214780949) (lf 117660831432790) (lf 8781478931584518651940) (lf 2214780949)) (node (lf 16980123837) (lf 1008901982499110958) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 138004547862560) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 8707908114877520871436) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 7527136358968959959068) (lf 8560181064089500958776) (lf 6509830173)) (node (lf 15638143175) (lf 954868682575216704) (lf 15638143175) (lf 15638143175)) (node (lf 15906726059) (lf 1130512370469748792) (lf 15906726059) (lf 15906726059)) (node (lf 3342675) (lf 1071938082556870676) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1543626759) (lf 89620801503262) (lf 8781478923887937257494) (lf 1543626759)) (node (lf 1071961176664227982) (lf 86869874950174) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117540287063797563540) (lf 1071941932593037320) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 6051198663690790535176) (lf 2007157) (lf 2007157))) (node (node (lf 9530605704) (lf 963875879145463872) (lf 1062957271447273504) (lf 9530605704)) (node (lf 9076653868811560468630) (lf 138554572243056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 85222083919892) (lf 8389369933) (lf 8389369933)) (node (lf 1139548160517701820) (lf 1071931485487497224) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5972959241) (lf 6715326497336932417564) (lf 1107975676206120996) (lf 5972959241)) (node (lf 8523341855) (lf 1080962874132250676) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 1044925283906158628) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 1107963581577822222) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284114751620) (lf 7896161312436369653788) (lf 7969885260326791331908) (lf 1026915284114751620)) (node (lf 15772262603) (lf 8855401037858544992332) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 138001863278660) (lf 139104127639725) (lf 139104127639725)) (node (lf 3318163) (lf 1098959680723877908) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3252619) (lf 9076861015148939018260) (lf 90119)) (node (lf 11745452171) (lf 123155906297886) (lf 1108015258624950352) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 963886876946251860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438094895) (lf 1130533262130511942) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1122437) (lf 13690830883) (lf 9076861016248450646038) (lf 1122437)) (node (lf 64324987297813) (lf 131953073193006) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 1130512367516958732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 747672307484590088) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670533) (lf 112161125810252) (lf 1071986461069115424) (lf 117108525670533)) (node (lf 1564861) (lf 8855401020266358947884) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 891797948437413910) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 1062926485121400844) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 6715389547731715719196) (lf 1071957873766367280) (lf 103914386137229)) (node (lf 12953551032) (lf 1008906378532208694) (lf 12953551032) (lf 12953551032)) (node (lf 7047274535) (lf 1130534359494672422) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 882783597659455502) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 878296495806578716) (lf 738672805482364950) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 783713205037154334) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271052884099148) (lf 130852286586990) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129856946225) (lf 1130533263338471512) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112710479093899) (lf 94568939372588) (lf 882796790993436704) (lf 112710479093899)) (node (lf 9002839869819446395028) (lf 123158187999296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687700) (lf 747682759824424974) (lf 123159866687700) (lf 123159866687700)) (node (lf 974937) (lf 747672310303211528) (lf 974937) (lf 974937))) (node (node (lf 118208171532435) (lf 1135023667417153620) (lf 972867685371478052) (lf 118208171532435)) (node (lf 1548349) (lf 864786794422992942) (lf 1548349) (lf 1548349)) (node (lf 15101313240) (lf 108862053597216) (lf 15101313240) (lf 15101313240)) (node (lf 3162383) (lf 8707691942095406694412) (lf 3162383) (lf 3162383))) (node (node (lf 855771350710796430) (lf 7527082315773431414812) (lf 1071984262045827120) (lf 855771350710796430)) (node (lf 14295801989) (lf 8855355995265201438784) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 138004279394352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342663) (lf 9002686729286012026900) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 1134992876326379548) (lf 891795194289455126) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 7896071241543333707806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 891787497707888648) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7583965233) (lf 1108015258624950299) (lf 7583965233) (lf 7583965233))) (node (node (lf 9961593105864873598982) (lf 1135014320561684532) (lf 891813885987192864) (lf 9961593105864873598982)) (node (lf 105015777091735) (lf 1032270) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728667) (lf 81372115107860) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 9002839845076273135624) (lf 1040507) (lf 1040507))) (node (node (lf 3825475607) (lf 1135030259721961539) (lf 882795692287361060) (lf 3825475607)) (node (lf 12684992669) (lf 7084369478396991160372) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 135250333057056) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 6051198666989325418510) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 8265006121918684200988) (lf 1044936275599687736) (lf 303139)) (node (lf 14564237449) (lf 9298167925027583557696) (lf 14564237449) (lf 14564237449)) (node (lf 1941613) (lf 1044936279022436408) (lf 1941613) (lf 1941613)) (node (lf 3473749) (lf 738671705970737172) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4764917767) (lf 963857187447791646) (lf 9076680872263355498518) (lf 4764917767)) (node (lf 62126769446957) (lf 954849990877544478) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254343) (lf 1107970729612066824) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 7969660047360073564168) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1080971125838446656) (lf 1044943972181000224) (lf 1204243)) (node (lf 4362543159) (lf 7822230229749414133804) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 1044920335634071572) (lf 15101305037) (lf 15101305037)) (node (lf 1040509) (lf 8781623031379431981064) (lf 1040509) (lf 1040509))) (node (node (lf 10330573028832359645192) (lf 7895918118056491204636) (lf 9076770951952484466724) (lf 10330573028832359645192)) (node (lf 12819292335) (lf 954862085505450036) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 91269867372582) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 7231862345302922264590) (lf 3457327) (lf 3457327))) (node (node (lf 10847144912193109418018) (lf 954848891365916700) (lf 8707908145663846449220) (lf 10847144912193109418018)) (node (lf 59928820162629) (lf 9298239989218691383372) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 1044942876092203076) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162467) (lf 8707691946493453205524) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 738672804677025814) (lf 1204357)) (node (lf 26941055131685) (lf 6420241643651337650206) (lf 8781713147352444665944) (lf 26941055131685)) (node (lf 44535523106831) (lf 1080980467258097748) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192090799) (lf 1130538759688732742) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9597722763) (lf 1597518) (lf 90163174998048) (lf 9597722763)) (node (lf 101716973740181) (lf 116560312827956) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401685) (lf 1130522263121756172) (lf 5973401685) (lf 5973401685)) (node (lf 65428660084791) (lf 891787497707929608) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 954862087519248530) (lf 123156241842254) (lf 747687701318516772) (lf 954862087519248530)) (node (lf 2056381) (lf 1080958477025542188) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 1130531059885998102) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 7305649320498383061004) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 7822194192156302082076) (lf 1062957271447273520) (lf 990895282651873420)) (node (lf 680003) (lf 954863185017077814) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1130538757541249062) (lf 7986798631) (lf 7986798631)) (node (lf 3375425) (lf 9076842997451894620174) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 878307490923020316) (lf 738672807629848598) (lf 2483101701)) (node (lf 1062952877763674276) (lf 9297969747952281223198) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1130484879457419272) (lf 5839167571) (lf 5839167571)) (node (lf 7584211025) (lf 1130538760896692312) (lf 7584211025) (lf 7584211025))) (node (node (lf 11611119757) (lf 1080971124496269356) (lf 1071947978161569824) (lf 11611119757)) (node (lf 31339772698647) (lf 13690847308) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 891797947900542990) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986683961) (lf 891787497708060680) (lf 7986683961) (lf 7986683961))) (node (node (lf 118209782210711) (lf 1008923970718318659) (lf 1098968476816900132) (lf 118209782210711)) (node (lf 4094074909) (lf 963865983540903982) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 10402529312) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 8707745985290935238668) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140077751713934) (lf 9297969746852769595420) (lf 1108015258624950320) (lf 8191210140077751713934)) (node (lf 12027664488512300269574) (lf 963875879145553984) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 138004682096688) (lf 16175145189) (lf 16175145189)) (node (lf 3408207) (lf 81367081943060) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 1062931982679670806) (lf 13221666949)) (node (lf 105015105872015) (lf 7896125284738862252062) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400518164) (lf 137997836746760) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175186152) (lf 1099009161364930670) (lf 16175186152) (lf 16175186152))) (node (node (lf 11745222791) (lf 100066497904694) (lf 1062950674377408544) (lf 11745222791)) (node (lf 135802102669463) (lf 138552693194836) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 85222083657748) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 9002893888271801679880) (lf 2056435) (lf 2056435))) (node (node (lf 5973155863) (lf 131952335110256) (lf 7969885242734605287460) (lf 5973155863)) (node (lf 4362592303) (lf 7822284277342989189172) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 90170355744804) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 9076473702282449567758) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 7822338307344378200092) (lf 1107986671322398776) (lf 1400995)) (node (lf 118760544960648) (lf 1135012667670364224) (lf 118760544960648) (lf 118760544960648)) (node (lf 68727060930605) (lf 1071957876786708536) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 747678907372978196) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208302727) (lf 1080971123556745246) (lf 9076689879462610255894) (lf 11208302727)) (node (lf 1369155863667154988) (lf 8855446048566051340318) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 52232641372183) (lf 1130484879725854732) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664576213) (lf 675614713043927048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 105561572532288) (lf 118753162035232) (lf 14161207443)) (node (lf 466997) (lf 819749698637578284) (lf 466997) (lf 466997)) (node (lf 16980353237) (lf 1071941933398343700) (lf 16980353237) (lf 16980353237)) (node (lf 1040497) (lf 9076861008551869251592) (lf 1040497) (lf 1040497))) (node (node (lf 237595) (lf 711654511487467548) (lf 9076870031144286797860) (lf 237595)) (node (lf 1581121) (lf 9298167918430513791028) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1130511269750145062) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 8560027918612425900046) (lf 3244337) (lf 3244337))) (node (node (lf 100617059360903) (lf 8855446047466539712540) (lf 1044943972181082182) (lf 100617059360903)) (node (lf 100344237589254090412032012) (lf 1080980466318344270) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 1071964473856475204) (lf 139104127393965) (lf 139104127393965)) (node (lf 3211625) (lf 9002893894868871446548) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 891795194289324054) (lf 1204359)) (node (lf 59926672416805) (lf 8855211861385427648542) (lf 9076861061328427384936) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 1135024762298269782) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913796782) (lf 138004547862608) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13624270987) (lf 16107724912) (lf 90165322481696) (lf 13624270987)) (node (lf 101716973625493) (lf 112162400469046) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 1130533258238197772) (lf 6510288981) (lf 6510288981)) (node (lf 135805928128694) (lf 1062924286098145288) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1237015) (lf 138551552344142) (lf 7969741127546529169444) (lf 1237015)) (node (lf 2056383) (lf 810743598894448686) (lf 2056383) (lf 2056383)) (node (lf 6510288977) (lf 91269867290656) (lf 6510288977) (lf 6510288977)) (node (lf 3211529) (lf 882782497342357516) (lf 3211529) (lf 3211529))) (node (node (lf 34636696838159) (lf 9297933718055750565916) (lf 1062958370958917680) (lf 34636696838159)) (node (lf 1728707) (lf 963870384271835190) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 138001863180336) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 675621310113693716) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 107212853329948) (lf 8781388851895389683734) (lf 4630618117)) (node (lf 1062952877763625100) (lf 819741998834958366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 1130534363923857512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7527046286980775231620) (lf 918829992434565166) (lf 108856349163552) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 131955086458956) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 1130522263255973902) (lf 2056413) (lf 2056413)) (node (lf 7852597337) (lf 1071931485487235080) (lf 7852597337) (lf 7852597337))) (node (node (lf 963870386419851410) (lf 1135024762163740739) (lf 828752496758816804) (lf 963870386419851410)) (node (lf 8389107741) (lf 8855392014166615818286) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 118755510911008) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 972854491232206860) (lf 3391773) (lf 3391773))) (node (node (lf 4362346527) (lf 8264961085922410414108) (lf 8707746009480191049784) (lf 4362346527)) (node (lf 1035945575395639430) (lf 105561572622400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 138005219033136) (lf 7315742795) (lf 7315742795)) (node (lf 3244369) (lf 81369229426708) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1006706695) (lf 864780749256523806) (lf 828744800177422358) (lf 1006706695)) (node (lf 855780147877691534) (lf 918821193858514974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 1044920334828765192) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 1130538762775740532) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206178758790) (lf 105564055650368) (lf 891820483057057824) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 14362329174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 882790749048438804) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 9076689871766028861448) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825377289) (lf 138551552360572) (lf 1044925280483409956) (lf 3825377289)) (node (lf 4228309023) (lf 9298023803242437673012) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 1130512369127571492) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 891790796242812942) (lf 3162407) (lf 3162407))) (node (node (lf 10773348927598900822020) (lf 963856087936253980) (lf 8781695115361749106744) (lf 10773348927598900822020)) (node (lf 5302231115) (lf 8265096220299510841420) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 891820483057057819) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391835) (lf 81369229557780) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 107212987940894) (lf 1071939182068891670) (lf 13355835527)) (node (lf 12148170899) (lf 1134993975972691998) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1130494775330652172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980628) (lf 7305586267904576503816) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704491029) (lf 954875284275494988) (lf 134148203872288) (lf 5704491029)) (node (lf 105565532897460) (lf 9298023798844391161900) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353181) (lf 1107966880448954388) (lf 16980353181) (lf 16980353181)) (node (lf 1024113) (lf 8559964867118130970636) (lf 1024113) (lf 1024113))) (node (node (lf 1269907) (lf 112160655638556) (lf 1044926379995037734) (lf 1269907)) (node (lf 4362543137) (lf 1135006070600597556) (lf 4362543137) (lf 4362543137)) (node (lf 15906676901) (lf 137999850012710) (lf 15906676901) (lf 15906676901)) (node (lf 3473717) (lf 8560036925811680657422) (lf 3473717) (lf 3473717))) (node (node (lf 1035923583015338118) (lf 1134992876461064220) (lf 9076861042636729712710) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 1135024762163740750) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368015970476) (lf 1130538759554515012) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195245) (lf 9076689878363098628116) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 9003056024455457079316) (lf 90117)) (node (lf 11745468587) (lf 10603839518) (lf 1108013059601662032) (lf 11745468587)) (node (lf 990904631520952460) (lf 138546921832526) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574767) (lf 1044943975603830854) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1122313) (lf 12215148598) (lf 9003056025554968707094) (lf 1122313)) (node (lf 1482805) (lf 112161863598126) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 882790748511567884) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 9002686722688942260232) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 1080976073842098252) (lf 1062977062656868384) (lf 117108525670547)) (node (lf 516147) (lf 8265096202707324796972) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079)) (node (lf 794689) (lf 891789696731185164) (lf 794689) (lf 794689))) (node (node (lf 85837127663781805736280084) (lf 138548935098396) (lf 101160438923312) (lf 85837127663781805736280084)) (node (lf 106115624304824) (lf 8855355989767643299894) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 1062940781927301158) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 8707691943194918322190) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 10940022812) (lf 1098960780235374614) (lf 1597579)) (node (lf 95119232770189) (lf 8264925058224903012382) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 90170356359204) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 138005219033168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797121270128132100) (lf 878307491996762156) (lf 1098968476816801824) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 12885540928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384981) (lf 1130538755796418572) (lf 14564384981) (lf 14564384981)) (node (lf 7986913385) (lf 738665111048454152) (lf 7986913385) (lf 7986913385))) (node (node (lf 47832446984211) (lf 1008922871206674499) (lf 882795691481890852) (lf 47832446984211)) (node (lf 2056363) (lf 864786791201767470) (lf 2056363) (lf 2056363)) (node (lf 123709958095064) (lf 107760394469408) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457291) (lf 7231952416195958210572) (lf 3457291) (lf 3457291))) (node (node (lf 86441664369572614550798350) (lf 8855220867485170778140) (lf 135247849717808) (lf 86441664369572614550798350)) (node (lf 11953940565910645915652) (lf 1135007170112225334) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 118757658394672) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 7969669061156398088212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 1008913529384468508) (lf 8781397859094644441110) (lf 10000343173)) (node (lf 25841409253391) (lf 819742002056183838) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 882780298318929928) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584161873) (lf 1071986464089030764) (lf 7584161873) (lf 7584161873))) (node (node (lf 9961448981879698046982) (lf 954870335466537012) (lf 130849266073632) (lf 9961448981879698046982)) (node (lf 101717107957927) (lf 15033172046) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 1130534357884059662) (lf 1826971) (lf 1826971)) (node (lf 729145) (lf 7969822176946659196936) (lf 729145) (lf 729145))) (node (node (lf 1543675913) (lf 1080987066810892384) (lf 9002839860469435924516) (lf 1543675913)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 130852286480416) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 9076842996352382992396) (lf 3359007) (lf 3359007))) (node (node (lf 53330676293661) (lf 864776895597117468) (lf 8707755016679445807160) (lf 53330676293661)) (node (lf 14564253833) (lf 8855401031261475225664) (lf 14564253833) (lf 14564253833)) (node (lf 16040943819) (lf 138001057972280) (lf 16040943819) (lf 16040943819)) (node (lf 3375445) (lf 1098959680723746836) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617368583) (lf 86866653634590) (lf 9076626829067826954262) (lf 2617368583)) (node (lf 35737416622125) (lf 8265096195010743402526) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 1130534357481406472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679221) (lf 666607514862911496) (lf 7852679221) (lf 7852679221))) (node (node (lf 1163404) (lf 1008911876090257472) (lf 1071964470836232224) (lf 1163404)) (node (lf 1515577) (lf 16107159664) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 137998642053140) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 1098953083654373384) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5973155873) (lf 7084261378811794538524) (lf 8560262117887677497380) (lf 5973155873)) (node (lf 12953575607) (lf 1135006070466002996) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 6125057700878335901710) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682161262724) (lf 8265096193911231774748) (lf 1044942872669454404) (lf 1026919682161262724)) (node (lf 1053954476615417994) (lf 963882478899740748) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091621) (lf 972885277557686299) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375457) (lf 7231952420594004721684) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 9003083046053221351444) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 131951999451166) (lf 1108016358136594512) (lf 15772016811)) (node (lf 1062970472097415308) (lf 9298167936022699835476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110621361578709332567834702) (lf 1071965573368102982) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1138699) (lf 13691543628) (lf 9076870023447705403414) (lf 1138699)) (node (lf 93089501971846011145191444) (lf 138550143057966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571222) (lf 85221547048972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 74770012176392) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 112158642372675) (lf 1108015258624950304) (lf 117110136348821)) (node (lf 1548467) (lf 9298122878036193493036) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 1130512368188047382) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 1071933684510359564) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 7084324429206577840156) (lf 1098979471933243440) (lf 846763051944411276)) (node (lf 565315) (lf 1080963973643878454) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1098969578946330662) (lf 7449927751) (lf 7449927751)) (node (lf 3473723) (lf 8560181040999756775438) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 878300893853155356) (lf 6789140491931134230550) (lf 1089541)) (node (lf 130303739076749) (lf 7822230222052832739358) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771788) (lf 1130480481410842632) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584211049) (lf 1071975468972752984) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537246853) (lf 107213927071788) (lf 891803990382395424) (lf 10537246853)) (node (lf 9002857884217955877012) (lf 131954281152576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 85221681004558) (lf 778333) (lf 778333)) (node (lf 974905) (lf 8707610875103090622472) (lf 974905) (lf 974905))) (node (node (lf 118209782145171) (lf 116556688949315) (lf 1044925280483147812) (lf 118209782145171)) (node (lf 4362575917) (lf 918829986730311726) (lf 4362575917) (lf 4362575917)) (node (lf 15101296856) (lf 108859906113568) (lf 15101296856) (lf 15101296856)) (node (lf 3244303) (lf 9002839847275296391180) (lf 3244303) (lf 3244303))) (node (node (lf 999886538786652302) (lf 7822230220953321111580) (lf 1099005860212703280) (lf 999886538786652302)) (node (lf 8412670172895966150788) (lf 9298077853035035983936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 129752774836272) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 9076473705580984451092) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 1135014318951071772) (lf 82468741185558) (lf 11074117765)) (node (lf 96218744414351) (lf 8265006123018195828766) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 891797947497889800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 1108015261108060268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480971) (lf 98964502765620) (lf 101160438923296) (lf 10671480971)) (node (lf 135802505339063) (lf 117661971955796) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056395) (lf 738675560972320788) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 9076626821371245559816) (lf 1007731) (lf 1007731))) (node (node (lf 5972959255) (lf 123156242088032) (lf 7969876235535350530084) (lf 5972959255)) (node (lf 16980091053) (lf 8264961099116549947444) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 135248185573408) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 9002677718788222386190) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 8855301932278463594524) (lf 1062950674377605176) (lf 319523)) (node (lf 15637979273) (lf 1008911878103760960) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930667) (lf 1130531062167699512) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539285) (lf 7305649324896429572116) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4765048839) (lf 1008893184392585246) (lf 891795194960723990) (lf 4765048839)) (node (lf 1369129474381430828) (lf 8855401012569777553438) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 48934106488855) (lf 1130538755527983112) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 8707529810309797806088) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 1135012667535679552) (lf 1062958370958917664) (lf 10134659219)) (node (lf 4362543159) (lf 8264952087519248678956) (lf 4362543159) (lf 4362543159)) (node (lf 16980386013) (lf 1130531059751780372) (lf 16980386013) (lf 16980386013)) (node (lf 8523849841) (lf 9076842994153359736840) (lf 8523849841) (lf 8523849841))) (node (node (lf 10330573028833030750216) (lf 8264852999531353325596) (lf 8781695104366632828964) (lf 10330573028833030750216)) (node (lf 12819292319) (lf 8855401024664405458996) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 137999849750566) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 7305649321597894688782) (lf 3522863) (lf 3522863))) (node (node (lf 10847144907794593103878) (lf 8855401011470265925660) (lf 9076843027138708570180) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 1080976069211586636) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 1130531062973005892) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195235) (lf 9002839851673342902292) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 82466593570838) (lf 1335429)) (node (lf 24741897609229) (lf 7084324430306089467934) (lf 9076861052532334362712) (lf 24741897609229)) (node (lf 61028331806735) (lf 1008923972731666518) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058031) (lf 138003205521488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11476770955) (lf 14228676692) (lf 828752495148040224) (lf 11476770955)) (node (lf 134702322573477) (lf 138550545711156) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401685) (lf 1044920335097200652) (lf 5973401685) (lf 5973401685)) (node (lf 69826975031351) (lf 74772159660040) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087049461892) (lf 123151745400899) (lf 7231871364596804927524) (lf 954862087049461892)) (node (lf 1564851) (lf 1135001672554086444) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 1062934734277804054) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 738667310071709708) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 7895981168451274506268) (lf 1098986069003108400) (lf 8117414155484147122316)) (node (lf 1614019) (lf 8265105215404137693238) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 101165472088112) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 9003074035555431710734) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 918820090991370268) (lf 7969732112650693017622) (lf 4630585349)) (node (lf 1062944631225090188) (lf 810734802801426462) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102158438002440724053245970) (lf 698140414741495816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584210993) (lf 1062977065811017832) (lf 7584210993) (lf 7584210993))) (node (node (lf 13758603405) (lf 1135014320024813612) (lf 1107976775717404704) (lf 13758603405)) (node (lf 65424767508519) (lf 116561923440716) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 1130512367651176462) (lf 1827037) (lf 1827037)) (node (lf 958569) (lf 74772159791112) (lf 958569) (lf 958569))) (node (node (lf 118209782145159) (lf 1008923977362178134) (lf 1107975676205858852) (lf 118209782145159)) (node (lf 8389107765) (lf 1080959575597367342) (lf 8389107765) (lf 8389107765)) (node (lf 827427) (lf 8255045664) (lf 827427) (lf 827427)) (node (lf 3490073) (lf 9002893890470824935436) (lf 3490073) (lf 3490073))) (node (node (lf 2214846493) (lf 810733703289798684) (lf 1108016358136594480) (lf 2214846493)) (node (lf 12027736546106338197510) (lf 1008911876090347584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957033582820) (lf 134150821412912) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539279) (lf 828743699054985236) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 1107967979624464406) (lf 13221798021)) (node (lf 131404458746023) (lf 8265060166213724373022) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311307530389) (lf 972852292208517128) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175169768) (lf 1130537662861443182) (lf 16175169768) (lf 16175169768))) (node (node (lf 11745353871) (lf 107214598553654) (lf 1071957873766367264) (lf 11745353871)) (node (lf 100617327796375) (lf 123159664394326) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 137998641790996) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 891787498379329544) (lf 2056427) (lf 2056427))) (node (node (lf 2214764553) (lf 131949851967555) (lf 8560181053094384680996) (lf 2214764553)) (node (lf 4362592287) (lf 7896071253637961613364) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 828752501791981604) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 738668406630514702) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 8855355975473992138780) (lf 9002983986652628320312) (lf 1466531)) (node (lf 127556637982856) (lf 1080976068271784012) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129722466349) (lf 1130534360702631992) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490135) (lf 828743699055116308) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355786375) (lf 1134993975838007326) (lf 972859988790345750) (lf 13355786375)) (node (lf 1466419) (lf 1008893186406088734) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 85221546655756) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 6124994647185017716744) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 107215269642304) (lf 127550328799264) (lf 7748434236364146507923)) (node (lf 532537) (lf 7527136367765052981292) (lf 532537) (lf 532537)) (node (lf 14832803997) (lf 1130534358286712852) (lf 14832803997) (lf 14832803997)) (node (lf 1040481) (lf 9076870015751124008968) (lf 1040481) (lf 1040481))) (node (node (lf 253979) (lf 94568469331996) (lf 1107976775717486630) (lf 253979)) (node (lf 4362575921) (lf 1008905281033994292) (lf 4362575921) (lf 4362575921)) (node (lf 15638241445) (lf 891803996086911014) (lf 15638241445) (lf 15638241445)) (node (lf 3309873) (lf 8707601871202370748430) (lf 3309873) (lf 3309873))) (node (node (lf 127005875364007) (lf 1008892086894460956) (lf 8560262136579375169606) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 1135023662652096590) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 1130534361507938372) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3228009) (lf 9076680871163843870740) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 82468741054486) (lf 1335431)) (node (lf 59926672416781) (lf 9297933719155262193694) (lf 9076870068527682142312) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 9298240000213807661152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436268718) (lf 130852286480464) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 972867685371379744) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 117659958689846) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 1071941932861472780) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 1071931485487104008) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 2080563219) (lf 10939777102) (lf 8560036937906308562980) (lf 2080563219)) (node (lf 1466539) (lf 819750794927980590) (lf 1466539) (lf 1466539)) (node (lf 53332287299617) (lf 10402267168) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 76971183046668) (lf 3227913) (lf 3227913))) (node (node (lf 52228882882575) (lf 774704906270769180) (lf 127550328799280) (lf 52228882882575)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 108862053597232) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 675621311187435540) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 954870333855924252) (lf 9076536757075279380502) (lf 2483200005)) (node (lf 1433647) (lf 7896026205547059920926) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695729) (lf 1099005862830047336) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 107214061289518) (lf 5369102368) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 138552156323916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 1044920335231418382) (lf 1810587) (lf 1810587)) (node (lf 7852597305) (lf 1107960283043069960) (lf 7852597305) (lf 7852597305))) (node (node (lf 963870385950048390) (lf 1135024766928781398) (lf 7969822192339821985828) (lf 963870385950048390)) (node (lf 12953559221) (lf 8265105211006091182126) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 138003205521440) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 1044912086343876620) (lf 3440925) (lf 3440925))) (node (node (lf 6509830175) (lf 8855256896282189807644) (lf 9002893914660080746552) (lf 6509830175)) (node (lf 14564253893) (lf 8265096213702441074752) (lf 14564253893) (lf 14564253893)) (node (lf 7315742763) (lf 882806692436803640) (lf 7315742763) (lf 7315742763)) (node (lf 3260753) (lf 972858889278324756) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1543577607) (lf 864777994370547742) (lf 7969822184643240591382) (lf 1543577607)) (node (lf 1071961176664260774) (lf 963857187447881758) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771093) (lf 1130531058946473992) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 8707493781512778776584) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722761) (lf 105558351306816) (lf 107757508788256) (lf 9597722761)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 1130511268542185492) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527069) (lf 972852292208951304) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5972860937) (lf 86871887822876) (lf 1062939679261327396) (lf 5972860937)) (node (lf 8523341879) (lf 7822338320538517733428) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 90165322481691) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 1044913185855111182) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499013) (lf 1080949679992717340) (lf 9003056044246666379320) (lf 99517413499013)) (node (lf 7181279307) (lf 8855392030659290234956) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091627) (lf 891820488761327684) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440987) (lf 1044916484390125588) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 1098960780235767830) (lf 11208417415)) (node (lf 16308936883) (lf 112161729380396) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215052822) (lf 85221546786828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 675614716265152520) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704425477) (lf 963882476215304259) (lf 135247849717792) (lf 5704425477)) (node (lf 12416630964) (lf 864785694911365164) (lf 12416630964) (lf 12416630964)) (node (lf 1826911) (lf 1130538756333289492) (lf 1826911) (lf 1826911)) (node (lf 1024097) (lf 9076473701182937939980) (lf 1024097) (lf 1024097))) (node (node (lf 1269899) (lf 10469621788) (lf 9076843010646034153510) (lf 1269899)) (node (lf 4362477601) (lf 7896071254737473241142) (lf 4362477601) (lf 4362477601)) (node (lf 16443547845) (lf 972868789379727398) (lf 16443547845) (lf 16443547845)) (node (lf 3506485) (lf 1044913185855242254) (lf 3506485) (lf 3506485))) (node (node (lf 1035927981061849222) (lf 94568603549726) (lf 1044953867785797712) (lf 1035927981061849222)) (node (lf 130306960629957) (lf 117656200593486) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 108862053679174) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3244397) (lf 972858889278717972) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 9076843000750429503508) (lf 286725)) (node (lf 11611234443) (lf 116558836432926) (lf 1071986461069115472) (lf 11611234443)) (node (lf 1062962225558880396) (lf 8265105231896812109908) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856700463) (lf 1130531063107223622) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 145136138895364) (lf 12886237248) (lf 9076843001849941131286) (lf 145136138895364)) (node (lf 31339638464533) (lf 11677581358) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1130511268005314572) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800691) (lf 9076473698983914684424) (lf 8523800691) (lf 8523800691))) (node (node (lf 117110136283283) (lf 1135019264605519939) (lf 1071984262045827104) (lf 117110136283283)) (node (lf 1007679) (lf 8855392013067104190508) (lf 1007679) (lf 1007679)) (node (lf 6376054863) (lf 85222217875478) (lf 6376054863) (lf 6376054863)) (node (lf 7584096321) (lf 76971182915596) (lf 7584096321) (lf 7584096321))) (node (node (lf 85837127663781805736280076) (lf 10470015004) (lf 1044936275599491120) (lf 85837127663781805736280076)) (node (lf 12953567420) (lf 918834387998048310) (lf 12953567420) (lf 12953567420)) (node (lf 7986815079) (lf 1130533259983028262) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 9002839848374808018958) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 13087506460) (lf 1107967979624333334) (lf 1335443)) (node (lf 130303739125925) (lf 8855220868584682405918) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078771788) (lf 10402881584) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584211053) (lf 1130531064315183192) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537246859) (lf 918828892922937388) (lf 1107975676205760544) (lf 10537246859)) (node (lf 9002857885867424759972) (lf 116561118134336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 85221680873486) (lf 15101272279) (lf 15101272279)) (node (lf 7986913369) (lf 8707601867903835865096) (lf 7986913369) (lf 7986913369))) (node (node (lf 47832447049751) (lf 1080980466318344259) (lf 891802890870849572) (lf 47832447049751)) (node (lf 2056347) (lf 8265006131814288850990) (lf 2056347) (lf 2056347)) (node (lf 123709958095064) (lf 138001863180320) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195149) (lf 828739302619283468) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572064459407374) (lf 783712105525526556) (lf 1071975465952673840) (lf 86441664369572064459407374)) (node (lf 14295867589) (lf 918839882334961728) (lf 14295867589) (lf 14295867589)) (node (lf 16577781927) (lf 138003205521456) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 8707538824106122330132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 1080949679992627228) (lf 9076545764274534137878) (lf 11074084997)) (node (lf 34637770711055) (lf 7527136360068471586846) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327403610133) (lf 882790748243132424) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584161841) (lf 1130534364192292972) (lf 7584161841) (lf 7584161841))) (node (node (lf 9961593097067773902854) (lf 1008905279020490804) (lf 135247849455648) (lf 9961593097067773902854)) (node (lf 135802102669491) (lf 16107044942) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728715) (lf 698140415546802196) (lf 1728715) (lf 1728715)) (node (lf 7047159865) (lf 8707691939896383438856) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972877333) (lf 1080987063388209219) (lf 9076626836764408348708) (lf 5972877333)) (node (lf 12685058205) (lf 1080959576537169966) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 138005084799008) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 9003074034455920082956) (lf 3408159) (lf 3408159))) (node (node (lf 6510092321) (lf 7822284264148849655836) (lf 9002902921859335503928) (lf 6510092321)) (node (lf 15637995657) (lf 963875881829974080) (lf 15637995657) (lf 15637995657)) (node (lf 16040943787) (lf 972878684984377400) (lf 16040943787) (lf 16040943787)) (node (lf 3391829) (lf 1107966880112705556) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764852231) (lf 107212987547678) (lf 7305793441184017317910) (lf 4764852231)) (node (lf 62125695688749) (lf 8855392005370522796062) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002017000365523092) (lf 1098963530357309448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415253) (lf 6789068426640514777096) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1163400) (lf 1008913531800387648) (lf 1107993268392067104) (lf 1163400)) (node (lf 3825655861) (lf 16912466044) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 972862741596012564) (lf 8389369885) (lf 8389369885)) (node (lf 8523800687) (lf 1107960283043332104) (lf 8523800687) (lf 8523800687))) (node (node (lf 5973155849) (lf 7526983236581629083676) (lf 8707836070477622345764) (lf 5973155849)) (node (lf 12953575599) (lf 98964502855732) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 738668407435853838) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113556504708) (lf 8855392004271011168284) (lf 1098986069003206724) (lf 8412526040113556504708)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 972885282054144068) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408225) (lf 828743700665794580) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 9076870022348193775636) (lf 1106053)) (node (lf 8633859947400709554314) (lf 138549069316126) (lf 8781695132953935151192) (lf 8633859947400709554314)) (node (lf 44535523139655) (lf 1008922873220038740) (lf 44535523139655) (lf 44535523139655)) (node (lf 110620845065368920025317422) (lf 1130534361642156102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1006739467) (lf 13691805772) (lf 9076897045045469675542) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 105565196386356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 137998105182220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 828737101985218568) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 112163273293900) (lf 1108016358136594464) (lf 810733704834072708)) (node (lf 1548459) (lf 963864886713696300) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 85222218137622) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 1107962482066194444) (lf 3326211) (lf 3326211))) (node (node (lf 990878240020267148) (lf 7527046286976412385308) (lf 107757508788272) (lf 990878240020267148)) (node (lf 581699) (lf 1135007169977630774) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 1044913185855504398) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 864780749122306076) (lf 7231862349700968775702) (lf 872488965)) (node (lf 130304812884109) (lf 8264952079822667284510) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890756686) (lf 698136016694919176) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913489) (lf 1130534362850115672) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988677) (lf 963864884029186092) (lf 91264834125856) (lf 11610988677)) (node (lf 9002857885867424645268) (lf 138551351017536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 882790748645785614) (lf 761939) (lf 761939)) (node (lf 7986815065) (lf 828737101985349640) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615985488007) (lf 116561319805012) (lf 1062939679261065252) (lf 100615985488007)) (node (lf 4362575901) (lf 8855355985369596788782) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 138001997414432) (lf 843877) (lf 843877)) (node (lf 3326223) (lf 9076626823570268815372) (lf 3326223) (lf 3326223))) (node (node (lf 999903581552459926) (lf 8264952078723155656732) (lf 1071986461069115440) (lf 999903581552459926)) (node (lf 1630279) (lf 918839885556187200) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 138004547862576) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440973) (lf 738671705165398036) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221601413) (lf 85770363232284) (lf 972859988790083606) (lf 13221601413)) (node (lf 131403384971431) (lf 8855301933377975222302) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632852) (lf 1130512367248523272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 1108015258960576620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222795) (lf 963877534855512118) (lf 972878680487821344) (lf 11745222795)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 747682760227078164) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 882780299124572168) (lf 1007723) (lf 1007723))) (node (node (lf 3825393673) (lf 123153758814275) (lf 8707745998485074772004) (lf 3825393673)) (node (lf 16980091037) (lf 8855256909476329340980) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 138005219033120) (lf 1925315) (lf 1925315)) (node (lf 3277089) (lf 6051207674188580175886) (lf 3277089) (lf 3277089))) (node (node (lf 1351843) (lf 864776898818342940) (lf 1071957873766563896) (lf 1351843)) (node (lf 15638143113) (lf 9298239982621621616704) (lf 15638143113) (lf 15638143113)) (node (lf 68726792478797) (lf 1062950677531951160) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359063) (lf 738671708118220820) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597689991) (lf 1008913529518686238) (lf 7969885235038023893014) (lf 9597689991)) (node (lf 1369155862660497452) (lf 9298122870339612098590) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 65426915254295) (lf 698136016963354636) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 8781316786604770230280) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 1135014321366990912) (lf 1071965570347876384) (lf 12013707411)) (node (lf 466999) (lf 810742499382820908) (lf 466999) (lf 466999)) (node (lf 15101304989) (lf 1062934734143586324) (lf 15101304989) (lf 15101304989)) (node (lf 8523849825) (lf 8781713103371979554824) (lf 8523849825) (lf 8523849825))) (node (node (lf 10330573028833030733832) (lf 8855148809891132719132) (lf 9076843009546522525732) (lf 10330573028833030733832)) (node (lf 12819226783) (lf 963869284760207412) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 1130504672680280102) (lf 15906709733) (lf 15906709733)) (node (lf 3178801) (lf 738668409583337486) (lf 3178801) (lf 3178801))) (node (node (lf 10847144912192639614982) (lf 9298122869240100470812) (lf 9003074065242245660740) (lf 10847144912192639614982)) (node (lf 59928820162573) (lf 1135019264740130892) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 1062957274601717828) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342691) (lf 9076626827968315326484) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 828744798566613014) (lf 1597573)) (node (lf 33538393350181) (lf 7527046288075924013086) (lf 8781713156148537688168) (lf 33538393350181)) (node (lf 61029271330887) (lf 9298239994716249522262) (lf 61029271330887) (lf 61029271330887)) (node (lf 131957436268774) (lf 138004279394384) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13624254603) (lf 15033172035) (lf 882795691481792544) (lf 13624254603)) (node (lf 103916265447589) (lf 12080627764) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288983) (lf 1130531059214909452) (lf 6510288983) (lf 6510288983)) (node (lf 135805928259798) (lf 972852292208558088) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7822230220957683957892) (lf 131952334995534) (lf 7305658340891777351716) (lf 7822230220957683957892)) (node (lf 1564843) (lf 8264952088618760306734) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1071941933532561430) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 8707601870102859120652) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 972886377069330480) (lf 1302559)) (node (lf 1630403) (lf 8855401025763917086774) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 138001057775664) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 9076861011850404134926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 918841536836894748) (lf 8560027923010472411158) (lf 1409392645)) (node (lf 1062952877763674252) (lf 7084369466302363254814) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 85221278220296) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 1130533264412213352) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13758734477) (lf 94566456254508) (lf 101158828245024) (lf 13758734477)) (node (lf 30239992635415) (lf 117661435084876) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 85221681266702) (lf 1810643) (lf 1810643)) (node (lf 958553) (lf 1044909887320358920) (lf 958553) (lf 958553))) (node (node (lf 819742003734659206) (lf 1080981569252753494) (lf 7231952429390097743908) (lf 819742003734659206)) (node (lf 4094009373) (lf 1135002771931119662) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 16844980256) (lf 843843) (lf 843843)) (node (lf 3522841) (lf 8560181039900245147660) (lf 3522841) (lf 3522841))) (node (node (lf 35736342749213) (lf 7084369465202851627036) (lf 882806687403638840) (lf 35736342749213)) (node (lf 12027736550504384708614) (lf 1080969471202017344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 138005084799024) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 882786895388737556) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7231862348606289805445) (lf 774708756708950046) (lf 7231952421693516349462) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 8855355976573503766558) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237781) (lf 972862740790706184) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 1108016360619688046) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911371) (lf 918839882200670272) (lf 1098979471933243424) (lf 96217938911371)) (node (lf 135801968320663) (lf 131955757547606) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 828747553519894548) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 7969885227341442498568) (lf 2072701) (lf 2072701))) (node (node (lf 3825475605) (lf 131954482593904) (lf 9076689887159191650340) (lf 3825475605)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 78068547059726) (lf 3309861) (lf 3309861))) (node (node (lf 10773348927599370608674) (lf 918820094346887196) (lf 9076770962947600744504) (lf 10773348927599370608674)) (node (lf 127557845958792) (lf 1135019264605536332) (lf 127557845958792) (lf 127557845958792)) (node (lf 68726792233005) (lf 1130537659237564472) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539287) (lf 882786895388868628) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10134610055) (lf 89620801896478) (lf 1044917583902015510) (lf 10134610055)) (node (lf 3691421747) (lf 9298239963929923944478) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 738675560435449868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 675614714117668872) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 112161125417036) (lf 129749620490272) (lf 1220629)) (node (lf 106115288719541) (lf 8265006130714777223212) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 1130537656821645332) (lf 16980353229) (lf 16980353229)) (node (lf 1040449) (lf 7231790286609372577804) (lf 1040449) (lf 1040449))) (node (node (lf 1286299) (lf 98966515908636) (lf 882796791798988838) (lf 1286299)) (node (lf 35737953509409) (lf 9298239976024551850036) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443613413) (lf 1130512369261789222) (lf 16443613413) (lf 16443613413)) (node (lf 3375413) (lf 8781388847497343172622) (lf 3375413) (lf 3375413))) (node (node (lf 819750800901554310) (lf 9298239962830412316700) (lf 8707836089169320017990) (lf 819750800901554310)) (node (lf 100344827939107644646129676) (lf 116556688949326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 1098986071620747332) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309929) (lf 891794095449096212) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 972859988789952534) (lf 1597575)) (node (lf 33538124849165) (lf 774706005782396958) (lf 9076870070726705397868) (lf 33538124849165)) (node (lf 53331750412365) (lf 1080987064327864416) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436235950) (lf 138004682096720) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155085) (lf 16913031292) (lf 1044925280483049504) (lf 1155085)) (node (lf 134702591025301) (lf 123157516910646) (lf 134702591025301) (lf 134702591025301)) (node (lf 729173) (lf 1130534357749841932) (lf 729173) (lf 729173)) (node (lf 135805122822326) (lf 1098953083653980168) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 3691241495) (lf 8456355907) (lf 8707610890496253411364) (lf 3691241495)) (node (lf 1466523) (lf 7896026214343152943150) (lf 1466523) (lf 1466523)) (node (lf 6510223393) (lf 101165472088096) (lf 6510223393) (lf 6510223393)) (node (lf 3293449) (lf 1044912086343614476) (lf 3293449) (lf 3293449))) (node (node (lf 86440483642843358226989070) (lf 783712102304301084) (lf 129749620490288) (lf 86440483642843358226989070)) (node (lf 11953940565911115702338) (lf 1008906380545622070) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577847527) (lf 138001997414448) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 6789077440436839301140) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 963856087936163868) (lf 7305658333195195957270) (lf 4630683653)) (node (lf 26941189316623) (lf 8264961087021922041886) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 85221278351368) (lf 1744981) (lf 1744981)) (node (lf 7584194641) (lf 1130537662458789992) (lf 7584194641) (lf 7584194641))) (node (node (lf 25840603750411) (lf 1008901980485607470) (lf 118753161773088) (lf 25840603750411)) (node (lf 93696104730989123407855638) (lf 13691240524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 1062934733740933134) (lf 1827027) (lf 1827027)) (node (lf 7852466233) (lf 7231952413996934955016) (lf 7852466233) (lf 7852466233))) (node (node (lf 963870386419851398) (lf 117658683949142) (lf 8560118002699601379364) (lf 963870386419851398)) (node (lf 12953559213) (lf 8855401021365870575662) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 138004279394336) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 1062926485121794060) (lf 3473693) (lf 3473693))) (node (node (lf 53330676293663) (lf 9297978754052024352796) (lf 9076680890955053170744) (lf 53330676293663)) (node (lf 15637995717) (lf 8855392024062220468288) (lf 15637995717) (lf 15637995717)) (node (lf 16040960235) (lf 1130511270958104632) (lf 16040960235) (lf 16040960235)) (node (lf 3293521) (lf 1044916484389994516) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2617319431) (lf 878307491057238046) (lf 8560117995003019984918) (lf 2617319431)) (node (lf 1071952929991475342) (lf 1080950779504345118) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 1062934733338279944) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 5534689829625983565832) (lf 16577880275) (lf 16577880275))) (node (node (lf 9530605704) (lf 107215269249088) (lf 972885277557686304) (lf 9530605704)) (node (lf 9076626847213796245654) (lf 138553498501216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 891797948303196180) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 1044909887320621064) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5973155861) (lf 6346391615862070296604) (lf 1071946878650286116) (lf 5973155861)) (node (lf 4228243487) (lf 8265060178308352278580) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 90170356006948) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 1062927584633028622) (lf 3227943) (lf 3227943))) (node (node (lf 810742502000967812) (lf 1134992876326469660) (lf 9076861034940148318264) (lf 810742502000967812)) (node (lf 5167996939) (lf 954875279644983372) (lf 5167996939) (lf 5167996939)) (node (lf 132507057873101) (lf 1130512371275055172) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473755) (lf 1062930883168043028) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355901063) (lf 13087637548) (lf 1107967979624726550) (lf 13355901063)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 137998104920076) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513849524) (lf 7969669054559328321544) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5704687637) (lf 963882483530252364) (lf 1062968266563715104) (lf 5704687637)) (node (lf 12886417590) (lf 8855355984270085161004) (lf 12886417590) (lf 12886417590)) (node (lf 6510338135) (lf 82471626735638) (lf 6510338135) (lf 6510338135)) (node (lf 1024065) (lf 76969035431948) (lf 1024065) (lf 1024065))) (node (node (lf 1286173) (lf 116558702215196) (lf 9076861025044543668262) (lf 1286173)) (node (lf 96716463925156082222497824) (lf 8855301946572114755638) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443547813) (lf 1130522264866586662) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 1062927584633159694) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 95668115193886) (lf 1062977062656868432) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 123153758814286) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 138001997496390) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309933) (lf 1044916484390387732) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 9003074038853966594068) (lf 548869)) (node (lf 15772000427) (lf 117658348077086) (lf 1099008059235991632) (lf 15772000427)) (node (lf 1062970472097464460) (lf 8855401042256591503444) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 61030076637231) (lf 1062958374113345606) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1122439) (lf 13087801408) (lf 8781713111068560949270) (lf 1122439)) (node (lf 64325255864357) (lf 123156980039726) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 891797947766325260) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 738665108095631368) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626117) (lf 1135019269370642508) (lf 1108013059601661984) (lf 99516339626117)) (node (lf 94905178124558540946620442) (lf 954857687458938924) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 882790749182656534) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 1044912086343483404) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 6420241642551826022428) (lf 1062950674377408560) (lf 85837127663780156267462668)) (node (lf 12953567416) (lf 963870381587415094) (lf 12953567416) (lf 12953567416)) (node (lf 7047274567) (lf 1071947981182058534) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 9076626824669780443150) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 774708756574732316) (lf 6125057705276382412822) (lf 1597587)) (node (lf 130303739125901) (lf 9297942726354516951070) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513262256791076940) (lf 10402881616) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129856946257) (lf 1062968269717995608) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11610988683) (lf 918841537910636588) (lf 91262686642208) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 117660629778496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272277) (lf 738675560569667598) (lf 15101272277) (lf 15101272277)) (node (lf 974953) (lf 7305658325498614562824) (lf 974953) (lf 974953))) (node (node (lf 100615985488019) (lf 1135023662652096579) (lf 90165322580004) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 8855301942174068244526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101313244) (lf 108856349032475) (lf 15101313244) (lf 15101313244)) (node (lf 3244301) (lf 8560117989505461846028) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 7084360458003596869660) (lf 1062977062656868400) (lf 105014031999119)) (node (lf 15369609413) (lf 8265060184905422045248) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 127553751547952) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 8781325800401094754324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 1080971123422527516) (lf 828744798566744086) (lf 13221568645)) (node (lf 61026049777679) (lf 864777995108745246) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 1130511267736879112) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 1130537662727225452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961593105863866925062) (lf 1080962874132160564) (lf 882806686598234144) (lf 9961593105863866925062)) (node (lf 105015777091751) (lf 16912449614) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056403) (lf 81366008160276) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 8781478916191355863048) (lf 1024123) (lf 1024123))) (node (node (lf 2214780937) (lf 1080987068958376032) (lf 7305793448880598712356) (lf 2214780937)) (node (lf 16980091061) (lf 1135002772065714222) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 135247849324571) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 9076861010750892507148) (lf 3440927) (lf 3440927))) (node (node (lf 10625756967207516225564) (lf 7896071240443822080028) (lf 9076689898154307928120) (lf 10625756967207516225564)) (node (lf 15638143173) (lf 8855446067257749012544) (lf 15638143173) (lf 15638143173)) (node (lf 9224444023324234301610) (lf 1130522266074546232) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 6125057704176870785044) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617434119) (lf 954849988058832926) (lf 882787995705966614) (lf 2617434119)) (node (lf 62126769446959) (lf 9298113863140357341214) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1130537656016338952) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 666607517010395144) (lf 8389566549) (lf 8389566549))) (node (node (lf 1147016) (lf 1080969474624847936) (lf 108857020432416) (lf 1147016)) (node (lf 3825655861) (lf 783720898397323308) (lf 3825655861) (lf 3825655861)) (node (lf 15101305045) (lf 1130522263658627092) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 8707836055084459556872) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573028833030750228) (lf 711654508266242076) (lf 8781623046772594769956) (lf 10330573028833030750228)) (node (lf 12953575583) (lf 8265096207105371308084) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 1098968479434702884) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 6789140487533087719438) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 9298113862040845713436) (lf 9076770969544670511172) (lf 1368103)) (node (lf 51132727140421) (lf 1008918475173527628) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507057823917) (lf 1130522266879852612) (lf 132507057823917) (lf 132507057823917)) (node (lf 3514795) (lf 7969822183543728963604) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 9076897043945958047764) (lf 1138821)) (node (lf 1417261) (lf 10604232734) (lf 9003056061838852423768) (lf 1417261)) (node (lf 61028331806791) (lf 9298239993616737894484) (lf 61028331806791) (lf 61028331806791)) (node (lf 110621361578709332299202606) (lf 1130537660177088582) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 80396297311661228071944203) (lf 1335374) (lf 747687700647411744) (lf 80396297311661228071944203)) (node (lf 101716973740197) (lf 112162266251316) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 972862741059141644) (lf 1777753) (lf 1777753)) (node (lf 69826975260727) (lf 882780298318970888) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 954848892909928580) (lf 117653516173379) (lf 1108019656671526944) (lf 954848892909928580)) (node (lf 1548443) (lf 1008900882987483180) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1044920335768289302) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 738667307924226060) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 774704903049543708) (lf 1044942872669356080) (lf 990895282651873428)) (node (lf 614467) (lf 100064014483510) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1107976778201088038) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 8781695092272004923406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 864776894858919964) (lf 7305649325995941199894) (lf 1409359877)) (node (lf 846771849111306380) (lf 8855247890182446678046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513271053890756684) (lf 698139315229851656) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856913457) (lf 1130537661385048152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758472325) (lf 1008900880973979692) (lf 1062940778772611104) (lf 13758472325)) (node (lf 1499191) (lf 12885934144) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 1130511268139532302) (lf 1007711) (lf 1007711)) (node (lf 7986815033) (lf 882780298319101960) (lf 7986815033) (lf 7986815033))) (node (node (lf 118208171532423) (lf 1008923975214694486) (lf 1071946878650023972) (lf 118208171532423)) (node (lf 4094074925) (lf 918829989951537198) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 5368971291) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 8560172032700990390284) (lf 3408153) (lf 3408153))) (node (node (lf 999903581552459918) (lf 8855247889082935050268) (lf 1099008059235991600) (lf 999903581552459918)) (node (lf 12027736550504854511682) (lf 954868679756595264) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145191) (lf 130852286480432) (lf 16175145191) (lf 16175145191)) (node (lf 3457357) (lf 747678904554356756) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 107212853723164) (lf 1044917583901753366) (lf 11074183301)) (node (lf 131403384971407) (lf 864777998329970718) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974708232082422267924) (lf 85221278613512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175186156) (lf 1130538762238869612) (lf 16175186156) (lf 16175186156))) (node (node (lf 10671480967) (lf 1008906378532118582) (lf 1044936275599491104) (lf 10671480967)) (node (lf 135802102669479) (lf 131955623329876) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 1130494775867523092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 8707745983091911983112) (lf 2072827) (lf 2072827))) (node (node (lf 5972877321) (lf 1135039060579942512) (lf 891802891542118436) (lf 5972877321)) (node (lf 1564735) (lf 819754096684089396) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 747687708499165220) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 8559964868217642598414) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 918820091125661724) (lf 1098979471933440056) (lf 1368227)) (node (lf 127557845958852) (lf 1080969472141819968) (lf 127557845958852) (lf 127557845958852)) (node (lf 68727060930637) (lf 1130533261190987832) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408215) (lf 8560027921910960783380) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134560903) (lf 1080953531370700830) (lf 8781541974282720559126) (lf 10134560903)) (node (lf 1369155863667154990) (lf 963857190132301854) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 47834326425623) (lf 698139315498287116) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329169461) (lf 9002677715489687502856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 105564056043584) (lf 1107994367903711264) (lf 14161191059)) (node (lf 4362543157) (lf 8264961094718503436332) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 1130533258775068692) (lf 14832804045) (lf 14832804045)) (node (lf 8523849793) (lf 9003074032256896827400) (lf 8523849793) (lf 8523849793))) (node (node (lf 1269787) (lf 9297870667660967264284) (lf 9076861023945032040484) (lf 1269787)) (node (lf 864796144030826654) (lf 8855446060660679245876) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443580645) (lf 882796796832153638) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 7969732108252646506510) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120685952352403462) (lf 963856090620674076) (lf 9076861041537218084932) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 963886874261880910) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1130533261996294212) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178857) (lf 8560172037099036901396) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 882787994900365334) (lf 1138823)) (node (lf 26941055082509) (lf 8264916051025648255006) (lf 9003074085033454960744) (lf 26941055082509)) (node (lf 61028197523471) (lf 1080981566769725526) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913796782) (lf 129752774836304) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11476787339) (lf 15033983072) (lf 891802890870751264) (lf 11476787339)) (node (lf 103916265447573) (lf 105565330604086) (lf 103916265447573) (lf 103916265447573)) (node (lf 729175) (lf 1062934733606715404) (lf 729175) (lf 729175)) (node (lf 135805928259766) (lf 1044909887320227848) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 954862087519248516) (lf 131954482479182) (lf 747687703466000420) (lf 954862087519248516)) (node (lf 1564827) (lf 8855247898978539700270) (lf 1564827) (lf 1564827)) (node (lf 6510321697) (lf 90170355646496) (lf 6510321697) (lf 6510321697)) (node (lf 3178761) (lf 828739301008605196) (lf 3178761) (lf 3178761))) (node (node (lf 18144022421519) (lf 8855211860285916020764) (lf 1044943972181000240) (lf 18144022421519)) (node (lf 1663171) (lf 9298122883533751631926) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 107762541953072) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 9076870019049658892302) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 89620667285532) (lf 8707601875600417259542) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 7527091324072197799966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 738675560167014408) (lf 14295916691) (lf 14295916691)) (node (lf 7584194665) (lf 1071984265065775208) (lf 7584194665) (lf 7584194665))) (node (node (lf 112711552966797) (lf 107213927465004) (lf 107756703318048) (lf 112711552966797)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810635) (lf 137998239399950) (lf 1810635) (lf 1810635)) (node (lf 958521) (lf 1062924286098276360) (lf 958521) (lf 958521))) (node (node (lf 963857191810515078) (lf 1080981565829988419) (lf 7305739405685070168100) (lf 963857191810515078)) (node (lf 8389107757) (lf 95665967972398) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 118753161642011) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 8707754992490189996044) (lf 3375389) (lf 3375389))) (node (node (lf 53328528793629) (lf 7896026204447548293148) (lf 8560172056890246201400) (lf 53328528793629)) (node (lf 14430036103) (lf 1135012667535769664) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 135250333057072) (lf 7449976939) (lf 7449976939)) (node (lf 3211601) (lf 891794094777696276) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 878296495940796446) (lf 7305739397988488773654) (lf 1105927)) (node (lf 131404458745999) (lf 9298077834343338311710) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771141) (lf 1130522262853320712) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911367) (lf 918841539252813888) (lf 1107986671322202144) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 138552827412566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 1130504671472320532) (lf 8389402717) (lf 8389402717)) (node (lf 8389566573) (lf 8707754990291166740488) (lf 8389566573) (lf 8389566573))) (node (node (lf 5972959253) (lf 138546921832515) (lf 972867685371740196) (lf 5972959253)) (node (lf 4228309039) (lf 8855301945472603127860) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 891802896575283236) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 828740400520101902) (lf 3326245) (lf 3326245))) (node (node (lf 10773348923200854310916) (lf 954848888547295260) (lf 8707908139066776682552) (lf 10773348923200854310916)) (node (lf 127557845942408) (lf 112158642389068) (lf 127557845942408) (lf 127557845942408)) (node (lf 110016824881924623630630988) (lf 1130538758749208632) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359067) (lf 891794094777827348) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 86869874860062) (lf 1062931982679932950) (lf 11208351879)) (node (lf 12282405043) (lf 1080950780444147742) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 747682759690207244) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 6789077433839769534472) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3557007381) (lf 112163272900684) (lf 130849266335776) (lf 3557007381)) (node (lf 105565532897460) (lf 8855301941074556616748) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832738461) (lf 1107966880112664596) (lf 14832738461) (lf 14832738461)) (node (lf 8523751489) (lf 6789077436038792790028) (lf 8523751489) (lf 8523751489))) (node (node (lf 1302683) (lf 105563585773596) (lf 8560181054193896308774) (lf 1302683)) (node (lf 4362543153) (lf 1080962875072053300) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 91269867634726) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 9076536752677232869390) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981531652258) (lf 1080949680932519964) (lf 9003074066341757288518) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 1080981565829988430) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 1130537660042870852) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342697) (lf 9002902902068126203924) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204363) (lf 711654507528044572) (lf 1062931982679539734) (lf 1204363)) (node (lf 59926403915789) (lf 7084333437505344225310) (lf 9076897092324469669996) (lf 59926403915789)) (node (lf 62127843434573) (lf 1135030259856408672) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407344877742) (lf 138005084799056) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 42333143932939) (lf 1335422) (lf 1062939679260966944) (lf 42333143932939)) (node (lf 134702859460757) (lf 12214845494) (lf 134702859460757) (lf 134702859460757)) (node (lf 794713) (lf 1098963530625744908) (lf 794713) (lf 794713)) (node (lf 1112522164304265398) (lf 1107960283042938888) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5838725143) (lf 13087260750) (lf 8781397866791225835556) (lf 5838725143)) (node (lf 2056371) (lf 8264961095818015064110) (lf 2056371) (lf 2056371)) (node (lf 106389051217826615441096736) (lf 107756703186971) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326217) (lf 1062926485121531916) (lf 3326217) (lf 3326217))) (node (node (lf 86441664234464075638292494) (lf 7895990175650529263644) (lf 130849266335792) (lf 86441664234464075638292494)) (node (lf 11953868503918561476612) (lf 9298239977124063477814) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 10402529328) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 7305586274501646270484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 747680006884605974) (lf 4630814725)) (node (lf 61026184060967) (lf 8855256897381701435422) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135158341) (lf 137997836484616) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584194609) (lf 1108013062084804712) (lf 7584194609) (lf 7584194609))) (node (node (lf 25840603750407) (lf 1080959579020197934) (lf 127550328537120) (lf 25840603750407)) (node (lf 93696104703966975552176150) (lf 14227767374) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 1130533258372415502) (lf 1827019) (lf 1827019)) (node (lf 860249) (lf 7305739390291907379208) (lf 860249) (lf 860249))) (node (node (lf 7896026205551422750854) (lf 117656200593475) (lf 8707691955289546227748) (lf 7896026205551422750854)) (node (lf 12953559197) (lf 963865986225324078) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 129752774836256) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 1098955282677628940) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 819740902544556060) (lf 7969885253729721565240) (lf 4362346525)) (node (lf 13356277897) (lf 9298113881832055013440) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 891813891691561016) (lf 15906726091) (lf 15906726091)) (node (lf 3342673) (lf 1062930883167911956) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764803079) (lf 918841536971112478) (lf 8707691947592964833302) (lf 4764803079)) (node (lf 1071961176664260750) (lf 1134993975838097438) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406084) (lf 1130533257969762312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 666607513789169672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9530605704) (lf 954868679756505152) (lf 1044942872669356064) (lf 9530605704)) (node (lf 9076653869361651826838) (lf 15033417824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 1130512368053829652) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 1062924286098538504) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3825475593) (lf 6641539521041959993372) (lf 1098968476817162276) (lf 3825475593)) (node (lf 8523341871) (lf 918833288486420532) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 972867689868099620) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 1071934784021987342) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682631049378) (lf 85770363322396) (lf 9076870042139403075640) (lf 1026919682631049378)) (node (lf 5302214667) (lf 8265105227498765598796) (lf 5302214667) (lf 5302214667)) (node (lf 132507057873069) (lf 107762542051396) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490139) (lf 1071938082557001748) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 8781623039076013375510) (lf 13356032135)) (node (lf 16308953267) (lf 138550008840236) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881991) (lf 828747552983023628) (lf 122610110881991) (lf 122610110881991)) (node (lf 1103514964915290292) (lf 8707538817509052563464) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801187861) (lf 1008918473160097859) (lf 1071975465952673824) (lf 46732801187861)) (node (lf 12886417588) (lf 918828890439909420) (lf 12886417588) (lf 12886417588)) (node (lf 6510338127) (lf 738675561106538518) (lf 6510338127) (lf 6510338127)) (node (lf 925793) (lf 828739301008474124) (lf 925793) (lf 925793))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 9076870032243798425638) (lf 18143888187405)) (node (lf 106115624304824) (lf 864791192469504054) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 1044926383417786406) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 1107963581577953294) (lf 3408183) (lf 3408183))) (node (node (lf 3154485291) (lf 105563719991326) (lf 1071984262045827152) (lf 3154485291)) (node (lf 130305886822541) (lf 1135039055815114830) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 972886377069330459) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 1071938082557263892) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p30874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3c1669161261640c23b9d1590ee6356e0a690308ee7017c9a580850e3a1f843af81fd055e16e488b8773269e1c8635591608e1318842d945b98396164c0f641fd80be4d2c042871f0f1e1ea41c6808303fa40c4985916126a6445c2c983b50b6b119c34c41fd8e3a1f843b98719101e1e6438b880d03fa44e42dc85b5222e16ee2cd928e8b731c743f087730ebe1c7c3c787a90e32203c38487eb071a356c2cb934f090a445c34d813b0396164c969865501d214dc1da81eb224e002c2db85b90b76141411e841b0f62039c409809d0e42023a0fec38d26b645842c792af222e449c9aa859b039e449c0fe823b04de09ac2e99319074245229adc597090a1a6c9acc65926af1adc8af535586ea42629a9c59b26a3073c0fd534f8b36073c94782d5227207f411d91270c7e0ddc13745b5a2c2164c0e5838d0e321c7c38e880f0f1e1f843f587a90ebe0ed40f681eb0d2208ec29b85b50b6e45742ca861ea69b02149a5c03326930f1c8a453478d6a457a9a2c23d03d54d0e1c681cb0b2607b41da82af08ce1a6a9a0c23b01b14cfe3d3932f03d54cf6024929aa6770e342c7846907694ce692987a2a66f1e3c3d453358d66457a999c00d0032116c14e8112a6631a9c8b0532f8fc21d7a996c4bf08014cae2ce869f2653152c30f40c3a54e1fba003c07b222e01f48a7859300ea3db40018001000a001c11e80c303d606543b0878f0f520ed4233846902724c9e1689160a64b00cc991d149078e4c868ab816121314c7e11f81eaa63b152c33c531b8716159c22083a2a6330f1c751931782ca455a98ac6590af61552989c44307454c460a39098855b0ae4156530f8d8a1ae489c829d22bd4c36018802d1e254c2e2c7847307690b7e3f0871c85bb0b7418982dea53f072494f42ad83960ab2984c23b0c35030e0e5823d03d6030c3ae872b90121caa983c011001a04d2982c00d026d0ab62c4806703d90aa6156830b05514c0e27393018a1e148a928c07f24a14bfe09e8fb302b6433209ec15902ca3eea09cc13d003204e297ece5f1d3a0a2474352fb839a012c0ee468181d6043233ec4e7094e148a2fec6810a7a19f2054c01f01521daa2fcc5fd0a7617e297cc4eb0a4d1d964038764977f19a43368bbea5ef15fc0f246178b7a185a97ac6590cf54bce1b482d6a5e3154c01452ef81d604da976c78f0fed075e0e48037043e075a975c0eb02251a7632c867e8d331a642a2869ca5d346748cf862323354b761b38384a46f05dc91b84ce8207040c96e52e7839e16940fe52e586ca49a2971c39309ce13a41d5452b861a0c541c245298a5612cc294478190161e02970c68717394b7e1c9857b075613cc22e818ea5bb13cc0c7419182ea06428d1d1a323354b6e0e8820500514af602f92bca5b30acc0f652d786ca0dfa96ac23b0c314b4e2c983b3871a0eca968c38d00d60ed2967c277064d4b360e785a10aa94b2e30e8716a593168403881f8a58f02143a8c751258b203c38c477190121dc2961c5ad03d64b0630e87ee8f7b1f843de476d901a1db295bd2af256e021295fd2a70f694af61c683b32577021495cc7a1256f203438b52b58d46388a959c66719e94ac640a87c790161f1a8d1d1a10d46468a87cd0fb0d4643e232ec5550da2197426752af871a072c3ac87a103da1a341da52ad8b2a16ca955c38b07413bd601b803f1de90ebe1c683aea5531d3c953c80d0f414a9625d84cd08054a8e0e481d69f3b054c0a3815f1f394a861c5855d07414a7e142855f0076076294ec6770dbd4a6e075810ea53305cc1ac811d03414a5e0b9835d0182068a0d6c17703594a5623c92938e221d1a948c6f90dd23072370c4f50dc1045e36786df0dc219642ba855482230444008811687130734022857d0536078a1c3c38906120e1a385c00b0e161c22398c80b0e614a3e0e782cd03f54a362af81d6a517116c25452898b464a1e32c82d10d354a1613f8326a50709dc16c5281803e04da93fc0eb027549f61c981cd00a600a21fdc57707f60eaa3ffc80d0ffd330e6618cc1099d1e763f0879ca4f7203c3a852798cb21a6a93bc28305f149d607683268eaf013c15081128e1f1c3c3ab409b82f6026a935c59f0b4e096a3a1d26b0e8549ce2de8614a4e316940fd526f839e07f2936c0eb026949ae40c87e2821304240818028a4d3080c12f52678b460ee61ca83b8a4cb0e542d383b8a49b05d49265263867e0e12930c79b0e4f2024393525f86820e1292ec17524951fee40487faa4b7196433c525989d2100a92bc4eb068e495636786e0a4a7203c3cc52518b4e07ea3e6c8190f99493e39c87e48fa71f9c3e947118e221f423c1c7d30fce1e0a922c1752489493627b924b867e064239fc4f70e7d49263bb880b0e75491627c9244a48f1e6440787f0a48b0d340c852438406096a920c5450a96185291fc5390a76185291ec59d0d2d48ee0e881d3064d48e610182348e73204c39c523781e206b291ac3970732133a919c275051948c62488431089948be13b87e984060d0c193476b832206341a281128c3b20343ac461b8c36150c30e47158e2a1daa383c7070fd214da3b4c8070ed148b60758028a45705dc0d752298f22489e40c8742a44b20743a4c7e70e91488e19d837ea4430d0c118473f82ea02dc1a481908e271c4c39f418f82ea063a1f0c3e10801) (ReplayFast.packedGroup 6 0x15740fe915f2292455c22e8659261e19fa3b0d14f000e161c1c687f70f1e1d842dc812126e94e063ac8007264a44e49bc9330a45f0da4917537f8ee209ba129c7e70f1907ee03881cf25921684126825303f54df61418112a6f71afc8ab537980e21e82993c78f0ec107ee0fd82c385860c9a0fec759000e15740fe47f7800e161c3fb9326a587072c11f862f25854dde96085aca6eb0ed43d387e10fea19142d653738d8a455a938c1cf05aa49c29b8c0c30b594c9e99385aca6df08ec09c819501914db616782fca2bb073c16785a503ed02a627b80a88f43073c3d05159a2b245729b5c7e50f8b204c3e2531387161574989534da69a455a9a4c38d269149e62d282cf24f14da603e9264a6cf01fc93243a387160e8a9b2c62b0b5907b60e581eca6af0d1c193533f83963574123933ea2b3001c2ce91588eb31d649a6c6bf000d49460e79250a69311ac1da531f83964c7a976c5a726891f4625887d110161f6a3acc75922ae4bb40038481266149461669250a5db1d649769348a697162484c5349a2c2168c072934580f20ee2988c55d0b0618bc2d647598eb2455a751c02f01091d66751934d262240c49929139000e16ac07583d308b20144089829d22be1d6435191608eb30b443ac533586760e123d0c5a50f414c9e3228006a64b1b040035311a6223a8a976c6a7000d492e38f92ed0b59456e976871ea2b349e499a480d8c7616b2229c453099d1fe640787f88e5320343944801901220027e6c21b0ac60fbc2ec476d8eda09b27b6c23b04d91e1600f80d88e3b072c8ad41af90321e141834007a2b206bc00380731d4601f481883c1029e455a003c1af22b2001c0379349206107f61e49148800f45640d7871d1d4607f488b914f0b263f3400391268eb3121434c400780ea3db402b90990eb2203438b80852696001c8ab509983964d127e6cea3262240c23ccc6590d291c7638e87989e2715b42de864b0bed35762c5841707651e663cc807501c91e668188ea3029a44e2158c2b10b7107f603b80e4835f07f47519159078a06ba340c1cf24a119560358654835f453c0fe8ea322b21c749a490310b76445c1e683cb22ae45242c9806b071a3574044909902ae3f340759327076a1e8c4078799035e3c4c01c931b22be0a7434082ff022613cc92541af80d6357406d91271eda08f499282fd035e04d29a7c5110a4d4d261e691570296426299bcfcd02824262993c46708d24c9c09d41af8276144c1b381aea65f165c93c53258b26072c15782d103de45843b0933726754c8e1d99321818e4c6639587a4a5b313cc0c652af8ade4a3e2cb85b2a2b707ac137876d8eda1d6238ed139079a4c6234dc48505a204e214bc29d08b619fa148c29705220c9a32ad33b07ee072c96c45d98b6e1762299c5470a9200a21fec38d05724c2c2dc83f7a65e1e9a1d0c3fd07ee133a0fed159074207f2298c05f26750e8629883a107824d848ab45318a5a456c1d085330a62445c02e93650e3a1f843af865503d514c61d08599039e4abc9a783a18a5a453c02f9323229e0e84990805f22b64d2c0428531222e4d248934531a2c2017c298934b010a1c7c3c787a9261640c494786ab22710e868a7915b07421a6c88b805f224e4d249928084a69314cc296871d0fc21d7c0f5823b047e457498bc64b0c2d1a6e0e79317255d0e8602f85310a5a4d2c042871f0e3a1e3c3f087a90ebe0ed423383a1222e4d0c32c915f0ace4d221d0c1cf255e4d5c32c83a10d354c8e2cd8597222e4584990934b256d456e8ad856326454d8e25f85268fd7203c3f58536a6bb4c6489c53598f4e18343f08804a6a7024c014534d9f9a054c84c530d803e02e20fed15903fa0f048ab930d26c1195632a823b0b32449c11f861722b94d1e0e5805d25b3164496c530d8782455c986911700ba4d9438c880f0f321b0c89c935326b94c362cc81cf269e4abe89c87a1859e07ea390c38b00660e8a32ac64b26ce4572303c64b0b2a186229ac64b24e507f68ac81fd229e15b429a91390e42445c303802b006600bc986934b22923f348ab839307fe0eac22e93468c0f164c0e5805f0f4207ac11d838d010a4af438c871f0e2e203c3c7880d0fd61ea495791610b2e4d0c2a586550a6e181c8ae8d5b8c9618623d0c05f071a1d843ac878f101a1ea438b83b5010a125c9a591568e43017c1c681cf0b364a3c81881fb059e458498586a90f42455c4068717269914d602f86c322ae4d2c042871f0e3a1c5c3c787e1101a1ea43af8535222e164c95791610b2e4d649a145358d86455c39083a1029a05648188fcd090a49fa1d0c2d51ab507f68ac915b03fa0f048ab9363222e01749a7913926ca1c6440787990a6a0ef48a4838b00660e8c1d0931b08864d4c21e83ef22be3f348b08f13053a0ae402492eb20614d9e11f9126a6a70e2c9a95365810a00cc9ae453580ba072c38c871d101e1f843cc875f03da14d42c89161077a45249a9c03307464c6c221935322be0a747e653638782455c2cc81cf269e44e40fd82cf26c31aa48b0535f8e721d129aec3bd22914b169628798a6b7062408a535580664c6a9a9c03307464c6c21e915f0ade1a729a7c3c126331b0c8ab47738396164415c81ec83fb456c8ac914f071a017c990934b010a1c7c38e878f0fc21ea43af81fd055e16e488b87732272)) (q (ReplayFast.packedGroup 6 0x1cac9938b3b079a0f2c5ef823d019224cc7e581ef2136065c81941ef80ca45643d493270b2608f40f782af08221e9439589330192031c00187b90f46494c98d8f11085a146c15c90109e23190431a8fcf205e4cbc0cb909e85730ae4788502fa65e40da7e7d0a1032e40e27e5d095032e40b25efd1590f524c9c3d287b90e56104484891292246146c9d4842d07d218848968bdf029640a25efc59300ca24cc11d8247225e165430b4b3b8736001c944839b000e424489591590f4a1ee42088643276d24ce9cc80c89013158c04680390436028c93092aa87370e6c88a93b3078a4ec21cdc39b079a0f1484b9151101224be0a5902e90130e6c1e683c51012449411e9151212e001c9a183cb00de125c0ab8fcb00862f7c8b092ef01d624bc4998b3b06da4d4c12c4809a72e4542396d23f25590e6e0038fcf27260e6c8b59153224a202439692d325824c0a8b5c3c32722458a7e7cfcf0d7e4e727e7d3ab00de001c1df916b1f9d4ef6354916c9f9f123c00393911f9d4e660ca880703dd3f3e84e939902ae3f3a997c5950a69451e0cb80c89e23429499790a297bf001c8a38f1107d64bbc8b0927f05920b449159155096612fc2018be70d0e2f7a9ddc43d0a2a12a28b5c07322d54ee61f492a0a76f147421653b5a69a10a29d9d115078644629c9d3b307864e4a9d9d151077e452a8b5c41322d60ee435685a30b3e45c29d8c6bf22354ebe84e86c521254eb61df93ab8d7e454a9d4d117257e109a9d3c56d0b654e963dc842ea7470c340c853a180de4bba9cfc29d08bd4e7681a814b21394e6e2cf83b8a7334584561849515814e5e3619136a72b1b0c890528980c64a229c9c3c9228d4e462c486bf2252452c98ad3030c8e4c529c7c2af24fd4e362748400a71716f43ec516b88260ee42cf916aa7134afc2144105820a03ca94bc039252d4e1e2b383a28f7f491c1ce43f783da0fdc1da442b8c8210aa396c5890b26454a215c0c908561cb43df538583520dac1b681f4a7070cfc0c7538186ce06a29bdd03308d240ea58dcb31024a2c6a9bac5970f314dce29692aaa6c300e42c3929726734ce41da535d89d2100c25f8522a69b1ee43cd534b8a2206aa9a1d1510a36425a6accd571ab2133a813d027032e423a99fd02b032e424a99bc3eb25554cc6955852d07654c9692392d2a62b4b0496952d98c424b62989d2d30aba00f43f8925307454c3e9619116a617161c1d9530380c64d2a97bc58903d54b663dc842c8f7b1ef43fa52d38aba16b2964c5870c8e0ecc961d2bf08594ade323863522d54a761fb85b8a52f0fac950429f853e117a406c80d222d4a360528028a51345642c9823d101949069208694a4e308f438e516181d64bbc09d836b22bf14449154fcd8b2a49ca40cc4ed068a0642409c4ed0319203e208840f1ee920363d4932703d5202e2d081f8901344943239152900f0abc09c480380d64d0a2c8c591256d1dae0ba876a8fdb162496147e78ab220323f0c58b267d1f7e02c934a8fbb18a47e647db80ba42623ecc39326290ff603583fc8faf0e3498542b180d60ac23cac1c9251904f60af813c8f1f1b3c94e418382e2060a0cec1730339068e0b981a28db31b1c36c41d5839207520ecc1c903b106160b88184830f05c40c3418182e206021cec38b07390e7e1c5839e834b05cc0d241a182e606820cfc173033d07be0e581ee876b0e341da41eb839607aa0f4c1cb03d11b9e36486e687630e341d8474b8f2a1d2a3a0c7950e811cd63ca87348f171f9c3c547338fce1cca005c78f00151cb63c7872c8e3f1e3c38f47a78fc21e9a047c807011d1ebe40387ae8eef202c3bb478990261e22386c8130e191eae40987aa8f1b20643c6477d90321df23a6c8030e991ee640487b88e4b203c39245378fda14da258c7db09611f063ee84b08f1b1f5c258478b8fbe12c23c4c7d9096110ce3e08432860f1e3418347878f120c1a391c78b060d1c363c38306811f1c8c047400b8e1a002a8acc59300d610441d9515782ea4b626aec0651ab9453e25093028b7301ac2dc5149839a4bda89cc1cf2591075e2b281d6a22f01ac9694ef580763bd2370c6cf0dc140c6285929687f70e4c1fd40f382f203ca32fc6d10cbd08360e8820c83f3073c0fc41f7839e07da1f1c39707c5062e0ba818a831b05d40c6419382ea064a0f2c1cd03c9078e0e681e283bf07340ef41e1839a07820fac1cf03e90eae1c983aa8b8f1b4c2e346df8d9e1b7a36ec6cf0db90a060e9828083bb07340ee41ab82ee06aa0d8c177036106a60bb81a88dc71b3c37147f780f649c22ddc07b0b751d86032806b1ec507f618d831505b1001e003914f03fa01ac9c09116890f0bec19d82fc800f1d6400383c322ad08e60658028800f08e400386c50d5a1ae489c916122be121c9444239800e1d8489c8759206208e4034914f07864dca11cc761229108ce119830d04711d863b087590fee455c81880690786453a3b0c7590fee1d848ab47f78eb21fdc9bc93608fef40c488b87f72699094e258830704a61f7a307c6870c1d1fde03387f6a2931fdc9ae5127807a4c4a3fbc7590ec30f0c0fec00726f6449c00381fd266112162de85f283fb07f499291390ec2001c8a785870eb24de424282d1222e4b0c8ac4761a0624cdc8939031229e001c9c0911707fa45843b085570ab6) (ReplayFast.packedGroup 6 0x3da68d88f691f9e036c9048f47006e085c1df91f9079648642af86470f2a161c813d27b0fe216b27e7d2091f2a3da49098fcf2023146c8854fcf9f9e01941df91f89f9f46c41df83cb23f248647e3c41125913dde25e85229ed33ddc8448f6924253dde8f792131eee3d1c06d8f9522163f1c0b191dc850b00fc2b58f73050a3f2e3cf870f03b13f1e8f792091f8e45f492885bb079d3f1e8d88933251248641e291f89eef46c401f856b042e4a8c3aa879d25560fac9044f75a012055c8854f7388860e8a7b8c063047a162438e422984520772788c3bf078a47bc90c8f1124113dbe2cd85731ed74d440fc81e3245e07827b4c14b22153d9e2bf81e29ec715fc0f04f53808a07727a6c6b3243d3d2693d81d89e23162406d8f4708aa191c8d84bdfa41247bc7ca893323612cee01f83a303b210f49be49338b124c52407c6b9243d102e1dd91ef241218b49694405880a12dc205480d8b2601ac11f840f10191cae2f6864c8d1709542d0926e847303ac11c92ee890f09544054455a64a4a5a229c36b05b50ab622a8452818f01a49a440c5818e0ab47a680c51ede052c7a940c5818a031c1e68f71090e3d9c9bc86a71eed121e06383cd0d823dc2156c0c7055a3dac0628071000e1fdc7bb868b1ede0f347b884870b424d4416686af1ecd121e0638007018a0ab47b5868b1ede0f347b883c91ed215743fb8f7700e23dd4407862d0d5e3d9c166927f1e9200f4243468b8fee3ddc7a9868b1ee216ec3588f668d171fdc7bb84690a36163c038868b0b424d4416681631ecd1a2e7ba880f0c5a4b0c1d7460f88d640aa113c2270b82024a215c36307010e6e01c83eb08521edc3da9253254e4cc215cc0651aba090499041e98c8e18b489740c98b4a07e2063c0c5000e0ae42159379018e429406483cd0d52426a064c41100ca4de4852858f07661e8c929909d03d21a8c84d90a3079242542ae909125921454254843d08b60e8c01e8fac818f0314215937905720194003841100e2031c1e6859b0b7607e411d8b3b01921e941d983b10d164dec2359168819301c42cd81f9047616ec39587b91266032428d8f110859031e00380c508564de415c8065082201c41cd83c90c1e168489c935104760b3459d80c707660ec42c3868b22d9031e03284110f461e94929872b00c2031c81a902d00064b242ae93bb0745183e00380650822183c89991711aba09043d2872b17be018481d460f80ca10442c783b30f4a1cac5ef93850c1e40a481c8241019240d40dd92c897bf0b349b781f48737001c21582b900ca1044062839b22c644a42c383b30f4a1cac499823b048244e48b3493380c203248198195059a04e21cdc007018a10ac9bc82b900ca104428d839b2779183e0cb847314b510ae21590930c1e0f34361909a8c1f424c360909c8857001c15c8411018a01c449983cd0b360f2c0fc935104760da430787f7270a2f7c997842b229644a4819916500c20fa432087290f6a10a2215c0650822146c3619121226a44fc99f83e908552f7e11d80070822097c186837f17be44ec894903306ea065c5234bdf8822146c7b18bdf0ada1e9496c85b28c1f0ae449983cd0796001c03284110c1e4cbc7b9914b22d244a48b2858f07d219049c483b29ee74cbc28d86c3228a448489a913f26760fa432093a50f49183e06282b912660f34038859b26a207e41b4823b000e0194208825f061a0dfc7b9913b22ce45a4894858b0c6a35741ba87a5176220043074f738a36058c8a2912122824cec31a92c29ec7104428d8bdf0f4a1cac3dc8061085a40e4313903697bf01946ae83b108d640e2499c0c517be44f4355916d0fee24ca5efc0c500e20ae40038f7317be3d8a7b9c41100ca161c1d987a50e5616943fb81f9047601845ef90289ec74484357913297bf0194208851d25910e6e964839a96770194899902900c24c643eb4933829240d2497c45d07551d862a185f28573031415c8761125e24cc9bc86a722a9121e03882cd03ea04ec09c82fd090e0d9400f801124564b94259851101c6063c25480b9087a0f949da83a292671b0489b409381260832497c0c507861b0489d93790d4e45a215cc0c505720ab48a99397212e16ec497406180c2451a3b0c76122a60f348a8476187860f148b141e983d242721cdc6c50d5a44849bc9132857316ac24782ad275a0f3a156c0c500e249920f4d3af0d5a4de485240c5818a3d8c00381e91ed61d841568f6f03d23dac7b283cd1ee2191c1e48f690b264b4c3f792a70c3a07ac11d81ed055e0ed42ae87ed1eea1a349958f76855b001c0628f631eca07a47b582ad0b261d847a9851b261e203c35f8f7107963da49978f7307d2158c21787b70f6a494c953839d09220ed2156c6470c8218d47b88f73265e3dd20f7c59d248107a67b283c3078a01cc1df8f6f1ee23da42c4864725a61fc43f792530c3a449c7a483b90b46167c7bb8f75055a08fc7a6938f03d103161cd8065000e10440f79111211e031488d83cd07964464889851b057210b43db87b524a64a9c1d98d5d076214b488f8491265e0e741f4911c8573001c3208635223a4cbc88f40c5a11e019420885870c8e0ecc3d187a524a61cac3dc842d0a2a146c88c83c922261574254843d0746000c01e80c51f8e06549d0902683df001c1cd80650822164c8ac87a50f52))) (q (q (ReplayFast.packedGroup 6 0x121c8be805d1e9a45bc018808505be1fd4183920907ce48641e0900887cf16242af9036860f484c8fc913500c245b4243917d0b26203c7788f4d22de00c402e80bb0bfe392472692bd010a1c6438b925324f6187495392a303b216e40f583b5065e09d41ab81ff0a0a0c1c3868767049209948519219078e48248f7840d25560e8c1f384310f15484e8fc913500c245b4243917d0b26203c7788f4d22de00c402e8e491c9a484c04287190e2e49ec30e92a7254607642dc81eb018e0cbc13a835703fe1e1c3c091dd85ce0af289acf4d22de157c90c856b23de0f1c804d213101e44d47784f4d9e9a402288fc447270d3d367a69219009e48fc88f91dc87ef119c15783f69e9b40248a28f4c890f01dc24347638a9619fa122c55f0062162402c87190e2e49ec30e879503b21f7c97b81ed04ea0cbc1218245035e1d8c11052ad85060442930c02f1ee5492e981921fa43e1d7a920c04f247d487e16f8084967715ac59d521d8a2648aa8b6c80f01c945ae024935aa2c715fc0298f6aa28b013c2be82a103c5450632292d2a22b157c81951138afe014c1d5510b8ee209b2851c5870062426e2af847e9e8f1714106440b8a9614ec33f40618816392c7a3921d00c248642c1880f1de2426c4078ef11c963d1c3fa82df2021102e90e80612432102c8b7855f0b064d92844c02d1f9f0164042440b9f9e484c84482df0fea392c7a3921d00c248642c1880f1de2482488a840b23f13f3e7e7908905be1fd490e80612432160c96985ad23de155c2ad86c500a6487c8ee829b03c542267258f47243a018490c8583101e3bc4844909b80be47e4904862d08aa47bc1dd9140a113203c7788e4b1e8e404601680849f9f018490c921d0c5e46c223fd24b010911f623f847d099d3e561f292aa9c97018490c8f9522de157c90e85831c963f3c16f87f526c9392e72591f9101e3bc402d805d211245f488581612426120c9b44fcf9f9e45aa7cacf952013402440791131de13e5602581cd1f9e392c8fc8395243a018490c8583101e3bc48088f95012201e401480eb2112016c04282df0fea482431692d30b5a47bc2ad8e4f243d40460258fcf2362203c7788059243a018490c85830c5e0904042871b05be1dc43fa826d25a616b410791ef0ab64524150921e9f9f487472591f9101e3bc401991ef006245bc904802f20123f3c2098f95012201e4885927d028e45127e7c061243200ac4078ef1006245bc01991ef005e4024727921f0ab6392c8fc921d0b0618b42d687f30f7210b41dd90112425393e2bf845d05420eac05a81e49c97487403092190b06203c77883ad00be426c1d992bd0f4a00ac0188033005e1ee48b791ef201215fc904862d0e5210a42ad83e507aa487c22d83aa8e53160c316840f1f9d018690e872923f246c4030917d101a4822030d16323de487439491f90b16203c77880611c9e392c03b916d22de00c4851516d80a63dba8b1d21d0e5247e42c5880f1de200cc851d2bd2137103c904509387464aac26d84310f830fcc3d787c08e53203c778872900b60174844909322f91ca639490a320111ca64078ef10e5200cc1de91ee8e5346c490e8061241201e41ca880f1de2021438c87170e36494c30e87710f7240d48be81cf21363d1c04880490e5200a48a2c0eb2111426e84d804f00a245bc8b091eea137393c72583bd23de45847b7916e8e53046490e91b1206a45f403080790b321ca40fc50358b1a4c7a394c0492362487403092090c6a393c725823b04da09bc10783710e52442c1ba91dd206a09448a25035831201240488079072a48ec01480ed02020c9c12582e105f11ca6048920901720f94217910b0a36426a030d1b1243a203c7788f95048240d48ee92410c3a1ca48b1917d0b7642248b68060a48340d48ee9241101e3bc402c8717010949064078ef1005600c4017916f201248fe2b991718532078a81ac80f1de245c401991ef078e40d28b8c80f1de2487402c916b0e2e4a9c6ae917123f1458e2c687da850f0a1c8b15171901e3bc402c91b122d648748b8871b0f720f0490492130c6a14642165171a43a45b62099208a2d7203c0428ef0a2d30f948b2c56b2555458e2b481d8a2c315ac99b51558b1644560169114a2a709dc16d514b8746451e3cf871f010945168be858d03d54506909913582c2442a88fc80f1de2057c885511d89d6495288dc085259607aa88cc58b222b103c95e511382a6442a851c80f1de2056c84dc3c12425424e4078ef10b760f048ee903582ca484a7bac5a703f108a614a8228901f203c81a880f1eea161c8494f75901e3dd4849c3cd24313dd640783c924123dd48f750378c8e16b27e7d37107653dd68d8864708aa3d1c96987ef254e3f3c1d980651ee940d61e191f880c301848855033806e085c9514fcf88223dd606d8f949ed31f1c2584f498afa078a788c03f1e921fc25efc27706d20b6a407ce4f1c96484c7b4916f008a3dd4039903324322f7c8be8681101e169c0fc922f1f9d203e81992191ed245bc0229213101e078a5efcf75077e40cc90c8f1117bd40ce1e28f74a05f02d4202502d808a01c47b7502b8ae607827e7c1e1101f15f44074f759f9e3da48b7804524260f3c2b981e31eea47740b1910a9eeb3da48b7921305323dd27e7c3cb24323da48b792130d72487c362838923b9) (ReplayFast.packedGroup 6 0x17404280e101761d9a45ccd9f18f6133425d8d970806115431085f68a43367c0638da718f613340ba84bb02ee0e4c6cb840307d620d442f8643252e1e6c3dc83eb1a36110e0db842e818f31ec2668179097605ec22180c700520e4c6cb8d9f08060fac2908da311170f340734521891e367c26184bb0a42146448040c7818e368c1878321039a08bc2a781cf081215b463d84cd062e12ec6cf83c71b2e100c1f585f70c9636bc12d88b91212182447a40c7911630f406383c51b35031e4458c3d18f607346a88037018e1e5c1e58d9727db45846cf40c7839e35a4035859302f205dc30e92a7018e0ed46828467027e4f8615785b8911731ec0e68d51006e073c6b4830f064208bc0ba808300ba21ec41180a11116038495283bd27c2366a299c17902f614ca9f4c56d27d24cbc6d753e9881e1c241cd53e58a8617ea221d3e91b464f946cb8c7b088630f46cf93ed27df056c66853ed805605dc0278d5122c21e7c38f808502ca053c02e8d9324db34149368d6888874f946cb93e91b46010c6688443099212ec2308c7b1b3e4a941f58ab2a7d34f942048c7b06420c3c9f48043009e30f411793ed27d636ba9f6c56d099a12ec32585bd080617da9f4d3e51b2e00ac204856d18f605d466893e90c9616f41e083cd1b36367c9528c3d00aa017c1f585f7010a076c38c8a8f12f2494c07f839ea7d331ec6d793e9008a30f49f5cd9f22aa0f046cd53e9a7ca0f3402a53e5878e4f929f3c17902ee04da9f2c05119a2011c61e815b1b454f469e887548813102404480e683af15940eb53e3811a028a0ebc63b0b0e409c0eb53e18b264f3a9efc05f0c7615642c3847ea7bb020c07353dba28e4aaa983c17b02ee095406c480987de20223b7d27b0edd354e166930699ff05e40bb81590286354c67f82cd02694f668ad8084a7af090413653d581b2330a9e9c3ef25551ff62cd81f88fbb1f743fe93d18f3a4aaa3a7c17b02ee0362204c30f064208d426684bb081236ac63d874f080e354410f88a507da367a3a7c30f064208d40bc817b27a510263a7830f064208d40bc817b0812086410d93d318e94f3e0bd817701b208ec88d44098e9e0c3c1908235099a12ec9e7840927a222929e9c1e1039a14fc01448a582f205ec45288a700514f469e883ed07d2320a9e8cc8b07de377a43ec17902f621ec43e8028a79f0c3c190823502f205ec1c9887b00511d3e1878321046a05e40bd8c970e9e00a40e68d63042e21ea3a7c30f064208d49e78d83192e05ec0bb8393072a37b470380390b2601ac9e98d63042e15ac95193d10e9d4f4e29f81e0a7a3187484c81eb268232f29e7c4cd02f212ec0bd81cf00520e4c29f8409279e325c9e881e11ac54f461c98ded042e229c1f58e16a79f12ec266839308124f3c25d84cd0726102410c88a727a2320c1f48c8aa7a30e4c9e853cf8a7e0e4c9e7821b114e4f461f783ed1bbd4f3e0f08c74a79b01ac3f6419f823e067a3c7c4f1068e1e3a8b1c5a700fe458a9e5c0a1030917962ee85e50aa94f260e881cf04b14f1e26c9314a78b49140249398825f04a4097802884c30a8413053c387260e5c20053c189aa0fca9dfc5e30bb615529dec6730cea1552098c36b0a2604c40d653bb8a8a14e433f53b787ae0f442cc83b8a76b0dac09681a8a76715142a385490cfe040c01452b189ba19bc36c92b124614e6627c9398a76313e41a686dea6fb13e49be42618afa079212ec261062a09729d7c5e908014eb6218878ca75713b429353a98ae607929d2c68726e14e760599244a7330d340c75397816606329c9c43b01e54e461a09254a71f14341b08693271d1c5603b81f4883715e40f042498182092438a841a8ec71b7c92a85750ec617da936c2cd00f649b29c7c125244b1b9c91281a48f0f1e043c3538985c60e1a926c0b324994e1e2ed8116a70b175427086d8a6fb0d3492a537b81ea112a1f9c3d907e54dc6218849108f14dbe28785268bcf179c2ef8554a6cb0cf41c2532b86964caa9adc0ad014e00a29abc4eb0dbd4d4e05a80e6a68713b40c7533f80ee097a99dc34926751f2e3a087caa67713b48f75337867a4b02998c0b1248945be29e916ea65713ac992c5eb24a94c7e1a092c0a4270db490953198b3a1a5298ac0f703054c3e155831b04614b96085818ea5b31ba45f4478b8f162072964c7c708914b061b28384a4bb1ba45f5523f89da4e0a916c6e916ed488e37489f6a43303fc0c3521381a6457a292c4e70a491ece069825e83ef166c0fb47158e2a1eca3e9c7d31039482653a86e914ed47e61f184cea3df02c40c851b18e721cba8bec22f040e17ca8b7c54b0be545b61b1913585ea488a804c04f03b939ce2b981de8e4713b492e43df81822a2215bc4ed03210ad610a82b500d601a473942b5842a3a9c0338e78842b016c02e805f207908462b9804503c1023e0e4838d0e321c5c93d861d254e4a8c2dc83b3076a085410882b7056a048c391870b07be023a7a6c07524593bc62c981ea9c9b19fc33c827726ad392695d83b4901f4b1c81940b783ca02dc0884785816a444a345c0770d151d5e22d87568ed301d43c2813e8ecf157c01887190e2e49ec30e879503b24bdc19781ff060d103601892c722290c1e2c4805d25ee0c1c0f6406180c246c2183c27506ae09243b4872280c3203c778806122da)) (q (ReplayFast.packedGroup 6 0xfac47a89ce846f02741908179061e05d40bd887b24fa20dc47a8237014222a24e7c8f7139e00a469f804302fe33b29e8c0830176027406f53418b12426a991c1bf0366291a958c50d03454a9603684088e9f01e43a74f75801a036268ed34d255533862ac85ac998701dc06c4c9b82ea05dc649caa912fe06d45044c7795521bd456f4c759b3e386c81a8d769223367c2078d9a91b301b407348619b5e0dec6a1485998da104c2088e0a907f218446c81bd122120b60bc817b011200a40ba817710b220b40e2883e90b306fc0d9885898e701fc7ba4c6d899a130c25d84c9196a330c2078cb08edb08fc3b6903490fb0fac01c82170ad621569e892a2814744542af902680ab0154051848701c520a61b882fe8ea7442c3a940a39052039c02a81cf10f610240bc817502f605dc42a8579008a078c299802926a20e548b6887d18ea0fac0518c6d18e531d61ca817502ee22946908c6d90722b9e43281b511b921f626684bb0806223242ac0e700aa215426684bb039e21ec201840906420c3c117808910f922966ed840f1be121f60bc817b005214fc2a686510bed215e2c1845490ab0154073817b02ee133426184bb039e21ec201817902ea02241e680290a462244446882510a6215444b4009881e0fac0044855836e1074698483581fa4ac2413c37b06ee347202ac857061e0c8442a822f01ce015441a83bf1a522294413483580aa039c4148855061e0c841178857099a12ec201883515ce21f46394ae782f205ec0448029150b05d40bb8c92914b133426184bb0992321c10b8d58904f209c43d46078b7a181a43dc17902f60e4c023802890af20a402a8321062e31d412c885718ee31b4208823d1509215e18b832118ea09642668857061e2154117882901ce015425d887b08062b9c1f5808902f205ec01488a5193623d243dc17902f6011c014887b111e326e10b8411194d2b9e6aa8cad1ade085c208823d15cd31d642b830f06422154117882901ce01542048c7510fb02240bc817b0052326c10b887c993705d40bb8d171927208c0d9885099070c8418b932298eb31dc63a8c83254a326c1e58c929937164c035817b02ee33841f34c839936320c1e583c919261afc6474c9b8b2601ac0bd8177101a326c7898c930c8e4b4c670c7ef0c3a4d040f54857861e0c8442a822f1052015420484cd09860c5c25d83930a7e153420185f70c42215c6418c7718ea01ac2c9803f101a326c7898c9325a61fc43f7925324f6187495392a10f2a07ac88b8263083a0e1429388e490af0c3c1908855045e133425d839308060054414805510fa215c10b8d549177104411e88ba90ab20a40bd817924fa133425d8403039a039c022802900aa10240ba817719c221546394ce182f605e40e68045005249f42bc8857008a05d46908ce103c60a6466c817f10493386690830f02ea0c5c0bb837f1b760dd442e8c8b836620c242bc3eb111920d61ca817502ee321c6ed83eb106a217c0d98d289053039c0bc817502f605dc6988829039a01140148855904a06cc42948299916039c02a832102f20c3c0ba817b02ee08bc003821719c2209c0148857036620a2413c17502ee21540d9882699c305d40218ce102fe25ca710c5bb0f4234343eb8e208e4b164c95e40a3a7f2321a004c03908520e6c3db80090e4a028a9fcc40f19354f56266832109860c5c25d84c902f605dc12d93d4a7ef192c72893751ca94fd6684814319b92e9e5f386f5174d4fce11785f8a7e333940b28cd4a7db056c1e08d7aa73f017490f9034a647096c3a752f1805a00cc64152ad8b3616ca93cc031005a31d2936c04f04c1428e30e87db197514c602f92bb0a61422622b86b318c925e671593111bc924261098d069203376c3ce8d549173152c2fd479d80be428a046c08d0573105c15c476780ca4c8a34ec48124f10b5616a85a10b3a363a16ace550b4a361a143c5bd2599031e0bc817509761324087939f0219015602a80c70d7e369a109c17902ee120c09b4055818e369c1098521005631ec26681750976015402380450086365c6a88cd11b3e100c94b83eb0f3e1c3c0ec80f712f101560638da704261484143802b1b4630f416a80850d8201546c945218aba157c6cb80531aa1015638c927b24a600ac3538db70a421a746cb8055009e334488f8db30cb20a6c33f4055805605d46a8876700a91a76015805300a2354466881d905060a2434e8db28a4349ec929802b087a0e8c6cb80531aa224040ec431d83b608ba16ac17902ee017c02e805b1b3635a46828483027e0b541668db70d5e364a143c213005631ec20481770aae15dc2bc85751b2e35446d9831d187a0154290843d07461e7c38f870f050e364c042805d00b649b2290cd5102ea14843aa8767a55a0762290c79d27d90c766d98d511b2e0c3c25d831d0992010c66884650556111c1448a908427084c6d1421d82f205ec2a892f08427031c6d38c2518f61024190817902de0c3c0bd8d9f0a4200a40e681cf0a82153c1178d511ad200dc2af858911721d9c2d687f10fde1fd493d861d05be4a8c0ec821d04260f241dd8c3d1b36455484483069203116422b8cd1051236ca3b3c409018e369c0bd81790a4200a42a0854f061e0c840e6822f039e35a42c488b91b3e369c31681cd1aa2073c6b48c7b006e30940b783c9187a) (ReplayFast.packedGroup 6 0x34243458d29059a057c6df44cda4f630a40418081099a05d426184bb099205ec2bb83ff075602e41ea8457041e08ac3ca8d591ace017c2c3855b010a456c81b4c2981060f4a480c0810b7a02b4057804b0092013404e817712021c64042805f00ba016c66e8d731a1205646a98dbe9203020493d8c2919b224046aa86210abe07642fb82890aea37d2614d27b24a615741d186cb19ba355c611c0fd03b11b2e2ae838b02de017c2c38085257a1c5c16f92a70fea0ed46e686cb0d9a308c0e487068a4302040ba817b1b36017c2c388f5010a1c6416f925324f61fd46148d13017214842d686210335344e1f283ff2542365a614c081041e08ac3ca8d5091eb05d40bd8d3e8a5f1e5495483b284c34f740bc817502ee14bc0e788f504c230a470585830c5e344c988855d0fe21fd492982df0746021421e805700b6342409a82cd1b7e056499e8cdc9a2702040bc817b1bb60e4c02680291a26015c84d4c29813a02040b7817502f6017c2c392bd010a1c6438b82df24a649ec95387f5076a36ac6148ded1b9a37c46b183ff0f2a381e10780b89b9b14142c3855d206e37349554ded985214142c3809d02de01340258df11aca15748b290371b9b0f648494dab810218bc20793110f3a360c026804b1201360e15c817502f602e4115800685730ffc6ef4261839e02040bc817b000200ac0018033006200bc6b1862f1a260ae4653807700520e4c4808cd9045609846fa855b0e52377a689c4cd02ea130c25d84c902f635646898dda9ac705d40bd8df11a263592653c17502f632b46898ca691eb14bc9ee808102ea05ec6cd8daf0b0e32f447a8d3f805634fa65ecd9b039e01dc64b817902f600ac01980290726365a297d3dd010205d40bd8cbd00ba16242978d9b1b5e1f846558ced12224af469fc0330062365c6a88d1387fe08ac05c4ced80ba003401593ce8a5f32f402e93dd013a05bc2978c2919da0034015804b010a359412293d499db14bc7058083010205d40bd8e1b0c8e1e746b2822b017222961ff83d28a5f162402e808102ea05ec11f862f206a1fb43b6875d0ebe14bc2ae820f10020b7c3068085005602e41ff88a51bbd32f69ee80811ad235cc6c3862f0f3a06f46a74c9792224af262ecd050fae36da58dc1170be52b9e9c58e3a939f329c6ae8d6491eb366c6558da71b5e160c472c417257922ee6bf8d87262235ba43dc07901c121b66bb823d1969210e07381bd809606f241cc321062e457499f87a0906f36dc2dd859b0ada16cc3258daf0dca20dc1e086a91b4520de6d78db71a0a130c2648d9b091a24442398bfa905b117435c8d668ed31bcc60040df8092037a0e1c06d0e1106f62bc822b03c106d62938175105a070c3b481b5037a210a3b4c831036e23920e1c17502ee217441081c310d91c2606d80548813091c20b8b1b1441094e006804100a9066e18784bb0bf217dc2ba86de833305e40bd854d0a9e00a2091c08700a902060408e16813f06640cd82528103048c65e87091c0e1044204809f192e0204026839302f205ec043888f00511c2604083bf0813048c072440782f205ec0e7807f0051020604084bb099a1004091809f192e0394190830f02ea05ec0208231017108de2b5803f258e4a8a091cdab0102027c64b84cd064205e41878175097605ec118812301b6317411b8079080e02e40148401039e360c02e80811ac600c404283bd05be38cc3fa83e6880f027c64b80db18ba34fc024815319d908de0408d63013e325c190830f0462036c62e8031024605e40bd8e07046e017c0428d830e2e073c03b92a70052013402483d319da05646e685bb1a26121c3d087d71c9508de04f8c9706420204187823101b631746b18031099a05d425d817b00d6164c9e78085001a1c5c16f80b90c3a4a9c3fa84010ed20f9c719412382ea12ec0bd8015278602e2040c09f192e05e40bd81cd0096048c6c1808124fa00a46f683951c0e01ac2c9823701b6317401993ce846f027c64b817b009605e40408dab039a00a41ca8e070246360c1908317197a096445d40818102344c2038daa810308dc09181190812020465e440980da31740a38d3e880f08dc70381231b0601d49448cbc810302ec0438080846f015c0918d83013e325c02584cd02ea12ec0bd807300f2317465e82371bda100401980b9041e36ac11e8933010a38cc38d85730b321dc4384826c846f01f403c807318ba015c65e8d130246360c04f8c9700960ef4719814d1b9a36ac11e87df0c8e1d743af877105be09b4042820f005e452414c8cec8247048c03b807101c9048e091817b02f2073404f8c97009600a41ca81771c0e32f4208886502ea20e429f853303c64d4469f81b522da2372091c09f192e05ec025817502f2073401483951c0e14fc29981771a7e121c0f18e4326a2103c41c916d15cd027e04e8237197a21ec41b8c5d046e32f404e8409005a01740428717254e187438c81cb099a12ec04e840702ea05dc03c80751c0e344c1c685930b720ed409281231402256c04f870a915304841da487b9b0601dc02a476982ee0ef41e38e071c4e164c2dc9349076a07ac1578d1308ce08ec3b44837846e32f404e92a4846f05e40bd93d118ba08dc2088e07072a01cc0448029150a34fa11bd3d118ba021c9e88c5d099a12ec04e840702f205d40bd82371bda)))) (q (q (q (ReplayFast.packedGroup 6 0x5ec47a83ff0172083c1158d51010a14c438c87171b6e49ec9538597254614b42b492bd076a244423393f70b65031e0f38213077a0f04063424587ca381a063cda31b3e0c3c26183170976031c1bf8d1b0a46146c64d40c79b46031c9f741e7801a015402481e719a2012c6a8804d1b2e084c04085211b361b2c1228d93050a0f046d146cb83ce14846cd800d00aa01346cb804b1aa215ac0248cd10056084c6b4805d010a1c6492983c124c2368a290c00d00aa01240f38cd10102084c02f81591b2609149978d691b5e320c3f08caa848b1e8441b41e7801a084c190831703ce166c290824504be07e234ec7190e2e49ec95383b30a5a162c9518d64848b084c12281e70a420034187817b02ee036411d85852582188401586cb00be1a74042882726fe1c6a34ec05f001a0154024802b0b761a7438b871b254e1dc4137886122323882365c4bb0986149c6fd8d290a3a31da34ec08500be4fd22c2c59b0a6b4e9c04045218426079c2cd84c98a6a02020f3c1e7048a0204109932f001a35cc0158d871906162c4728ca883cf09140408213265e079c015800d19060b546588cb5101a330216ac05d03ce021438b861d254e40d463a91591c150916006805504260b541e0805d0b32012c024804d0056003404082450992332c04282370e321c5c10792530c3a459481a83e51e2633c2264c05d009600ac04080850e321c5c929861d206a132493092ab1abe38ac1f28237041e3c4a264c04b010214b42b581eb1aca122e11d9316848b091466c42d584260b541e085210916056c0ac8dc48917132400680810986122a290c213001a015416a808100920f0426184c919ca059466a848b8b764cbc41c848b24c90b56109800d00aa01249f68ccc848b056c6f281431211084e9ee82131b4e09146f480330a4235fc2c28e0305aa164c02e808519da428c38b42d5842614846bf805d27ba369c04082d5037a35822c2c2130a4235fc02e93dd1b4e09146f48033010205d40bd8585001a01e416a8cbb010a358438c87170456494c30e80b921320f949b94585872a084c9ee817902f616146b081cd009600a22c2d3dd0a42084c6bf8da700ba09146f48033010a1c6493d92530ad60b541d181d9009203f4674452184264f746d381770a420e54203804919d205642c28dc900b6354c687458584264f746d382451bd214841ca8407009635842b5804919d200cc0408085046e1c64107925324f64aac1d1911f03b20f9421e8e3b050615d433f854b0bee01fc04184430ca114861228c28899b104495e42d5848a37a415cc56b006605d40bd8085046e1c641078261a4a63e5405c4245810205e40ba817b072615dc02683ff075602e4107822b1ac200c41228d7f039e101c0148e0300ae01dc03d80851976343c38c871724f64a9c9518d5d0fae15a471b8e3f05aa2b9a122c0310106017404287190e2e49ec30e92a30a5a15a43ed81eb1c7632ec11d84570e9e0f52109d3dd010602040ba817b048a084c015803300620ae2109c24504c24f7410984cd0a420e54203804d1bbd133602b807f0999084e12282610426161402b84cd80f2367c2668d768b0b084c12285219aee01746cf8589279e13369258cb4860f01743f6421384c20e5420393dd0092012c2ae821300fe0914041830708874c1c07243079b3e4c4470d424584c24f742668443001a0134024804b048a0c1c32383e7260e14842ae821326224b4c6b28cf10b0a056472a8dd1059e4b9c11d869d0f361e7c3b8870f04de07641b892768d3b4c4488f91271ca21a744bc4213801a05dc3f887f524a649ec16f83a3010a016c3658cc51aa6084c9f846cb984633fa290c1771aaa33642af8df10b0616b43f8927b253e050c6dd8d531a0d0f9e04180e4860f110c9ee804919a2054c68d4245a7ba110c024800d099a0984122808500ba016c6668d010426056c6bd4245a7ba110c0258049009a004c2668261013a0b7c3fa8521060e0174122430785be1fd438c9253072a02046b48d6f1176333432385bd0b3e447c9698d8b0b0a15d46c786590aa909162af871924f607643ca832f05be1fd438b861d02de0f9c9a092f7184a18b40ff8245060d14866aa8d511a9e157432385890b59110e2668261072a4f74040817902f6101c29083e507fe110c36580850e321c5c929861d1a264a846aa8d6f039a1f7c0148079194d1b2e0bc817b00ae017401481cd1a9d110e9ee84cd0a4202041ff83e504c20e5420386cb08860212365c08107fe0f9438c82df24a61fd468992a107ce35ba221c17902ea05ec0bb805700ba00a46b48d6f1046214432392a10f3634643dc84428a4309841ca8407099a4f740bc817502f602e410785210f2a1d5416f808500ae01740148a851a311486040817b02ea02e41158395080e35446a7864700ba1624042871705be18743fa87df25ee4b4c29044cd84c24f74040817502f600ac0198031005e13342bb83ff075602e41dd822b1abe20b46654521994e08ec3a744cd837a3552130d3dd0106020413085bd0a4213340158033006200bc452817502f602e41158d55199615dc1d5845907a90ae615c80b904561d62266c4cd12020274040817502f637ec02f80850e32494c93d8cdd0172083c11587950d96360a66ec3e525420ae2266c901099a1c64042805f00ba016402d8cb11ae6) (ReplayFast.packedGroup 6 0x9ae1608303057d094e0248189261a45aa122d25324f62cea109c051125d070e01f856b074506d62cf861483370a240ec416f80d61ca2091d37703d5045e03a80d8818f045c063812318aa130c25d8c4f186a148c28d8123018e30d41878317070a326a091c1c3022e130c25d80870a46094c0bc817502f605dc0918029072a20944298897036e09144484123862e073c9e4887f150a3464652823d1a35045e09183c3022d048e04080c7022e0eec62283c118b215741ca816f080e00ac0738049185e012c61b812318ca15d403f81cf187a313c323817926b602bc0da8c610b064c4498987f1087a49ec0ec82830cfe152c328819a836b031c08b816f00fe110a0b7c3bb188a0f0462c8c3d189e191c61c858912664b4c61687ef00f218740b7859f0e9e0ee411d848303d6019c619416f80f2320a091d11f05123f2a08bc0c70246045c62c80e701020f4c2bb804d07fe42241d541238426045c1e4812302de380c6cd8d731bb637ec06d8933196105be1908179062e05ec02080db010e09640b7826b036a223c448802884d721b46cf41b5861e130c18b84bb082232941c281b4842705e40ba817b02ee073c109807100aa01040148709104a214c44881b3048b34c469484111949084e08b80c701ce31646258587039e02040bc817502f60f4c62783930aee01341ff8029075602e402b807708b2083c1158c2d185e30dc208803b0a5d045e0638081061e12ec1e68c3d1896313c109864b0b5e318408b840f039e224456486e50dd231a49c38ac68427031c1e68c3d0b0a084c08b421d8b2601ac30e92d503d5084e2ca853483cf15b49564199807e15ac951416f82f205ec43f88810051045e6258c4f18c2203461c40c7822e031c0f38213010205e4187817b02ee08740cc8dfb02de073c0de8d57006213247058635048a376c15c805700b2016c0148cb11a1203642dd8d2925ae0ff46df4245839e02040bc817502f60e4c1ff80290172015c03b820f010a32c438d8241221505be10e8081037a066408b8d7300ba031c04082131aae00c404287170c3a05ba0ccc21d018e079c1098395080e0ef4214819905aa091469083c102c23792122c395080e05ec0bc8029039a09140ba84c3097605dc01980850e321c6c9298771279e1d3c1e0852d0476148c95583e50172083c11b826b04da001c68b8371083e20fa122c2451add0b5602e8d19078205846bd4199872a079c203819900ba01646544199862e0e540f3840706420964063817b02f210a401481cd033208741098081077a16646ad82d4848b05d40bd8d4f0a42091411b4429843a084c04083bd072a079c20380c706420c5c02b807904b210a40de82d48853166498b42d588520b546ef8c750066487a214c17502f635946f88031046e021410787190172494c8b442d582ea05ec31a82d5041e02e41f28521206a1d743af87b905be10a40428413006632b2290cd4f1ade1056018914722c90b563b68d4f046e35ba10ec08300aa21ec063811700aa015c04082130106321c01680850e2e187407080771ae605be81a932f1c15045e0f3821302f205d408b802d005e05bc978927918de0f1c9208c8f18fe0b5408a82a104390b56109816f022e00b40178c6f25e20f1c6479279248231fc22e821d8d7a327a0b7c213022e00c4019816f1aaa0f1c6af81611a2d05be0de8080822f13249ee805f075a031c0f382130102045c0de816f010a1c5c95389cf043a31b442c8d5d1c35087602f80850e32494c040817502f64af434e858b041e02e41f283ff22ca37c20b7c081037a073c04e805f02f205ec0bb8077043a00a406c8393010a1c5c953816f0a424af41d8858b08ce0b520b7c05f010a1c5c953871924a605bc70d8c271bbe001c2c591650ad64af41da83d9082a424a290c05f010a1c5c953817b02f2073c0148393043a0eb40418175081e350c1e882d50946043c0a98cf085ab350c18782d51caa1f5c68a85bb1ba24b5c1fec375110d0b562cd8694822f017c1fe82d5190601d404292bd0e2e187408b8c75081e051c68a42d587fa0eb495e8c6d10b20b546bb44c98426165426443fd8b16164c6c341179a8640d468c40c79b3e079c0638d9b042614841e38d970066045c2cb86cb0a65045e35a82130a420f1c6cb8033018e366c1fe87590f4232ac03b8d690b261c3c00d801d010215b418784bb0b7a192c2aa81170cb217cc2fa8db307ca083c115856710aa35423d0c01b003a00cc6cf8081018e366c02f82130ada0c3c25d8411010a4af438c852d0b16494c9558daf07ca16f43258b1a8eb3084c29083fd078e365c0198d9f03ce031c6cd805f02f205ec10e80850e2e187495388031ad2073c0148759195610444484759818e366c9838daf0b1632f21fec2130a420f1c6cb8033018e366c6db858f07fa1c3e64b8dae87fb031c6cd805f010214846cf8213078e365c01986cb07fa36dc2c785bd0c964af4208861904aa32aa1fecdb70b1e05e40bb8d6907fa34149f38467076a04d43d482af264e16e2365cdb70b1e017c04292bd0e2e10449538cab00ea317235ac2130a420f1c6cb8d9f0102031c6cd805f18f64fac6d7859527d114866cf8081018e366c10980831b460f44290805518f6006c01691550a6236bc6db85bd0b2a1f6435a8db28a4302040f380c71b36017c109856d02ea)) (q (ReplayFast.packedGroup 6 0x8d26c9c031000d023e035808e813f05cc04f47638a724eca2c8c4eb0ec508e603a8238875301ac2c84105875204140144d8f837607044ad4d8b8172007c0874339866a0ce200bc017001a02e2280c5010a0613f45374d878af60eaa6c1c353060535fe2d38554907f0ffc41f428f86860a641474d7b868e1b8a6bbc3ef1e0903be077810e9adf07346b74d7389f21b8a57cc33b25ad0ce619c8af8886f3ff40bf8f3a820b10dc082482782ee209a33bc5eb0ced163611f858c830b0cb40c24d6f83a208c26b4c5790bf5359e2e480c69a9f353c8ce4d658432085c79e4d638aea4c742fd42a58ade15cc152458d8b1a1c7261ac347186926de34489b685270d0c14948b9862a06b2083c345020e01340c542798a7a22e2082c2790209358629c93e485530aa4153834303c11fa63f491ca9abf0c4c0794d5b8172038a6acc0b901cd355e1a1930e9aab06ec0e281c112c520fe2bb883e9aa70c4c18482aa93f709e4155482d93f627fa3a1c74303410a5614a882c9aa3160c2d64d4f9e360fbc8c64d43868a05d4430d23b10c20c9a4fec5450a7219e2160c0b3058108361a281750a96083413d49fb93fa098c4fd4839802e20e269fc4f3069106761ae8173033934c62848125034934a62a8853f0cfd344e1aa835314e51df60d98a168db319b436c42bb892e047c6368302848729cc0d989f2833b489c3be81af033a090c15d416b823e05aa605c57d0cf52dc66898c0b16e1344e3348d1296ab0bc41798b548503078c00c853d0501346e07c8b669a3344a435f912a9a2f0cc426f92189a2b05c40b9896a98eb0d6c63a49e381ee278a689c66716cd343e04e92448cbb168c32e478192221d1c3c08689057934260ff832f0e19341e19f92dc857b09d417282bc9a0b15149944d01801e007c0894cffa7324f140894cf186960c9a676c62b217d33a62bc85f28db30cc436c8cac981719b4605488f892e223a145c33101ee0a2c3ae4ce58a92153c30a42bf86960afa63ac50718e9278e07e89e28db303fc36c4ce1822203e47d94cdd84fa0b6a66cc11f02cd19ae32c86968a6f198c335853699ab03fc668c66d051933362cc8554999719649dd869698d32dbc3788b72849f31a439d4097849e025a662c30d06fd330607e8fea8e671ccc3bd4cbd84fa0c9a65ac2311963012c2b981e2995b0cc426f80ff0305208e1ac8822995714e433d4ca980a63d9a145c73b0eee0a2a36cd24905190b5627283390db20b52653c235046232960258f4887070d1c61b838298271a243468c12993f244464dd35f0991325e75986431d693246006810e98ff4a6c63f4c8f8a1a0d840d04677868e19dc27886e2990f0d849584c8386d244d263fc2a318ca078263dc5790be931d634986e698df092c979412d825a049c014427b8da209ea5e4c25f04b216849a84097812e3d1a412c8251791301624e8c04904b1ba44124c6d8e8e31a6398816698cb0a8c2be82a6904f09dc4134bc997921bd460f4c1d8a12124c60e4bcb903a1b9a4e4c9c90dea27ca484c9091795318637a8a7298bb1bd45874c5589be315262cc3e90e11315607c849d08a1312e1ab835f1739311637889f08e831a342188491024a11e236cc7410db1118626384b908c130f624e816c92131bd448443fd8d1a10c428483fc987346c40b64c2d89be30b261bd399053a4ec261ac4f927320a743714c338b5e1932617c4df065a30b607c818297972f1c3788bca85270c6c149823095530bcc554428f8456064a112c343051e0892614c0f92461309e2a3854d0c2919d61a186750bde1b72612cadf0de22b6a4bcc59712f21a5a0b5c16b0e8d307621883fc902f09dc16b416b8e6205aa36cc8170db108961128326963706b403a922a95cf08fc8864a858e720b524e7c31b045d25e629e85b2928f1df439b49438dae3ea2397c7c50e5d24be0389350857b047415e49118a1a4a62135c1210d2609aa480c6fd120124263808c1c92031c0460d48f58bd21b82472c1d310c11fa61f791b481af05e413c87e881ab035c06a48bb8202041c01448a5888e4c4a447c12102cd035606a8028910306b491b813a90f70a94153804f03c121b64a189470aa9218613c802890b301341eb4855809640aa429c07726a109ee13d8326907f01341d54839803e04ea0ead27b03a920de03881f4841b025c106483583b608ca416c28f064d12ee27984ba904f0dac19345c7840e171a412c6fd17951a761a2869c9047049428481a08fd714cc0f0804507ad199633287ea88a709dc22947e1868a063a3efc2030461184630886130aa902de02480b68fb7162467047d98b0e40da054c00f0151066e2b4819a86670ccc41a47d7883a4f023d0c1c1278d067e284819e8ebb0cc498a47598092393a3a7c03722c11c3e01e8f7288670e4421944c9866a132216ac33905a91c2601f91648d9701ac77846b5807a447a19bc33727090d261a491ee8d3b13cc9724229809608a2306c0690fad16161b3915e8a6b105c314858b048216dc30642b98af20ae2109c57b0425101e1ca84068a67014c7b1452f86824472290c0532291132627193ca8977063c0c880910211110e26e80f90672060a214cc91191e133a1fed29503410c5e18a830904610c0e284811f03410b562728184858313dc0c842bf8be21b8215cc04b04560792144c575050d) (ReplayFast.packedGroup 6 0xc6425c863b0b5a1fc43f787f324a64a9c3b887211c860e8c6288c8d0002392c985829901b6402469a8349245632dc1078d8f04da129c0608a088f7f19bc1d687bf25520f4c8a28e1f18e3490463852a98f7e19bc9548da0a5632aec3338ab2a553013c95482992012319493252a98802451470f8dc31c961af47094e4b99e6451472583cd1c29392e6e18e1906220c6436785871c9618ec3f9877106fe34d47b4c375155a2a842ea82709c8700e49e94cf3a28a387c2bc917118e31adc6e147bf8cde451420086d306220c6436787bf07d20fac6388573248233cc67a81bd0be6320463e864b193a0e042078377154533d62b986d30da207347238dad19ea15542cd85951b0a37564068e4499eb224c1e684411c5133ce2b991450da61b4436781cd193206f47238c5f0ace017c01980850e32494c1d191191c8a16542aa8667113932662b986d30d9e30ac64c80330be6192c88c8c9c98e30fac1f4914518e2338c8a281bd1b9e390c71a4ce39902328435d8c9498e345c414c857920123264632c0b1022130c62188f6924612a3e729840f15611f9e6ea888d0da61b4418c831f039a15cc2aa859b0b2e0b646c68e5905662a623dfc4010d9e4a72337c40119c62a3c3df866f15661b3c55d8c0b25651efe6718a8f080212e4263843d08ca11842be87e70f7e33aa547c3e907d633bc0de8c708fcf2af42518ab526ea1a1c67d47bf8da61b3c2c387bf18e2115431086390be633ba3dfc55d037a33bc66983e90f7e1f9a337c40119c619bc36886cf0cf2338c1d686d30da20c4418f81cd054e078c00a80450096155461883d318e245542ca8cf28cdf0c4425c86cf063e131c2bc857d18ca33bc67a846507d22acc55d866f151d4a9635c86c51ba94a7e2348d90a53b2af43748abaa52b1b442d282cf0d2d49de2be9276a4fb48646f5527995c61ba45705171809e45c27a3c6a71e8d49de36886cf228a118433c4401899612e420181bd08014996191831103ba078c2bc8234a4c308fc544524b82fe34f284ccccd039a15fc6bf8d81213214ca91bc6b31cb1486635786a31b7a302c6fb51ef9cae1a8c72951b58d46319a540cc6318760c8c18c825b150230fa666c1cd0ae63332540c23f15013d1e3508e3c963b1b442d18b1c99af16946e08f471c0922966e58dbd1baa335c31c88a4a36300cc9dc4d7f8da61b441ca8d7e8ff3390c6e746659b7a37ac35d8df68baf1fe433285d6a2d74ae41d851698c8e18b46d8516585420ae28b0c6d122bb169434a4ccf999e35f46058d8d22b21a8c6c851598da24562667c3950da6132c19284c1097207343568d910cba15f46674d0389820e4c0e6857f09721b4c26583250cba364460586a31b19333e35c8d8c8c1b35e46058d8d0ab6017c72880530e521f646c487ef0fea167495382df1b2218340428d03005e333c14c845925d5456e3238c50a2b3168c240869498f71b4c3678061194608ac63d51499ca215fc1c986d309960c9426084b9039a3ad42ad8e0f1c5e19743568e589bcf37dc35c8de6a26b1a8c0304eb5a26a16b43238eb4a26b1b4c2658325098212e46fe8e1f0cba4ad2893ce0f0d463842778c6d31de1302e36886cf1815447e36886cf0d66302c6da511d8b5a456c6e845b58e2e4a9c2da8dcca217162436886cf0e2e0b7c95387f51b9a186c31085ad0d1a156c72c8c0b8536302a851c75f05be3742688c3d7090634440a38d3ca13718a43b650999ca2167c71c820f00ba36a43b686351c29424e94e8dcc87ef164c03586d10d2a0fdc34b4ccd8da61b441ca8ccca1131b4c2658325098212e46fc8ddd072a197281bc6d10d9e19e27e5c02d005e31c27e3c6bb1c3d3e562bf86d10d9e3dca311ce510afe0e4c36984cb064a130425c81cd0cba167c3578e570c4601827b9c4570cf12c76240869e91a72c743438b20919b234c34388cc9ecf388c3578dc2992735546494e339c66371a7b1c57d0cf13d1e3578e109de3167c30f4eb58c5a36742cf8db09cab14e434a4e518da61b440e683930afe15522b0c56108820fa41ce4e4f8476187a0dac6d31c9e35b46de858926224b4c6e986210369393e1ca86d309961b4419284c109720734727865d0aaa167c72886af1bf1394698886af1cad393e2bc857d1c96162435d8d8c9c971f9c721c6bb1c8d38fe2c385891ae938ee3578d909c6f1b143568dd69c671abc7184e2b8aba156c6fb4e2787d2158c68e842e9c430d0436f4e1b84324a8a70bc6b31e89382e031823d02451dbe10c81990ede09c2703c33f0315380e37485d69bf70fa42b183b300024aaa091c5890245037e02180de979714341af90310c121d245e54df581f2093c6164df18a220d9c0d64ded823a4a641728c6c9bd300cc2b183a2994b0a6c6524de58c6a1db26efc2af0c3a16e26edc0310109374602e80849b9b164c96847dd87de00e43ee4dc984761b2a6e2cec3029639da6dfcb050baa2f6a6ddc4e71eee117a6dbc07103f1324600c8c9094ff174c53f4db38302493c28f4daf86821b726d5c4d309fa48c49b5851e9b4f1d749af83029b470d0447a4d9f80ee1ff223dc36103490a3e343847a844b05d411284b9051d1d0628487409b3701947e340a982ea02a219cc32d0671360e0dc8d829a630d64698419b8076066a6cbc33d25b91e8619887a086430c8406385c9061e))) (q (q (ReplayFast.packedGroup 6 0x1a3c20084c10972148c6a2851b156d10a60e681231afe15f426384b908be1a3c1f486390b921004214864d0e0e38b2214c4cb098212e426384871566111c2208ce71b4a32e440484290cae0a6463292fa8caf34ec6d283110632371c1bac37f06ea2a82091c68f07d218e42e4839508021b4c36881cd0cae167c2aa857d024636341e186b91af9048e2c4859f0c72156436985ad0fe2494c9dc80011c9e048a3f5c21b072a1b4c36881cd18b6318c2cf85550afa319c35186b918d6456462b421b8d1e086c62383e90c4e17fc2e484010caf193455c421b8d1e189c2ff85c90802195c3f5864d043622961f48ab88437156431385ff06460c6410d80db04be32bc6398e0b1ae1086e2e48323062208d464283ed04362bf23f5c8a50afa1a3c20086270bfe172425c84c71b3219346da83e907861fac6d248a5808a1a3c31385ff0b92100418c81cd1afe07846cc864d24860fa45f58b2d0c122f4a32bc68f0c4e17246f583e91b5237ac2ff84010972131c32683c31c4a195c2be8e3d0fd7117c383c44117b5195e20085ff063207346bf87eb1b02490c11f8b2c839716042ca85970b3638347088d750b6e195c0e58706913b01740914899981616ac7a34893a6f20e24893488da58a3742444c05d22351f9e72386a322b201823dfd21921111a3e0048dfd199a385434780091bfa333470a83950da6132c19284c1097207342be865d18163d9a348c6d30d9e35a2347ce1f0d461ae471191591c251a1636983230632185430d85a104b10fde48686e9120d0e7e36986cf19d107e65e988f702df16bc2aa400988021b4c0048de102de336c8a2839f1bd6161c71583f7190a06f46f786390b5a1fbc3f992a70ee236643429171053214e4804820f04da08ec0fc840f0c3e37ca0fcd117261635c402b81f88d0b34946cc831106321b3c6de837f1ed11736032841126150fde04e839f001205bc66d9145009e499414c8664873f002420086d30d9e07342b9839f1bde1efc2f9416f80120c4425c80f502de37bc0de8c8503261b3c2e686e907ee260a2e6c98507ef05fc692416f80120e7c6f585871bc20eb41e9816f0a7215f42e68df90d0a0fdc6b846859bee37ac07a93790d7622922e6c009073e49f20b7c39f001237ac0b785cba43237e2230d2a70c3a0e340e585b91b9a1a44349870715ca173455e416f80120e7c6f585591bc21b4c36881cd08c215542d2859d1ae205bc6f94461873e00246f58de10c7217243298898873f002420086d30da21b3c0e685730f7e0e7c6fc85970aaa227444685cf11310e7e0e680090ae61efc6f08d990c822b8c95686890d0e424c6b8400988020e3436986d10d9e07341cf803d0012158c347857308c20fa455d888d11122af495585550f2e16042ca85970b5e2ae431385cb1cae1a1438344618d1e15cc004839f01ea10040e687e7206e11846058dc302b20f3462847e781ea1b4c36884b90d9e131c2328e1f088e4ac456888930b9e15542d78ace8d1f00241cf803d01ea100425c86cf098e1a3c2be84650fce161c5588e1f088e2b4455985cf26252ac69dc9247196d1f9e70a8e3d07d2111c559468f8012158c1cf803d08020e3436986d10d9e073455887e71c2a0fa455d888d11122af49558ab90b9615543cb86270b02187471c8707259a16746c08e410d1e16e23f3cab1001210043f383e90c722ae23f3c58700120e7c36886cf1b4218ec3f34ab180122a3e2e4865280130e7c20086d30da21b3c0e680091c3215e42f986210f7e38542c387e7a62610f422386791c3d1efe36986d10d9e16bc2aa866f913a1ba44504009801249dc00483ad0cde16ac1e7466f873e03d4004846108020eb43f38ca1088e224c1e883cf151e33d2004c39f0802002433787bf0fce32842b3844711262a3c71a8cf519192a3e36986d10d9e07340de8579192a15542d785f28fcf0fac55984471c8e2a3c9978e3c8f7f1004004866f073e161c3df83eb08aa2acc32384471b691efe1cf8401001219bc2c380f506221b3c18f8ca10d6a111c351879715a22acc98992a70cd21884323841f152231ec88b82a7252a35aa337c6d10d9e3d8a004c39f01ea100425c84c708ca19bc25180090f7e1f9c2538ad3083a2b023f3c687094e2b7c20e8ac88f7f2af43438ab4801315f436986cf0f7e06f42f985fb0c42083c3f38e4119464cbc0048e568fcf1b449ba91610d2a36a46c0859d101a38e23dfce3526ea0182337c43d0b0e190c989439f880212e4263866f228a1efc21e845f18e2326401c83eb111a2af41cf84a3094e1e5c9298ab5156e18743f886870fce33cc671858708aa10845584cf38da61b4436781cd0ae615542cb85af0be601823f3d145196e338c92087e699c739048b0869927c2360264ccc710cde451426384b90f7e117c20086cf19320fa494e4cb78b0e18e49694c99a28a326465b843d0da6338c8b882990a7215e48048e35041e36b432387d90fe21fcc9298771074600043948e451eda187a671d1451942326467981bd19c533ce6e786bb1c69328672381bd194132de2ae85671c79326621e914524821f9c1e68c99191a06f42b38e46991b32640de8c5f00be00cc8a547e78d9e0fa455d86d70fcd31c633791451c3e32346388e14991b19bc8a284c709721efc22f84011b4210f46798e190b0e451470f85670982) (ReplayFast.packedGroup 6 0x38d46c08e41037a0fdc1d4437586ea048c0048e51101a391471c8401837a165c2008e57005a0ea2220c323063230fc61d8c5b0b2a096c631840f047e16bc599427184e2110461f8c3b101a318a220c5ab075a002472885a90246017c1ba8441010a00b420081bd1baa36b2220c7171bbe16d2200cc7d101a32721bac1231b0a36240de915518f109c62d58123001239442ce837504e236146b58d91037a0fdc2988d7d0c1a1abc6b64271801239442ce812305d609c46dc86af223e3652138c2711ba10bae2d580090afe00bc1fb81bd00c233bc35791711b9d09c60048e510b3a14cc10787170e36187495387710b721b2c6e6827104760bac346910b1bad0fde004857f005a3f2c8b8851a86eb0024728859d195231ac3578c41053646d2091c0091ca215fc0e685c9024611041ba8c5b0c7210041fb8c4c880330fc19183191afe167c61d864d18c6096c93043f7801214cc2e48323062208d4728812308820dd462d86390ab2160436783ad07ee30ec200859d0b5a31ac3f780b508c10fde220812306ea316c31c80090b9215fc1c986d30da24b343268c63081e2b121bac00906ea14cc2e48323062208d422080db0ca61a121bac0090a6617241918311046a11041fb864d001214cc26080b5222619f41ba45cb877e0022220c009024639442c085ab199a16542cd8441079610066268c3f18c630ec2db840f047e4d6488b41238b921004091451b992a328c3578c808803002472885af0ca5048e0918083001214cc1078e510802426422083d50982131c2ca85970b36122428d85d90b9636946ce8db9081e11a45fb45d98982131c2448d751afa103c94f8bf68b97017484d451b8982131c2448e0d1cae38b4223c46915a9110632086271b5216546d844018246130425c85230c720dd20b7d17108c5048e0b786390012100429985c906460c44091823482df002429985c906460c4411a8401078e05bc6d44429898212e4293440180120f1c54743f78c72189c71c43758d9e06d60da830798421bcc60d41b58df64a420b7c641024700242998ac5016a444c55c84a7083a2b6a004c16f036a01fc2d38ccd0246020c0048d110771002600481230d1e1004367830707d200cc31c8abd15761bb47134307839a05bc0da8d7f0afa3334332816f036a1a0416785ca836b00240b78ccd02461a3c18386390ab206d46cc8d7100ba22743f6823b1de237ca0dac68f0012048c0b78ccd060e18e48d892530fe21f6c6b58ccf03690c1e6f58d810066158c1f481cb911a4aaa004c16f199a048c34780091bde38d4019855d039636146d6821b8b12191c88e41cb8012073436886d302de0e540e58e450b3e15542be8e47024637bc0198ccd1c6a1a3c6398487047636b465f864700b2021438d877104de1a8c1b8806126da1fe20e5c00902de333471a81cd039636146bf857d1c8e1ae4714807f0b4e0ee42409134839700246f7816f199a38d42ae812300ba1fb46d64009839605bc666839502461a3c20086d1039a06f42bc839f0d22179c6bf859f00120fac64a8c9d18fa31e42ae8306801307340b78579199a00243df8dea839705bc2008323063207340e58def088e15e42ff8d7f1b32096c10d8d70839705bc66683950246100436881cd0066072c71a8579073e1a442f38d7f1b5216042cf8d811c7207e611f88888397048c019808302de33341eb84010aba4a843cb92530c3a1fc455e81cb073e146c3108d50839705bc09181cb1b0a162402e81ed055e1a2458e8060839705bc0e68d7f0afa1f9a0b7c12301060f4c09180091bba00cc3478401039a15cc0b78e090ac60fa4955879b0ff6072c10781f907ee38320fcc6270bb1072e0048ddd0d1e05bc70483e9024600cc2b192ab0f2e18742b9838b0da61b440e68e73205600542aa85970b36072c7088d751c1e4d1c14d8dc082471a3c20080090da60c8c3688311039a048c2b98ccd1bba3134108837502de382411a83e907ee38340fc80db0cad0fde36986d10b2a155436783f682df00246668ddd0ae61a3c20086d30da21b3c0e681bd073e32241f583f702dd0dd60048123199a367434784010c4219041cf8e08824700240918c4d0d1e00246ee8e05088238246ce842919120dd46ba893301b632ca32bc41319650dd6004868f1bba38142208e091b3a0fa420083110632195c6e083751a59195e0048892885318e42ae87dd101210a47068487196511060048ddd0d1e10040de839f0d2232246ce8621041e00e41f592970f36494c39387f127c632cc214848726223832214ce3f08a9048e3478401024610a42208c5f188e06f41cf851b1856188442b451b872a1a3c20086d30da207340de8579073e155431085810b3e115464e4447872a1b4c36881cd1bde37cc2bc859f0aa911061e1839508021b440e6927708821ae43568e471cb20e7c34885a30bcd11061ca86d309960c9426084b9039a38a471785790d461974718442982460e5434784010da60c8c3688319039a38d46f581bd0af232546bf85551b520fac6c0859f1c72096c10dc23f1505048e1ca868f08021b4c36884b9098e073410d87eb024637ac71c83e90b3e15542be8e3d0786389422f84411c4a130425c8d3d0a46146c5ec4123824637cc1e181cd0da21b4c1ca859f0aaa15f46f341238786048c34783e9085207346bf857d1c5e)) (q (ReplayFast.packedGroup 6 0x174c483472b912e1bfc37d894e8bb34ec422d9398898f131c2ec88208e4f436c6bb90f48e2b2334344868d12810dfe19f837e8e0f1bfc44b446589b2119237bc11f20351ac661680f918711ab604e87d688cb070423244ef8bd24df2232c51f249e1e821ccc393073213bc23246a3a4be0e1c61b869186c60bea347c0091ed51a1626f86798cda48c2332c34b0bd61b7232ec34b2649146e27a851a8caf32b43e5844c89ef0e5c1c984f70166100a1f9c41f07e5195627886238bd64e42306c5eb0fbd17b62fb937c83270d340c9442b85ea10aa2f3c4f7272d16d633385b48bb3131c0df885c8b9703e447c45b58cd2230a2d4c6871275169619f833b1055167e0e080f91b65165e37a884e8a631bd4450451b872e0e4c9d744c78372322a220c4eb0d9e0e5c1cc84408983131c260894e898f1bc42608958888305dc22044c18df21ba44aa44898912240c2ea88b08913173c2e888a688c30c5492f444786ce4872222c315045d110628884ce880f24a433688c88803245c48f86f711b90fde08f8f9887530db4915439f81f23eea1bac3ed21c10c9619288f70846245a192c41d0842240a18fc04110b10b0e16382c284bf16f42e0825e85d714e42a185f685b303f407b897c85672a4407c897484e3157c2d6426d867e4b02112c569042e1d4c81941f983f2406423690ee83f311ac2349024839b159470d416f8abe1f62091c4eb1c4100b60298009080e458a004c123005a384c0048e51195207346e1829b1c3e1ae4352816e839b1ac4362816f9c46165c70a412382de00b40918e1482df0f1c0044123824600b46e18fc71f2a0022091c00902de394409185a519520a6c91b889902df002472881230b3600b470a4123805a002409183c71c29048e091802d0012388c654829b0d46387a091c00919520a6c0048e510b3a165c2d1802d1b4237f470f8d791c2a38742ad93cc805b002401683c9001207e40b783a5024505be56486cf0dd22b1a091c0091ca205bc2ce85a3039a16ac09182250ca20e7a112ce09081e39120b7c1cd02de38dc0e68e3302df07e401680090afe12e4263838902dd07e60e685ab005a00242998e510afe0e4c36986d10982131c1df9113079207e496685a522d21cac2448acf158a2b54112840f09223802112ce0d1cae11a471641f98012444c2bf802d07920efc0e685ab1ca214cc191831903f245a412d85a90e561b3c5718ac515121824716925b0d72394a0fcc009222600b41e483bf039a048c72885330982131c2ce848903f238a46d28e310bda191c56a868715c507e626080090afe00b41df83c9098e39442ce848922260734091853303f209b4112914522e24a920fcc0090afe444c0e681230a661b44367867903f109b626080090afe00b41df83c9098e122488981cd024614cc36886cf088a19e4136422599be334c677822519f509b67078e471b6a3964112c5ed0c8e111a0fcc6b91c8e36d42f68647159d0736016812300123944654857f0a660e4c26083190972131c2e583cb079238d47028e25037a32540e6838922e2089471e846319d6444c22285ed03f209b42ce8e41091211a492589e084db36046d483230632096c71c8635047e2ce20fcce251c0a1b4c36884c1098e4b342d28e391c821224207846917dd07360168009079636a41e48e250b9638147288dcb039a36042d286b11c81073632a880d1c82167471c402d801215fc138802d22e20dd40e69099001239442c08e0519be16542cd802f1b3a38340fc8d74839b0dd4004857f005a45c4654829b04e239442c08533041e0e4c36986d1039a0acc7078cdf0ab600bc6ce864704363ad46ba87f3259a1dc4706826d27ae050c11d8cb31a160b3438a42b3839a00242bf8d7f005a340c0048e5119520dd40e6857f09820e4c25c86d309960c9432e802d053609c4091858100ba0bac04282df0fea0eec8a4402d84e20024728857f07261b4c265832509820c6425c831f039a00b46268c411afe19742cf8c3b05b231ac1598a80805b09c40048e51005a166c2d38cd6805b09c40048533041e394401690991c0a36746ba859500ba3794706402d84e2048c0048e510b020ea40de83f7191236746e08d75005a2224357823f1c22167470643f78b56002472885810a66083c2bf83930da6132c19284c10972073432e859f22d20fdc2008d951ba607e46b644019c7601743578db90eda395a1d4c0090a66083c7288e091b5a373c6c2859f0c4601743b68e4484e30eb40048e5104e2166c1ea83750012394413885a50da60e4c368857f259a166c20084410752395c3578dd2875311048b48009081e0ea488c8ac5228a115c7e5883f0c9911060918e351c7206f48aa8c94880300242bf917119520a6c1ba82711ca2166c2008ceb02a634f2200c3750012394413885a50da60e4c368857f259a47bc1d4c05f02464554394855b19410dd6091884318bd09c60048e5104e20dd461f915b0c6a316c2ca8c6286eb09c43108123001239441ba86470c6a0ea471c8e45080236221d4c0091ca216042ca8e351b0206f464a802d261222221bac05f04e2188409180091ca236b46b581bd18fa00b41ba8da922d2021438b861d1b92186a1bac5950c6236c2138c12300123944138844106ea36b46d481bd0b2a31f48aa8db086eb002472882710882048c1ba85950b3a) (q (ReplayFast.packedGroup 6 0x1e5c30e92a7043a152c4014551809a20fc1d5857b0dc502562df809507c5005600a8f4c820b0054082454d802a23922a3c01510c114fe00a8d428a63005445d412d802a04b206ac01501a912ee00a84ba85130054144451b802a1842097c015025d13de00a93be899700542f244c7802a4ef2084c0150211130e00a935a8473005411c44c1802a4b6a220c0150aa900a600a80288807162402e840305da07b2201c55f00621d6c93d82f103b1100696185cc809f013c7b743f78bb214a2122c0eb008609121cbc74f258a40421cac05d1bb5009e013877d13290e4e36886cf0af63dca1bcc58704e10c8e004832309960c4425c86cf08064fca18cc31906f22cf43008b3e86f318243028c1686332fec598860317ed060607c818085b30054055928c821b043480a8e8d02863eca086cf9d1cca050473b40df802a037c01480a502190ace17882f315190a1e16c82b2843300542bc828680071d9c00192bc84230044982413f8de61c0c5d64027837607044ae40238f8e1eb200ec36d0f650056298801d042214a41e686510cde0c6400e82110a520f3429884a5094e04fc2a383970aa20e4c220869508020de426182190982496400a91050d4e443200ac027002a043c09f8401072a0e4c011859707ee103c1f590d8898743cc35390fa898314c41ca8f051e16103c78143798a9a14fc99d84f70bd90c66108854d0a7e0c642634211827e084200ec13f003a08463ee8896804704fc47488f30c02237200ec5470aa214a4252866f0d2a009c00e8441026e0e5429884a70982008c2618cff01ca03645ef871526a2084428d83790cf6471c76c814d20e10de609f8379110d19ee20791df1de6053484542118a620e54877910d21f6103c10844c389d6149c26185470aa214a42528695004e007422081370d9e0e541c983d3094e005408784c70e0e1b7c694867b0e2a0b7413b8f6f05451c1e2a385510d2a0c2c18482db0e2a19ee74f90d702b23f12263c13f0e0e131a28dc13f0e4a2372260c13f05fe130433d88970cde0054011932b0a3630dc6ac472583722192383c4410cdd19ee09f87dc8983151c29f8395072616cc1e94319a67613dc2fb937d0981061e0199118827f061c09f8319112d189623990b887330d8c1cc45b585ea4a0a123cf7f22e6091c8d945a986c64d920c3c13f112e1db40c385310bd6193a204c33518590e6617a9152864b0d8418143198dfe1022108c39507263a7c87790e5216600cc39241878422061c09f8409112d086606d85310732103c2088f5e842304fc3834187830e04fc44b8da30ed9061e29f8015030e08440f0800684230c642a6853f042217dc0c38531002a008c192937d0172086490291fd1e7a18ac48188b10142211a10cc211030e0c6409f8897043218dc204c6f312a9086629891ff0432189445842198432466a192c211027e1caa10fc21f042e4672108c2110633061c00a813f112e0c6401180b911161bcc00a80230172213c48688b7093e028479c4319827e1f7c44b4187827e225c19281870a62153429f8015004608441e6864f0bf61a8c6ac42118a6219420c3c0150046061c1a086a30172038c00e802325820e141b380d8830f153429f85fb07260e541e883cf042204fc44b8531093e0c640c3841d114e1024207919504324542204d1a50432459a18cc531072a48448fa840f1121061e48c88f70baa22aa09fc529003a008c09f84eb030e4cdc6cb80d90ea613020c3c13f09d614fc29884e90a9a17ec32784c0827f14a40c38441003a008c09f931f079a1f9a09fc5310a4e143c2048715030e110400e85470aa21a5409f85290632008c98f80d90ea616d42d2c5a50c8618ac90545a5a40618c490d4409880e061a09fc5270a1e061c220813f080f0d8c92f413f8a8e154434a8715263e009c00e813f0a8e49bc01180d90a620e5481290ef221a3d8420490b2830f130429481870ea50e66298839521ce3d6420990ec830f149c287853109824d3c18c854d0a8e14fc013801d002a0e5c2a88393004602ec06c93372582193c2fd83290676100c08683990cf61a5404e85a50fda1efc26f81870e6e489c40485a9080e403a404c879128206cc0cf45a98dd216a23f6c82b109d16963f6883b01fa16923f6c0f90f7f24a4374892c8ea714c434fc0e5079a1942244c0b508050c663a9924d2676153429f85f70a5e12240ba85470aa2498c18c8363246a143c34f871500c11d4e298854d0a7e1a8c99d84f70bf6193a298c54d0a8e1d4c3df8531110d1d4e3a98c270a3619ba1ccc53f0aa219ec1cc47db86220e123a9c7530a9a151c41088090a9a14fc00a8023017217ec61387db112e14a43f680e690571ba44254821a66e187a404c7530a9a151c1a092c10c3d1fe63e893708ea71fe4263853111e61fe442e87530e6e489c64380bb10111d4e3ed8897184e1d4c99586e911d9202647987db112e309c00a80230dd223b49958d5a8ff31f6c44b854d0a8e484c30f47ed879a194a3f5c3eb1e810de61bc837b23051f9e06c80e48fbf1a8c3b647db8fb61f722cfc49b0b3d1f7638186f311e51f6e2a685470c3e4c7c3b647bf84da187a3b6c6f30df625621d4c0d30751172e1f583e91e110fde013801d026e217c2e583f711f916d642381b310e1101e2da84068ea720c445184c911ad1226244894f1166) (ReplayFast.packedGroup 6 0xc880802d214a00ec1c4803480771ffc88340358d72443a001ce9f000642cc35d91071f8a00bc01690a521f6086c2ac80610a6608ac073400380063d8402c8fc5005e00b48528d4921f64464406402d80063d8435d91071f8a00ec1de855f216600b474f808d00c215dc01a87f124f644543ca819b1e1a083c88783ff107e0a2487d847f221900d68838053077a42cc88380350b4e09542de861e811b0ef48599107007618ec0e6927b0fe209c42c18059890e4432016d107005a49ec3f883bf00a743bc0b790fa805b44543cd40038d76441c00190a50abe00b474f83bf21de43ec2e680c30fb100b600190a5077a42cc35d91071f8a00ec02c8fcf081a00b438c82df1e1a018493d87f50aee0ffc41f87950336083c8878289006b44342c1862f04e100b600190a51f8a00ec30581cc80071aec8838fc50006000401a802f1e1a3a7c0fa857f00a63524038802d037a1a3c87780610b42443420b8535100a1e9c98540038afe014c35d91071a92000c74f87fb00e200b434790ef0b4201948868417261602343d28f0d100206f429a80608ff7000c74f86bb220e07d685993030ebe1e9c1df87fb21dd000e35d91071f8a05640a190d7204a000c85990a32605000e166925100f607d49a890ef047616042d08003082e4432406c80f21dd1ffe42891008ff7173487d475582b63f1235dcfc5078e44041e5815b1d3d175e1de90c489171aec88743bd877a3a7c24590ef0bae0efc87245d7a1f6175c7b083bd1d3e21f43cd45d7877a3a7c24590ef21f624cc1e29106877b1d5488383bd21ca15ac02e90fb0bae072c11b910d07ca0fa41078f1300c11d561de90e50ad61ffa1dec031077a441c2af87fa877b122c1de90ee8c171d5416f8fce8917122c3058e9e891743ec01888590b2601ac406910d072a165438c871724f618740e681eb0916018242cd1070abe182c74f87ff80621fee10d90fa8c1743ec2c992891ec2182c88380a30f35182e9448f610c161e6e06d8f0c8c1721f41e590e48147191c05145d7872a4b2c3ef447f8c5e160c0e7911908fe43bc02d90250bda3f140ad9369090644022dbc6bb21ad00161f485b70c5a160c2ae838b081e182c6fd93b90e120e743d18005007a42942eb8fc5228a443a305c40f0b6e1e5c3cd87ff0ff6380c30546c58d8a440242bc6bf2201214636290d6872f0e5c0ac8f0d0bda3f12427c3c7079a439474f83e90ac600cc02f93da90970d346b9484385363d2241dc011001a04ea190c17909860c82415c6f915551d0e3a18aaf0dfa2b923a1c6e90dea2ab2342c68512b606fc4ff4685836606e44bb41f186d2080c12c81f10d9e0d2c34284c302f232f2342c34b0d9e0da41018321250a1d0a10fc21f1e350a3e283828e824b0d64092418189be0602027c009009d03fe07f868490430174808480f8012458a3efc05d206917963ef85e48f0306fc61745b586c616d2370c56f25e911ee286847a8cbf002481643f98ea626ea04ac3f90129164658d88808ae715cc9564553868216422a7c3590f011526176888e806f00dc407429580120a5215ec3590579150637f86f315c509fe13f865e8037006c1a5884282c71b3c67840218ad6072a00dc83b0a822084010801b1056058c378887480431bc44a5401b804213ac9b7801a804313ac1878d6724a9006e2a985490d2a339441081950d9e006c01086f111de246c49e8341263e48ec06c88c106c6181406088d10d1a3e5a2a0c8210a9e15242a0801b0aa60084473886d263e058c2758619117e036443789150a4e03044a8850f0c1224d434a86e0908f17249be48438bd635ba306c34b0c1920ee37f86f312a120c61b482e082c705dc367816290571bc447748218dea1c044a847db865a138c0c144018822100234bc51103590ff62528528847f098c1be4125824a0ff20c9c4970e4904d624e8df4804b13e40c94013913e154c00983630a921a5c3ed836506ce0d3c0e7801b004a04d441088510a1a21fc344811d208a08f411f922490432144344811d20a51f6e009836311051b863438f9683a71824060938e83a3187c32740138fb6004c0e8801b03a6008440483410fbe0c9c06380550b921b8405c480991361ba444f480381a6096224dc6451ee1058e1b38162873f126c1cf4163868248ea09ec13d02ae05840b18e64827b04f476181551cd104f609e81531fcd1fb63f68803028e054c7d148038fda39a40a08e7c8fdb055c0b0814b1cb91f9e0af814720b51c96284811f0e491f7e0ba86cf069a48ea3eec5030a1a142c5fe47d784ea47722ccc59926891efe1b3925e87fb12441fe47b38d8e13743c447ad8a22165a33dc67b0e6d1db61b680d303511d4e3a98b7d0dea2e823a9c76d0ea61df661b83868ea71d4c5cd876d067e493499885290bb216423b6cb9f0dd22e823b3c33f09da0adc3a7818e897748ac58d84ba8ea71bcc5d0474f9be217b42c24611a462184418147479a1e1f5a10cc20304311d0e10192690433096491c8219045d1cae24e82f31be91c960dc83530e2b31b40d04707868e1b7a33dd2272061195e26f80ff0cad19be08f8c1c8c231f1c3a345fb806239220e5c033039517b60488049002917962758511069a063c15b93c522be06b4048801485130a242de86710bf50e7e0e0839e8b2f13a429345558a061d0c28f421d8b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb632885bd0ca500160ed854c8007431401b90b3000a3a7c00190e5006600b43fa82df1f9e3d8403b803507a60f5c2d38040805b00d48838645009e01840169101006e42cc01a910700064394988910d0b4215742d6858721de01fc01a91070006439487d80051d3e00cc01d80850e32494c94b8f0d1a9235341dc809508fa1b0435990d7221e01c436d80592149013e0169101006e42cc01a910700064394988910d0b42001474f80330aba18ec2d6858721de01fc87d91b10f3e1c7c020c0850077016c1dc8483204900de0028e9f00ba000c872803327b200d48838589000645048724005a1f6431400290b3006a441c2c4800321ca191c22a8933009d001601a9107000a161c87783c3220200b601a802c800b431401a91070c8a000c8728035220e15742d687ef254e43ec22a8f0d000a0f0c87785cd006d001600190e5006a441c002855d0b5a43ec22a8f0d0fe2494c3f9877124f6431488083cf0d721c3c8878fc500d242940ec82450506010459d80ed0d0231cc1b4823b05b620a41374005806a441c00190e5007200f401f8f0d1f8a42948a281bd221e01842db8389221e00d48838d491a9a08a40fd910d000a43bc1e1803a800b43ec01a910700060014872407185360ae202cd25324f61c240e1819907ca10f41078d6280a709f49c9404f9e1a00de06d8f60806b00dc859819b006a3a7c02980351d3e0f1487780372166000c872804f24820e247e2910f0d6a1e5c95384971b99013e36190d6806b016402790d7006a4294920875480b3440401b90b3078243bc02c90c50fbe44349978061109e43ea02cc03721661d7c16f80b70ebe0b7c3ad9253006e42cc02790d7000643949208fc50d6a443c65288211e19013e01b90b3000643940198d471a9600d4852804f0eb61d7c92987a702ca44040ac814d1f8a409407583c10eae43bc8878dcd222e159c28292ab0e420f6426d843f0ff1013e01b90b300ba000c8728033228e00d485280372166017400190e50066016487783c122024d5487d910f00d214b42b181eb009e0182034c00321ca4aac38783e907d63f1403091651e19016601b90b300ba000c8728033257600dc85986cb04760ac46e6911700b20184303910d0fbe431202cc505000643940198d471a96158c6f492ab0862136c1ec84b10e22059423c404f847600dc859860715ce431201ac035006f013c74f80371f8a05640a190d70b764092027c04f204a00dc7e2814500a70f34880404f9a92197c85280371f8a16ec86b800321ca0f341429100806f166c0e780031a92353401b8467009e3a7c1e68071125e010c1e291010ffa0da40fc80eb27420b4c01482392456082425e84b3097e0c9c04d818901be0a7c94d404f809e409402990a52482053486b4053806e43ec027902500b6000c872803308ce014c7b08487221a44649b390ee80a7000c872856b0066021411b87190e2e1c6c1079253254e1ee462c92ab00c20f94789910d0c62104c6ae842d21de14641e09100809f00dc233859b00f6013c1dc90ee809f352403d804f214a16ec86b800321ca43ec0e7805f072e022c7b04037806e367c3fe8c7300e201648774037a1f6000c8728053248242942b5803f0b76409401b8e9f079a44041e290ef00d202a47b0841107621e8c92983a3263610f4887829d05fe09b408840a98006439424380db218a44347868635081e0e6a01bc00321ca014c92090a50ad600fc2dd90250b3635246a6805b01163d84429824b218a0b0c01b8085046e3c3438c820f012201240c48260811b02ec072408b81760f9a029d0d700a643bc1e086c32201014e0298e9f00be35240458077090e013c88690a50b1617ea045c05300b33d8474f805f0006439401990fb082245ac0424053839e01c402187fd0476016407583c50052033487d90ef01163d84032805280b301c43fe823b0b3624bc1b48d490cbe429402181cf0006439481282db04fa00a404583c521f643bc03480531ec20244862887d1e19014e20893210761000e001910700a60f2c74f400380b243bc87d8003214a02343d387f502de4312051c29d05f5023600190a500a63a7c87d805921de161c2e68f6101b643140518f0c8007000c046910f08ba084c93682a10e7e0442046c0531d3e0f2401d405980a60efc74f40538006014c88383c722020164852924102ca435a02cc03500a6441c1e3910102ca435c2dd814f2049014e029808d0b56020c00190fb07aa02a422c91132149014e02c90b300060e9c87d80a9214a014c8b8807b0186435a054c08d21de4314323879c80b307d4054808300060164852829904374d4c2904059a1f6016416f87f50b12190c13841f58006084c88786b922021164889819b8bae429202cc059016f0e5485240598152000c2bf829910423c3402c83a5016d016600182132226016488740a98006066c04680a88337435c8598403214a451424540a9a1ae02a4029807b018502a687790d7015244342c390a50062121c7b084cd21f5014e04681cf000615fc8b890d700a6030e0a6902480a7000c02880eb0052030c880845900a6444a061c0830b56123c1ea40a98d8a017c001845921f61ca48aa85591e1a20fc030408d8776215a02cc4590075014e054929a80771ae488040358bae42ca001c003218900b635f91068007000c1e486bb220e) (ReplayFast.packedGroup 6 0x41e0dd81a1069e041a0e1c6ff12a5041e0dd843f270603d40b382e306fd0146011819b1082248c028894c815302a48ab40518336141c1c8838d0dd22524489805110361c4411440518a0e1a1c0cd805106aa0d7c471931f117901469cc834d09e6066c1c5838d0dce18042ec93b124aa2514338845d01be47842d191e6806b0cfc1b381c28047066c13882c308ea210443584030336014447f80351292137401184b30972041c46283330baa1bbc4578d9711c5041e21e911307160e441a2810725be0dd43e1844b01ea0aac0c583130636029458d853e86eb141c1c8838d0f9a110423b844f028e11a2011c4dd03360e2c1c8838f069222bc2ea8333118a0d143f0819101ea0274225802307e901460cd80351292493437788e2806b141c21e838b07220e3427c834d004a063c92280f5107e00d43308374804b0d3427c8551004a014410983ab0aee212a201c19b08ea2104161840308f6114423685070d920e2c1c8844104721f0c225814121b91146233843d08a111ee1c5838d1bc637641e18c428807066c23a88410586100c236c4db09ba23fc9ce89488807141c236844f07160e441c6814702a6100c23b446d8a0e1b241c58391088208e43e1846c88eb1bcc161446d8286112a234c4691bfe0f24624446987760efc6294451833612a2227c38b071a108669b8d270776347a16cc7c526f50b0e13888770586066c426894d038a341c47842c384e221340cd82c305b21bec4a642d990e6066c4a48d070e0623aa161c38b072213e41a6828909fa134c16187c90f8a1ebc3f2851f26fa172416c890b09de254c210891c85b30e2c1c78d0f07e90a260cd894c84e3066c1c8838f02e60b04284811f05120b643e787d50e221f143a5827103420c1425884d309b62104471924d11fd09c60cd838b037621044a4939901ea4ec4330827088830e441c786c90a0e1e3221fc32111d5105e1b081b306051036274936e87e3143c97c43e7813a0fc211cc391071a08e2147c2af051d0e6e34c80028583142414492931b05066e160819a85874dec0c7419b83361bd437e89568583066c160801b0dea21da14fc66d0cad0a3e34c86930005066e1f382c30736144414f867d1be204643df819b07fa10340b886e90d920e441c6838f051d103627284df124d08e611c87cf08ed0b0e161839b0a2219f449542c385860f9e247852885870f9c333819b09be0e6c14f838b072211241fe82c287cf0a7c1cd87bf12ad0b0e3e388150a2205c416185971b2e0f9c282891c87cf23ec19b88ac87370b0443b82c107361ba4439439b85820a7c0cd838b07220e34275812326de149c43b85290cc221a427d8687091e129c23a88670f9e1f1462a419b853e0b041f3819b10e6207c9cc839b01ea0b04431838b07220e3429483fd2762123c25388690cc2219c28283758d0e0dd4138419b83361efc42443e7853e0b041f343978f5e0fd214fc2c110b60e5c160885b0a220a7c97c88ea853f0b0442d85110cfa237c26f817111b614a424784a5053e141447044038f9e1f14225428f9272141c3e8828e87cf1ba41cd43bd894e14a21cdc877033621321cbc069105d0dd623a82db8f9a1f0a16cc50902e60e441c784930f660b62085c9250216231a16cc7cf05110b4e276852285830b0429442c389ba0a7a160c4a7094a123c16187c50582142414487d50e96360c16982d905b60e2c47881230cc209c462a80f5247e213216dc50905121f543a58d83023e1f140b98391071e1b2464787890366136c19086f105b50c8646a939d105d0b6e1c581230cc209c407a923f1066368c42242d9894a129c16187c50582123c28482890faa1d2c388881b023e24ac1b0868708f61b9c37880bb0bfe1a7c49242d3894a129c16187c50582123c28482890faa1d2c6c182d305b2249c374892a85b305cc1c8838f0f66136c26f88eb120a493442442d38a120a243ea874b1b061f140b9838b072208e43638305124e23ac181844b036603d491f88488583123c1c5839112420b0449c866709ba1122160c2c109b6137c47d883d069a0b4c47088f50e0224da161c4a7094a123c3e782c309560a2449084db09ba23ec49c82d311c21bd449f42d39b4624fc37889368587129c25282c30a16142448742c38f9e123c0b98391071e0a24490829f12720b043e1878d0d9224fa160c48f07160e4422580f501f24e6441e429f87160e441c786c70cce4b24258428987220e3408f8476850b0cec9674271889e12b4228426f904a1c0c41286fb0de62f42130c2230529035606a81b0848b1d744a387d684730e3c1c8878884531a1c23a421f89d61b8a04dc1992746026a02ccd65043d013e0278058841314440fdc12d035907e6236846920ad07d6998939d05d64df20f8d05720c611a482d4013802607c20f5c0130641076e00985ec839f004c3a741c3802612ea0cdc0130ecd066600982d8802b004c00a410580260412097c0130a6104b6009812c81ab004c06a41098026146a075c013025d037e00984f68187004c26540b78026131a054c0130211022e00984c280ff004c11c407180261102014c0130051019e033877280d314449d5401b8a224be2009c80900d2221400d801280d31bd444f405b868a0b0202cc5cb1e01013e39385cb06e901063448002807709d4386403786da058a01ac4f50dc5)) (q (ReplayFast.packedGroup 6 0x3dc3ae83310e6e1cec91387310eee068c0d080bb017a02fc08d849f02da020c07083290b92089c0638229064e037c13985810db20a2c14681c90062198c005802308661b341ed8201013d0ca69c88daf09e20ca221cc35d0a06135c09886f30caa19942f5849f065214fc08e8555083a10e4256c2ed095914fe8b68a9e895b03e438a4357883a2e3a194d3bb03a3102c0e841318262091637984ac8263135c29f81310de617ec1cb85cb06ce144c6838357035a0e141c3859f02320ca419d82e3099216dc39d824504ea03dc3988777051a1a940b345fb8a7e135c37983971b2e170a098c131072d17b628185cb0b3e175e64d92988a7f135c379853f06ba172c08e86fb093e15542e6c41d1805172e37d8ba28a7f0d8c8b692630b3e14fc2db453188ca107429845c38df62c4a2dbc6fb16f1167e37d89f88a7f1d7439b9227206214c229bd26306c614d617d83868a631bec601452d9d163ec40a190128a57173c2e98a1a8a4716bc328451b93b6268c30489f688bb28843008a28886b29dc8188c0087eb10d41fa415d8c82117209ec13d02b900d619880348a33157c0ec428586c60a12147c467051d0f9e1a583e6811f164c0474517892a36aa27fc1b31b4d13de31d876e89eb02b4073435386a20d4c51240b7868e02dc36f44f3883a1302277c4c915f5139626a84e489af1c0c26b44e58142167a26bc6f3155d134e07c8b50899b03ac0d644cb8a2a09ba263cb110b9e2c4a261c603176913063798bb885030a045e444bf8dfe1bcc37d8c2089771bcc37d8ae489731bfc53b44b1a5322c82256c6fb17d912ae91e859d2651122e19e848a89331bcc5a2448b8a5608ba114c363045111fe26b84d50de62fb223ed2550dba13c49dd447b8cda299a23bc4b3265904ae18d80f30981014e095805288eb32d411a415da5fe397c746815d1d2911b629c876088d34ba422fc45d23fa18bc902445d8c5218ec8ff445182f249d2227d17d04651136328802d0c3d112e7fd8edb028641ca224c6f30dfe2f3a21cc6f317e90fd61a584b508721b7c1fa9254806f080c01b40998b8602641f1444785e60bb41788b4888832efc5ac866716a110fe1768a96887709dc17044218cce113206ac36d01a910666548f4908bd100e00f843b23f10fd62f7867e87cf17ac91c43b789a60eda13ec27d02c50f4618a8b1b09810ede26a8bdc872f1bcc37d8a7887231bcc4e6438f80320034089438d8dfe1bcc60b438b893e3012084c1090c9d0dfe0f9883086ef0e9425383d086eb1bcc5e2435584fa0b82199c5ef0bc201c2190c1ef04b50bbe5e2868916f50b9e60b868917290b6613a82e70db10b0e54d868915b10b064db89ee856f2a143a24289967e1a244694133826629ba138c2ed20c508e637a8c188083010460c42298da24a12109c35506a629ba011c0230a6d002e011800a8413008c38541c58d122e1a027c04f0e4d070e3748c16808301045cb41b78df6063e3798c1882671a2451d412989da0adc0c7804902170dac104809122bd02a69cc81db2489010634c80408047070c08581c51b4602a4379890b004604cc9c884f1042604a2011c1c5021602a401181b70f7e21da099c023015213641c5838f0b9217ac099412981521bcc08581c51b4636bc9c8866109e208a4495936502520e1c18a88cb05364882109c213015108a601180a909b20e2c1c8890b125622d422487cb0991084e24c86f3125507160e280a8838702a437981c2833716c4329410b821602a2099c8b5014213241cb873c8253008c1c8829e8207041c915403581ee0bc491940238452066c4a6822903362104011810310d600d424b8931047204a201ac19b045200d2081c229033604a40cd8229006a066c1148841067e008c24b8931093a248c1c6878f118a34fc9228103115e066410983b7010e233c09982710296053c7484271a032058473c4229893e008a0d5c1070355008e05486f30045084e1b081730d92066c13a8689057a1dfc68492c1117904a637a88e28153066c44a40358dd22522011c19b129a008c11481290e061bfc01a84f30716255c4788953276208e46d1887703764e0c2ec821321b900d63818023045204a41c58391071e255c478892b276208e4269866110ee00d422481730a061f0c3c6838b071a02a211cc513088e0d9c922939903b606b201ac1bb006a21da011c023127d00d69268035121504a637d8288806b066c4a6838b0722144c1b38447006a06b458d891d017624ac0948199083a08e470382d90f6108e61c6838f09fe1062114c19b04522102083c0cf019600a2054cd231a560eec69c409b80a20dac27981a92456049c25f8199013602a2028c0cf2769008e028822900460144083810b8e0608e2083c11f0215008e02881070452008c085cd070215071637986fb12ad042e37988768047008c0288229071a0e4427e84770f9e1eac0e2810a84731bcc478410b871608e49cc810b2762237c2ec845d21b9042e1c6839109fa11dc3ea8735273203d40b393c527620d341c5870505de0ddc08584ef25be42da11cc70309fa0e2c1c688eb0d8e135c2108238838b071428b851d04e223ac37688f084e30e2c1c7924507ce0c82114c6f31099041e1c6839109fa11dc3ea87350e9605cc16081bb03420c1411c84d109aa135c083882f106621246d186ff1089) (ReplayFast.packedGroup 6 0x147c2aa87e306ba0d841ac9227033e02ec08d8013076d0376090811f1469026e33786a10c2100ee090869326e1008e011809b0de613bc00586a30075026e00580230076026c06e81c10de61efc4e640dd8136002c011803b01ba13f424a84cb00161efc01d40dd8f7e0dd204dcd8f0016008c01d809b092a1404265800b0046026c379803b0a2a03743c7916d0952175c34c818d12e227a409289be831b125426a818d09921cdc39d92270e621f1c0c78a69148603e42a4418f823e208c8408b910d4230a20c6c503160e049457840dd8a02037420e89df01ba107426a84990e761cc45b280f705e2063450740dd892a135428f87e50e7212644c2409b8de62b6201dc51504de06dc24a803b09fa0d9c931851504de0d9c99a86f301b900ee0db84950a2a09bc2728501072e06ec08f809b00761a74254916d031d00ee27281b70a02026c37985b7065e0e5c0db811f037605cc28a826f24c609b41a7836305160c0c09c85cb03fe1d1467e803a81370e5c0dd851504de026c19d8325085617b2192c1bb0dda0c9464d84b08137125426a809b01bb167c29885b681371bb41b084b109fe195a011c023013617ac9be80dd0382365c1c840dd8016008c06e809b0cba13c433286610bd64df46cb86f3139a2f0407c84f30a2d03766cb8374813714546cb826e8047037432e84f10bd64df40058515093e12a404d80231aaa136408f901d04224a6c37989cd073e2f02011c65d09e2002c28a84a9093e1bcc01185eb26fa12b4005811f0b52063e09c901c81370dd42f5937d0136127c28084d5263e1bcc4f78a6f167e0d742da855508ca04745b6916d1731037600583970df6063c06e84b10c26047c24a81bb0a2a09bc26a841d0c16155206ec3970df6063c08f84950a2a09bc28084d501ba107430946578de616da06ec1bb0aaa11941ae836106b203745d146138de6300a305c34f24c517ee51282691421175e19d8139042209dc17a8c7e8b9b36fc60745b5883a2fea23cd2eb19ba044a1ccc3990b6a01ec09b41a982421a3423c418d892a06ec66c40dd96f2320c5a3409b838206ec4b4404386d648ac0d484b300a2026c09381990ed60374021818c8b874f14975939880a7048408f86871485002e029813f00161bcc02986fb263e2fb22bec5d317990ea6176832f04ea03f4668405380a6144c1d4800a8a47022c1f345038de62872277c703155d09ce379827289cb1bcc2e144c19432175453a447f86d24b3a029c05308fe136438181bb0a06135424f84f30a3d12e6309852280a7014c23f87030a2a09bc9be85c90fca1eac3a384c0889303340688028816302c41f3405388fe014c05ec7030891014e28a847f1aaa002c02984e504de136428184ef0de61c0c5bf80bd097113be30683e70bd6199432e80ad0afa13c41d584ef088e14fe339810889df434486383e921951396029847f05f9014e23f805309b31bcc3818a4e897313bc4e64053801612e4029850308fe355424f84cb89aa13943c786f3099613642648afb0f022c1a272c4d50de6132c24c84d98e721f9428f841d0e062ee2265c7031399014e367836904060d2c1f38013015a029c068802908a2014a25cc4cb08ff002c1b29263001611fc98f839688ff1bec005847f263e12c637989f888ff1bec005847f097e4c7c00540bf8376135408d8359017d11fe379931f0376140c24f847f0b8617b48b6853116f111fe0dd850309aa11fc2e6851e88ff1f9439c875d0fc6489c94c84b1174611fc30683e70cca329457c44b1a63e320c5bc44ad838206ec4b844998eba1324576447f8fc61f94913873925321d745a74439838206ec4b2424984ca07fc1ae83d90c0a092221ac6f3097110ce0e083db8de605b2005c4d707b61efc0054357868219942f58235194a08c2005c00b09ae0f6c1c383571b1d0f6e26b800b07b607041b392630de6167a1edc00b03760e5a194c6e521fd002e00583db09aa0ca21edc6f3165d0ede37f84988653002c14584d70f7e1a8c1944357986e14da194c6f3093e26945148329083a2cda194c5030a3e11943f18b19244e45b4258428b8df61bcc5a3400b8516002c1ab878f09ae14dc19443578de60eda194c00b09aa1364146c6f313a90a2e23f800a84e71bfc58842018baa3082005c6f300162af2098c11d05da1c5205fc503017e108c5bb8ba101ee37b205fc5030aaa119408e8b4e8017002c26b813106821bcc05f92dd097107d620e84230ed102fe00581310d9e1bcc26b850306ba02fc0b6817526fa4ec40fa9399248a03d41138201050a127c08d866b023a000c355871484034e6407a809f093e140c6f6811b032b0d8c931416d8dfe27da05fc35d0a0602fc3c7916d093e046c08e8555084612b4608411b8dfe2e8205fc503032a027c3ae8737244e02fc24f8464817f108c21a409f8dfe2dda005c4d702621bcc00580238f7e283a005c4d702621bcc005835d0a06027c01187450f5602fc08e898527320e1c24f80f505c61c5205fc9bf26fa49142e486ad171d027e1b192631309002e1ae850309ae04c4379843900161e3c8b6849f013e4a6408e82ed0e8a1c5439c80f909922c1a04fc50315e22e441ab84e48017140c005809f15da175c5a740bda6be4a6204fc5030eba1cdc9138023a0624a645c7400b952a0d041b1838105c60d7428186cf08ce))) (q (q (ReplayFast.packedGroup 6 0x9c1a586cf002600d40bb804f04060074069836d006e09ec10c825901ae02b404585a100f60ccc06a81b7096635ea027c035004e365c02740b180761f4c63a404f804e00d4998801306961b3c554878f121217ac332865d052612d4259812b009e0bf406480b1025a0c5411a80a701d603cc0d5412d82ee058c096820501d502c634c84a9060602c45c992e123a904b60798107036103268a2929b117208c2027c12b104e081402780c8825702b441a40c9840a0dac25984b5025a04ac06781b0809f0dac8a28233015a04b402740b18d32304c254830323a9013e13b829d021e454c06482d6806b00d401381ff184900d60138013006a242433a85eb0a7e199201ac013004e1e3c01a8c931212272432e804f09a202c20b3c32d0d6104d62ce80708193006406440b1813a02c46308a4a809f013c5d340b181622c945dd8bb30cf60602058c7dd1a26061439b9227072e068a027c013004e19dc2f582332226013a009c0b1004e4cdc00940b1804e004c99880b1033a19543df8135162a2d2c5b989ad16ce28b41c08c4b05da127407c811d0a1a1c5209ac0270cca1954665933102221efc19481670342074401386550f7e4cc40b389e30c4604d42688a3d07221d74146873683a3009c99886550f7e059c4f189b9026b1a2409a8fec82cf27cc1218166833b31a4058802700264cc40ce8d97188a1bc45cd8a710366153a0d0ca2307160d420cec0b10652009c0099331168227cc5f38b9d1896138c6cb827513e60cc41218a730eba047439b922703420672058c02700260d8c1a583848027009c0e889090162004c5aa82f905b20f9c306804b0026080c0bb80d306da0a0401b42d98cba324c27882d883a3242401385eb0696199432e847d09e2074216cc11107b63ecc68d89ac857b10c43e887408027004c068852303d605b20ffc387026b11841ab4035a662009e6128035068e23d401a813503fe1e3c3df8b03142e45b43be8aef132a009c07c811d06b2127417687150a1a2c3a0ffc135076d00ee283803a826b31dc3df80350efa0dd401a8c7703fe1e3c3df8135064a1cdc91382bd1222282215ec03518ee45b454e428da44e10220ffc03518ee1df44bf4135806a31dc3be916d0f7e1e3c5398c0d173a090c09a89f2835f0d84343866e82cf2e7416c8c0c806b31dc3df8035142e0e7c5778aeb0a6e009c2a78b0e806b10746128c771b460d043df839f0a6e059c27886df0cc200d44d68381145a2d7464f8b72806b34541978275051a1b241ad82e525821a241c581ff035e0af43ba803512d50b9621080350eea1dec913871312221324529428d848627cc20392490069059e29b8da306821efc0b3828d135a0e045168b67026b0cd409a428d86b61b2468a832f05ca09d421192c10d120e2c0ff81af057a1dd44b5828d14c5108e21083250e6e1cec9138777122200d43368a628843153c4b5416784862dcc1728166883b0e7c54e4409a0622e22203c9f309922f9a1edc11113c63eca1dbcc5d15e9059e6068a73173a03f424e811d07521ccc0b3439f880e31da1cbca8701822b0a15ec27502e61e1c15e4391947a06cc4dc438d871a057c0a48e80871b3b1c0a3906086530b94194438b934206cc5114381945a06cc4d64375941206cc4bf4351963e153c58a432985e22d2a192c40909922f6209ac11d05da04d2181c4970715064e1798192849b0c9c12682e0853f1d049498d30844307fc13187790eca211c110409f813e40c2146c33119a903fe68b87cb01fd068625781a0851710c4248829e84fb0f6430484db0d921a1c218878b0dcd09ce04880d884bf10c4210424f89b648c2124c5052759091628984cc847f107c285824883eb139c23140df8ce6037a0c8c3450fc204040cc8190838309dc15541bb837618cc67641bba186191488241b78526329a0c7c34b0bde15bc371418d85fe11fc17e416d84060da413e413fa302460c1f58f16824b048408f8a368047008c4d480fd13a1008e07b80f916b5002e011813f00161a8c01182448017002c011813f00461efc122400b8016008c21c813f048a0d04146818d02da1e3c3798bdd024a10ac5c2418d8de629620b6c11f092a1bcc5af87a101ee0bc4127400b8016008c3798be28237132458240bf86d62e82011c703004502f60248d8a813f48a41958351047d008e04f80230179027e04f8d07004610cc0058023031e02fc26a838d04e60f6c27e84c90e721f940fa851e817f365c04fc023017e046c0b680bd013e06ec21a409f801612fc1c693b10cc213e40c7850109aa06342118a772706047c98f80f5168a0d74308871518221a74178809e831b002c25f838d26fa4ec42ba85f7031e140426a851f0fc6489c21a8303033e0d3c1ae80bb04be0eda0b6c023017e046c05e800b097e0e349be93b10aea17dc2de854b05d613e40c784d5031a147400585150d2a4e0c001928b0651046e01184bf266202fe0058023097e063c280811b071a05b4211851d0de629dc5e789f7068202fa0b6c4d5036e12b428f87e50e7205b42648272836f13540c6c4350376047c1b085548237008c21a800b004612fc0c7818d017a002c25f84230a3a0e341a5818f0de627dc05fc11f036e046c05f81250f1e30420dbc36322da0e0404f82e30f4203dc127418f892a0e320c6c501071a10d426a81bb023e) (ReplayFast.packedGroup 6 0xc1a16dc2db26e10cae2528490860f49745f441938dea2faa067c247060e01ec05fc0f9032501ee067835b060e01ec1ae86f50232048405f8696848f01ec1f38247273203d40c9835a848f0dc41ba4221802603f44f2407b819e088403d836b0bca0f9a03dc22100f60fe41f382e9092e091c183c6f51821091e34684670d320dc434e82f90bb24752110c6fd0dea3082067c00b099101ee03d800b0dfa0c1a03dc6f506e201ec1b589f70bca0dd203dd2130dea119c1fc86fd13ee2d14610869909da4cec9228b11013a0cac13182210752004c0c880cf269601ec5a2868d0c36091a269c00b060d13062759300897713ac383447f8de2002c37c847e864b180c3028b8e830306041928bc4838b1a1c0e24341a66a14d2100c7bf0432484c310861b1b2e1eb41a086050de218842fc8201240a107c37c8bec86831be43788c0284330d043df92130df20862256c5110cf9121619681bf1be90d760df832d0e550d06380801b155a484c3758b288513266c256834112ba144497c828886830d044c586f513350d061a089970de2266a1a0c35d132612144cc8341263e0e144cd8987131e0d8c0e9898886bb12b48a784bb06ba12144cc435d930e26446d1899b131a1434256835d02e6263c97c827d0a1e264a25dc365090a497c4cc44858dd2266a144c6e9133108663788b4683ff49cc0ff4201843208042e98288840308045f544138a5628542e88a568807130452a4383823e048451f432795322acc14f8a0086173f7486081531d6d0c160018ebb028e414a172c38d21a509c6770814720f1035606a82711d320554735427182b2057c7df41a98dd21212002c343064e151c00280ad035109269018f4307d647aa0aec15d08d218d4323921483530c2c4e7413180661332094c3470dbe1984252809b176a2ef45d48bc309b60f64218850502361f340d48b7d179e1b241728249023e05c452681291395046e26d87c324620bbc20140c18f9a0b945e7409b8f7e046c04d8a5d18022fdc343811f035e06cc8b689db07f204e434c8c3704e1026e3df848f018205c426f80f90706142c0d9813117d6305c1ec809b060a30c2098c1b30a1603e426f83610c2204c48b68b94870729ac52a8a770a0a0f643648c3081831efc0608a6b12da29dc1c1836506c606dc0588a3e8183104c4fb8c1707060d941b18b4501820fe2209c7bf08261df44f5441386c2142c08f868705ca1f54388916d0e96206c1fc81390d3234c4373841320f9046e3df8a6517e2301c6088687023627941c1836506c6105e59c81d307f1046e5ed8c110366105c5e5874516721ce499b811a8807272c07a84088027004c517922d16ea100c3df8b5688fb05f4670401388fa26bc0d9801308062d5a009c013245a2dd2009c4bb16ee4c7c97c8b61162e143c5e5868716d5002e00580128803002c20044cd8016389a265c00b16e113260058900898f002c6cd44278016109a217c00b085d10b6005842c8987002c60641c78016071a25fc00b178d12ee0058b6e8963002c56944af80162b72256c00b1329127e00589f2893b002c56f449980162b3224ac00b15b5109600584248923002c5f24489801627c2242c00b14e511fe0058c1e88fb002c5b7840316ae13b419f8b770a4e4b045b0850f162e2dac0e98195169911ee4b88d8313dd119617f82b3050e1a147d9406f80fa01bc1e94463a276183c89b446187aa10d41e9445d837e06cc9918a45083e293221cc9cb037225b2211c18b06af0d5c37e842286af06fc1ab4435894e444a219c6fd0e0227d2215c6f50dfa29e21abc1b306ad108e37489cc83172ab40dc81bf12dd003e007800d03160362210c56d0909107636886d300e1102627687e0880f002c63b42398dfa08e2201c6f516ed0f9e37a89f687b71bd44b843b780f24e6a1cfc4e909110e5e1cb8a2b0cce28c21cbc66908f50e462e98a4487170e2c568866915210e2e333866d15250e063748a3286eb0dd437e882a86eb2b843808aac86b71bd453b43578dd2293a1a8c6e917710cd62e885cf15e5097e248825e865f1bc4526424f81ea093a0c2c185065d0cce33082ee865f2c9c3008b22858303f407b89e884cb0994160400b8a82135c0058da309750ca618184d2864b1a1c3468b7e863b14e49a2430381ee03f44e242d78be240ba095c0b311b204aa0dbc1b705ae28920b1c18502c506a624b81a8806f1fb401b425f89ba097a177c4df18510b9628393a4831702b40c5416d82f205b216cc1790805016602c800685af06dc22e429381ca076c073428d8baa15f2144c5d117d90a068fe91e307de3cea13dc1ab0bf509d62d1934484cb1a1c34689be8487098c4b9423589f24df42ed80b68433131c57f42058d5e432a0ffc3e10c2907ee3438a9e833749ac9a2410997e203e44ed40c38972030c0cd81088317080c1a1831c825f04bc0c540c181820a7a0e8c07907a506de0db86090c0a29da0dbca610c0629720d8c61f0b2a194a0d5c1ab04ce098c50c41ab949a099450941a1a2ba205a0cec5451955061630484c283031a1c17741638c0a2ee209bc68d174504b634c800311a61a34144412b8166038a06bc36b03f5035676290d102a63fa2064d0fd1d32056c7df404f80ea4a0408b40379f763e640a78e5e806b01f409b4027801e3dd200ec089010e00a2009c027057e)) (q (ReplayFast.packedGroup 6 0x3ffa27cc30b09e6189c85d8eb302a63f62279d0c31d72054c7ef44f18c7218ec85d44ef8c822292275d0c91eae432c26390b4899b120c1e944cb8c5a462212cd367268a096207bc0f701f22ba225ac3cb075602cc073449f9fd643540a98ec8880f17f4143838b1fd50db69cd8c330771034e20380d306da0d02203d213080d112620b8f2307d23c921f3c637217d0f461e886a10d6640121e8d0030d4e403a1cac11f023a2a6a1b2ca490366271a13fcc110dea2ef2135c27f002500160f58004807700ec3c1826a86430bc4009430f863631ba167c36b104e06b409383d0858b3f6c31c8fdc858306cc37b42ad808204de3438136844b0d9401b834083bf077c0a381431f6d077e80c81531f3d05ce08f8121147104961f381251701030e37886f914f1023e31886490c7a190c86190c11f9a42fa01bc3651906030c0d4925f02e6498c99b8387070a0b3c16882c5061a0c3c188825b04b200dc25e850f06c2127c0cd81ef0a52023c2538110811f18840ef80cd0176484c11d80f3089200ac253801d05820ab497e8cc71f623e647e18faf1f5a33247db8395044a15a404742ad89c20074266403784b2033412d859701320ab401b8527096a03cc00e403784b609642cb8099055a167401b832104f2129434a432184b609642cb8099055a00dc066921306421884329852701ce1b841e384e7017200ac16084cb099a13861cb81b30cd2260a266cfa9028e39ba265c4cb09290b0607b80fd05821ba44f344cb9f7213347da4321894a0c82261c1471cd50ab608882ad0a49127e29e8e54893b07a48954381822204f21b0c19d0f3109fe334866d181d05ce13f836524be320c9318173136109fe0d4836524be484c641827f070228c213fc0c3070e0b3c1b28683070a0c3412d82590bfe02ec13f850d06c21b9c40e87490366321a13fc365035205f492f921319062de41de811116d2199c13f40d381860d940698cc50eda1fdc40140c3818606a60d4800b095d030e641838705c6484c1b2925f01862b945068a9304da0d844c181b301ee0aec56b914f0bfa04441c58fc281870ef40614431a34e189c8d441dd89d6002a0d4c6e90939034e069830d2581030e061838703ba06a437484c28353320c36a84cb0bfa05f408880f91f860da40d98385061a06a4069c36901a64e04166880283bb320c36a85fd018605f4088921303ba09fc07b8fc303660cde3748a0e84ff1b542fe827f01f21ba45b4427f9f8606cc1c041dda426030c64186d5072e06cc3508002818709b406186e90df227da061c26d1906030c0b9c6e91365030e24f93370a5209b490980c3051219a437486c712e2277c4ea81730a1613841ec833710221294253878d13de10c44f4404583ba4bec02280e68187127c29486d51906165c25e80c3094e17f413f449f84da1ba424f44e589ca13bc53f8aba89df17442e78a7a89cb026c53e85d515c113661f59297269a10ba26bc5bd1ac2187a194cbab0dd22eb2181c3290606269a110c01301ee088226ac627218505967fc81531db105460a8906d237e053476a415182a2415c0a78ebe82a305440b28e7886fb0df456243df86a6276a1bec3df141502fe4bd8aa314062afc05f8ac086a70d4c196837d0f221e4c91387390f02299459c903117e1134e04d8701154113265448ac50c122b8a15ec2bd013511761cb81b908810cc61988965037e291221cc45d0872061420f8965037227020c2c9670372270a0b1c163030a2f3a260d0ff1d36053c8104489836e06e40b18488897f12d47bb44b785fe0d0a21fc2f3087d0d0e159810c83830d0c0e041f983f2471a232c11108c9125680f84951d31128622b8d86892b050c7df4491a042050c7e042c38d32000c0fdc2c30d1a07ea244c4891395123621c8489837e06cc5264417a372472c1f58f2887f328d40df896087eb06cc4da433183720cc21f3c125023a2942151c2fd05450ea68e88f2d07d646f2198c1b3138100de3f680368657059480e4037806e0cac0a1815b20390cae74a81451ce10c1e0678c06857b0af4597860517ad0af6301860116550a3e3788a4e82c706140b18b28836b12dc9b1419387da0fa4797411b9396091c4f540c1818206cc0c9848913d6143c97c811a8327030456a819309f213b40da4193a6de125208dd22313e9030608f81b90366026c15e828f0326134c1838bcd13964ec433080c102350c1e26982bd067645b496083f90a522604276812918422ffc0e98b42857b1a744e5833b22da4b044ed83f91346074c4fb428f977a0cec8b692c11822105c5f84193813613843638509037206cc0b98193139612fc20480f5176a0f643338c30832706cc04d916d07f21384363850902e61ba415e83d91801026e1958be106622fac0c98ba901360a3c8b68b8281372fac1838a5506560cc40c98ba9092206cc4e9869d0dd22fa409185290cc2026a195cbeb25b20cac26084908663064c5d48491066204646f88a55023e04745f08b830a1e0d8c92e8be909d6048c9c88575075212842a9867f266e0fd432c865b091a31cc17043a98922064c5d48331023237c452a811f17c249742608be88663004c5f58491060e29541b0925d17d20ea44e980f7066206cc64787450e7230b45ed914f17c20bc415d43a983262ea4248923f024614a4998845b0aa50c1e0c98ba90f7e) (q (ReplayFast.packedGroup 6 0x1e5c9bc92a725a2444210ed123000e03841e7932f225a0fa42b1912505ae0afc894856f0a521b0c354912122664de410e9111087a01ac99c839c85af0384894858f0b2644cc888937927290b3e032841105ae0ec215fc0e1092e44a210fc0e11a310876005925a83d30ecc16787a481c30a8c07084a5000e0afc89583c90786031489191250b0e07a422a821e83d3001c15f8643225503860709123043a44941e18ea100660afc895855d03d21fc492983a3087a0f0c75083372052120c25441e985b2087489282bf22560384891855d000e0c9c8998481076e07a46a8912e85b3087489283c301c9087e06d8f0e843b001c0709123057e0eb41e982d9018a44ac2c384b105ca3c3c94b84550f2e188410f861d090e44442dc821d0d1a44ca172c2d901c20afc1d683d301b6031216cc0e1057e0eb41e99123000e44ac16c8f6508fe100216cc467057e44ac2c380db1e1e4a5c9b0879700d64a9c88883af090e103c89740e187923a8416c83c91d420eec892805f057e44ac2c382e508ce128c1da87a9264e1c7c1a280e11d42017c2439111093216e415782fb001612bc3339131053a3a8c7e440e1800e3d9420080e10c7220fc896434587923a841dd912500be0afc895858708ce0ed43d287b9000e07a4897840f08590b961e48ea1095211641728fc8866f051c8484327857e1a9c89542bf857e0f3475042e582a6424216cd12102be424216bd2bf084d0b3e3dc842c857f020c151d0911d4203940738153028e3f240ed902884fb1bd457f41f9871a0b9474d814d204107c60f881f9237e11cc8ea41f988d607e213dce8d219a053c80a42598a0a30c2126c3eb07de3b7a11bc337141904ee330838b067645b409d927f13f507de63981f7106e0f4a118c6e9155904d632c813482ff3fbc0bf8f2e83570d7c0d5422fa4d6096210fd2b70939022e04584c0825f0d1409742198c96108205bc1dd016d081697c800a84070fdc0054201840211fa0f7c4bb001507ae10c847e83a707746bd41ab8a0a09f20c7c3690499060e2b983d282db1bd437e8bec82bb1bd437e8c0282b7009c295810e828b460c8c38639230904f60d5827b143d04b615786991a0e04e408e86e90d120bb4831812d05f630dc56b412d823a1a2468382af02721a6417690630dd204f461b812d03a62b1a09ec2af05f504b608e9063044a30dc54541158826100a079c15d08d203cc218410da5c64dba079c4690c5a18e48d640ef83b604f2066c0531ced02fe35380028147124474d408b811605840a58e80811741fc0a38ee8801f003c0ee800b069602fc3df812325f20e1c92f936f071212f4189831506c608bc09c80870116028c07940bf801614a415f80bf0016003c995834b0d9e129499d8089010e0f340f580cd01de186c08686850a22045409684ca821b186c0868511022a1454096c43f059e0aca08ac2ff059e0bf2086c61b087212248ff40ef81a61a12066c1bb03de186c0018203031a033407790cf087e48bc15940ef8c8e0812066d0bf0d5e42d205fc00b03ba4d3c005932b001e0afc066852301de043499d8083017d03be0ee80ef0015043615f8523019a002c99d932b03ba006c24680ef86e20e1c92f81290d21033e1f8800a819b0ef400540bf894a142413f84d303061cec3988c3c801f003c291408f8896147c0a2815b1cf5003e00780e4802b169c2cd83d2801f13d4007808f01a20334005822501a600a40b6801505f204342528138802b023c06880cd005205b400780cf03d60d2c112820301a6115c16b81dd0d9e151c2a68257002a0b6409c82fd05460a9c14d84c4802b023c0b680bf019a080c069845705ae002c995834b0a76150c2f0821f0462171c20581390b661332007c0cf017e023c06881eb019a080c069845705ae002c99d81dd06961b3c088800f0a9a00a400a80ef099e0f8c2df821f081608c2067c08f01a2002c11280d32676143c073808b02da1a1416140bf894e002a047c00b094e023a053c1b7023e0c62047c1dd06961b7c0ee84570036023c05380d900f20f4c0c78cc3022e002c995852b004e0b5c99d925f017e045433f86590cb60b8417c810c817f0f4c99d84a5021e14c49ba80030876033c0c0812d04ce14b2047c08f014f029c073408f8036009c05d845705ae002c99d932b03ba083c08b80d91986015c03c80bf0a5e0e1c1b180e704560dc49b786990c360bec094808f046e09c40db83190366047c132907c846f08dc560841f156908de193841f0de22b22047c08f046d02fe1b7852508ae0f4c005932b08ae0b5c99d820f0a624abc25282dd108602fc11b44d384fe03e408d40bf80164cec99580bf09a6107c55586f515c508de86d8e93046e001a298c61b08721224138452b803e006406c401b8036002a086c4470219131621f810c881713141f180f30542102a22bc4570a4b07741a586de88af07741a5852308ae4d4c2a880e68a4714a4005451f9ff63e840a78e668a3b4134839863520fd132e28e84cb23051476323862f2399145e28b86450c86460a28bd1c90c92461228ad1c90c624762289c9ff155e06bc55244e3949a047c5e140cf8302033c1734307860e2ef2180cad5019e2aaa0c1c09b0236138c3ed8183057729345e18301057514261798aaa8a070fb43f44501a18243d427fc647220513f677090f702a6) (ReplayFast.packedGroup 6 0x8ec12a86cb1d55026625d8099079e13041f2871924a6054c06483c706521c2484f44c180be3a8a04cc4bb00be00bc04280c9087a054c02f80f50e2e187407380e506160d4406a90f51a8216ec16c90af22121b2c04c85b904760abc0278437034e1644214838d097f365c17e40c981ea032225dced702a643aa25aceab00d6163215fc6b30473403c0a0908c820308e4080415d82ba0afa245c5790aea048c24585f88967433c1bd9184894f02c4246418b894e0fc4198848d0b9e062a008c011003e003c9be80b882c7058c0dc81b6896329043748a42895f1124210436594b606cc4ec40ed81da0d9222dc45b0bfa4df4088412782aa399a058c0b1037e046a081c36b024e040a256cea9215a051c81f44a984d6088480043b387e20eca253c11503720a32252c42f269a1c22174c3eb232506a617481a88947495c0d443a5874a06a2076c0ed0351029605281a887630ec40d44025804a06a213ec27d0351103620681a8893b4e340d441f583ea06a224cd357035110d621a81a885a70b4c0d4410d821a06a20dac1b5035104a609481a8892b12fc0d44409881206a2230c46103510e7e1cf81a887fb0ff40d44491a6de06a20e7c1cf0351121e3d681a8890736ec0d44481a47e06a223fcdf10351048e09181a888f316140d44477a69e06a2236c52f035111ae39181a888d3154c0d44467902606a222cd14f0351115e33e81a888ab49640d4444b8a1e06a2224c4a7035110f625281a8886f14440d444318a4e06a2214c4ed0351109e27481a8884314a40d4441f8a1a142c5fd42eb85d6003c23644198786105e1db80e487cf0f9c8604245a68a4d9c12e4021a12242dc7458021214d063e0c781a881d700a412280eb1abd104e0d484e90b2a181c1f0861883ff06a4274859503fd102e0d480e7079a0f2c9ae44078352139c20c4403a0e241f482984c71ea106ae02383d2816306a425681a901620ff45e140b183522f3c0698bbd164e119c058836b0d2e457c09380cb020e2ed400e80e7015602bc4e5809b02e305c40d54157895a06a2064c0c902ae054c773413b83520d9c2888b1b1be214bc09d900687ef10a40d443f1a67606a21f1d343035101ce039939a86ef0ddc0d4427b84f60cac6e243dfa6ce0f4a1e7c0e7016a21521e2cd9f01c90a5e0de88550ca506c60d8864e811b02349c74047808e0a5a061c0c324110586809816120990cae19581610fcd0cae041827b029a0caa1dad04b0c86413a1a6c6a10d4e420a1a4c62d0b0610bc3de85ac85d30f342944297809a039a13ec5230bd206d49c6826f878e194a0c8c0e5107e0652034cd1d085d002e034800a825f035476281db028e417a06bcebd02a63f8a028c05102be055473140519d5a054c7e9400b8016341c137404380a2010c0c880cb096604bc05580d684c747a43f591fc847f076c07242139d1639d40a08e62840713f431484f88217042c60741c384fa2bca0c7c4770b2d05d6110826b200d042e37e8bbc814b13b41a480a50c42042c076818f02ea2c343758b0a831f13b49c183490a5e048c1c385750bee152c14b852282eb063c0ba80a4831f03b4052820102162f8c5fd8a6f047e089459f41758dd62b5a076c0ed178a1bc4052410b81da4e749268aad0df20292076c701014b05d40768069021602940c7877d0386047453786e914d9070e5cc86e9172d063e524811d16f5042e0ba80ed021645b4012810184622f12052c1750d3207ec1d88819014a13b43f08101003a039403a869d00063a140af9063186e0a748468ad70cce2b2a0bac537021601a40768bc516a6292437482f1155a080c01285c30d32060417c8b7b023a418a096c0db1f0903b611c83710216006c9cc82050a46084c07a84fb091e00941da81b905d20e5438a4025a7324ec492280a504064e740128523278a0d3400d86cf02ea04b40e18087003a0f349d083b10ec603b43288799031e11320e1d245014a4ec49e293990406006c072807f032a4dd42d782dd046a330c1288478832b19441db83d2825b30dc17f410b89da0d24584812d14d6341c0698bc3167a098c0e19245278a042c10e86990c360c648d9412d982e1bd45e1812d032a1d4a0e1c1c318290ef62b884b4876b1bd453742e985d22a6a1b2c365037206fc4b443918dea30221a9c3310ba60a240df81b30721027e246809f091a0f7c5da409f86a60a244b6809f13450ece92285f8876313b40c843af8462293a1d2c3a5094e4d72147c701051d0cbe1978a4e8723284c1c88a4c875b001c6c9803f1d990b9e181811108823faa058cb7d02c62ef45e180b1179d087610e82e6871b20e441d80b886bf105c2818448866b3bcc0a3815321164034648927e851b2ab419a828d15ed0d4624a835102a6050473f435189863e92146c5d1051a026a194cecf02a6438207bc0f7051105b60b68328869728140d981b913890d164e681b3149d0616991818481df036c0774337886e43ca193c04f01c90b96320813085b3162c207863503d10b5e0888406857f0d445db42a3954a199c556421fa6ca0cf418a847481bf037c0f7421d8d1a1a1c5d040e1854603841e5821e81c3038410e83c51a31087689282d7057e001c10e912f081e0ebc3d287b90c6210b4003421da24a03841e782d722460afc0039129265e44b410e91310d7a1a942b091212266))))) (q (q (q (ReplayFast.packedGroup 6 0x45c06d80d9027645b405a800f07e2027405d833d028a10841c383850c9e12bc1a783170bfe12ac0ad829b06a210f40208a05011a04dc11c86d714da25bc52f8a2714f205c452b413784ca04cc07c8053128604da046c00302d204ca020c08d000609940b4841f00820adc0d1416980a604dc36b9022811b06cc13282390dae27b44fc808d137905168b6872d12f2193c8b68421095e0ff41e38c9106a205140b484f30146190406080c282d30af4053862707d20874834414586a213f410180c306320b0428d413b816a0cf409d814508ea16bc175413b8276051618a9364827704ec19e84750b9215b40638071070e08a417d413b867a081c23a85df274d04be0d480e6812f0bac2d94013812e004a093c069024d04b608d82690511045607680fd8d0e0d1207ac371037e06e41a583971982257a058c30716fa2f0c14f8a4c810318dc04040af8c92469a056d19d0c8a47f2040c63f23350116224808100220f3402280ad08da0bfc15981450c7619048e440ad8bfa0e2c05686390c764682056d1ab0c824802022c011079a194c022407ba31646ec8e791db238a1364263812d1e55011600982f10892123c21e801101060144236826b0bfa0f24040804505f6063c04d80ad07e20444110807a815b026c1b1826b0bfa004c2e680fd24c6044403dc4a907d23fc2022d1bb239e00f41f49143013640bc022405185fe0acc18380ad00a201ec26e84db09be2ab404d939d023502b6183800b016211f408d407b80260c1c07e80511786138c0b4872f0cf1014600980fd00a21c940dc80a508fa27aa028c07b14d5004600880810892039c028811103120fc4059845b0dba1392028c0e7013a0044040843d0892014400980af012f260456780ff15a9014607a80e501ce020421e80ad012e0bfc159864100a242d2056c0f501ce03940488081087a0804056864101ae04e401b8116815b03d40728011010210f410183b70e5a0f4c6548115000e18ec05641159ffa054c87940f58022020421e8449022a03d409784810c7a0a1c733412f85fe0acc09386411d5903d605782211cbe03d42fe826b1cdd045607280e70022020421e8449022201240c4807f014a0fc4059800b025e116c36e826b022a047c741412f8c7a18fc75941279d82049c74940f781ca039c08883f101664ea40f2831d08c103d623684a6815b159401880e5087a13e41db80ad00be021438c925324f64a8c2e992ab01ea054c1f383c7216d03d67ec8fd5078e0b1206bc0d71f36054c80940d78286051c7d840af82fa0294240939907e2179c123828c815b42e40a98fd6802309bc00840ab806207343a88dda8023039407380110c42020421e8449015604c405683870566431c0a380d720aa012403f40ad81ce0bfc17d846d06c606d49b2838524c6127412982870bfa0e2c7f840ab81ca039c04b846d070e17f432981b505f6087c24e8363070a498c1c5828704a6400204bc2ff056601a4865804900fe051c82c406980d23f940af8fb880d3054c0ac90ca80231884040844901ce004423683870bfa194c0da82fb19620f1c10f849d06c60e14931825307163b8c76883e9094a008c730403d87d21292008c0e501ce10f422482ff007a0444024807f0226029400885fd0566002c73b8ec9023e0e5a01ec2ff01ce0204224803d009a02ac05782b31d1a3b0473280d707d2008a01ec2ff0686039c072809100ea00a400882ff00d200f2008c27d002101a622485fd00d21104179837b1d1901a674e849f02aa39ba01ec449007a04441c78096807b1884040803d1cc63f640988fd507760f1c7eb8fdb0f3a038410d8460807b18840408653078e00f4034813102a642ea034c153216d00f67598eaf07d2158c01e8068810311240d88081015902661e08098815b05d40734081825e06c4224808102220e3c68080e5015a002c06c822506e902b6224838f022206c404bc0e7033206240728d0107e20fdc327800b01b2025c12b8450810306c4073808101ea02b4097837481eb02b40d8843d089203d41a880d5844a0c9a056c1b1015a12040da865301ca0f1c10f8091093a02e2056c1b101a90206224812f0bfa06c402580ad0102035617f80d4810310f4224864f0ca603941a883b70422020409d40ad815a02ac0d8843d089203dc07a824c81ef112409785fd036210f407b900704d6110413381eb049b08441a841759d6e43040a3830b02ea414207bc303044209a407b412f88da06c417f82b301ce039409790d083630f0c1e683c9036211b400782ff05663d4c8e591c32372461c8eb913f0c8e131c2528f8301b60d7a0d8c449079a0f241268285078617f40d882d123fa192415142d18bfa06c432282a38ca609aa142c3cd0786469c8ce91991efa190c200424d8bfa036c1c59207235e485c8f68f450477191c26c41b1a40e46bc8fb9217098e3e4a0bac04925d503d623685fd039e341c10081748193017c16c4081813212ec07a8329019203541e38ecf1dbe3a9475b8649094a093472d843d08923b7c75b864918be03d474c80e506a20dec04885bb096a3aac776859300d6165438e823b022e10dc005843103ba02041689287071a3bbc6cb82a281030204030861b036217140fd8287050a1d0a194c099097610841f28ea51d6e3b7c1e38ecf0e1212943cb86210c6a1874776841301ca) (ReplayFast.packedGroup 6 0x67a021c2e3070e081c021938902920bcc17682030de22df2021c14927120dd435b86ab05c60554179820306422f0c283878f03de2ef4339804303ae06bc060939d0919010e5e18043034207d44e54155a7121bc410141498d821adc361814904260554236812301fe4dd4328415585e6055410d8449043e196498c8650843f4ec40f781110606400a10dd1fb241e00ec32c87992632168c906840f23e5052636086ab04264e240a441f5823207d2109d38905e608c41014149829205562d7818f056505260ee8003029205540af8431210a401477584372741081e22582050e85080e1798aae83430dac0d0845283eb0b6c17741f1891a0d4c007818a83d713c41f3864121e503fe2de80fe83cb1acc8c941d7865e0a3c1ad41cd84aa330a0e3ca4f06ba11ea0e2c1bf07b6029409083710dea07140128a42837f06fc37a842b14de0cb42108449140a30b4145873b14661f1c19981ee838b10ac1d741c187b6258a0cec437020503e6183811b090a37d407c82ba81af035c10941918c9218c4279414583660512038c5af0b6201c20becf431df211cc79a4053a0ae014c8e34177843a02b48294071884e01c41f085dd0b6505d61dd842082cb0b240b282fc819b0334765414b82ea02b40a54175992e19243228edc82e312bc07a402382da18842108387095e036c044843d079a11ac329816102e6008c03f811108fe45b40b841738bfa0e246b1833b088a4cd2011c421087a18841e88023067645b496e813902e304941a6804d2109058634c85a9036105761da86490c8a41d20a5c699043a3a12083c161028e053c85e40ff8aea04d2078c0f10c62190c8d440f1a33618ac8cf40eb9f2e486c8d9849b22fd028618c868d0d0e08741928b2080772b2401d84af0142121c07f80eb020e0d940bb81750dd203c2083c1070dd22fe207fc40d014310840a586e9014210f45fc40a1829612bc3748bf317aa00ec4ee815d01e2365c96e8b010676028407f8b6281e303c40d98a5e8297077424880eb803612bc01d86f501d606140a540eb83ba00ec257801b086213ec112925f02460d3c1b1866101d604e434c81c506ca05cc829817102ef275c0d98a0482e34dc43e787d50e221f143a5881b05de1b9c4b3899d048206920a5ca47175e06bc5d8403b8016052c0b8833f070a0d8c09c8699038a02940b9907d01d6414c374838705c609b41b8817d0c4212bc21687bb0e9a071c3518bf3171a2cd414f823d0075052e37a800b0852291c2868491014a1a1c08f84af175e4dc40ae87cf273a4ec49cc87c5174a1984127410781e21ba45f940f18dd206bc52f40eb838a0e6a00cc0190b2a1a5402e8219079a00341cc805d0e85003602b800d05fa04e4020902b01ce005c052807d03f63a14030903b01560c1203ec11f024212c202ec00f1e261cb42ca818f008a148a026d07d009a3a141e4906900ba136477d405da0fa013406d8e84809b10f4026903b0abe01742d683790b1203aa026c083009a42342ad843d00ba16b42c4858701d501763f987b900fa40ec02e803320d210d41f2842e80bb1fd416f843d010a017402f80eba08a4d9c838407d887a1fd416f80311f9e3d44042879d00ba41c49769044809b11242d5807d053603ac22482ff08d60444026800280fb418c3609084809b3a140a98faa801310f400f83c70011007e224883e80130024026801f0af60e9c11f81390812070401ac0b9002e4a02004c04d02ee10dc072809100ea076c083854d0762002407883a1017212846ab401f827245b4108811908920eac05a80b3091e194c251808102360c1c2468509067237d2004c3110295001625780e7042200140c88460800b002409c8277042201f401a83b125de007c0c880b9001e088c00282c9055227f41dc4191816a07820a5c393055503d61fe86530322039a075c2b9008a0f5c3c28520819f01ec15983c9079a18840d6407b81d601ec922868480f7033c07580ed0566038c073808905fe188403d844901ea0d840ce934503e201fc233842281eb1124073808908ae12f420383a501da07d424193a107960efc23181f101ea416c08f823681eb052c82b842320ba3bdc82381d707e206c482f407b8bfa03d41e483c308ba0f3403d40f58bfa03d424b844123a503d62fe81b9140a0e5c24991d281d710dc102845705fe002c15982d6819f0bfc21e849108b2125421483810222033c044808701c6032c07540cf892210a422c8111019e17f417f82b301ea0b9a0d8cd6104f21a520d6ceff219e432c26c90c683530e2c14390031fc23d2c80084c71fed068e1488110815f02bc0014199a04e07620c7c0df094505d637489dc82e310a4248410997fe2fc408489db08861f2c12f4169843a000a057c625202502b61c18b95023a29aa040c0810c8618f40574081810202b2081c36b020606b20b2c3670271051628d81450de2277a0a2c6010c0a2692020c0410352039209dc56d012d04de1cb84e1036626ac33389b0825f3a040a98fa6808304bc048933701b201e402b80db001e0fc46618117013a0cf409d916d00821724303822b08420e1421e84af078e056c34c8d530cc204dc0a2800304ca0b5415641458d3205140b2830505b20eb4256939f1dc9051613286e50366290c3468a6e826f1a6425780a303f60cd2046c1411cd9010699b812f0122)) (q (ReplayFast.packedGroup 6 0x10bc8c68f89260645d2011c04d08420f3402a86530ca2188402880630792010c0da80e3035a115401180ff017d013621083cd00aa194c328862100a2018c1e4843d036a038c22a8023003649141988387044a04cc92f80ff009e0d8c092804c80ab0144031842107920f340da845501360204321862b0c8a07448cf405180c61084224843d0112021c2478043010601543228051076202dc02c819d01c6033c24680c2819f02ec04383b10d0a021c1d88421089210f424780430106033c1b980e1029204041c8800f031e1ac412184b9133d03860df81c0819f10842248513084210f455340c3860e046c07e80f880b302dc21082fd010e01441d8806300aa191402c83e5079210f41e68043035a0dec3428437040a05fc0c083a8816f021c02883b100c6015402c83e50842112421e8387044a45b499a80e306ce1a6409c80b702e6030c0b586a7057e000a061c44902b6354a05bd16d084210f499a8367070e021c1d880630c8a0f940f7812d0cc20a7401d82c307b210f409c8699089207ec0268395028228145038cf719f2136c12c405180c601543228421016e01441c3869124bd0146224843d091e020c17f80cf00a102de03180550c8a10841e48449087a0f342478043010602dc17f805100f606b205bc42100b20f941e68387044a0bec06183630ca24d9426b405580b20f9421083c908920224021813f00aa0bfc17d846b033a0d8c070936524be04dc6b191a105d23c8202ac421079a0154016862100860f2409f805907ca018c224843d0112021c1d880b701c2042c0b0817303ca045426c91a2822b1acc790410b85fa067421140e1a17642dc1f58efc816f0a0c00781ef016e106c14e858101c23bd404fc55f03310156043842107ca016402183c9027e030c1d882eb0646015422483cd021607740078347016e11dc93985c101e204a41b8818d013d042e21083e500b2010c1e4813f01860bac21e83cd22de17e41ba8d97044a45b434a8617027203c40bb40c385fe0bec1b1838524be0cf42fc405980c610841e183c908920f34043848f0102194c02284a3076201646a780c31e320fa478f40c389b20fb48c8405980860d7c1f280830216045402c816707da1acc06191e482cf059c1c486b323d9059e8a68233042e29f202cc23b07de059c02c823314f9059e1c486b3240d045608a81671e7a13dc359800707123cfa0b3c28309de3cdc0b38f150712385a0b3c55d1e2205ba08acf310d663ccc061c38904661392031c42107920f340b6806303d2045406184050ca6026c140819304c504568cd8f1d231e06842178039094a1edc070925307124aac2b391aa81fb059c27140c380c605b421083c9087a0f3404481b501c61154061865101fa491400d800f083603fc08a817d044a497c099804f06c60494842417d8662070c7838217213904560318421079210f41e6817d04920dec08a40ff8b3a03fc0c7812305fd04560be9245022a04ce92f836303f503f60318421079a030c1e481b508aa05b421e8089010e4a740be837b02fe092409980fc82ff108421e808902c21a640d88aad033a0fc41ab40fd85fe0bf408083b1033a03f2099c4210792018c0da8455253a0f3432883c3089210f4112813309ad05f60f190f282670924235822501c6365c9b28363027209940ad833703c606cc0bf813307d605f20f1d0df07d63c1a061c4210792018c0da845503d210f404482eb076604b48b785f906ea122c19e8d97070a113c0f180c30d2a0d8c060816882170dc41bd837308661ac4085412d8842112421e848f0086020c0ee800f03da04a41b8837b06e604b4358827e83db003c234805083d310841e6808103d2466c031863323fe0f2431081d083d310841e680810c42018c1e4864901e207460da845500cb0bac939406382da10841e183cd0112021c06d80630c4201940e8919b232e42fc078841103520bfc17e83b1033a06120e8c421079a018c310816d0112021c324863321e647fc0d781a9844a186a032cf8d0c923dea031c0db08420f0c0b68449087a0f340318f8d1f163dec032822508f206a430d8f8f081e0b6418c81b7014e2fc4035829f1e9e3de41668b8a835301941128421079a036c0318cbb07860fdc0b68449087a1944329844d1a0a089c29c859d1f2207ec17a83631c9a498c0d1925f0351019606d8421079a018c7bd8f5b06f605b421e8089010e0bfc17e83b1033a123407686510ca603f41ab8f91155a03fc0f74063884205b41e68089010e018c8798065035f0bfc17e83b1033a1a12032c421079a0f0c03191f100ca466c879837b044a06bc328844d227216049389178835f036c23c837c80c7036c210816d087a0f340d7822508f2018c0328411007607a45fb8a5d0b02164c2c7811f1b6e45ec34d904080c7036c0d78479044a0df421083c3079a465c11283710ca2113489c858122ee018c93841af88420f0c0b68449079a0224043848f0086020c17f82fd076206740d784110d0a43a20d7c03b17e2276c0c28167176905b621083c3079a010c28b8387239247040b680db09663e04208803b176905b621083cd00860f248db91c9070e145c0448f2707d600e4252842f227a1edc92981b5255611542ab816d001e07820d0d19b1e3a0fac8c7419f915207b20b5c57922e101b603681d082ab017410c414982d6) (ReplayFast.packedGroup 6 0xf241e190b7217213642008efd01b63d52002c04f005e000402f8045089201840028e97010e0f241e183b121be43a401e83e90ac6427421787b724a64aac1ce80fb00723ef478382a101b6074c7ad8411059e00ec084402f800e0f0c749400580c21564000805f009e002c00d80e501ce00bc025804d077600143458e911ce20ad474487d900aa1fba030c00100be013c87a8e9922060f241e190e121d613642638f0901b63d7202fc1eb0a01013e0008083005e0eec003804f03d613fc1f3404f887a013400a80010ca501360008045089210f4329802a809700040228449087a03cc326802b087a0052017c0e500020114224843d07a601b420c836d24ce03cc001821d005745b41804001879a0f041e38007005e0004023802b2182442406490ea808f001c86c90b70192438a015c2e509aa04c2000c0071d323a447478e8b00563a6c31382d90ac6103c21280011a3900be1e680e501ce02441e08007078e002c0e6802f008e3a647488e8f1d123a2c2b18641085e12943db87b51d0e494c30e92ab073a03ec72f81db248239c41588e8c808f0f3407280e70122002c0e6802f0782001c1e3843d008e012c86c90b72152017c320842f0f6a187402a85b9100e405a025c0e501ce024400581cd05ca158c0e590a6808f0f3407380e5078e0f04023402f8782001c1e680e701ca0f1c022843d005600bc023d0e1215e43ac04c803300d63efc04281db0e2e015480f402f800e0fa486c90b700be02ac84a804b005e431c0a68159202e01fc7da402f9a4249040348fb502ca050c80b402b9d320fa4747402380c2414c320907c802b1a640b4400b890e11dc0ee80d300560d9c005842126ca135c99a8044801700ac1b3847703ba002c0ab80150036039c0e780230c9e4d9499a8d6307160a1c8054023805611dc0ee820124f1005600d80e7084200ac0e7836708f211fc23b81dd0016055c21b843d070e4cd46cb80450bfa0e342fc80150076008c1c58287081e3fda015c47703ba1d0a011c01b087a0eec1e08194803b039407780e68023006c749400788420044003801b1cf6010c00e8ec1089210f40728e9301ce02440a08e6700920674011838f01b2089417f40239d6645b4076811f0d0a06bc1f880d11059007621e869903f63b92004c11f0279001e003801b0526049a003c011009a002421e8165079a007400380e700d232c2003c43d02ca0f342dd8ea9078e3b3400383ad01ce03940ed8e6700461d6c2dc82af009d008e2b5925324f6308c1d140098036002200ac20505ea1204143838b0bfa4002004c011002a112421e83d301ca3a4c07381ab00ea076c0d7809d000a002407a84810402004a00ac011003a009421e8165002900760bd8179003a313a00ac1bd008a3294025843d04c20a540f085330a7601bc04980d302721a6c8b681af21f243ca008c42100b200bc0268083008e008c07380150106039c072805f0022069c0ed8063009e0abc0ce802b00a1013e1a082fc8047011c02c802f009a017c9ee8015009e112421e802280a3017c028402385fe008c3a183010b5e063a034c26110a9018e7e881532159013e21e808301aa00461e380832096419c81f901b00664e7c042815304e21c647d0932f24f6013c0084015808e020c00a8225078900560178059008e16ec8258d0d01060f1c00a8449087a013402f82ff05fa0b1c03180070156008c3a1830101be41da031c18304c20a5a023c059005e013404183d300c610dc005848701ca039c02380cb020612fc05c40638892020c073883f000a412c83b907520361acc9ef815320f6364c3ac8fa0800b112441f8011087a00242bf800480b300bc031815f00b2406a031c02f20b2016604180e501ce076c034402f805e051c0a690ca80a3487c2dc402f8232020c028802b1b2600bc02c83d52482023a02cc083087a11240a38fb9053203da028c147029e43c4041805101cd0156953861d0b26067a028c143028e01347dc809d089210f402f80850e3249ec9298049009e011408881130b9220fc15c80a501d234bc69990db000e11c4237856b082a07241d184db04120f743e0404f85060a7414c80070a3207642b5856924020f1c8f2404d80363b4c07290e701ce051c0a9906b03b63fd201fc01f07a9009600d80e680471bc43808aae803710841e680630036008c1ba927903520092011c1dd08ee006c0318421089210f41e680870086008c18086430a2e191417f90bb005b0ec434240258c8a03c2011c0230036036c21083c9087a0f341b8822524be186c1b1869903f607dc2d284c901d5006e01180db08420f0c03183c9089210f41e686210ca2194c0de80c5009a013c007801b070e0894351925f024603fc22680bd06c616049dd838d058607ec1418403013e050401f8ff28037013c00d8421079a194c2f1802d0ca2018c0438025076207bc3428135017d0096027801b08420f3432985e3005a194401180db00c60f0c224843d00860bfc23284eb014a4ec401285c3026a07ec8318f87032e071406e404f809a018c210843d0046036c1e68653037a03142af86510c421d0c1c3822509ae113410793650b020d8c2d682fb0fe20a0c0ea404d80c6108421e802301b60f3432981bd018a157c32886210792021c1f2827d0e860894405844d0b0216b43f887ef0fe6494c30e87b90e12))) (q (q (ReplayFast.packedGroup 6 0x36403c8027022e14ac000840d01660ddc076810f0912035c004812e8057006c07280e70122002c00f81170002062c2fc8eed028e421a014c033273d00761c3801b01ca039c048800b003e045c00081f902c6006c07280e70122002c00f8117198607e401483130612007415280d900f2001c013852b00760dbc20782dd02a210f4224937510f60a9c1f8810e8053006c07280e70122002c00f80d900f2001c08b8cc300020e1c00e881703f200a401d843f081e00f2014c01b01ca039c048800b003e045c6618387003a205c21f802a803b006c07280e70122002c00f811701b20acc25b801d08920e3a00fc01f00360394112800100161a140548742803f108421e8039003e0da4112801b01ca0344000830f006a07e412d8007005207cc016803b081e00dc159803da0ae051c75f4037803603940688225006d00b6000800b274e00b201cc2250036039406882ff006f0ec4010402d805a0112014c225003603940688011008a0ec4014403586d20ee4933822f06360dfa017c00104fa042a014c00100161934079848c803f00a400f8225003603940688001001600bc01582f9076200d41fc8001001600a4112801b01ca034400f802f00560be41d8818507fa03b42828497027200d424681210d1a1474224834b0de24dc43ea874b038d00d6000800b091a061400d80e7013a039405d850b036606e44da811d06b206943a287ab006a1034248833103e213441f94035800206e40d989b5023a006c07280bb001603b409c8497053e1474224834a805f0004005844707620bcc17683f5146900ae00d80010016007421e83c10272001c0fc802b028e415c0649046805739dc75686350159007600e827a8053007c112801b01ca0004005803b05fa10fc0108429092203b409c85990d3207e4003840f00a50086000800b0d09007e32882250036039c000800b003e112c21e840d0922116416983d7063e10e40f883fb091a117c8ce401f801604e4112801b01ca02ec00084af0296051c0ae81d7037202c2009c13b0166102a001c145036d000600d8001000600a41fe801301ca3a4c74d8e970c6a1664748840f00410006001801300024cbc00d8e96800700042d5800300360046073803f07a5000e1fe8013000a000c008400580e6105a001c17507fa4d9c00f825d04ea000c12285810052191c009800100363a2474d8e8f0aba16b41a487ef07ca187400280671ce100a6009801b1d15007e00d801e804300ec562401f8026000407280e71d163a4c00a807900ae3a4416c8e9b0c0e00fc03640158016039413980e680270ff4014801301060394000800b0b32001c00a80d10c0e008401d85af095e00ac0ad838f07e204ac11a80a50362000c00f90ed08e6408200fc029010603942cc801300420004257801501a2181c01d8007084200ac1c785af0016056c11a83f1025606c405280af01ce007c0238033006a103c9cf90aa804300a404180e5002a034401a80130b3208540108029010603942cc8001002a034430380e7005e007c0238033089200d4009800b21da028c81090b102b6014409080a48043001c00580a70042404a017c0010052020c072801501a2181c01a80130b320854003800b020e022c053802185b2406200ac029010603942cc80010ada00d400980e7002a008401793b707fe025a017c0e50016039c04880d9006e039c00f856d012a16f4017805d007100de1b4856d04b60c6c94782e08043020c072800b01ce024406c8369000200d40148225000e004c310803b0c96490c0de842104b6007c187802b008e0bfc0248033076202e41f284a5004242849cf908e802b000404180e50052002c073809101b208942cc80070026108400f8037002a192c21f804703f2061c86440158002020c07280290b32001c009803d0b7a005201ec029010603942cc8007000215b400980e7012a00e400785f703fe005600a804703f200cc88c8635217100e62f9839f0be900de04180e50016039c04880d9044a0bf2014c0350026020c07380e501220004005803907aa0f5c18f8079107e15dc086802901b208940829267006e0bdc1954039806a004c04180e701ca0244000800b087a007c03683d301b2499c01c836905c20c6c0cd4039810603940738001003e10f41e984190376065400a403786d20d5201ac08301ce000401a8037087a007c1ef403781ce0f541eb831f26ce15dc0864035806a079c00040358b3600042b6841d0106039c0de80e50122002c66182510496073403b80130b92031c310803b084212bc00f83c1000e011c0158049005211440c4822d0172068c1f281f9094a103c84b402b8106028c20781de8027020c07380e50122002c210843d0272004c0e682cd26ce016402190b52192032486940138106002c0008421087a039c09c8449013a0014059802f006a06ec328802b002500d600080830842001407380e5001610f40488117027200dc01a85e90e8500d600084210782001c2b6800501ce0254072800b087a024408b813906d200bc12d820b061a02cc00f839f006e112424781db023217d424c937503fa0b8c0c880f8805f039c00f843d08320f4c32581fe800b039c210801f087a0394048800b022e076c002841902aa0f4a002c00b02720da4108825b24860c341f1803480031084000804f00be00bc0028e8b217e) (ReplayFast.packedGroup 4 0x3c004801b01ca002c00f80270a5600040018481002612bc08940138016007c004800f0002000c2148491014e49340db801b01ca039c048811722da030400986990142008a007c00900160dc400d80e501ce024400f80d900f2001c02b81171986188401d864f07fa003c09592630d4602940b0836300fa00ac207903d0b1a4122015c1fb2115003e00d80e70016002402084af007618840728091003e036403c800700ae009c08b8cc30a56000400b810f07ca035c21787b50c3a003c014c12f028e0232007c40f206a077c7534009803a006c07280e70122002c00f80d9004e00240078029005e005a014c0090036039c00e800f10aa0bf415782ff0b5e00ec07280910016007c06c8079004e045c661800108521a7424883bd01da00ac1658029005a00cc81c8e81208600c40284033828e11cc779402d805a41ba014c01b01ca039c048800b003e036403c8007022e330c000840f005a419481e8e7900524122016c147023e20b4758402b841a1a5421d400f80360394005801f004e00041f8800f0215002600d80e501ce0244005801f01b201e4003800100120fc405a84388013002c00f800102c6000400d80e501ce0244005801f01b201e400380090872007408b852b011600ac2248cff002630d2004c01b01ca039c048800b003e)) (q (ReplayFast.packedGroup 3 0x3621484910006002c1128387249a341400d817124c61a8c98c80150c0e0d8c00640098006002c0048025004208942108d05003605c400a8041078e01c400b400f8022194a004c0210352000e000800b003603940738091003e036403c8009002219340078003001e006c07280e70122002c00f80d900f200241ea8011008a03cc3268001016603040db400f8036039407380910016007c06c807900120f540088045089203cc3268027022e14ac0008029021e02cc0608a0a8013006c072800b003e009c0738091022e03642958001003a0024007808b005210f42249333021e02941c7812322da1a6403e802a801f) (q (ReplayFast.packedGroup 2 0x16002800100ca000a003c0450841001600480b3004900060048001001a0014059805b00f50016001800908521244002801b001e000c00d80e50016039c04881cd0842002400684290922001400380a50c960f1c02e80450762034403a8d052632004400c82dc80230bf421f807d20be033482382e520a9) (ReplayFast.packedGroup 0 0x30012000400280070762021c07280d10c35)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30874 : (runProg 6 (evenMask 217) (s30874,get4 s30874 0) p30874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [12] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [60] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h80 h84 h88 h100 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R Z7269 u104 104),(R u1 Z3 1)⟩,⟨(R u29 Z1057 29),(R (R Z5199 u20 20) u84 84),(R Z7805 u104 104),(R u29 Z1057 29)⟩,⟨(R Z1971 u104 104),(R (R Z5834 u103 103) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2795,Z6576,Z2795,Z2795⟩⟩,⟨⟨Z139,(R (R Z4260 u20 20) u84 84),Z7381,Z139⟩,⟨Z1304,(R (R Z5328 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2223,Z6060,Z2223,Z2223⟩,⟨(R Z2998 u124 124),Z6775,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z491,Z4604,(R Z7472 u80 80),Z491⟩,⟨(R u29 Z1468 29),(R Z5486 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),Z6242,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z6936 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z693,(R (R Z5084 u20 20) u84 84),(R Z7633 u88 88),Z693⟩,⟨(R (R Z1654 u88 88) u128 128),Z5674,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2575,Z6428,Z2575,Z2575⟩,⟨Z3575,Z7122,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4124,(R Z7303 u80 80),(R u65 Z29 65)⟩,⟨Z1119,(R Z5227 u103 103),Z1119,Z1119⟩,⟨Z2038,(R Z5871 u127 127),Z2038,Z2038⟩,⟨Z2840,(R Z6622 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z267,(R (R (R Z4312 u20 20) u84 84) u127 127),(R Z7407 u80 80),Z267⟩,⟨Z1353,(R (R Z5364 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2269,Z6092,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6794 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4651,(R Z7501 u88 88),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),(R Z5531 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6310 u80 80),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3363,(R Z6979 u88 88),Z3363,Z3363⟩⟩,⟨⟨Z747,Z5110,(R (R Z7664 u88 88) u104 104),Z747⟩,⟨(R Z1735 u36 36),(R Z5704 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2614 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3642,(R Z7180 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4171,Z7326,(R u65 Z62 65)⟩,⟨Z1158,Z5256,Z1158,Z1158⟩,⟨Z2150,Z5988,Z2150,Z2150⟩,⟨Z2856,Z6668,Z2856,Z2856⟩⟩,⟨⟨Z320,(R Z4418 u127 127),(R (R Z7429 u80 80) u88 88),Z320⟩,⟨Z1385,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1385,Z1385⟩,⟨(R u109 Z2320 109),Z6154,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6831 u104 104),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4692 u127 127),Z7518,(R u12 Z566 12)⟩,⟨(R u93 Z1530 93),(R Z5580 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),(R Z6332 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,Z7022,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z790 12),Z5139,Z7699,(R u12 Z790 12)⟩,⟨(R u100 Z1852 100),(R Z5737 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2714 113),Z6500,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3706,(R Z7198 u80 80),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4222 u103 103),Z7349,(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),(R (R Z5291 u103 103) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2184,Z6014,Z2184,Z2184⟩,⟨Z2946,Z6750,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4531,(R Z7448 u80 80),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1412,(R (R Z5413 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u45 Z2337 45),(R Z6202 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3208 u128 128),(R Z6859 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u12 Z583 12),Z5061,(R Z7544 u104 104),(R u12 Z583 12)⟩,⟨(R u29 Z1569 29),(R Z5628 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),Z6378,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,(R Z7080 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z932 u84 84),Z5172,Z7734,(R Z932 u84 84)⟩,⟨(R u109 Z1905 109),Z5803,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R Z6540 u104 104),Z2769,Z2769⟩,⟨Z3756,(R Z7235 u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3854,Z7285,(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),(R (R Z5203 u20 20) u84 84),(R Z7810 u104 104),(R u93 Z1082 93)⟩,⟨Z1975,(R Z5842 u127 127),Z1975,Z1975⟩,⟨Z2807,Z6584,Z2807,Z2807⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),(R (R Z4277 u20 20) u84 84),Z7390,(R u100 (R u72 Z180 72) 100)⟩,⟨Z1327,(R (R Z5336 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2236,Z6068,Z2236,Z2236⟩,⟨(R u60 Z3006 60),(R Z6780 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z503,(R Z4618 u127 127),(R Z7479 u80 80),Z503⟩,⟨(R u93 Z1484 93),Z5495,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6258,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R Z6941 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z714,Z5090,(R Z7639 u88 88),Z714⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5682 u103 103),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2579 49),Z6436,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3593,(R Z7129 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4132,(R Z7308 u88 88),(R u65 Z34 65)⟩,⟨Z1138,(R Z5234 u127 127),Z1138,Z1138⟩,⟨(R (R Z2053 u8 8) u36 36),Z5939,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2844,Z6636,Z2844,Z2844⟩⟩,⟨⟨Z282,(R Z4338 u103 103),(R Z7413 u80 80),Z282⟩,⟨Z1357,(R (R Z5368 u20 20) u84 84),Z1357,Z1357⟩,⟨(R (R Z2291 u76 76) u124 124),Z6118,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6810 u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z551,Z4668,(R Z7505 u88 88),Z551⟩,⟨Z1500,(R Z5541 u127 127),Z1500,Z1500⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6314 u80 80),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,⟨Z3382,Z6987,Z3382,Z3382⟩⟩,⟨⟨(R Z771 u80 80),Z5118,(R Z7674 u88 88),(R Z771 u80 80)⟩,⟨(R u100 Z1753 100),Z5721,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2626,(R Z6472 u88 88),Z2626,Z2626⟩,⟨Z3651,Z7185,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4183,(R Z7334 u88 88),(R u65 Z66 65)⟩,⟨Z1172,Z5262,Z1172,Z1172⟩,⟨Z2157,Z5993,Z2157,Z2157⟩,⟨(R u64 Z2860 64),Z6681,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z325 u8 8),Z4464,(R Z7435 u80 80),(R Z325 u8 8)⟩,⟨Z1392,(R (R (R (R Z5396 u20 20) u84 84) u103 103) u127 127),Z1392,Z1392⟩,⟨(R u109 Z2324 109),(R Z6175 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6836,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z571 12),Z4703,(R Z7523 u104 104),(R u12 Z571 12)⟩,⟨(R u93 Z1534 93),Z5587,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),(R Z6342 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,Z7039,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5143,(R Z7706 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1859 100),Z5745,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2734,Z6510,Z2734,Z2734⟩,⟨Z3712,(R Z7203 u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4231,Z7360,(R u1 Z103 1)⟩,⟨Z1216,(R Z5297 u127 127),Z1216,Z1216⟩,⟨Z2197,Z6022,Z2197,Z2197⟩,⟨(R u60 Z2959 60),Z6757,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z406,Z4540,(R Z7455 u80 80),Z406⟩,⟨(R u12 Z1419 12),Z5436,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2357 109),Z6210,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6865,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u12 Z589 12),Z5067,Z7550,(R u12 Z589 12)⟩,⟨(R u93 Z1590 93),(R Z5637 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R Z6402 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3540,Z7085,Z3540,Z3540⟩⟩,⟨⟨(R Z958 u20 20),(R Z5177 u127 127),Z7754,(R Z958 u20 20)⟩,⟨Z1936,Z5812,Z1936,Z1936⟩,⟨Z2774,Z6546,Z2774,Z2774⟩,⟨Z3765,Z7243,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7293 u80 80),(R u65 Z21 65)⟩,⟨Z1096,Z5208,Z7823,Z1096⟩,⟨Z1984,(R Z5849 u127 127),Z1984,Z1984⟩,⟨Z2817,Z6596,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4284 u20 20) u84 84) u103 103),(R (R Z7399 u80 80) u88 88),(R u65 Z221 65)⟩,⟨Z1336,(R (R Z5345 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u60 Z2245 60),Z6076,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3015,(R Z6784 u80 80),Z3015,Z3015⟩⟩,⟨⟨(R Z508 u76 76),(R Z4630 u103 103),(R Z7489 u88 88),(R Z508 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5505 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),Z6272,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3333,Z6950,Z3333,Z3333⟩⟩,⟨⟨(R Z721 u80 80),Z5095,(R Z7647 u88 88),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5692 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),Z6444,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3614,Z7161,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4148,(R Z7312 u104 104),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),Z5245,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z5964,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2848 64),Z6648,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u72 Z287 72),Z4356,(R Z7419 u80 80),(R u72 Z287 72)⟩,⟨Z1368,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1368,Z1368⟩,⟨(R u45 Z2312 45),Z6134,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3062 60),(R Z6820 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z557,Z4675,(R Z7509 u88 88),Z557⟩,⟨(R u29 Z1506 29),(R Z5560 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),(R (R Z6318 u80 80) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3434,Z6996,Z3434,Z3434⟩⟩,⟨⟨Z776,Z5125,(R Z7680 u88 88),Z776⟩,⟨(R Z1787 u36 36),(R Z5726 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2666 100),(R Z6480 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3682,(R (R Z7190 u80 80) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4190 u20 20) u84 84),(R Z7338 u88 88),(R u65 Z70 65)⟩,⟨Z1191,Z5279,Z1191,Z1191⟩,⟨Z2162,(R Z6000 u104 104),Z2162,Z2162⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6690,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4510 u127 127),(R Z7439 u80 80),(R u72 Z332 72)⟩,⟨Z1396,(R (R Z5401 u20 20) u84 84),Z1396,Z1396⟩,⟨Z2329,(R Z6186 u88 88),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6845,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4718 u127 127),Z7532,(R u12 Z575 12)⟩,⟨(R u29 Z1555 29),Z5601,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R Z6354 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,Z7066,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5158,(R Z7710 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5752 u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2749,Z6518,Z2749,Z2749⟩,⟨Z3719,(R Z7219 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4240,Z7368,(R u65 Z117 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5303,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2207,Z6036,Z2207,Z2207⟩,⟨Z2978,(R Z6764 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),(R Z4551 u127 127),(R (R Z7461 u80 80) u104 104),(R u65 Z447 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5453 u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2361 109),Z6218,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6876,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5072 u127 127),Z7562,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,Z5645,Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z6412,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,Z7089,Z3547,Z3547⟩⟩,⟨⟨Z979,Z5183,(R Z7770 u104 104),Z979⟩,⟨Z1946,(R Z5819 u103 103),Z1946,Z1946⟩,⟨Z2780,Z6554,Z2780,Z2780⟩,⟨Z3794,Z7254,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7298 u80 80),(R u65 Z25 65)⟩,⟨Z1108,Z5218,Z7835,Z1108⟩,⟨Z1999,(R Z5862 u127 127),Z1999,Z1999⟩,⟨(R Z2836 u103 103),(R Z6612 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4300 u20 20) u84 84),(R (R Z7403 u80 80) u104 104),(R u65 Z233 65)⟩,⟨Z1347,(R (R Z5354 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u60 Z2254 60),Z6084,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6788 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z512,(R Z4644 u103 103),Z7494,Z512⟩,⟨(R u93 Z1492 93),(R Z5520 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u64 Z2452 64),(R Z6298 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3352,(R Z6972 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z741,Z5100,(R Z7655 u88 88),Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5697 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6456 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,(R Z7173 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4160 u103 103),Z7316,(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R Z5250 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,Z6660,Z2852,Z2852⟩⟩,⟨⟨Z298,Z4386,(R (R Z7425 u80 80) u88 88),Z298⟩,⟨Z1380,(R (R Z5386 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z6144,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3066 60),(R Z6825 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4687,(R Z7514 u104 104),(R Z561 u76 76)⟩,⟨(R u29 Z1510 29),Z5568,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),(R Z6323 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z7009 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z783 12),Z5133,Z7692,(R u12 Z783 12)⟩,⟨(R Z1817 u103 103),(R (R Z5731 u103 103) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2687 49),(R Z6488 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3691,(R (R Z7194 u80 80) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4210,(R Z7345 u104 104),(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),(R Z5284 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2177,Z6006,Z2177,Z2177⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4522 u103 103),(R Z7444 u80 80),(R Z352 u103 103)⟩,⟨Z1408,(R (R (R Z5407 u20 20) u84 84) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2333 45),Z6194,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,Z6854,Z3183,Z3183⟩⟩,⟨⟨(R u12 Z579 12),(R Z4732 u127 127),(R Z7540 u104 104),(R u12 Z579 12)⟩,⟨(R u29 Z1565 29),Z5606,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R Z7073 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z907 u20 20),(R Z5166 u103 103),Z7719,(R Z907 u20 20)⟩,⟨(R u45 Z1873 45),Z5797,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,Z6533,Z2757,Z2757⟩,⟨Z3735,(R (R Z7230 u88 88) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4252 u127 127),(R Z7373 u104 104),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R Z5312 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,Z6052,Z2212,Z2212⟩,⟨(R Z2993 u124 124),Z6770,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),Z4596,(R (R Z7465 u80 80) u104 104),(R u12 Z472 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5462,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2365 109),Z6227,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6926,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5079 u20 20) u84 84),(R Z7606 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u64 Z1625 64),(R Z5652 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2555 113),(R Z6420 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3568,Z7101,Z3568,Z3568⟩⟩,⟨⟨(R Z985 u84 84),(R Z5192 u127 127),Z7789,(R Z985 u84 84)⟩,⟨Z1960,(R Z5826 u103 103),Z1960,Z1960⟩,⟨Z2784,Z6564,Z2784,Z2784⟩,⟨Z3811,Z7263,Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7280,(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5200 u20 20) u84 84) u103 103),(R Z7806 u104 104),(R u93 Z1070 93)⟩,⟨(R Z1972 u104 104),(R (R Z5837 u103 103) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2796,Z6578,Z2796,Z2796⟩⟩,⟨⟨Z141,(R (R Z4266 u20 20) u84 84),Z7385,Z141⟩,⟨Z1307,(R (R Z5331 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2224,Z6062,Z2224,Z2224⟩,⟨Z2999,Z6776,Z2999,Z2999⟩⟩,⟨⟨Z492,Z4608,(R Z7474 u80 80),Z492⟩,⟨(R u29 Z1473 29),Z5489,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z6244,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z6937 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z694,(R (R Z5086 u20 20) u84 84),(R (R Z7635 u88 88) u104 104),Z694⟩,⟨(R (R Z1655 u80 80) u128 128),Z5676,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2576 49),Z6430,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,Z7123,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4126 u20 20) u84 84),(R Z7304 u80 80),(R u65 Z30 65)⟩,⟨Z1127,Z5230,Z1127,Z1127⟩,⟨Z2044,Z5899,Z2044,Z2044⟩,⟨Z2841,(R Z6624 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z270 u8 8),Z4328,(R Z7408 u80 80),(R Z270 u8 8)⟩,⟨Z1354,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1354,Z1354⟩,⟨(R u100 Z2270 100),Z6096,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3054 60),(R Z6798 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z528,Z4655,(R Z7502 u88 88),Z528⟩,⟨(R u93 Z1497 93),(R Z5534 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6311 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3366,Z6982,Z3366,Z3366⟩⟩,⟨⟨Z748,Z5111,(R (R Z7665 u88 88) u104 104),Z748⟩,⟨(R Z1736 u36 36),(R Z5707 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2615 113),(R Z6466 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,Z7181,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4172,Z7328,(R u65 Z63 65)⟩,⟨Z1160,(R Z5257 u127 127),Z1160,Z1160⟩,⟨Z2151,Z5989,Z2151,Z2151⟩,⟨(R u64 Z2857 64),Z6674,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z321 u8 8),Z4444,(R (R Z7430 u80 80) u88 88),(R Z321 u8 8)⟩,⟨Z1388,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1388,Z1388⟩,⟨(R u109 Z2321 109),Z6156,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6832,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4694,Z7519,(R u12 Z567 12)⟩,⟨(R u93 Z1531 93),Z5582,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R Z6334 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z7025,Z3460,Z3460⟩⟩,⟨⟨Z793,(R Z5140 u103 103),Z7700,Z793⟩,⟨(R u100 Z1853 100),Z5739,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2719 113),(R Z6504 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3707,(R Z7199 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4223 u103 103),Z7351,(R u1 Z100 1)⟩,⟨Z1203,Z5293,Z1203,Z1203⟩,⟨Z2185,Z6016,Z2185,Z2185⟩,⟨(R u60 Z2950 60),(R Z6752 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4535,(R Z7449 u80 80),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1413,(R (R (R Z5414 u20 20) u84 84) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2338 45),(R Z6204 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,(R Z6860 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z584 12),Z5062,Z7546,(R u12 Z584 12)⟩,⟨(R u93 Z1580 93),(R Z5630 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,Z7082,Z3527,Z3527⟩⟩,⟨⟨(R Z933 u84 84),Z5173,(R Z7742 u104 104),(R Z933 u84 84)⟩,⟨(R Z1920 u103 103),(R Z5806 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2771,Z6541,Z2771,Z2771⟩,⟨Z3758,Z7238,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7287,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),(R (R Z5204 u20 20) u84 84),(R Z7813 u104 104),(R u93 Z1083 93)⟩,⟨(R Z1976 u104 104),Z5845,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2808,Z6586,Z2808,Z2808⟩⟩,⟨⟨Z194,(R (R Z4278 u20 20) u84 84),Z7393,Z194⟩,⟨Z1328,(R (R Z5338 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2238,(R Z6070 u104 104),Z2238,Z2238⟩,⟨(R u60 Z3007 60),(R (R Z6781 u80 80) u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z504,(R Z4619 u127 127),(R Z7481 u80 80),Z504⟩,⟨(R u93 Z1485 93),Z5497,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6260,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3320,(R Z6942 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u80 80),Z5091,(R Z7640 u88 88),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5683 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z6438,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3594,Z7139,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z4140,Z7309,Z35⟩,⟨Z1140,Z5240,Z1140,Z1140⟩,⟨(R Z2054 u8 8),Z5956,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u64 Z2845 64),Z6638,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4340 u103 103),(R Z7414 u80 80),(R u72 Z284 72)⟩,⟨Z1358,(R (R Z5369 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R Z6122 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6813,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z554,(R Z4671 u127 127),(R Z7506 u88 88),Z554⟩,⟨(R u29 Z1502 29),(R Z5551 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z6315 u80 80),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,⟨Z3385,Z6989,Z3385,Z3385⟩⟩,⟨⟨(R Z772 u80 80),Z5120,(R Z7675 u88 88),(R Z772 u80 80)⟩,⟨Z1763,Z5723,Z1763,Z1763⟩,⟨Z2628,(R Z6474 u88 88),Z2628,Z2628⟩,⟨Z3672,Z7186,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4184,(R (R Z7335 u88 88) u104 104),(R u65 Z67 65)⟩,⟨Z1186,Z5263,Z1186,Z1186⟩,⟨Z2158,Z5994,Z2158,Z2158⟩,⟨Z2867,Z6682,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z328 72),(R Z4467 u127 127),(R (R Z7436 u80 80) u104 104),(R u72 Z328 72)⟩,⟨Z1393,(R (R Z5397 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u109 Z2325 109),Z6178,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6837,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u12 Z572 12),(R Z4706 u127 127),Z7524,(R u12 Z572 12)⟩,⟨(R u93 Z1535 93),Z5593,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z6343 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,Z7050,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5144,(R Z7707 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1860 100),(R Z5746 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2736,Z6512,Z2736,Z2736⟩,⟨Z3715,Z7206,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4235,(R Z7362 u104 104),(R u1 Z104 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5299,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2198,Z6024,Z2198,Z2198⟩,⟨(R u60 Z2961 60),Z6759,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4547,(R Z7456 u80 80),(R u65 Z434 65)⟩,⟨(R u60 Z1420 60),Z5438,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2358 109),Z6212,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3266 64),Z6872,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u12 Z590 12),Z5068,Z7553,(R u12 Z590 12)⟩,⟨(R u93 Z1591 93),Z5639,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z6404 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3543,Z7086,Z3543,Z3543⟩⟩,⟨⟨(R Z959 u20 20),Z5179,Z7757,(R Z959 u20 20)⟩,⟨Z1937,(R Z5813 u127 127),Z1937,Z1937⟩,⟨Z2775,Z6548,Z2775,Z2775⟩,⟨Z3767,Z7245,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R (R Z7295 u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z1101,Z5211,Z7825,Z1101⟩,⟨Z1987,(R Z5856 u127 127),Z1987,Z1987⟩,⟨Z2820,(R Z6604 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4288 u20 20) u84 84),(R Z7400 u80 80),(R u65 Z226 65)⟩,⟨Z1342,(R (R Z5350 u20 20) u84 84),Z1342,Z1342⟩,⟨(R u12 Z2246 12),Z6078,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3018,(R (R Z6785 u80 80) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z509 u76 76),(R Z4631 u103 103),Z7491,(R Z509 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5508 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z6274,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,(R Z6951 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z722,Z5096,(R Z7649 u88 88),Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5693,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6450 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,Z7164,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4155,Z7313,(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),(R Z5246 u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2107,Z5966,Z2107,Z2107⟩,⟨(R u64 Z2849 64),Z6654,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u72 Z288 72),Z4364,(R Z7421 u80 80),(R u72 Z288 72)⟩,⟨Z1369,(R (R Z5383 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z6136,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z6821 u88 88) u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z558,Z4676,(R Z7510 u88 88),Z558⟩,⟨(R u29 Z1507 29),(R Z5562 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2494 49),(R (R Z6319 u80 80) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3437,Z6998,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z778 12),(R Z5126 u127 127),(R Z7683 u88 88),(R u12 Z778 12)⟩,⟨(R Z1788 u36 36),(R Z5727 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6482 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3688,(R Z7191 u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4192 u20 20) u84 84),(R Z7341 u88 88),(R u65 Z71 65)⟩,⟨Z1192,Z5280,Z1192,Z1192⟩,⟨Z2166,Z6001,Z2166,Z2166⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6692,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4512 u127 127),(R Z7440 u80 80),(R u72 Z334 72)⟩,⟨Z1400,(R (R Z5403 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u45 Z2330 45),(R Z6188 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6848 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z576 12),(R Z4719 u127 127),Z7533,(R u12 Z576 12)⟩,⟨(R u29 Z1556 29),Z5602,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,(R Z7068 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5161,Z7715,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5792 u103 103),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2750,Z6520,Z2750,Z2750⟩,⟨Z3722,(R Z7227 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4247,(R Z7370 u104 104),(R u65 Z118 65)⟩,⟨Z1254,(R Z5306 u127 127),Z1254,Z1254⟩,⟨Z2209,(R Z6042 u80 80),Z2209,Z2209⟩,⟨Z2979,Z6766,Z2979,Z2979⟩⟩,⟨⟨Z455,(R Z4552 u127 127),(R (R Z7462 u80 80) u104 104),Z455⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5455,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2362 109),Z6220,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6879,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5073 u20 20) u84 84),(R Z7576 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u64 Z1621 64),(R Z5646 u127 127),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2552 113),Z6414,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3550,Z7090,Z3550,Z3550⟩⟩,⟨⟨Z980,(R Z5186 u127 127),Z7776,Z980⟩,⟨Z1948,(R Z5821 u103 103),Z1948,Z1948⟩,⟨Z2781,Z6556,Z2781,Z2781⟩,⟨Z3795,Z7255,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R (R Z7299 u80 80) u104 104),(R u65 Z26 65)⟩,⟨Z1111,Z5220,Z7838,Z1111⟩,⟨Z2001,Z5864,Z2001,Z2001⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6614 u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z244,(R (R Z4306 u20 20) u84 84),(R Z7404 u80 80),Z244⟩,⟨Z1348,(R (R Z5357 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u12 Z2255 12),Z6086,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3049 u124 124),(R Z6789 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4646 u103 103) u127 127),Z7495,(R u12 Z513 12)⟩,⟨(R u93 Z1493 93),(R Z5524 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2453,(R (R Z6302 u80 80) u88 88),Z2453,Z2453⟩,⟨Z3353,(R (R Z6974 u88 88) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z742,(R Z5101 u127 127),(R (R Z7661 u88 88) u104 104),Z742⟩,⟨Z1712,Z5698,Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R Z6458 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,(R Z7176 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4164,Z7318,(R u1 Z43 1)⟩,⟨Z1148,Z5252,Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z5980,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2853,Z6662,Z2853,Z2853⟩⟩,⟨⟨Z300,(R Z4392 u103 103),(R (R (R Z7426 u80 80) u88 88) u104 104),Z300⟩,⟨Z1381,(R (R Z5388 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u109 Z2317 109),Z6146,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3067 60),(R Z6827 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4688,Z7515,(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),Z5572,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R Z6324 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,(R Z7010 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z784 12),Z5134,Z7694,(R u12 Z784 12)⟩,⟨(R u100 Z1846 100),Z5733,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2688 49),Z6494,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3692,(R Z7195 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4211,Z7346,(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),(R Z5286 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2178,Z6008,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z6726,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4523 u103 103),(R (R Z7445 u80 80) u104 104),(R u72 Z380 72)⟩,⟨Z1409,(R (R Z5408 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2334 45),Z6196,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3201,(R Z6856 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5057 u20 20) u84 84),(R Z7541 u104 104),(R u12 Z580 12)⟩,⟨(R u29 Z1566 29),Z5618,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R Z6369 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z7076 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z926,(R Z5168 u103 103),Z7720,Z926⟩,⟨(R u45 Z1879 45),Z5798,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2762,Z6534,Z2762,Z2762⟩,⟨Z3737,(R Z7232 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4254 u20 20) u84 84),(R Z7374 u104 104),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2214,(R Z6054 u88 88),Z2214,Z2214⟩,⟨(R Z2994 u124 124),(R Z6771 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z474 12),Z4599,(R (R Z7466 u80 80) u104 104),(R u12 Z474 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5463 u127 127),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2382,Z6228,Z2382,Z2382⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6930,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5080 u20 20) u84 84) u103 103),Z7621,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u64 Z1626 64),Z5657,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2556 113),Z6422,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3569,(R Z7112 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5193 u20 20) u84 84),(R Z7797 u104 104),(R Z986 u84 84)⟩,⟨Z1967,(R (R Z5827 u103 103) u127 127),Z1967,Z1967⟩,⟨Z2785,(R Z6570 u104 104),Z2785,Z2785⟩,⟨Z3813,(R Z7265 u104 104),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z7281,(R u1 Z6 1)⟩,⟨(R u93 Z1076 93),(R (R Z5201 u20 20) u84 84),(R Z7808 u104 104),(R u93 Z1076 93)⟩,⟨(R Z1973 u104 104),Z5838,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2797,Z6580,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R Z4270 u20 20) u84 84),Z7386,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1321,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1321,Z1321⟩,⟨Z2225,Z6064,Z2225,Z2225⟩,⟨(R u60 Z3000 60),Z6777,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z495,Z4615,(R Z7475 u80 80),Z495⟩,⟨(R u29 Z1476 29),Z5490,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2393 45),(R Z6246 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3284 64),(R (R Z6938 u80 80) u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z695,(R (R (R Z5087 u20 20) u84 84) u127 127),(R Z7637 u88 88),Z695⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5679 u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2577 49),Z6432,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3589,Z7125,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u20 20) u84 84),(R Z7305 u80 80),(R u65 Z31 65)⟩,⟨Z1128,Z5231,Z1128,Z1128⟩,⟨(R Z2051 u36 36),(R Z5907 u88 88),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u64 Z2842 64),Z6632,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u72 Z275 72),Z4334,(R Z7409 u80 80),(R u72 Z275 72)⟩,⟨Z1355,(R (R Z5366 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u100 Z2273 100),(R Z6110 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3055 60),Z6801,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z531,Z4659,(R Z7503 u88 88),Z531⟩,⟨(R u93 Z1498 93),Z5537,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6312 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3373,(R Z6984 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z750,(R Z5114 u127 127),(R Z7669 u88 88),Z750⟩,⟨(R u100 Z1749 100),(R Z5717 u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2616 113),(R Z6468 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3645,Z7183,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4175,Z7330,(R u65 Z64 65)⟩,⟨Z1165,Z5259,Z1165,Z1165⟩,⟨Z2152,Z5990,Z2152,Z2152⟩,⟨(R u64 Z2858 64),Z6676,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z322 u8 8),Z4451,(R (R Z7432 u80 80) u88 88),(R Z322 u8 8)⟩,⟨Z1390,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1390,Z1390⟩,⟨(R u109 Z2322 109),Z6170,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3072 60),Z6834,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4695,Z7520,(R u12 Z569 12)⟩,⟨(R u93 Z1532 93),(R Z5583 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R Z6340 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,Z7028,Z3462,Z3462⟩⟩,⟨⟨(R u12 Z796 12),Z5141,Z7702,(R u12 Z796 12)⟩,⟨(R u100 Z1854 100),(R Z5742 u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2720 113),Z6506,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3708,(R Z7200 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4224 u103 103),Z7353,(R u1 Z101 1)⟩,⟨Z1205,Z5294,Z1205,Z1205⟩,⟨Z2187,Z6018,Z2187,Z2187⟩,⟨Z2952,Z6753,Z2952,Z2952⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4536,(R Z7451 u80 80),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1416 12),(R (R (R Z5417 u20 20) u84 84) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2339 45),Z6206,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3216 64),(R Z6861 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u12 Z585 12),Z5064,Z7547,(R u12 Z585 12)⟩,⟨(R u93 Z1581 93),(R (R Z5631 u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,(R Z7083 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z934,Z5174,(R Z7745 u104 104),Z934⟩,⟨Z1924,Z5807,Z1924,Z1924⟩,⟨Z2772,Z6542,Z2772,Z2772⟩,⟨Z3759,(R Z7240 u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7288,(R u65 Z19 65)⟩,⟨Z1091,(R (R Z5206 u20 20) u84 84),Z7819,Z1091⟩,⟨Z1978,(R Z5846 u127 127),Z1978,Z1978⟩,⟨Z2810,Z6588,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4280 u20 20) u84 84),Z7395,(R u1 Z195 1)⟩,⟨Z1330,(R (R Z5341 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2241,(R Z6072 u104 104),Z2241,Z2241⟩,⟨(R u60 Z3009 60),(R Z6782 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4620 u127 127),(R Z7484 u80 80),(R Z506 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5498 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R Z6262 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3327,(R Z6944 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z719 u80 80),Z5093,(R (R Z7644 u88 88) u104 104),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5685 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,(R Z7146 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4146,Z7310,(R u1 Z36 1)⟩,⟨Z1141,Z5242,Z1141,Z1141⟩,⟨(R (R Z2055 u8 8) u36 36),Z5958,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2846,Z6640,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z285 72),Z4347,(R (R Z7415 u80 80) u104 104),(R u72 Z285 72)⟩,⟨Z1359,(R (R Z5371 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z6130,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3060 60),(R Z6818 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z555,(R Z4672 u127 127),(R Z7507 u88 88),Z555⟩,⟨(R u29 Z1503 29),Z5555,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),(R Z6316 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3390,Z6990,Z3390,Z3390⟩⟩,⟨⟨(R Z773 u80 80),Z5122,(R Z7678 u88 88),(R Z773 u80 80)⟩,⟨Z1765,(R Z5724 u127 127),Z1765,Z1765⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z6476 u88 88),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,⟨Z3674,(R Z7188 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4187 u127 127),(R Z7336 u88 88),(R u65 Z68 65)⟩,⟨Z1187,Z5264,Z1187,Z1187⟩,⟨Z2159,Z5996,Z2159,Z2159⟩,⟨(R (R Z2889 u88 88) u104 104),Z6683,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z329 72),Z4492,(R Z7437 u80 80),(R u72 Z329 72)⟩,⟨Z1394,(R (R Z5398 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6840 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4707 u127 127),Z7526,(R u12 Z573 12)⟩,⟨(R u93 Z1536 93),Z5594,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2516 113),(R Z6344 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3472,Z7054,Z3472,Z3472⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5147 u127 127),(R Z7708 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1864 100),Z5748,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2742,Z6514,Z2742,Z2742⟩,⟨Z3716,(R Z7207 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4236,Z7363,(R u65 Z115 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5301,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2199,Z6030,Z2199,Z2199⟩,⟨(R u60 Z2962 60),Z6760,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4548,(R Z7457 u80 80),(R u65 Z440 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5442 u127 127),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2359 109),Z6214,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3267 64),Z6874,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u12 Z591 12),Z5069,Z7555,(R u12 Z591 12)⟩,⟨(R u93 Z1593 93),(R Z5642 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z6408,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3545,(R Z7087 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z960 u20 20),Z5181,Z7760,(R Z960 u20 20)⟩,⟨Z1940,(R Z5816 u127 127),Z1940,Z1940⟩,⟨Z2776,Z6550,Z2776,Z2776⟩,⟨Z3774,Z7246,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R Z7296 u80 80),(R u65 Z23 65)⟩,⟨Z1106,Z5213,Z7833,Z1106⟩,⟨Z1994,Z5858,Z1994,Z1994⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6608 u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4295 u20 20) u84 84),(R Z7401 u80 80),(R u65 Z227 65)⟩,⟨Z1344,(R (R (R Z5351 u20 20) u84 84) u127 127),Z1344,Z1344⟩,⟨(R u12 Z2249 12),Z6080,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6786 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z510,(R Z4634 u103 103),Z7492,Z510⟩,⟨(R u93 Z1490 93),Z5516,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6278,Z2435,Z2435⟩,⟨Z3339,Z6954,Z3339,Z3339⟩⟩,⟨⟨Z724,Z5097,(R Z7653 u88 88),Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5694,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6452 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,Z7165,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4156,Z7314,(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),Z5247,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5970 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2850,Z6656,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z289 72),(R Z4367 u127 127),(R (R Z7423 u80 80) u88 88),(R u72 Z289 72)⟩,⟨Z1374,(R (R Z5384 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u109 Z2314 109),(R Z6138 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6823 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4678,Z7512,(R Z559 u76 76)⟩,⟨(R u29 Z1508 29),(R Z5564 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),(R (R Z6320 u80 80) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3439,Z7003,Z3439,Z3439⟩⟩,⟨⟨Z780,Z5127,(R Z7689 u104 104),Z780⟩,⟨(R Z1789 u36 36),(R Z5728 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2681,(R Z6484 u88 88),Z2681,Z2681⟩,⟨Z3689,(R Z7192 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z87,Z4194,Z7343,Z87⟩,⟨Z1193,Z5281,Z1193,Z1193⟩,⟨Z2175,Z6002,Z2175,Z2175⟩,⟨Z2893,Z6694,Z2893,Z2893⟩⟩,⟨⟨Z340,Z4519,(R Z7441 u80 80),Z340⟩,⟨Z1406,(R (R Z5404 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u45 Z2331 45),Z6190,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,Z6849,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z577 12),(R Z4720 u127 127),Z7537,(R u12 Z577 12)⟩,⟨(R u29 Z1557 29),Z5603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R (R Z7070 u80 80) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z905 u20 20),(R Z5164 u127 127),Z7716,(R Z905 u20 20)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5794 u103 103),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2754,Z6524,Z2754,Z2754⟩,⟨Z3724,(R Z7228 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4250 u127 127),(R Z7371 u104 104),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),Z5308,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨Z2990,(R Z6767 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z459,(R Z4590 u103 103),(R (R Z7463 u80 80) u104 104),Z459⟩,⟨Z1440,Z5459,Z1440,Z1440⟩,⟨(R u109 Z2363 109),Z6224,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6907,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5075 u20 20) u84 84),(R Z7589 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1623,Z5648,Z1623,Z1623⟩,⟨(R u113 Z2553 113),Z6416,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3563,Z7091,Z3563,Z3563⟩⟩,⟨⟨(R Z983 u84 84),Z5188,Z7777,(R Z983 u84 84)⟩,⟨Z1949,(R (R Z5822 u103 103) u127 127),Z1949,Z1949⟩,⟨Z2782,Z6558,Z2782,Z2782⟩,⟨Z3799,(R Z7257 u104 104),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R Z7300 u80 80),(R u65 Z27 65)⟩,⟨Z1112,(R Z5221 u127 127),Z7844,Z1112⟩,⟨Z2032,(R Z5865 u127 127),Z2032,Z2032⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6616 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4308 u20 20) u84 84),(R Z7405 u80 80),Z247⟩,⟨Z1349,(R (R Z5358 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6088,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6790 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4647 u103 103) u127 127),Z7496,(R u12 Z518 12)⟩,⟨(R u93 Z1494 93),Z5526,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u64 Z2455 64),(R Z6306 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3357,(R Z6976 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z745,(R Z5107 u103 103),(R (R Z7662 u88 88) u104 104),Z745⟩,⟨(R Z1733 u36 36),(R Z5701 u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2612 113),(R Z6460 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,Z7177,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4167,Z7323,(R u1 Z44 1)⟩,⟨Z1154,Z5253,Z1154,Z1154⟩,⟨Z2136,(R Z5982 u88 88),Z2136,Z2136⟩,⟨(R u64 Z2854 64),Z6664,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z314,Z4403,(R (R Z7427 u80 80) u88 88),Z314⟩,⟨Z1383,(R (R (R Z5389 u20 20) u84 84) u127 127),Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6150,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3068 60),Z6829,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4690 u127 127),Z7516,(R Z563 u76 76)⟩,⟨(R u93 Z1528 93),Z5573,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R Z6328 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,(R Z7011 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z787,Z5136,Z7695,Z787⟩,⟨(R u100 Z1847 100),Z5734,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2708 113),Z6496,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3694,(R Z7196 u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4212,Z7347,(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),(R Z5288 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,Z6010,Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z6748,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4524 u103 103),(R Z7446 u80 80),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1410,(R (R Z5410 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u45 Z2335 45),Z6198,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),(R Z6857 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u12 Z581 12),Z5058,(R Z7542 u104 104),(R u12 Z581 12)⟩,⟨(R u29 Z1567 29),Z5620,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6370 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,(R Z7077 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z930 u84 84),(R Z5170 u103 103),Z7725,(R Z930 u84 84)⟩,⟨(R u45 Z1880 45),(R Z5801 u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2763,Z6536,Z2763,Z2763⟩,⟨Z3738,(R Z7233 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4256 u20 20) u84 84),(R Z7375 u104 104),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,(R Z6056 u88 88),Z2217,Z2217⟩,⟨(R Z2995 u124 124),Z6772,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4600,(R Z7469 u80 80),(R u12 Z475 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5477,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2383 45),(R Z6235 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R Z6934 u80 80) u88 88),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z671,(R (R Z5081 u20 20) u84 84),Z7625,Z671⟩,⟨Z1627,Z5659,Z1627,Z1627⟩,⟨(R u113 Z2557 113),Z6424,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,(R Z7113 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z988,(R (R Z5194 u20 20) u84 84),(R Z7803 u104 104),Z988⟩,⟨Z1968,(R (R Z5831 u103 103) u127 127),Z1968,Z1968⟩,⟨Z2786,(R Z6572 u104 104),Z2786,Z2786⟩,⟨Z3816,(R Z7266 u104 104),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,Z7284,(R u1 Z7 1)⟩,⟨(R u93 Z1077 93),(R (R Z5202 u20 20) u84 84),(R Z7809 u104 104),(R u93 Z1077 93)⟩,⟨(R Z1974 u104 104),Z5839,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2803,Z6582,Z2803,Z2803⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),(R (R Z4272 u20 20) u84 84),Z7388,(R u100 (R u72 Z174 72) 100)⟩,⟨Z1322,(R (R Z5335 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2235,Z6066,Z2235,Z2235⟩,⟨(R u60 Z3005 60),(R Z6779 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z502,Z4616,(R Z7477 u80 80),Z502⟩,⟨(R u29 Z1483 29),(R Z5493 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z6254,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,(R Z6940 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z696,Z5088,(R Z7638 u88 88),Z696⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5681 u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2578 49),Z6434,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3591,Z7126,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4130,Z7307,(R u65 Z32 65)⟩,⟨Z1131,Z5233,Z1131,Z1131⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z5923 u104 104),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2843,Z6634,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z276 72),Z4336,(R (R Z7411 u80 80) u88 88),(R u72 Z276 72)⟩,⟨Z1356,(R (R Z5367 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u100 Z2279 100),Z6114,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6809,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z550,Z4667,(R (R Z7504 u88 88) u104 104),Z550⟩,⟨(R u93 Z1499 93),Z5538,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z6313 u80 80),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨Z3375,Z6986,Z3375,Z3375⟩⟩,⟨⟨Z767,Z5116,(R Z7673 u88 88),Z767⟩,⟨(R u100 Z1750 100),Z5720,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2617 113),(R Z6470 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3649,Z7184,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4176,(R Z7332 u88 88),(R u65 Z65 65)⟩,⟨Z1167,(R Z5260 u103 103),Z1167,Z1167⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨Z2859,Z6680,Z2859,Z2859⟩⟩,⟨⟨(R Z323 u8 8),Z4455,(R Z7434 u80 80),(R Z323 u8 8)⟩,⟨Z1391,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1391,Z1391⟩,⟨(R u109 Z2323 109),(R Z6173 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6835,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z570 12),Z4696,Z7522,(R u12 Z570 12)⟩,⟨(R u93 Z1533 93),(R Z5586 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),(R Z6341 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,Z7029,Z3463,Z3463⟩⟩,⟨⟨(R Z801 u8 8),Z5142,Z7703,(R Z801 u8 8)⟩,⟨(R u100 Z1858 100),Z5743,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2731,Z6508,Z2731,Z2731⟩,⟨Z3710,Z7202,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4227,(R Z7354 u104 104),(R u1 Z102 1)⟩,⟨Z1210,Z5296,Z1210,Z1210⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,⟨(R u60 Z2958 60),(R Z6756 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4538,(R (R Z7453 u80 80) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),(R Z5423 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2356 109),Z6208,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,Z6864,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z588 12),(R Z5065 u103 103),Z7548,(R u12 Z588 12)⟩,⟨(R u93 Z1582 93),Z5633,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),Z6390,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3538,Z7084,Z3538,Z3538⟩⟩,⟨⟨Z936,Z5176,Z7752,Z936⟩,⟨Z1935,(R Z5810 u127 127),Z1935,Z1935⟩,⟨Z2773,Z6544,Z2773,Z2773⟩,⟨Z3763,Z7241,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7290,(R u65 Z20 65)⟩,⟨Z1095,(R (R (R Z5207 u20 20) u84 84) u127 127),Z7820,Z1095⟩,⟨Z1983,Z5848,Z1983,Z1983⟩,⟨Z2812,Z6592,Z2812,Z2812⟩⟩,⟨⟨Z218,(R (R (R Z4282 u20 20) u84 84) u103 103),(R Z7398 u80 80),Z218⟩,⟨Z1335,(R (R Z5343 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3012,(R Z6783 u80 80),Z3012,Z3012⟩⟩,⟨⟨(R Z507 u76 76),(R Z4627 u103 103),(R Z7486 u80 80),(R Z507 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5502 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z6270,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,(R Z6947 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z720 u80 80),(R Z5094 u103 103),(R Z7646 u88 88),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5686 u103 103) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),Z6442,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,Z7159,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4147,Z7311,(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),Z5243,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2056 u8 8) u36 36),Z5962,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2847,Z6644,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z286 72),Z4351,(R Z7418 u80 80),(R u72 Z286 72)⟩,⟨Z1360,(R (R (R Z5372 u20 20) u84 84) u127 127),Z1360,Z1360⟩,⟨(R u45 Z2304 45),Z6132,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3061 60),(R Z6819 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z556,Z4674,(R Z7508 u88 88),Z556⟩,⟨(R u29 Z1505 29),(R Z5558 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R (R Z6317 u80 80) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3433,Z6995,Z3433,Z3433⟩⟩,⟨⟨(R Z774 u80 80),Z5123,(R Z7679 u88 88),(R Z774 u80 80)⟩,⟨(R Z1786 u36 36),(R Z5725 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2660 100),(R Z6478 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3675,(R Z7189 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4188 u127 127),(R Z7337 u88 88),(R u65 Z69 65)⟩,⟨Z1190,(R Z5267 u127 127),Z1190,Z1190⟩,⟨Z2160,(R Z5998 u104 104),Z2160,Z2160⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6684,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z331 72),Z4495,(R Z7438 u80 80),(R u72 Z331 72)⟩,⟨Z1395,(R (R Z5399 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6843,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),Z4716,(R Z7531 u104 104),(R u12 Z574 12)⟩,⟨Z1553,(R Z5597 u127 127),Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6350,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,Z7062,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5157 u103 103),(R Z7709 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5749 u127 127),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2748,Z6516,Z2748,Z2748⟩,⟨Z3718,Z7209,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4238,Z7366,(R u65 Z116 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5302 u127 127),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2204,Z6034,Z2204,Z2204⟩,⟨Z2965,Z6761,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z4550 u127 127),(R Z7459 u80 80),(R u65 Z441 65)⟩,⟨(R u12 Z1425 12),Z5449,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2360 109),Z6216,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3268 64),Z6875,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z618,Z5071,Z7559,Z618⟩,⟨(R Z1604 u127 127),Z5643,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2550 113),Z6410,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,Z7088,Z3546,Z3546⟩⟩,⟨⟨Z962,(R Z5182 u127 127),Z7761,Z962⟩,⟨Z1943,(R Z5817 u103 103),Z1943,Z1943⟩,⟨Z2778,Z6552,Z2778,Z2778⟩,⟨Z3793,Z7251,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7297 u80 80),(R u65 Z24 65)⟩,⟨Z1107,Z5217,Z7834,Z1107⟩,⟨Z1996,(R Z5859 u127 127),Z1996,Z1996⟩,⟨(R Z2835 u127 127),(R Z6610 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4296 u20 20) u84 84),(R Z7402 u80 80),(R u65 Z232 65)⟩,⟨Z1345,(R (R Z5352 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6082,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6787 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4636 u103 103),(R Z7493 u104 104),(R Z511 u76 76)⟩,⟨(R u93 Z1491 93),Z5517,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u64 Z2451 64),(R Z6294 u80 80),(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3351,(R Z6971 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z729,Z5098,(R Z7654 u88 88),Z729⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5696,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6454 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,Z7168,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4158 u103 103),Z7315,(R u1 Z41 1)⟩,⟨Z1146,Z5249,Z1146,Z1146⟩,⟨(R u109 Z2116 109),Z5974,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2851 64),Z6658,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z293,(R Z4368 u127 127),(R (R Z7424 u80 80) u88 88),Z293⟩,⟨Z1377,(R (R Z5385 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u109 Z2315 109),(R Z6140 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6824 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4679,Z7513,(R Z560 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z5565 u103 103) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),(R Z6321 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,Z7004,Z3451,Z3451⟩⟩,⟨⟨Z781,Z5132,Z7691,Z781⟩,⟨(R u100 Z1800 100),(R Z5730 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2682 49),(R Z6486 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3690,(R Z7193 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,Z4196,Z7344,Z88⟩,⟨Z1194,Z5283,Z1194,Z1194⟩,⟨Z2176,Z6004,Z2176,Z2176⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z343,Z4520,(R Z7442 u80 80),Z343⟩,⟨Z1407,(R (R Z5406 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u45 Z2332 45),Z6192,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3169 64),Z6851,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u12 Z578 12),(R Z4731 u127 127),(R Z7539 u104 104),(R u12 Z578 12)⟩,⟨(R u29 Z1564 29),Z5604,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6366,Z2522,Z2522⟩,⟨Z3496,(R Z7071 u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z906 u20 20),(R Z5165 u103 103),Z7718,(R Z906 u20 20)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z5795 u103 103) u127 127),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2755,Z6528,Z2755,Z2755⟩,⟨Z3733,(R Z7229 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4251 u127 127),(R Z7372 u104 104),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R Z5309 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,Z6050,Z2211,Z2211⟩,⟨Z2991,Z6768,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z471 12),(R Z4592 u103 103),(R (R Z7464 u80 80) u104 104),(R u12 Z471 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5460,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2364 109),Z6225,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3273 64),Z6921,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5077 u20 20) u84 84),Z7599,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u64 Z1624 64),(R Z5649 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2554 113),(R Z6418 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,Z7093,Z3566,Z3566⟩⟩,⟨⟨(R Z984 u84 84),(R Z5189 u127 127),Z7788,(R Z984 u84 84)⟩,⟨Z1957,(R Z5824 u103 103),Z1957,Z1957⟩,⟨Z2783,Z6560,Z2783,Z2783⟩,⟨Z3800,Z7262,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R Z7302 u80 80),(R u65 Z28 65)⟩,⟨Z1114,Z5224,Z7846,Z1114⟩,⟨Z2033,(R Z5868 u127 127),Z2033,Z2033⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6620 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z256,(R (R (R Z4310 u20 20) u84 84) u127 127),(R Z7406 u80 80),Z256⟩,⟨Z1352,(R (R (R Z5362 u20 20) u84 84) u127 127),Z1352,Z1352⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6090,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z3051 u127 127),(R Z6791 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4648 u103 103) u127 127),Z7497,(R u12 Z519 12)⟩,⟨(R u93 Z1495 93),Z5527,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2457,(R Z6309 u80 80),Z2457,Z2457⟩,⟨Z3359,(R Z6977 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z746,Z5109,(R (R Z7663 u88 88) u104 104),Z746⟩,⟨(R Z1734 u36 36),Z5703,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2613 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,Z7179,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R Z7324 u104 104),(R u1 Z45 1)⟩,⟨Z1155,Z5254,Z1155,Z1155⟩,⟨Z2144,(R Z5984 u88 88),Z2144,Z2144⟩,⟨(R u64 Z2855 64),Z6666,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z317,Z4406,(R (R Z7428 u80 80) u88 88),Z317⟩,⟨Z1384,(R (R (R Z5390 u20 20) u84 84) u103 103),Z1384,Z1384⟩,⟨(R u109 Z2319 109),Z6152,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6830,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z564,(R Z4691 u127 127),Z7517,Z564⟩,⟨(R u93 Z1529 93),(R Z5576 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),(R Z6330 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,(R Z7013 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z789 12),(R Z5137 u127 127),Z7698,(R u12 Z789 12)⟩,⟨(R u100 Z1848 100),Z5736,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2713 113),Z6498,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3696,(R Z7197 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4220,Z7348,(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),(R Z5290 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2183,Z6012,Z2183,Z2183⟩,⟨Z2942,(R Z6749 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4527,(R Z7447 u80 80),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1411,(R (R (R Z5411 u20 20) u84 84) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2336 45),Z6200,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),(R Z6858 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u12 Z582 12),Z5060,(R Z7543 u104 104),(R u12 Z582 12)⟩,⟨(R u29 Z1568 29),(R Z5624 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),Z6374,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,(R Z7078 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5171 u103 103) u127 127),Z7728,(R Z931 u84 84)⟩,⟨(R u45 Z1886 45),Z5802,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2764,(R Z6538 u104 104),Z2764,Z2764⟩,⟨Z3739,(R Z7234 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4258 u20 20) u84 84),Z7379,(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2220,Z6058,Z2220,Z2220⟩,⟨(R Z2996 u124 124),Z6774,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z478,Z4603,(R Z7470 u80 80),Z478⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5480 u127 127),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2384 45),Z6238,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z6935 u80 80),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z682,(R (R Z5083 u20 20) u84 84),Z7628,Z682⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5662 u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6426,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3574,(R Z7116 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5197 u20 20) u84 84),(R Z7804 u104 104),(R u29 Z1044 29)⟩,⟨Z1969,(R Z5833 u103 103),Z1969,Z1969⟩,⟨Z2787,Z6573,Z2787,Z2787⟩,⟨Z3818,(R Z7268 u104 104),Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30874 ok30874)
