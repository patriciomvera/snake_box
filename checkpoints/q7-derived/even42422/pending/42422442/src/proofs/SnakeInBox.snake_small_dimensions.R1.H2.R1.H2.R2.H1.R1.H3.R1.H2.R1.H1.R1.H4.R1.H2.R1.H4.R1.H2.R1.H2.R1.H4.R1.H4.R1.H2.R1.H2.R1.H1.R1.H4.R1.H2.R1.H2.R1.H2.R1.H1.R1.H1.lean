import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 891813885987192864) (lf 57349)) (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 1130534361642156102) (lf 17248821457) (lf 17248821457))) (node (node (lf 13355835527) (lf 3293509) (lf 8707908128071660404772) (lf 13355835527)) (node (lf 128104984289417) (lf 9371864802941729341456) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035945575395639430) (lf 9298023803242437673012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274569) (lf 792723703497785352) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046280383705464964) (lf 3342709) (lf 936857586492817464) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 8265105198911463276568) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 1130534357481406472) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007157) (lf 936849886958518284) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 13423370312) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772715033) (lf 117661166649416) (lf 31339772715033) (lf 31339772715033)) (node (lf 1745049) (lf 138005219033120) (lf 1745049) (lf 1745049)) (node (lf 2056427) (lf 140751448211476) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204359) (lf 3211553) (lf 1107994367903711264) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1144037463741677664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 9371909854331165917228) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1130537662458789992) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 3490127) (lf 1153022670817132582) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 756688303369289752) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 9298167919530025418806) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501035) (lf 1044931879700856840) (lf 8389501035) (lf 8389501035))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 8781541999571487998020) (lf 10035172900632860393480)) (node (lf 103916265447589) (lf 139649252048936) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1130494775464869902) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 828759097989333006) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 16913031292) (lf 14429642887) (lf 14429642887)) (node (lf 101717107875993) (lf 138553498501216) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827037) (lf 138000521805862) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902398014) (lf 828759098526203926) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 1108019656671526944) (lf 4630618117)) (node (lf 1035927981128999074) (lf 100065222246416) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 565315) (lf 900825483422728238) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 140754334695542) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 3490139) (lf 114361558761528) (lf 7379382255801213173892)) (node (lf 130304812884133) (lf 8264916047727113371672) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 9298167929425630068808) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 8781541966586139164680) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936845489248256136) (lf 1135014318145765392) (lf 1098992671576195142) (lf 936845489248256136)) (node (lf 65424767508519) (lf 13690830894) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 1130531059751780372) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 96766955618324) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598984) (lf 954870334661230632) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 499755) (lf 7822239234749645635624) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 138004279984232) (lf 8389369933) (lf 8389369933)) (node (lf 17249050849) (lf 8781713111068560949270) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 1098975077108449316) (lf 1006706695)) (node (lf 101716168335525) (lf 6641602564839673528336) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 963886874261880878) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 8707538817509052563464) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740152582149) (lf 3211625) (lf 140750777352262) (lf 24740152582149)) (node (lf 97318390276241) (lf 7379517368183718068248) (lf 97318390276241) (lf 97318390276241)) (node (lf 8707854109071898132676) (lf 138005084799003) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17047609578) (lf 1153002877862707212) (lf 17047609578) (lf 17047609578))) (node (node (lf 83418980840614172431630340) (lf 13087604776) (lf 140753327751276) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 11811422235) (lf 16577650839) (lf 16577650839)) (node (lf 2105589) (lf 140749300727828) (lf 2105589) (lf 2105589))) (node (node (lf 14966513807) (lf 1144008874291871788) (lf 14966513807) (lf 14966513807)) (node (lf 2056363) (lf 9371864816135868874792) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 1130538758749208632) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 882796790993436704) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286727) (lf 3522835) (lf 1071957873766367264) (lf 286727)) (node (lf 88255274414894044227608610) (lf 1008911880586788928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 8265006130714777223212) (lf 4228309039) (lf 4228309039)) (node (lf 827459) (lf 140754334302278) (lf 827459) (lf 827459))) (node (node (lf 1122313) (lf 3260743) (lf 1153052357497307172) (lf 1122313)) (node (lf 8560081976655523119240) (lf 94568200896536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259986953) (lf 8265096207105371308084) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257833) (lf 8560027915313891016712) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 3277175) (lf 1044949475108126776) (lf 1171471)) (node (lf 64325255864371) (lf 9371954879332323426328) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912656949392) (lf 1130481581190922252) (lf 114912656949392) (lf 114912656949392)) (node (lf 68727329300533) (lf 9076861010750892507148) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 84023517546404981246148614) (lf 14228414548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953443865) (lf 116561923440716) (lf 35737953443865) (lf 35737953443865)) (node (lf 1646745) (lf 1130504672546062372) (lf 1646745) (lf 1646745)) (node (lf 14020088513050675216444) (lf 1153052356423565332) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335435) (lf 3227941) (lf 130855843250208) (lf 1335435)) (node (lf 8412526040113556504708) (lf 6346364587667236257808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187618913452064) (lf 864790088797028398) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990819) (lf 1130537662727225452) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454791) (lf 3424597) (lf 1071971071664439334) (lf 92918464454791)) (node (lf 11068532865973856059428) (lf 7379454317788934766616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027399305) (lf 7896107289032050409536) (lf 14027399305) (lf 14027399305)) (node (lf 8389500973) (lf 7305739390291907379208) (lf 8389500973) (lf 8389500973))) (node (node (lf 97316511015053) (lf 3441023) (lf 1071971073677705284) (lf 97316511015053)) (node (lf 103915996881045) (lf 105564659515436) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200348022960848916) (lf 138002669092878) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826975260759) (lf 1107999867072856078) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 18143619768341) (lf 774711505823563816) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288703129) (lf 7379472340983537303592) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 138002669289510) (lf 1827019) (lf 1827019)) (node (lf 141304358887647) (lf 140749300744214) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 1384489) (lf 116557896908816) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 1008911876090232878) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 6789068426640514777096) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793767399556) (lf 3408225) (lf 1107986675215024184) (lf 7379454317793767399556)) (node (lf 8707655931444491223180) (lf 864774695634190360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323595) (lf 8265096220299510841420) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 1071971069651173384) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 13087473688) (lf 8781713137456840015942) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 16912449582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672326) (lf 1130537656821645332) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372058511608756486326) (lf 1062930883167911956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10268893333) (lf 1144021519011135528) (lf 10268893333) (lf 10268893333)) (node (lf 417835) (lf 9371765736944066543656) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 138005085290612) (lf 14832804045) (lf 14832804045)) (node (lf 1157564759124213952) (lf 747687700647411744) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 8560118002699601379364) (lf 1543626759)) (node (lf 97318121824393) (lf 810727101253926928) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 1144031961552699438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 747672307484590088) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 17181573296) (lf 81000834017446539126980612)) (node (lf 105564995944616) (lf 7379562404179991855128) (lf 105564995944616) (lf 105564995944616)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 24696963180) (lf 828739301008474124) (lf 24696963180) (lf 24696963180))) (node (node (lf 117110136283283) (lf 1335342) (lf 9076861061328427384936) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255893) (lf 101163324604448) (lf 15101255893) (lf 15101255893)) (node (lf 2105577) (lf 8560117993903508357140) (lf 2105577) (lf 2105577))) (node (node (lf 14899724430) (lf 139646432993326) (lf 14899724430) (lf 14899724430)) (node (lf 4362575917) (lf 9298167911833444024360) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 114362363183131) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 1071947978161569824) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3326229) (lf 1044942872669356064) (lf 548883)) (node (lf 99517413531813) (lf 954873083104755784) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581247) (lf 7822338316140471222316) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 138004682899566) (lf 1925349) (lf 1925349))) (node (node (lf 40133852209157) (lf 3457353) (lf 1107982276497424422) (lf 40133852209157)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 7379562420672666271798) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 6789149491433807593480) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 3187075) (lf 140751448506424) (lf 9731956875)) (node (lf 64325255864341) (lf 98967321215016) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 1130504670935449612) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 828740400520101902) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511056563710483300376) (lf 139651667968076) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761931) (lf 114360216150052) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 891795194289324054) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 1071984262045827104) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 7379382255796850196496) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197728433) (lf 1135006070465789998) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852597349) (lf 140753326931995) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 3424599) (lf 8781713119864653971494) (lf 110510650499205)) (node (lf 130304007577771) (lf 9297915701458217795608) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 8781478916191355863048) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559503) (lf 684626312694005776) (lf 8781695121958818873412) (lf 114910844559503)) (node (lf 9002857885867424759972) (lf 117659287601196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 140754333843470) (lf 14832804037) (lf 14832804037)) (node (lf 13798732086116386390102) (lf 1153052356020912142) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 31338296188951) (lf 810740302842593320) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416622745) (lf 900812289283047464) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 1130537658029604902) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 8707745990788493377558) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 1153012775078117412) (lf 10000375941)) (node (lf 31338833174537) (lf 139647641436176) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 1008916274136809518) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 8559955857719852957704) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3514795) (lf 1044942877501489220) (lf 9597722763)) (node (lf 61026049777679) (lf 1143997876691910680) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735087) (lf 8707908112678497615880) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 819738699561877528) (lf 1062977069367787624) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 109963242962996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248573974) (lf 138002669158422) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577896633) (lf 140747420729364) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094446217) (lf 900814494413422636) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 7527172394363048755240) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1130511270958104632) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 114360215437344) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 936857585150640164) (lf 4764917767)) (node (lf 101716705222821) (lf 1134986279256440848) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 7084369478396991160372) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 891787497707929608) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 3482023) (lf 1108015262517346412) (lf 112709673787531)) (node (lf 864788446778294416) (lf 9298023787849274884120) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 7449665551) (lf 1130494775062216712) (lf 7449665551) (lf 7449665551)) (node (lf 111830139851395719213236274) (lf 1107962482066194444) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 810731505810817156) (lf 12080144436) (lf 1153052362329145452) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 112163071557696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101255833) (lf 108856349032475) (lf 15101255833) (lf 15101255833)) (node (lf 1153056760913526968) (lf 936856484565254164) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 53330676293657) (lf 954862087988478004) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389107757) (lf 819749693805674540) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348640) (lf 1130534361507938372) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326217) (lf 108863462883360) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 114362497417248) (lf 1204357)) (node (lf 125906229469349) (lf 1135019267223158860) (lf 125906229469349) (lf 125906229469349)) (node (lf 2089151) (lf 9371864818334892130348) (lf 2089151) (lf 2089151)) (node (lf 1925351) (lf 17181573243) (lf 1925351) (lf 1925351))) (node (node (lf 40134926082057) (lf 3359055) (lf 8560118003799113007142) (lf 40134926082057)) (node (lf 7181033515) (lf 117657945423896) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 8265060179407863906358) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 828759097586679816) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3416479) (lf 9076861034940148318264) (lf 9346855575561)) (node (lf 101716973740197) (lf 116559507521576) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 1130531059214909452) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 140747018076174) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782161559) (lf 15033172035) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 139652204838996) (lf 12416639157) (lf 12416639157)) (node (lf 778267) (lf 1130534359360454692) (lf 778267) (lf 778267)) (node (lf 9335178535360133824700) (lf 140747554947094) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 1108015258624950304) (lf 2483101701)) (node (lf 100616656707719) (lf 92368640737296) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 918834384642424878) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1130538762373087342) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 3359067) (lf 1153055656166457382) (lf 110511187435657)) (node (lf 130304007577765) (lf 6715389545532692463640) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 9298167925027583557696) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 8781532959386884407304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114910844559497) (lf 900827137522073616) (lf 1153052359644790852) (lf 114910844559497)) (node (lf 9002857885867424645268) (lf 12080021550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 1130504671472320532) (lf 16443416725) (lf 16443416725)) (node (lf 16577880247) (lf 8707538824106122330132) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 900812289283219496) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 7379508369780556333096) (lf 12416524441) (lf 12416524441)) (node (lf 6510321741) (lf 138001058758712) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002305) (lf 1044949472826425366) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221666949) (lf 3473719) (lf 114361021792292) (lf 13221666949)) (node (lf 57728185999397) (lf 7822176171160722800656) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 963882476215304238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1153002877594271752) (lf 7449944167) (lf 7449944167))) (node (node (lf 909820592747806859) (lf 3260771) (lf 1044943977013116998) (lf 909820592747806859)) (node (lf 11142328850567594852366) (lf 7527082313574408159256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323533) (lf 9372081019704308629600) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 9076861008551869251592) (lf 8523735087) (lf 8523735087))) (node (node (lf 29138736029715) (lf 1134990677302861848) (lf 140753059315816) (lf 29138736029715)) (node (lf 105015777091751) (lf 123157382692916) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038151) (lf 140747555692566) (lf 14967038151) (lf 14967038151)) (node (lf 2023657) (lf 792724803814735892) (lf 2023657) (lf 2023657))) (node (node (lf 828746454143238280) (lf 963864889196724268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 9298059825442386935848) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 1130531062167699512) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 1107975676205760544) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1071971071530221604) (lf 11208302727)) (node (lf 128105521160357) (lf 9297969740255699828752) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789314) (lf 9297978767246163886132) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781927) (lf 1098953083653980168) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3195253) (lf 7305793459875714990136) (lf 112711552868493)) (node (lf 12282405043) (lf 7896125281440327368728) (lf 12282405043) (lf 12282405043)) (node (lf 1504262754990112782) (lf 1130512367248523272) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16577880275) (lf 6789149493632830849036) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087049461892) (lf 12886237248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813353) (lf 138551351017536) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843413) (lf 138004547862560) (lf 1843413) (lf 1843413)) (node (lf 1007731) (lf 1044949472692207636) (lf 1007731) (lf 1007731))) (node (node (lf 303139) (lf 878307492667850806) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 1144008871808188460) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 114362497417243) (lf 15101321425) (lf 15101321425)) (node (lf 3244301) (lf 130853695766560) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3457297) (lf 114361557778464) (lf 90117)) (node (lf 1466531) (lf 954868685058244672) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 8264961094718503436332) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 1130537660177088582) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11208417415) (lf 3342661) (lf 1153049058962374692) (lf 11208417415)) (node (lf 128105521160329) (lf 9298113855443775946768) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 8265042163909842763828) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 6789140484234552836104) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401546) (lf 3162487) (lf 8560181064089500958776) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 9298122867041077215256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556881) (lf 1130537656016338952) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727329415253) (lf 1062963870664851468) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832446984211) (lf 13691543628) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953542185) (lf 123158724870216) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843401) (lf 17181925408) (lf 1843401) (lf 1843401)) (node (lf 2072701) (lf 8781713109969049321492) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335431) (lf 3244321) (lf 140750776483872) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1144052856904466556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779568160) (lf 9298167914032467279916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 1130538761970434152) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869320014209030) (lf 3539279) (lf 936857585284857894) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 6641584554839210524696) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 9371954895824997842998) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478797) (lf 1071953477465128968) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1224996691971784716) (lf 3359103) (lf 1153030369411907652) (lf 1224996691971784716)) (node (lf 103916265447573) (lf 11543101484) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 138000521609230) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 1071953477867782158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429905047) (lf 17046986878) (lf 14429905047) (lf 14429905047)) (node (lf 12416639145) (lf 139653010145376) (lf 12416639145) (lf 12416639145)) (node (lf 1810635) (lf 1130504672680280102) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 1044931880640380950) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 140753863868448) (lf 2483200005)) (node (lf 1035920284480454790) (lf 105562780467216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 581699) (lf 918839882200645678) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 5534689829625983565832) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454313395251101828) (lf 3539291) (lf 1044936280431722552) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 9297933715856727310360) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 9371954905720602493000) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413930401964) (lf 1153030365385375752) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 936845489248239752) (lf 1143993478645571600) (lf 140751448621126) (lf 936845489248239752)) (node (lf 65424767508503) (lf 14227767342) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 1130533258775068692) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 828743699054985236) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345582600) (lf 963862690173468712) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516147) (lf 7896026211044618059816) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 138004548419692) (lf 15101305045) (lf 15101305045)) (node (lf 17249050817) (lf 9076861016248450646038) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 140749300858916) (lf 1543577607)) (node (lf 92919941079177) (lf 7084324422609508073488) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 1008922871206674478) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798663) (lf 8781325793804024987656) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217707533) (lf 3260777) (lf 127557308907624) (lf 42334217707533)) (node (lf 106114751766673) (lf 7527091320773662916632) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117504253868195217548) (lf 138005219033115) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17047609574) (lf 738667307118886924) (lf 17047609574) (lf 17047609574))) (node (node (lf 10182981059645284720644) (lf 11544059948) (lf 1108016364176457838) (lf 10182981059645284720644)) (node (lf 135801968418967) (lf 112162400469046) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 11812167712) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248985273) (lf 7231952420594004721684) (lf 17248985273) (lf 17248985273))) (node (node (lf 12751913102) (lf 98966985670702) (lf 12751913102) (lf 12751913102)) (node (lf 1126004373065187498) (lf 8265096200508301541416) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843423) (lf 140754334187576) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 891803990382395424) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 1107986671322202144) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 138004280246376) (lf 942183) (lf 942183))) (node (node (lf 13745036271623) (lf 3293511) (lf 828759099599945766) (lf 13745036271623)) (node (lf 8560118005452542083208) (lf 10200924184) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 8265105214304626065460) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 8707601867903835865096) (lf 15638241449) (lf 15638241449))) (node (node (lf 3154255887) (lf 3309943) (lf 1062963873617641528) (lf 3154255887)) (node (lf 64324987412517) (lf 9372080980121890029592) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734800) (lf 1130484879725854732) (lf 123159329734800) (lf 123159329734800)) (node (lf 68727329169461) (lf 1153051256375050252) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777044238889312262) (lf 14227767363) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11511056563710617616424) (lf 117661435084876) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1008923978503880856) (lf 1130511269615927332) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 14020088513050138345532) (lf 1153055654958497812) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597579) (lf 3260709) (lf 134154378182688) (lf 1597579)) (node (lf 1368103) (lf 684626311284719632) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 900818886352863278) (lf 106115691389105) (lf 106115691389105)) (node (lf 8929278100447367282850) (lf 1108015258624950299) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001325703) (lf 3539285) (lf 140751448358950) (lf 92919001325703)) (node (lf 11068532865973856059404) (lf 7822176175558769311768) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 8265042170506912530496) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 936849886690082824) (lf 7315497005) (lf 7315497005))) (node (node (lf 114908697059469) (lf 3473791) (lf 1098992671441977412) (lf 114908697059469)) (node (lf 134702859460773) (lf 109962706092076) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 1130531059349127182) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 65428660084791) (lf 1153049057485979662) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 13745439023113) (lf 878296496611885096) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 8264916056523206393896) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 1130531060959739942) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 936849887629606934) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 936839992964333604) (lf 10000343173)) (node (lf 31338833174565) (lf 117657408552976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 1144019866924613678) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 7231790284410349322248) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3440993) (lf 140749837828152) (lf 1138699)) (node (lf 8707709976289488486540) (lf 918817891967942680) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 9298113888429124780108) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735147) (lf 1098992667415445512) (lf 8523735147) (lf 8523735147))) (node (node (lf 10134659219) (lf 756694357796782104) (lf 9076861042636729712710) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 17046683694) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12617996332616565440534) (lf 1130538756333289492) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249001717) (lf 1071938082556870676) (lf 17249001717) (lf 17249001717))) (node (node (lf 101715094462601) (lf 94568939110444) (lf 101715094462601) (lf 101715094462601)) (node (lf 352283) (lf 7379562412976084877352) (lf 352283) (lf 352283)) (node (lf 16980353237) (lf 138005219508342) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 96768029392928) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 8707691955289546227748) (lf 2617368583)) (node (lf 128104984289447) (lf 819734300642885648) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 1135030259721961518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 96766150311944) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270329483274) (lf 3375473) (lf 1071984266475061352) (lf 9887797121270329483274)) (node (lf 97318323159184) (lf 7527136356769936703512) (lf 97318323159184) (lf 97318323159184)) (node (lf 8707854109071898083468) (lf 1130485978969063432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 24696963176) (lf 114358604791820) (lf 24696963176) (lf 24696963176))) (node (node (lf 99516071190661) (lf 548910) (lf 1153051262549065832) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150857) (lf 138001057775648) (lf 14430150857) (lf 14430150857)) (node (lf 17248886969) (lf 8707691946493453205524) (lf 17248886969) (lf 17248886969))) (node (node (lf 122058542596238) (lf 139651063988270) (lf 122058542596238) (lf 122058542596238)) (node (lf 8389140541) (lf 9371954888128416448552) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 138002669535300) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1107976775717404704) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 1062957271447273504) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 1135017068199903304) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 7896125292435443646508) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 138005085552756) (lf 1990885) (lf 1990885))) (node (node (lf 22541666230281) (lf 3391821) (lf 140749300875302) (lf 22541666230281)) (node (lf 3154485291) (lf 109961363914776) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 8265006136212335362102) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 8560036922513145774088) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 3219847) (lf 8707908139066776682552) (lf 9731956871)) (node (lf 64324987297813) (lf 105564391079976) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718232147) (lf 1130511268005314572) (lf 7718232147) (lf 7718232147)) (node (lf 13724936101521842143284) (lf 891790796242812942) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10268893319) (lf 14362894422) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719541) (lf 117661971955796) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 138002669273124) (lf 761883) (lf 761883)) (node (lf 9445872513900345131196) (lf 114359275880470) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1108013059601661984) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 7526956208386795044880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197695665) (lf 1144013269854748718) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 140753327054956) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325701) (lf 3473751) (lf 9076861025044543668262) (lf 92919001325701)) (node (lf 130303739125925) (lf 9371702677753190219800) (lf 130303739125925) (lf 130303739125925)) (node (lf 630859) (lf 9298077853035035983936) (lf 630859) (lf 630859)) (node (lf 130307900154029) (lf 1153022668803866632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316510998665) (lf 10939924496) (lf 1153049061109858372) (lf 97316510998665)) (node (lf 9002857885867424759956) (lf 123156845821996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482325) (lf 1130493676355878932) (lf 16443482325) (lf 16443482325)) (node (lf 13798732086116386390070) (lf 675621310113693716) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 31337759301641) (lf 819747502097350696) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288604825) (lf 1008898681950552104) (lf 106115288604825) (lf 106115288604825)) (node (lf 1126021967398977738) (lf 1130538757541249062) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9408965512754617893054) (lf 8781532967083465801750) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 828759099465728036) (lf 11074117765)) (node (lf 57728185999399) (lf 756683905322778640) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 1135017065582231598) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 8707529810309797806088) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3539297) (lf 1071964475265761348) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 6715425574329711493144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510062301381) (lf 9372081013107238862932) (lf 121510062301381) (lf 121510062301381)) (node (lf 909359) (lf 8781695088973470040072) (lf 909359) (lf 909359))) (node (node (lf 14161207443) (lf 900809545872900120) (lf 1071984268622545000) (lf 14161207443)) (node (lf 101717107957927) (lf 112162266251316) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 1130531059885998102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001705) (lf 792723704303091732) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268876937) (lf 900827139401121836) (lf 10268876937) (lf 10268876937)) (node (lf 1548459) (lf 7822320299542938452008) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 891813885987192859) (lf 6510338135) (lf 6510338135)) (node (lf 3260675) (lf 1044925280483049504) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 8560181053094384680996) (lf 4765048839)) (node (lf 97318121808009) (lf 1143993478645399568) (lf 97318121808009) (lf 97318121808009)) (node (lf 5839069255) (lf 7822239241346715402292) (lf 5839069255) (lf 5839069255)) (node (lf 16040911047) (lf 114358336356360) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 3506545) (lf 140753327489132) (lf 112711552835723)) (node (lf 1466419) (lf 9371810764144247308312) (lf 1466419) (lf 1466419)) (node (lf 1504262754990112838) (lf 138000521560072) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16577896691) (lf 140746883858444) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 12215148598) (lf 9076897092324469669996) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761481) (lf 138001997414432) (lf 1761481) (lf 1761481)) (node (lf 2056315) (lf 8781532965983954173972) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293649) (lf 954870335466537012) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953559221) (lf 918828887084220460) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348640) (lf 1130537660042870852) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391755) (lf 13960085536) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1044943972181000224) (lf 1335429)) (node (lf 125905424130181) (lf 1135019269370642508) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 8265096202707324796972) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 17181925584) (lf 1990887) (lf 1990887))) (node (node (lf 79790579942186610048679940) (lf 3408207) (lf 8707691956389057855526) (lf 79790579942186610048679940)) (node (lf 11611234443) (lf 123155503644696) (lf 11611234443) (lf 11611234443)) (node (lf 13490512009) (lf 9371864823832450269238) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 882802293115224072) (lf 16040943787) (lf 16040943787))) (node (node (lf 18143082831885) (lf 3441021) (lf 1153051259327840312) (lf 18143082831885)) (node (lf 101716973740181) (lf 117659019165736) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 140754333827084) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 792723703900438542) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 123159664394326) (lf 106115288719529) (lf 106115288719529)) (node (lf 680011) (lf 1130537657895387172) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 792723704437309462) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 140753326932000) (lf 4630585349)) (node (lf 127005875314855) (lf 94567664025616) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151792) (lf 963870381587218478) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 140753461166107) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 3391835) (lf 1153056755678101542) (lf 110512261177481)) (node (lf 103915728511117) (lf 7084324427007554584600) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772246155) (lf 9371954901322555981888) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 1153029265873731592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 792713258540826760) (lf 918841536031588368) (lf 1044949476047650886) (lf 792713258540826760)) (node (lf 1499191) (lf 12214255662) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1130511268542185492) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1153003977911222292) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338296188937) (lf 900827139132686376) (lf 31338296188937) (lf 31338296188937)) (node (lf 7084382990303170461848) (lf 8264952085320225423400) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8389402717) (lf 138001864065092) (lf 8389402717) (lf 8389402717)) (node (lf 17249067233) (lf 1062963871335940118) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 1044931881579905060) (lf 13221798021)) (node (lf 57727112224777) (lf 9297915697060171284496) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 1008918473160097838) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 675614713043927048) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3309923) (lf 1071965574777389126) (lf 1155085)) (node (lf 11142328850567594819598) (lf 8264952076524132401176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 137997836312584) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663206) (lf 1153051256106614792) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801155093) (lf 1134996726496591896) (lf 1071986467645800556) (lf 46732801155093)) (node (lf 101717107859607) (lf 138550545711156) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 140754333909014) (lf 14967038103) (lf 14967038103)) (node (lf 16577798329) (lf 828759098391986196) (lf 16577798329) (lf 16577798329))) (node (node (lf 221203) (lf 1008900885470511148) (lf 221203) (lf 221203)) (node (lf 2056383) (lf 9371846801737359360040) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 1130533261190987832) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 140748494503968) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 1098992669294493732) (lf 13355786375)) (node (lf 128104447385737) (lf 9371756716550672252944) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 9371765743541136310324) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503777959) (lf 1107960283042938888) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3228021) (lf 936856486981173304) (lf 112711552835717)) (node (lf 12148170899) (lf 9298077831044803428376) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754990080014) (lf 138002669043720) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16577880243) (lf 1153012773467504652) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813060) (lf 12885450816) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772813337) (lf 139650862661696) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101239449) (lf 130849265942555) (lf 15101239449) (lf 15101239449)) (node (lf 2072827) (lf 1062963871201722388) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 7084360466799689891884) (lf 16980091061) (lf 16980091061)) (node (lf 17248821471) (lf 138002669551686) (lf 17248821471) (lf 17248821471)) (node (lf 3260685) (lf 134152230699040) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 1044936275599491104) (lf 155653)) (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 9371765739143089799212) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 1130538759688732742) (lf 843877) (lf 843877))) (node (node (lf 13355901063) (lf 3162439) (lf 9076861023945032040484) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 9372080975723843518480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259987013) (lf 9371846808334429126708) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 7305649318299359805448) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918828891447050372) (lf 3211639) (lf 8781541992974418231352) (lf 918828891447050372)) (node (lf 1482805) (lf 9371909843336049639448) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1130538755527983112) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329415221) (lf 1098992667683880972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256632912558071889926) (lf 13690830915) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35737953542169) (lf 138551887888456) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101141145) (lf 1130494776941264932) (lf 15101141145) (lf 15101141145)) (node (lf 14020088513050675347548) (lf 9076861015148939018260) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597575) (lf 3178789) (lf 127557308317728) (lf 1597575)) (node (lf 8412490009117514285188) (lf 83572547584016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702560) (lf 9371954890327439704108) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925283) (lf 140754334580840) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869320014209028) (lf 3375445) (lf 1153030367398641702) (lf 79791760605869320014209028)) (node (lf 33538124849165) (lf 6715371531134182948888) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490495625) (lf 9372080996614564446262) (lf 13490495625) (lf 13490495625)) (node (lf 8389501029) (lf 140749300629512) (lf 8389501029) (lf 8389501029))) (node (node (lf 1224996691971784712) (lf 3383707) (lf 1044949475913433156) (lf 1224996691971784712)) (node (lf 101716973625493) (lf 98967589650476) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1130504671069667342) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 140749300678670) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7896026202252887867526) (lf 17046683715) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 139654889193596) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 1071953478404653078) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 140753998102560) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 109960827043856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 954868679756480558) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 666607513789169672) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 1071957878195994680) (lf 7379454317793297612932)) (node (lf 6936768500368374268044) (lf 810731499300438040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285601153036) (lf 9372081006510169096264) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298226494919463764140) (lf 1044949471886901256) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 10939990040) (lf 8781695123058330501190) (lf 1204243)) (node (lf 65424633258023) (lf 14362001454) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641372183) (lf 1071938082556829716) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310421687) (lf 114359141662740) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84122774184073) (lf 1134999476013858856) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 8264961092519480180776) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 130853695766555) (lf 15101305037) (lf 15101305037)) (node (lf 141304224555201) (lf 1153051257046138902) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 7305739405685070168100) (lf 2617319431)) (node (lf 128104447402149) (lf 7527046280379342618640) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840311429) (lf 1144030862041055278) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798631) (lf 1153003977105915912) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887652990688889487364) (lf 3309929) (lf 129756332163180) (lf 9887652990688889487364)) (node (lf 106114751733905) (lf 8264961083723387158552) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707800064226900869260) (lf 1130480481410842632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976937) (lf 747674506507845644) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190675) (lf 11543273516) (lf 140753461969006) (lf 99516071190675)) (node (lf 105015642742935) (lf 116560447045686) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 16845766688) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007273) (lf 7305739396888977145876) (lf 2007273) (lf 2007273))) (node (node (lf 14899396750) (lf 105564055535662) (lf 14899396750) (lf 14899396750)) (node (lf 1548349) (lf 9298113868637915480104) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 891820483057057819) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 114360349671456) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 891820483057057824) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1144021520621748288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 9298059827641410191404) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 138004548681836) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 22541129293831) (lf 3342663) (lf 1044931881714122790) (lf 22541129293831)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1477220814650114056) (lf 9298167918430513791028) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638012073) (lf 1153011673687425032) (lf 15638012073) (lf 15638012073))) (node (node (lf 3154239499) (lf 3342711) (lf 1071971072872398904) (lf 3154239499)) (node (lf 31339638464533) (lf 94569274638376) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329702032) (lf 1130494775330652172) (lf 123159329702032) (lf 123159329702032)) (node (lf 13724936101522781798452) (lf 9076870017950147264524) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893331) (lf 14228676692) (lf 10268893331) (lf 10268893331)) (node (lf 11511025036863824265240) (lf 123158993305676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778333) (lf 1130512369127571492) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 747680004065984534) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3309861) (lf 135253889826848) (lf 1335443)) (node (lf 30239724216359) (lf 6641512492847125954576) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197744817) (lf 918833285130780718) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 1108015258960576620) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 3359063) (lf 8707908129171172032550) (lf 84122371432581)) (node (lf 97318390292645) (lf 7895963151853741735960) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012041) (lf 9371846814931498893376) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 8560117987306438590472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015049) (lf 3506559) (lf 140751448604740) (lf 97316511015049)) (node (lf 134702322458773) (lf 112161729380396) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 1130533258372415502) (lf 14295916741) (lf 14295916741)) (node (lf 69826975031351) (lf 9076861011850404134926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301653) (lf 92369915854888) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973658265) (lf 9297933724652820332584) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 1130533259983028262) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106334) (lf 8781478923887937257494) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 918844280247222318) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 7305577260705321746440) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3473761) (lf 891820490170613828) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1008889885857529880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 9298167931624653324364) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 1107999866670202888) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 774708756306296856) (lf 1153051260267364422) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 100067638165556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 140754333892628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577896681) (lf 1098959680723746836) (lf 16577896681) (lf 16577896681))) (node (node (lf 10268893321) (lf 810742501865848876) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558540946620442) (lf 8265006128515753967656) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 17181311003) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 828752495148040224) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 1153022670682914852) (lf 4764852231)) (node (lf 101716168335497) (lf 864770297587679248) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 1144037459110920238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 828737101985218568) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270329483268) (lf 3408241) (lf 140753059053672) (lf 9887797121270329483268)) (node (lf 105564995944592) (lf 7896071238244798824472) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449698375) (lf 137997836353544) (lf 7449698375) (lf 7449698375)) (node (lf 1990771) (lf 1062926485121400844) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235077) (lf 1597486) (lf 1153052362060709992) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761493) (lf 107756703186971) (lf 1761493) (lf 1761493)) (node (lf 2105529) (lf 8781478922788425629716) (lf 2105529) (lf 2105529))) (node (node (lf 35736342700049) (lf 819754092724666420) (lf 35736342700049) (lf 35736342700049)) (node (lf 4094074925) (lf 9372080988917983051816) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818524) (lf 1130531062973005892) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227913) (lf 140748628738080) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3211543) (lf 1107993268392067104) (lf 1106053)) (node (lf 125905692598437) (lf 1135017070347386952) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564855) (lf 8265060173910305767468) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 138005219770486) (lf 1876163) (lf 1876163))) (node (node (lf 40133852274697) (lf 3457357) (lf 7231952430489609371686) (lf 40133852274697)) (node (lf 7181017131) (lf 112160387203096) (lf 7181017131) (lf 7181017131)) (node (lf 14027399367) (lf 7896107283534492270646) (lf 14027399367) (lf 14027399367)) (node (lf 15906726091) (lf 8707610875103090622472) (lf 15906726091) (lf 15906726091))) (node (node (lf 79174434898054) (lf 3375485) (lf 1153049060304551992) (lf 79174434898054)) (node (lf 93091568025198314593337380) (lf 109962437656616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 1130512367516958732) (lf 14430150867) (lf 14430150867)) (node (lf 16980549875) (lf 1062927584633028622) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282175639) (lf 15033172003) (lf 12282175639) (lf 12282175639)) (node (lf 101717107974313) (lf 123159530176596) (lf 101717107974313) (lf 101717107974313)) (node (lf 778323) (lf 1130531060825522212) (lf 778323) (lf 778323)) (node (lf 9445872513900345000124) (lf 1062931982679539734) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3260711) (lf 140753058463776) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 9297843639466133225488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 869299194305118384) (lf 864791188308672558) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 140754334613612) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111941) (lf 3490135) (lf 1153051258119880742) (lf 110512261111941)) (node (lf 103915728511141) (lf 774702701878804504) (lf 103915728511141) (lf 103915728511141)) (node (lf 614411) (lf 9298113881832055013440) (lf 614411) (lf 614411)) (node (lf 139104127590605) (lf 936856483759947784) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697043081) (lf 13087408144) (lf 9076861041537218084932) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 138550008840236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 1130494775867523092) (lf 16443416773) (lf 16443416773)) (node (lf 13798700558169410289718) (lf 6789077440436839301140) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 18143619751945) (lf 864783498371137576) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526441) (lf 6715425583125804515368) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 140754334040102) (lf 1810525) (lf 1810525)) (node (lf 17249067261) (lf 936857584211116054) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 882802294994272292) (lf 13221601413)) (node (lf 57727112241161) (lf 6641584550441164013584) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 1144024264971190318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 8781316786604770230280) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3162467) (lf 140750643134532) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 7084360455804573614104) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323589) (lf 9371954913417183887446) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735147) (lf 1153049057083326472) (lf 8523735147) (lf 8523735147))) (node (node (lf 945853788350218387) (lf 918817891968114712) (lf 1099005866386817128) (lf 945853788350218387)) (node (lf 101717107957911) (lf 116560312827956) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134471) (lf 1130534358420930582) (lf 14430134471) (lf 14430134471)) (node (lf 2105591) (lf 936838892378947604) (lf 2105591) (lf 2105591))) (node (node (lf 12416393365) (lf 918828892922937388) (lf 12416393365) (lf 12416393365)) (node (lf 2056381) (lf 7896107275837910876200) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 1130512370469748792) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 1071946878649925664) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 1044949473765949476) (lf 9597689991)) (node (lf 128104984289445) (lf 7084360451406527102992) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217821732469624815622) (lf 7896026217641687826484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1044909887320227848) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 3424627) (lf 1108016362028974190) (lf 95117487743109)) (node (lf 3691421747) (lf 7822320290746845429784) (lf 3691421747) (lf 3691421747)) (node (lf 1504253957554880526) (lf 1130504670667014152) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 16443662547) (lf 792723703766220812) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087250813074) (lf 12214362166) (lf 1153056760375722092) (lf 954862087250813074)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (node (lf 1761433) (lf 16846028832) (lf 1761433) (lf 1761433)) (node (lf 1024123) (lf 936857584076898324) (lf 1024123) (lf 1024123))) (node (node (lf 1297071879269580816) (lf 1135006073083625524) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12953559213) (lf 1008900880973807660) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818464) (lf 1130538759554515012) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178765) (lf 127555160834080) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1062958370958917664) (lf 1597573)) (node (lf 99517413499013) (lf 1144031961552699459) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356228129) (lf 9371900847131911159852) (lf 35738356228129) (lf 35738356228129)) (node (lf 1892547) (lf 1130533264412213352) (lf 1892547) (lf 1892547))) (node (node (lf 79791760533807327459983364) (lf 3440975) (lf 8781478932684030279718) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 138548666662936) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 8265096208204882935862) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 891809492369981448) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 18143082831881) (lf 3473789) (lf 1153052358839484472) (lf 18143082831881)) (node (lf 99517816152213) (lf 123156577386536) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 1130484879860072462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549813) (lf 936838891976294414) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 16912769148) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719513) (lf 138552827412566) (lf 106115288719513) (lf 106115288719513)) (node (lf 614427) (lf 1130538757407031332) (lf 614427) (lf 614427)) (node (lf 14093884496544902529118) (lf 936838892513165334) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 1108016358136594464) (lf 1409392645)) (node (lf 127004935774343) (lf 9664053264) (lf 127004935774343) (lf 127004935774343)) (node (lf 1153027620231119024) (lf 1008906378532012078) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 140754334629998) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261243017) (lf 3440987) (lf 882806693846089784) (lf 110512261243017)) (node (lf 130304812916909) (lf 7527046284777389129752) (lf 130304812916909) (lf 130304812916909)) (node (lf 1053954476615417994) (lf 8265060189303468556360) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 936857583271591944) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 936828446616682632) (lf 954852740864573456) (lf 1062963874557165638) (lf 936828446616682632)) (node (lf 31339772796967) (lf 12885426222) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1130512368053829652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783959) (lf 738671705165398036) (lf 17114783959) (lf 17114783959))) (node (node (lf 10330320810210796666888) (lf 918841537642201128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516157) (lf 7084369471799921393704) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 138001998282822) (lf 6241820749) (lf 6241820749)) (node (lf 17249067201) (lf 1071971070590697494) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7231862348606289805445) (lf 3178809) (lf 1062946280089419812) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 9371702673355143708688) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 1135019264605519918) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 6789077433839769534472) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740152582155) (lf 3342691) (lf 1098987172541661254) (lf 24740152582155)) (node (lf 91277957943849737030778894) (lf 9297969744653746339864) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 137998641618964) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017663206) (lf 1153052355618258952) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10182836929063844724740) (lf 1143997876692082712) (lf 1099008065410072684) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 139650057355316) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650887) (lf 137999715434528) (lf 16577650887) (lf 16577650887)) (node (lf 2023609) (lf 891809493175287828) (lf 2023609) (lf 2023609))) (node (node (lf 221195) (lf 1135001675037114412) (lf 221195) (lf 221195)) (node (lf 1466539) (lf 7822338313941447966760) (lf 1466539) (lf 1466539)) (node (lf 1040479) (lf 1130534360702631992) (lf 1040479) (lf 1040479)) (node (lf 3416479) (lf 96768163627040) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 1107999868549251108) (lf 10134610055)) (node (lf 101716705222793) (lf 7379517363785671557136) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035937878814244998) (lf 7822284277342989189172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 140746615422984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774698310208405636) (lf 3277173) (lf 8560172056890246201400) (lf 774698310208405636)) (node (lf 16308936883) (lf 9371864807339775852568) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879004368910) (lf 1130531058946473992) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16309182643) (lf 114361021595660) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 112163608428616) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745097) (lf 138004682096672) (lf 1745097) (lf 1745097)) (node (lf 2089211) (lf 1071971070456479764) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 1144014369366499382) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 1130531063107223622) (lf 15101305041) (lf 15101305041)) (node (lf 3293453) (lf 135251742343200) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3522833) (lf 1062950674377408544) (lf 155655)) (node (lf 29140078370853) (lf 963877535526600768) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 7527136367765052981292) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 140750776483867) (lf 942181) (lf 942181))) (node (node (lf 13356032135) (lf 3211591) (lf 1153051257985663012) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 92369177608216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 936838891573641224) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891648401540) (lf 3252619) (lf 1153030368606601272) (lf 918828891648401540)) (node (lf 31339638579237) (lf 9298167903037351002136) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734856) (lf 140754333794312) (lf 123159329734856) (lf 123159329734856)) (node (lf 64329148440629) (lf 140751448145932) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10256777044238889312274) (lf 13691805772) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 31339638497305) (lf 139651399532616) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843353) (lf 138000521789476) (lf 1843353) (lf 1843353)) (node (lf 14020088513050675347516) (lf 1153051256911921172) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1204363) (lf 3195173) (lf 129756331606048) (lf 1204363)) (node (lf 8412526037914533249156) (lf 6198790635077291409424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047669792) (lf 9372080991117006307372) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990851) (lf 1130534364192292972) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 3391829) (lf 1062963872409681958) (lf 84122371432583)) (node (lf 59926403915789) (lf 7084306412609045069848) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077641) (lf 7822320312737077985344) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 7231952413996934955016) (lf 8389501005) (lf 8389501005))) (node (node (lf 79724190736521) (lf 3408255) (lf 1062963874422947908) (lf 79724190736521)) (node (lf 134702591025317) (lf 100067101294636) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 1130511268139532302) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 8781478919489890746382) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (node (lf 106115288703145) (lf 7084324435803647606824) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 1107982275423682582) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 792724804888477732) (lf 4630814725)) (node (lf 1035927981061849222) (lf 112159850332176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 680003) (lf 963875879145439278) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 6051198663690790535176) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399558) (lf 3375457) (lf 1098979475960266808) (lf 7379454317793767399558)) (node (lf 8707709976289488486564) (lf 819738698689396760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 7896161338824648720460) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 1062963870396416008) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1543675923) (lf 10201096216) (lf 1153049061244076102) (lf 1543675923)) (node (lf 65424633159703) (lf 15033172014) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1130534358286712852) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 1044916484389994516) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101715094462613) (lf 1135014319756378152) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 9297978760649094119464) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 138004682637422) (lf 16980386013) (lf 16980386013)) (node (lf 17248821441) (lf 1153052356557783062) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 936849888569131044) (lf 4764803079)) (node (lf 101716705222823) (lf 9371720687753653223440) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172896167502018) (lf 1008923970718318638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 738665108095631368) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797105876965343236) (lf 3342697) (lf 130855843790958) (lf 9887797105876965343236)) (node (lf 864788446778294416) (lf 9297978751853001097240) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707854109071898132620) (lf 1130481580922486792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522370664) (lf 96766418747404) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 117108257235091) (lf 13087637548) (lf 8781713156148537688168) (lf 117108257235091)) (node (lf 135801968320663) (lf 117659958689846) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 101158828113947) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007225) (lf 936849887495389204) (lf 2007225) (lf 2007225))) (node (node (lf 14899724438) (lf 123158389325870) (lf 14899724438) (lf 14899724438)) (node (lf 4362575925) (lf 8265105207707556298792) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 1130512371275055172) (lf 1827031) (lf 1827031)) (node (lf 3383707) (lf 1044926379994693664) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 114362363183136) (lf 548875)) (node (lf 88255274414894044026257412) (lf 918844288233209928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 9371846803936382615596) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 130855843250203) (lf 1892581) (lf 1892581))) (node (node (lf 40133315338247) (lf 3375433) (lf 1071953479478394918) (lf 40133315338247)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614661) (lf 9371954894725486215220) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 792724803009429512) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 1098992670636671032) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 11274666024) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229187940496) (lf 138000521592844) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724936101522781667380) (lf 1153052355886694412) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 100615582834835) (lf 14362632278) (lf 100615582834835) (lf 100615582834835)) (node (lf 11511056563710617518104) (lf 138552156323916) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 761939) (lf 114360215437339) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 828744798566613014) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3326245) (lf 17181573152) (lf 1597587)) (node (lf 30239724199943) (lf 6715299469142098378768) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115557171377) (lf 1008905279020367918) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726437) (lf 1130538762238869612) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454789) (lf 3408215) (lf 1153049059096592422) (lf 92918464454789)) (node (lf 97318390292621) (lf 8264898033328603856920) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 7896125303430559924288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 8707691939896383438856) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114908697059465) (lf 3539327) (lf 8707908145663846449220) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 116559775957036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416787) (lf 1130534357884059662) (lf 16443416787) (lf 16443416787)) (node (lf 65427854778423) (lf 1153051256509267982) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 18143619768329) (lf 107213658374184) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622761) (lf 819747494782418984) (lf 12416622761) (lf 12416622761)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 936856484699471894) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 8707610890496253411364) (lf 13221568645)) (node (lf 57727112241189) (lf 138548129792016) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 954873077803057198) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 936830095480487944) (lf 15906676901) (lf 15906676901))) (node (node (lf 80396297311661228071944203) (lf 3490145) (lf 114362364067908) (lf 80396297311661228071944203)) (node (lf 8707709976289488437388) (lf 1134990677302951960) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040495) (lf 140751448113160) (lf 1040495) (lf 1040495))) (node (node (lf 14161191059) (lf 810737553325326360) (lf 1153052359779008582) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419007622332438) (lf 138000521674774) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023669) (lf 1107966880112705556) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 864785697394393132) (lf 12416393367) (lf 12416393367)) (node (lf 1564861) (lf 9298023796645367906344) (lf 1564861) (lf 1564861)) (node (lf 1135030266232471756) (lf 17181925552) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3195139) (lf 891802890870751264) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 936856485638996004) (lf 2617434119)) (node (lf 128104447402121) (lf 918813493921431568) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 1144052852273938478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 882780298318970888) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 3457393) (lf 1071986465498316908) (lf 95117487743115)) (node (lf 105564995911824) (lf 8265006119719660945432) (lf 105564995911824) (lf 105564995911824)) (node (lf 7449862215) (lf 1130493675550572552) (lf 7449862215) (lf 7449862215)) (node (lf 7986913395) (lf 1098955282677235724) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136316053) (lf 12080930868) (lf 9076870070726705397868) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843415) (lf 138001863180320) (lf 1843415) (lf 1843415)) (node (lf 1908921) (lf 1153022669609173012) (lf 1908921) (lf 1908921))) (node (node (lf 53328528744465) (lf 900818892459933748) (lf 53328528744465) (lf 53328528744465)) (node (lf 8389107765) (lf 810742494416715820) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348640) (lf 1130533261996294212) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293449) (lf 101166881374240) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 140750642249760) (lf 1138821)) (node (lf 99517145063557) (lf 1144024264971190339) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325175) (lf 9298077842039919706156) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 17181573147) (lf 1876131) (lf 1876131))) (node (node (lf 40134926016521) (lf 3490125) (lf 936849888703348774) (lf 40134926016521)) (node (lf 3154468875) (lf 116558433779736) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035271) (lf 7896125297933001785398) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 1153012773199069192) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3391869) (lf 8781713129760258621496) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 112161460944936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 138002669076492) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 1107963581577822222) (lf 16443662517) (lf 16443662517))) (node (node (lf 14429659287) (lf 15033720928) (lf 14429659287) (lf 14429659287)) (node (lf 101717107974297) (lf 138552693194836) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 1130533259848810532) (lf 778315) (lf 778315)) (node (lf 9445872513899808129212) (lf 1107967979624333334) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1071986461069115424) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 9371630615761105649680) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595545776) (lf 900819985864507438) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852630117) (lf 1130537662861443182) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001391241) (lf 3539287) (lf 1153052357631524902) (lf 92919001391241)) (node (lf 97318390243469) (lf 6641602569237720039448) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 8265105220901695832128) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 8707745983091911983112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114910844559501) (lf 819734301515366416) (lf 1153051260133146692) (lf 114910844559501)) (node (lf 9002857884217955877012) (lf 139649520484396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 138000521658388) (lf 14295802005) (lf 14295802005)) (node (lf 17114783987) (lf 936831195797438484) (lf 17114783987) (lf 17114783987))) (node (node (lf 31338296188949) (lf 900812289282998307) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526425) (lf 7084360464600666636328) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 101166881374235) (lf 6510321749) (lf 6510321749)) (node (lf 141304359002337) (lf 1153030366324899862) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 891809494249029668) (lf 11074183301)) (node (lf 31338833158153) (lf 7379454313390888255504) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 954875276826345518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 9002677715489687502856) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3195235) (lf 114362498285638) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 7379508360984463310872) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724033677) (lf 9372081014206750490710) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 8781713103371979554824) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 954852741401444376) (lf 1108013065641574504) (lf 1220629)) (node (lf 135802102669491) (lf 117659824472116) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134423) (lf 1130538756467507222) (lf 14430134423) (lf 14430134423)) (node (lf 17249001657) (lf 1153011674492731412) (lf 17249001657) (lf 17249001657))) (node (node (lf 12416393353) (lf 918841537910636588) (lf 12416393353) (lf 12416393353)) (node (lf 1564851) (lf 8265042157312772997160) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 138002669436984) (lf 8523620447) (lf 8523620447)) (node (lf 3293443) (lf 1098968476816801824) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 1062963872275464228) (lf 10134560903)) (node (lf 101716168319113) (lf 7822230214356251344912) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 8264961099116549947444) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 1062924286098145288) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 3178869) (lf 140753461706862) (lf 112709673787525)) (node (lf 7717969971) (lf 7896107267041817853976) (lf 7717969971) (lf 7717969971)) (node (lf 1504262753647902734) (lf 1130511267736879112) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16443662515) (lf 936838891842076684) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230218758660702340) (lf 12885426211) (lf 1153056760509939822) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 123158187999296) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101239497) (lf 138004279394336) (lf 15101239497) (lf 15101239497)) (node (lf 1040507) (lf 1153030366190682132) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 864791194952532022) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980123837) (lf 1135001672419229740) (lf 16980123837) (lf 16980123837)) (node (lf 193520556802080) (lf 140754334285892) (lf 193520556802080) (lf 193520556802080)) (node (lf 3195149) (lf 129754184122400) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3490073) (lf 1071965570347876384) (lf 1138823)) (node (lf 125906229502117) (lf 1144031966183538774) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568160) (lf 8265105209906579554348) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 1130534363923857512) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 9002839861568947552294) (lf 79791760605864921497911300)) (node (lf 1053936882281627786) (lf 139648178307096) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027399365) (lf 8265105215404137693238) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 114361021562888) (lf 1941613) (lf 1941613))) (node (node (lf 18143082815497) (lf 3506557) (lf 936857587298123844) (lf 18143082815497)) (node (lf 134702322573477) (lf 138549740404776) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 137998239006734) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 936839991487938574) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 16912449603) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 139652339056726) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 140754334023716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529086) (lf 792724803948953622) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 140753461166112) (lf 2483134469)) (node (lf 819747502366670982) (lf 98965710602256) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1153027620096901296) (lf 1144014369366392878) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564517) (lf 140754334679156) (lf 7852564517) (lf 7852564517))) (node (node (lf 6198790635083801870468) (lf 3473755) (lf 891813893100847160) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 7895981166252251250712) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 8265105225299742343240) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 8560181037701221892104) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936845489248256140) (lf 963849490866397200) (lf 1071971073811923014) (lf 936845489248256140)) (node (lf 31339772698647) (lf 13422362670) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 138002669142036) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 747678904554356756) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330428900450345598996) (lf 954855490918711336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 499763) (lf 7379517376979811090472) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 16846028976) (lf 8389369941) (lf 8389369941)) (node (lf 141304358772929) (lf 140751448227862) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3211577) (lf 1071953479344177188) (lf 1105927)) (node (lf 97318121824421) (lf 774698303832293392) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907571875973) (lf 1144026463994478638) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 936831194992132104) (lf 7047274535) (lf 7047274535))) (node (node (lf 42332338626571) (lf 3178857) (lf 1107994371796418630) (lf 42332338626571)) (node (lf 106114751766697) (lf 7084369463003828371480) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886822541) (lf 137999849668635) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040935654) (lf 936830095748923404) (lf 16040935654) (lf 16040935654))) (node (node (lf 10182981059645284720658) (lf 11275624488) (lf 1108015264664830060) (lf 10182981059645284720658)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430036119) (lf 137999849668640) (lf 14430036119) (lf 14430036119)) (node (lf 17248985321) (lf 1071953478270435348) (lf 17248985321) (lf 17248985321))) (node (node (lf 12819030159) (lf 1135014320024813612) (lf 12819030159) (lf 12819030159)) (node (lf 2056371) (lf 8265060171711282511912) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1130537659237564472) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 828753594659684384) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 140751448342564) (lf 11208351879)) (node (lf 128105521225897) (lf 9298023783451228373008) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466154191170060422) (lf 8265006135112823734324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 3309941) (lf 8781532985775163473976) (lf 918813498284261508)) (node (lf 12282388627) (lf 8265096191712208519192) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 1130533257969762312) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 140749300662284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830433718291) (lf 13423108168) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953558553) (lf 116561655005256) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295834777) (lf 138005084799008) (lf 14295834777) (lf 14295834777)) (node (lf 2056435) (lf 1098992668220751892) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 1135012671898681516) (lf 8264952087519248678956) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821469) (lf 1130533262130511942) (lf 17248821469) (lf 17248821469)) (node (lf 3162383) (lf 17181311008) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p38004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a442bc90f10ad4a761da84349e273c4c0f981ef152103fe06880fe91f3244c47c529b863605c294cc201053600c294bc34104694a56011862aa5271124235801709794a46221807308e94a3e41588fd91d223f2946c2f907c54a2e0e68860a51307fc33a862aa50f1b8c3f4528582a6155c28e52838f521b82940c09f104f209c93fc9130fd549f637188dea4f7377c1868d488a4f149c93cc91b1153243c45451938eea464a93bc449094a013c23652758c561dfc37c85b2a4e7004c41289110f9549c62028420a4df0fac3c3526d88821152935c911110949a67e58ff5049e3f72933c341177d49960fc820a8f0f1dd43c34efd823e3bf279ac1b5035e06ec79a47858eea1e12931c77507de1e1a37ac77f0dea16ca930c30d0c6a010c106525f871a4976418891110b9496e3918794a4b3052c0b9525783ce495620c86e0820f17a420c87b08207040c00b8106a34f10548d352538b92116c271525188261df439b87bd0f5d48ee202923aa49f0fc4356878aa49b0fac2dd85d3249707cc923c5f3084a48de46788d110e93f8e2f08fe2a03f16dc2f650018ef6172c38d87989fe3170435391929fc71df43df8fcf88261ec27c8c5a103d13c4e54d81ed16ed1e5e2e68796887f1b3c8b2417b8ef61e543cb86f30c9618aa0bac175003205ea21ec1fd009a194c1938277044d032621f83cf0879031e0648015018d218603b80c6903b016423447d180261f3e3e887ce811b021404647d58be61e8c1c7d18d118d023e487881c811b112c2b286770901022e323846680171924132868e8013018c032806700c2045c047808b011a047c00588611e263e447f88fe300be07fc6b9838f0cae19e433a901f001208fc1b287d49f1b18d410547d583c206543d98aa10db22aca004c05f248a406c004800104be099c7e787d520010e3e02f9245203607fc0048001101e090c123900104be0d9c7e790210c6a196c1c74861823e018c032805f089621847c6867b090247fc2f3841503cd203e0ff880ea437112c90d48618896047c032805f246e3f9433d924723fd1f5631a838f8d0a238447187d10faa209c430820b071e0a8420d82eca49347fc33d844b248f068c240480f84ce0d6c12247d9905a05743ec880ea48b07fc337826b0485490e39a86070d0949062e484e6a47f0be41b5523d80b205da91dc3eb0849217e912885ea473244446f523582960692918c3e922fd40763be87b29fc323a4430400b823e018c032805f0676002c91a91ff1f19002e19d811f011a023c032806700be002400090191fe23f8c0ff8247047e183c30c86570cea19bc12f901f20363f3c31a800b0d0a3f8447087d1104e082c15082a72462407291bc05f244148d691a8065023e017c7f292218896488291ac33b00be47fa919c44903fa016c018432b8a2a16ca18fc31f06560f8a918c4d50d8148be91586849017244c405522d8fb223fa697cd2f0b6548ae91288e0a453195402d846aa44f231444052259226209a911c377154548862af849508f5487e24b921d8cda485290dc55f092a11fa417c14d07c5002e32c863300120004005868501c6239c10587db8fb620ba408c7db1021486606c8030a42f112c23d5215889611f2906c44b2419484e1098030a423193c360519f8bae1ddc36784fb0f46227e8cf889ea41f1df412386750cf21eca906c67b08f9482e33c82449fc340348ff8fe0a41307fc123489991322494463416d82ce05b4018520788961202902d1f10be5480e22592018cf612028ffc1ff0cf6091a3fcc9070ff147f61fb843a8017196400551fb924a2262406c8e9101921462e284e28fcb1f9442851f98ef61e5a8fbc91310f947d633d8244915b249445647e18fc2227a8f9c919107947c68c788c8916b234445a47df8fbe22c28f7c8b511a2216a8f6c881118a20b28f5c5cd09d1002e00580010c6611548f4c68523cf21f448988e0a3cb1a4c35f51e392461ba2427c84f121e246a8f0c61b23bf188436d51dd8c1e184436d51db8d9e474c8ecc6eb1247248c49288eaa3af1ba4477c7e111dd47568c68914a3a71ddc2ee86cf0f3947461d98434a39f0ea48c151cd877e0d328e5c20104060f8a8e4c10903d145fe3bb86cf22fd471e3bd83fd0d761e628e2c24f1fb11f9e3f38853069946a620191a8900b245c21047e38fc620128e1c21107f20b12606c3eb07d230328e0c15303cd213648c884ca37f113422785b2a37b144429551bb8a2215328dcc08508f946de35482aaa36b0fac5c251b382ae06fa48bd18f10dd1f763ba83f10d521ba447588ed0fce1f7444c89170f1616348c351b187f246be16682cb04220bba8d6ca9303da29128d5c2d907920d328d4c2f50699469e0ca81e684ff09fc17751a58ca211b2371c91110611b8637086190dc5468e436842091ab24bc21088778fca21da425c7e510951f363e688d50c1946868ce87a2a33f23c4495519d9256211e4788846a3371b4c14986e923330b644758841924a21028cbc14b0061465610b828aa3271ba43c5919191da463e48c8916a31b2494491518b87a20daa8c4c92312561f9c3f08915113e1e2c8c3c59109f146161d3918387e610d28c0c3f9058d45fe20385dd0f4645f6212917b9246249443644298baa17ca213c429077a109a2fbc6d30dd517d62fb858d0be945e61bf8403084d) (ReplayFast.packedGroup 6 0x419c743806708863e740d993a1014602840198005007600dc984906f1eaa0c8c123907d260a4c7c30442479d0e06cc0ff8067088619e4409860911c2244c43e8247264b045c82c8e8720ea007c99193252145204e19d860911be244440981848c13112483a865d25a6477c316860920ed4e867438f9d20ea019c22187f110d62234473930520fa4b4c318939f8e9e41ea921c8e7121a490a9cec7f110324c429c9c1ff27254b2e05192cb0141120633b844b0901480602f80652402412a9cdd07d0eaa41fa9ccc08508f54e5e83a8087264e412c997907aa72b01949ca81ff209512060438480916322c448788bca72b0194031904b1f3a4e4e1ad91f4a72341ec3b0907e8fe718c496940cf89f2033c44d89190fe54d167aa8037268a028293fc65b26150c8e83a84890886147c29b832320de00ec22b927f01414e060e89380a71f20e4306886b11b946e68dc8f9ca71b112c042856508fd4bae03792eaa6cf0944032866526cd11f6225808708f94e2e334868ea71306e41889384a70f18f42928710a70b09441a0925f252d1ffe48887fea707074c9c0c04b01894b0632392c0a6ff20e4388886b12014d4e0399352a6fb178430152c18a6e4b02431c92510c60f329bdc32324ee41ba9bcc69b0dbd4dce0d99372814b190c05253778c421b7a983c54706864c1a9bac41103c54dce12880a1250e4dc619f933aa6df074c02580c0a6db3d540a38184a6d7112c336849d08f94da60ff91f4a6cf4a5c3778735269620e29b2c1c501894d8e7aa906720f60cd41888ad6a6c33d540d48fd0a6bf1124236535d9eaa4d6e0db8fd0a6a74cec94b833b26a641f29acc6110dbd4d3e4888812a6930cfc11a460989be11ba26ec44900aa1372302c6090c0e18142a393050686222c9a48734864714dc29c934f20dd0c6e191831b07c54a5e0fd9296a6af051c0c4532b88860d1c982933b2656222a9aac027003203f226ec4df08d5133e26e84cf0b654d4e2b081a4a6a30ac406a829ea69f18f483d534d8e6e18aa9a5c86b1219235e48988d70c194d26462890aa45b07fc1224881a45a2202481c91112054d1e7aa9345836a3f429a1c0d1025204529a0c1fb00ca4a5e3329296814b1a4c36040a381460004052533f888200ec22b533d8d261b7a91ac1c724694b0622492c0a4ff49fc43e533983f619941a38234a0eb4ce483a52c180b24b0299dc1fb0cce08d299cc76920fd4b06251846ca50706ec7e850a3822e4b047e890a309064a0c74380792096416499b906704a64c4c83d8079209601dc7ce801500420cfc0d8932f25de3d5441881d30a6e24440bb885d060a0e32941c11d09123c740409070a1474b0408b805f25063a1c03d807900ea412c8518f1d26720924129906703ae12940635339a57e244446f8684a66f075c13e80c6a5073f4483b811d1e3a01f4372907920fe4a0c92b533588324cce2f481e6a57f07ec95f533191ca1a12997c33f0622497c9775327802a009432893018a6a11b2960c05f20de4b04743803b09163f4408e8f1d00fe020403e904b214641c47ce8255264e06bc98042af85760abc1f1532da3ee221a974c1fb03620cfc129818525d208d2995c8c5106d4b0602f906f00f641c403c90a3209601d478e92c104a64ca698e9066a58307ec9609327890a1a12992c2bf020212fc26f906f00761152991c015003e18bc83b8633057e41bc26f8100a3bf18bc342455b8ce2477c3a445578ab6155c2d953218d0a4c7e93588dea63b1db483f52cb9fa2045c01b8f55029600ec8378449261200cc6c9811d20b23c74068803104060804965931b83be0f8a965c2bb25954c66043920ca60f4c149838188a62f419c98ac1b11fa14c4e328853524ed469622491a4a623018c0c4800501414c3e0d78fd0a61b0d1c977530b89061244342863320dd4c2601c80351ded4c1e9738888a60b198c2a38474a6074b4c033930191ca4bfe05092fd918a1fba97dc1cd25f301dc06243718cee01ec23f436f86de0f5c1b852f780d20334009526183f24982977c1fb25dd4bd62af847ea5e707ec1288233250e0282978c6290c3601fc12152ef8cbe01bc11a52ed889611e2975c1fb028e06b419f823503124ba641a92e791d2205a141c283095a031a19cc08108f90cd619c83d1066947d604391f4a5cb157423c4c818c1a1cc446b891312092fee6008c8107e22fea600c3eb07ce0fa460052e3a5c64b947e9825720094b9612d825d1f994b8e73a8e6d04b2399a970c8df1222240c39952df9c8a39e41898e66a5bb07f40298220a5b70e1c1bc838315bd1b1e0a581708d871b1c30886c2a5b30f541e787b70f614b5e3ba85c101c6493c35682ab25ab247441fc8f1107d4b4e32e8684a5a30a4c16c52cf8caa08a2966c6cf0fb94b2e06880fca5930f3c963c5e303d13c0e0718f02a58b105412352c3a2124434372910aa583237c48892bf9062042c11952bd8efa1b828d0c2d90eee4682956c0e3171920f6956883ca147197432f90a2841707e401f82a704154aee0a58176a573034408a52b781a2040295ac6cf21ed4ace8e583e30df60c0a958d0e521ce4abe37290e2a53b0b7c1fa841125394ab648c8926a38347042d952ab83fe4aa633c8246a54f045414d80d105994a9608a81e2a5470f4c1ec82df08754a864978869879a21e4434529f869a)) (q (ReplayFast.packedGroup 6 0x14849cd452384a64cba290c6ef0686151c0c487352696206223ecf5520ce091483a9071090a41bc989907b06220cd4546445780f21fbc0624455a0ce3d5483a90710cba09146c88d8f08fa3e740e6881320de18cc8fa904b04a6482c96980450886238446f8913122221f4442845508ae11d429185210bb212cc458c59f11621532905c253252e480e93e8684a3eb091423e8f9d039a01dc83888a720b247d4486c90d1e3947d61228077025a46e605f90a3802e0452743c1ff06ce482a486c1ff09e2090c33a9078914f1fbc1224813848a4c4c252936288fb419c7aa9071048a051c453907d08fa412c03c881311cd11f683a825308f9239e33c846c914f110c9834813a0e209147aa9067049211f482587ef84d2416223ed07526564cbc9cf907c88f30d0c2a38c94848b41d4743824504ba4ca2236c1ff048509167439075048a120c245848920de41c4224846d00be0194031904b1f3a19ec97a446d9d0e41d4122848b20de112424490710906416423e88130a6e016423686170c1e194483d84790a7e15742af907d1f3a196c3f786ef0e6a2424474883525de412c13380870485204e7439075048a122c837848920e2120c409855f08924e62409ce871eaa00dc23e9075048a1224838848320b23e740a381ab102614fc2ae907d0fde062440b88e9106a4bbc98c904a902741d47438245091241c4245906f0906229c83e88e701024c9c0438f1d20f6412c31888132619239e83a8e87048a12248388483091641bc224847a914f112433b92e4902720c448887e90136428c08c864d09ba3bda23ece8720ea0914245906f089212248388483102614dc02c846d0c1e46e47439075048a122c8378449102614dc241805908da194483d860f091241c483388a70a7e157483e834326ce11f482548a79d0e419c0d99075048a122c8378449102614dc241805908da1934307862d091241c423f80872146412c32f92a9106224447e887e9013600149744813848a120c7439075091641bc24490710892204c2af93989027419c7438f550372091483a848920e23e740a388130a7e157483e865b0686062440c886b121a1cd437793909027091424190751d0e122483890671eaa06e4245906f1f3a4e5c224867f08fe19dc33d907d06de0a2c1a181d91549181648c88a689bf099c9c944818dea16cc0a9851c86bb021c9014245a0b23a1c83a824506ba14fc2ae855f20fa3e7426f90670fde120443587f1103218123f7c33b068e412c13393688c0b4c3c98844df868606cc240886b2739120632d924286bb091482c8e8709020d74032939504ce412a1aec481048a3a1c83a91f51f3a0d7426f907d0cb64d140429075246a0cec1ad904b03f6204c11a44df86ba09148fa8f9d010a1204743867706be181426f435d848a47d47ce80850902073c22590750fe21fbc1ae886b118a412c473883703f6197c11a833b034a0064342930b0c5a18c4319907b260241ba93fc5252403110422b51f5890241d493f904b0cbe47d483e930d102720e443588e70d0a18c440951f59d0e47d41228677240149fe74391f5048a19ec900d30f09bd47d624090750fde231441b835d20964c343ae907c86bb1fc443588e709020914225905920ea07fc043867b04ce11fc8fa835d24fd1206122844b1d0e480483a9067250641f432d8245090219ec8259297107241fc43588e70d0a18c43b0907aa5073a1c941806500c6412c1918f9ca507091433b848189023a1c94184df848a112c82c8e8720ea028c0508117007600dc984906f1eaa124429b881d08fe137c99190a2890309142258e8720ea1fc4240886b00be019403188e720963e7433d847f064649fa240c245089641d43f887ef10d62314473883709020214965907d0cb64a5c985904b0cf611fa965d0750cee4e34985865f0646412a95fc1fb046912063f788c5106e1fc443588e7048a112c83a8f9d2552412c043867b090211fc93fd27f20f94aa60fd865f269112062408244a0ef1a5c9a84245a0e24c7412248138ece41ea302d235268d0916122904b20ce3a1c03386050fde204c462907d106e4a5a302d0671d0e4a0c8338245209618147ce8e8700ce41d432e92cb014641dc03e887b1e3a244495f50779d0e019c22192cb0146028400a93252611204e0fd90750cba1fc43f7886b118a239c41b823323be41dc36990790c1319c499e46059d0e019c0d99373067e4dc40028835048f23a440b8184848b419c743806720ea197422186090a7e11d44458885118a244447287e9048a41f496986052551091683a865d08863a1c03386090a7e11d444488e9102e221448887e9110e244c43e81ff048e419c2b086791f3a06cc98880a301420cec0199309264a0912304c24720ce3a1c3048f9d01060c8c83e93a503fe41d432e88e7121a4b4c121823f0c0e19d419d88130e65182612390671d0e06cc304907d0a8e2f542c48aac8c1307fc1238e8700ce110c33c93a310d61fc405180a1006600ec01b930920de3d5429b860911c2244c43e932504854e8e33c81ff20ea1974473824300fe3c74278907923be4cf483b52a99f3a020c9d14247a0ea19fc14590671d0e091c04192a9274b21ac3f893a3a5064b2a9d0c119013d4b2e03392caa55341d447387f32721204e36790788647020c0ff83672551091e83a867f0516) (q (ReplayFast.packedGroup 6 0x78c0f283d707b216a40aa9218a43717a40f5520f89720362905cd8d0b65004e9738012a3ff190c34751c78c9a11aa37fc68b0eb21d9437f862aa36f105496351a980ee46260e680c0a0fb17843dd85c50c0541e682d8253208d41de33a846ca0e31da4831506f8cf611fa7f8c66d08fd3e363ba9188890346fc240492584ce11b248cc06525e5244e244930292231dd47f8490f8cbe482a486c065270924261f892d6920f07fc90748f587e246da0f0c44903c11f3e03f87ce91e301d448648e980ca4e2246ec0732655236e221930491b301cc9b848d1829a4a6a467c1f91f1923163ba924e91871dec92d478d8eea1e32104c1f90411083e0fc820e841b07e410644598882116243cc377235108de0fd823688eb110c23a423383f608ca3cfc7770f3d1e963bb87a48f431ddc3d0479d8eee1e723c4c7750f111e2e3ba878a8f471ddc3d1414990f20522403c879100d2196468886491432344467489791a22282435c8d1112d207e468881e8fe321ac3f847d7918a1f5a445c8c511151ff646287fc912b23c444a489191e22242401c8f110051bc648786f09013246440447d392321f4a449c9191125219e492886690a7249442948c191d22422411c90710451fde48987f68f9724443e546f191ea1bc2306c8dd0c1922fe46d860c917b2364306459f9186167a45dc8bd0b3d22e645f859e90cf22e42cf48659182167a404c8bb0b3d0f3643383cc8fa721941e6414990120522009c7d300251f2e3e580128faf1f5c00950678ce64bb2141c1d705054166039933a8673112c19c504b83fe4b127e8c1fd259d082e31d820a9f9f113c9424f918bc24b623cbc77b0f2d3d5612c9260903b112440e4f1d88223e42743c77d1f9d364e042922081171124045480f8106203a453c0852435002e337800a8dff1dfc37f429f84020a7a3d6c77d0f591ebe3be87ae8f631df43d8424183fe090225ec44d097908a60fe8228844f07f4113422383fa088a112c1fd044908fe0ff823e88d31124234446f889211ba34ec7810d391e563bd87948f271dec3c947918ef61e4223fc44b08fd0c0e10183028a3b113c28e422183fa08823ccc77b0f3111ae224846a88cf112423348618cee4e323d9c20120ed11ee03f9244820f1df40834455810e47fa123c449245109162e691c683c3135c235406d88f641c422a806d1e3a091483781e1048a091c453824920fa15cc43041e188f641c422a806d1e3a0914837847b20e21154039904b048a091c03b88a704923a1c83e806d1e3a364c05f8019009606947aa835b06ca07848338fd1036e4164167867520f21ecc83aca9f0da22a2a453c24508f641c422a806d1e3a229c837c12d20b1090e018861d0485229e83788a70ae648e2837c8a720fa11ec8388245048e01dc83a80c5009e41bc2428b14914f11ec838845500e6229c82552399fa241f423d907108aa01cc8258245048e01dc05f8019009606947aa835b20ce06dc543507f84d204b4430507d848a07341234f9d831a00c23e7c269025a030a23dc7cf0896091412380770abe11ea77bc1110061363e38d87c88f9f126c12242358cbe07ec9018234859f01e40ff826904850b2616483d3059d091e6c78245048e01e47ce80710f9e41c26c7c245048e01e422a87cf8cf6126c90a42479f3a412c3e78246921b09f409680be8f9f0914037845500f6126c3e79059048a09f49c093608f9f0914037845509361f3c78e881720b12216225853f08f5205e09693368f9f0914037845506e241f41a381fb20b209140eb8455093601ec13e9337270203140998f550066013c77b814720de11040c292f70f9e2052123cf9d2096419c83a825300de091c2418455048a0dc41b79317102e074c7aa932f2721205e8259067067e41d412992ef106a23a440b824500de115403d867f154a0a1c4428f1d025a4dbc9b64885848a01bc22a807b110a217483c4885867e0b4456342479f3a091c442487d80f621763399214848f09140eb845506e241f424d885d00f641d443e81fb068e24341249383018a031c82c8f550066013c024812d028e41bc77b8fd11e3a110497b81a9048e1f4a486c65b24064c3243ec24508aa126c03d887c910b41d4122845506e241f432d849b10ba01ec833920b10fb483482543718936112c2ae83708a431974290923925a5137632684dc88ab4c7422a907120ea419c43e848520de4d741229067034e14dc9218d8e90fb2214833845520e221f49ae4885a09622141228f55009601e422a81a7121a41c283dc6750db5363e98a8f9c910b4c7422a935b20cd217612290750c6218cc83d931320dd20e643588389063094c954452183f6110c4188885046a11d419d84578a7e069222ac45520e24ca483a865d1b1e120c242906f0a6e0914989907b08ae412c0e992431f3a012c129833f255220c4488885d071a0c1483f81770eaa0514290907ca487012c92c4457848a074c0258456a3eb12e42734d9186a60f8a6c7cd8f20964ca443ec87d048a074c83a865d04a61a1446f891110624aa47ce807702964d4a6c7c24500f2074c025890da0b209a405f812d121921f612290750c5a18cc9bd4819809e129497d4813834a1fbe013811488ab4c7422a47d581ae045223ec5d70fa911568338f5520ea41c432e824508aa1214837931320f611f40e68f9d028e) (ReplayFast.packedGroup 6 0x4e5624b8338a43f11ec79684f1243e452a9bdc015002e43c49bd914b09e2457c79693938262045293fd27f22e509fe13f916ea70b4e148b4538d80263b640d981ab22320c947c2427f80263b6413f914b271a45a412a825d2166446487880870cf624929c8c2b5064208829c6c0131db24e34842824d2166021c90f538d8cda0924324915f092e1a3a9c4d0b304a24e1688c876b22e94dee12480131db20954859867b08d909fe12480131db238bc8af84f11e5a09fc8b4825504ba096c859911921e2421403f9373847e11b41a983590c1e089c112832108570ab41f1427f8492004c76c8e2f21e204c423d90b3049a094484291190c92089c11282b5055a0c641f1842b04fd4dc608e9038a6db004c76c936b835e40e29b3c4f11e594d8e03c80c4a31301d40939188a6c31d948b9535d808a0c34106535b80de0cfc95f53538abe48a29a8c8a911754d2e3298226a63b011c242931d04191f2e3e588e0a693183c90a53478c1e08929a2c0f909c906460c88154a677063c94c532f80ee072c06253258c92089298ed22511c24b4a90fd21f22bd004e00990f0a5cb18cc89a52d9861a3d541c8c85f072130de32a8226859f0fd421a818587b20b2a009c185216649848b782cf1e5a004c9974a7d809e128406140698caa0892009c185216609a403c80131e120124099931d0185004e0c290b304d24da419d8079264a3e141678f2d019a00f48af8139093241bc06180c70a7e013c02681a7033244d48428fc3088207e4034814700260622418c2b704491f3e03b81cb017d061696c87cf030920560268220830b061411582cf1e5a4cdc88c8815018e07347e1836f067e29f40858c36902b4cdc88c8185264a3e14124828104e645a4842865f0fb33d5431a922e830b0b3c796806b264a3e14241915f02724cdc88c87d9226a011440a90850c82092c186820d104a1b8c0c280c7050245a432f8831090a08cc7e1914b05a2229c339916e830b205484287d9226a1904241915f02724cdc88c824b264a3e14022830d041a20949a782cf1e5a01ac0e68fc3067e061240ad3251f0a1f6489a80450882120c8af8139266e44641678f2d00d607ec026827301864bec03d8fc32296051c19f8485030a45a440a86490fa2089406682b71e111f66241915f02724cdc88c822b059e3cb43ec9085048e09cc26b88191e123f0c1b79039067e046c52047d9a64a3e14241915f02724cdc88c931322e60c441678f2d00d6010c31f824b041a209437192e522d20a043ec52e5a5ca20c403b8fc2a65f13c48a553298ed245d2992d325229601ec24d87cf26dd4c963e781d300964c9485992d926de031c99b807704920a04139911906de3f0c8b4908511b218d44199225265212148af9135247214dc8b98469061e135c106803f1e114ca619f8ae1036240e2992c07904d202fa3e7c13922bd1f2e912820c892701ec9b542cf859e44642498249025a01d40eb91b8859f124c12480751c5e1f3c842804d0f9645a412990b3059e183c11f8225044e0be415a82ad0fdf10541f147cb895a1f2a3e7c259049645a423d90b28f9701d42498249025a030c0269085018e1f3c8b4847b2166092c3e547cf84b21f2e0eb9118892704b403a87cf050209a413e9169216644643f78493226a4ca43e5848522be452c9b78f85242e364c29f92eb1f851f2e9948493226a1f3c1399085050245a49928f09007e18d413e9119025a1f2c025915f1f0a3d54416922724da4cae25f8508a653124c89a87cf090602d43e544938f9e09cc842828122d218d413e911904d242cc09680752652120c05e8493229601cc11a833f022a3f0c0138520a6531f3c13e9119050245a403a812d04d242cc972c04f0182069c989936f039a4ca23e7c12d00ea1f3c89a804f094a030a3e7c12d0f9e00cc026804b210a3e1432092d90fb3031c99b81a7039a44647e1830d028e1f64106525b901a20aa3e7c12d00ea030c24187cb825a01d43e59169050212b406147cb8f96110499286331e1201040e981d7039a3e1488c8fc3028e1f3c859836f03f601bc418883323ee1f4493680df25b2496a3e7d2d90f9d1fbe32b865f059e42ca3e5c12d00ea02fc14091690fde1f2a96cc4a922bd1f2e3e5915e8a7314e40bb47cb825a4c94784826904fa09cc842803f0c6a42cc88c807525b2126405e914b00e64b943e585211f854b6631a865f01824b647c2922f1ea94b660e28fc300de0cfc96c5325a64a457a994cfc31f0a148c8b952e58c664b92992c0d100ea04e408a53238c6a1a1298ec49922bd4c5e9a190f089d7197c12a823289cb13942d184eaa5af1b8c08a9059004e4b5a3e5c66700e607ec22186e324d6045482c84750196060c3e553158cea482277bc14b1ded4c4620a836c830b051c0d68184a6171444985530f873a10d2985c5f110122322984c14b24794c1e30c86bca60b19a499e53038b8e1e42980c35503494bde0378830a5eb19cc90352f388324bbe2f481e8a5d318cc34252e591be4b4a96cc63304694b5e19d81a482d305a40aa52cf8c621a12965c63d24014b160d88fcaa55314dc9af529b8c8e11aa942c5a90c054a0e2c0935ea0f341e4829526184d201e483b525b867e094c5df80b714f9493e1d2836ea43307942d39218a487178c0f252398a764692914c07b242d488603d8ff0a433)))) (q (q (ReplayFast.packedGroup 6 0x22e2067c17f24aa4f3485980812296004c76c8065270a01f47e1925f22d212249c6883720b2033c06f803b093e44d206fc0131db21224333844300ca07ec9c28e2b1c5a02843f587e923ee49ac23a85450306127c3e89135096a18cc9d780df24d9033e0bf9255279a42cc040914b0cce004c76c8065270a01f47e1925f22d212249c688370466416422181fb02121b2471593cf01421fac3f4926b08ea15140c187d1207212d414b811f019d4f3e0098ed9007600d489a8f090caa07829c6d38500263b6497e80a1007600d489a93b31e114dee0bf9255279a42cc7e180131db201949c2911926f623640d9883725fa028401d9135093e457a92fc17f24aa4f348598081229601f47e18015270a19241138305271a1dbc88c88d9067e497a9c2d25502fe09249e6938521654f3603f9076a70b004c76c825104aa4e129e5c65f0d094f263b79168a4ab49540f4817f0bd21b8292ad25502fd4f1e431883b05554f16307935881cf1fdc07353778c364dda9e1c05304493cb632a8f2ca783179c0f446f787c61bdc18153bfa3ee004c76c803524fe1fdc11182a101c949fe31686550ca649fc89a53bd80ae194c1968226a77722bc2a453b980aa11a2954c49125514ed63188037274306e448953718caa016c2375287881e473a92dc69b053d48e60098ed90906121c943868ea41b00ec050516f8b6613be0a7851c84ff4bf447280131db21224969417fa2de05fc7e180131db248e40098ed904fe13bc784925b11ca4bf49b8516fa2de09fc92d932922d248348428635273319643425371806a1982972c03500c24e82906d25b22de4ca48b4865904fe483497e88e525ca4ba489a536782960c940bb52e5a2de4ca48b4915f241a4bf4472925b0cb209fc32a805b093e4d7c29a92cf22e548360bf8fc300263b64906923980ca019c859914b2472457a949c55f092241ba91cc67b114d483692d80131db213bc784803504fe19869cb809e82ff496c0098ed909de3c2401a827f00c605fc330915ea2eb09c419382268cc319848784f2d80b64d7a330c7e90dc6004c76c806324b613bc784827f22de45d479684f10cc2452c8599239092a48328bac7eb23ee04c4949860122e94a4e99491690a1a4a4c24f92e4a527496c0098ed909de3c2401a850b0a1a12fc24f926d226905fe9b580a081bb110c0fc8063006a238446f88e5244a49ac97e88cf08ea028404f817f01ba1f4292dd32922d24a4c7e19367210a18d492d536780263b649498fc300c613bc7848483265245a48af84892296122c89a9399006a09fc7178655048e016c26384d326be1fc429b8f850356026c90b87e90dc648e2949d32922d2004c76c915f0912364c8a5525b89de3c240098ed9273200d413f806324b64dac04d525b80263b649949169091644d4244914b22be120c2778f09006a09fc71787eb0fd24894371820d2472496c9b387f1098e4854307861925254d9e269853108ce20743288f85062645ca91cd32922d245bc0098ed9010e020491c525b80263b6499491690912452c2419216a47342cc9da8f2c8fe315642aa85b289df4ca48b4827f00263b6427784830912122c8af914b226a015426b9239048e11a4316860f0ca2421428f8537114e45cc01c8f851f860c4c0d5814724b60832277d0f100263b6427780611e5a017c9a144ef89de4ca48b487f1210a18d49b3916f0cb209fc0098ed901424cc697e933089df457c277914b00263b6481c81af1b263f0a446c01327363b623f8c7f11e5a2234277914b0fe23cb404092b88fe343c40098ed900c24d9c13f87f126e2027a3f8c0131db20184029932922d245bc3f492fd0dc623943f890b3276b0b44275536789de452c0098ed9007644d401c90850caa457c91cc48f03c113be8b784ef09e23cb4446c12b22bd13be277803300aa014c0289135210a3e1413f80131db2019c44692fd27360282446d32922d245d4878863304fe20b49ae88cf22320a8421982ec89df45bc27793668fe345bc99491690cb209fc15b825f044a18b434244ef80263b648af93b522de004c76c8067265245a432c90390fe213bc276847522be036c13f8e2b1c5a22347c281b501421fac8fb93b9226a135c07f488da2de4ca48b4865900263b6403390390fe211d427784ed22be036c13f8e2b1c5a223491c91350c6647a49dc5239893e48e29dcc633275d22368b780131db2019c99491690cb240e43f884ef09da11d4994916922e618c48af80db1c5638b444688e123ee4ebc89a84d7093e4ede29b881c911b4ca48b491730c6245bc32c827f0d091fc68af80d100263b64033827f111a1fc49db809f014206ec0d781b503da07bc87891191f863e1403e814b22ea18042198a09141600c29dbc0131db24ed601c803b210a44d49d9c655093e07829cec271273a44629d8c0592471078602a81e0a75f480493685bd0a22131444a88b8a75b09e432493ab864a089a9d3c30f274d4ea6042921ca72b1904936521f8cda4e52330c661006a046490f53a78c7e08329d2c30d17711a7625b869ca7470be41b6438d90be0e3292dd25b02c14e7e3308232a73b004c76c9389837640e29bdc22b22323f0c1b7833f177d4a1e3239134a43f0b4404f9287046509fe8b7827f21e24dec8b4801500263b6490f9388a73706d481c539980263b649cbc11f2071) (ReplayFast.packedGroup 6 0x45a40098ed90cba12240068033007600dc01a91351f0a3c24067816703aa0392067d1690cba004c76c8489001a00cc01d9135006e3e1401a8f09019e11d406e908511be239437180df02fd039606e908500263b648b484890cba059c29b832502e9033e06e908500263b648b484890cba033c44588e501ca059e06e90850caa45a4067938524aa004c9679173065a14ec11482b702ea0a3403f816682ff4e348af416781a2195422481fd006205940b3822926e203e408a415d80fe4c52006c0dd210a033c006827f216500368b480131db2122406e908502fe1fa400686e3019e4e1446c80e5223100368b4865d00263b6424480dd210a05fc3f4926b08ea3f0c3718497216613ac3f587f710161fb441192fd11ca037c0069119019e039613890f0801b4e1437190b320b20cec92a807d00263b648b484890cba037484280cf021238bc1ba92cf051a45cc9a186531e1212d40ef9039023e00347c28057065a08a415682b50ded003620481f506ee0574006919b01c912d692a807d019e009c00c8145029604547c282e1096a08a224bc0dd210a033c13fc25f21e1037e29f80dd210a033c0098ed904fe125c7e180df04c2151206fc0dd210a004c06f80cf270a42cc1469059067648d42a14497819e4e140098ed90366060488c905904c242ca13fd38524aa01fc03e90b31f86060482c417fa70a004c76c80a121e2037e9ce80ce81bb45a49c29255021205fc36480131db238ac7168039052e452c033848901be01fc85980dd04fe028206ec63500721fac3f492250dc6233c10684eb07da0a4c06e427fa4aa01f49b68fc281bf004c76c9169052e452c244865d00ce00e49c29255092e3c2413f90b301be209441686e324d64bf482c84750012027c29f81a70302045c96b8fc284ff004c76c9385091243c401c80cf04ce446413f9389001109fe31a938504fd125e98b9254854b179c0f34009814200240514297a4aa05fc040829681bf45a40098ed900724e1446782a3054a18d4106817f24aa04243648e2b1c5a019406e883725fa198206ec65f00ca13ac44692be819f4e1492a810902fe1b240098ed91c5638b49e690b300ca033c842803901be03740408883013e1fac3f492250dc643c49a18f09092e45a432f8635119e13ac95f820d054a0a8c446c2f5081248e224bc17f24aa037418f849722bd220e92a80dd022e02040098ed9022a03449cb8f0881bb22340098ed9019e421401c938501ba209493282a124be045c45c40dda4be045c8a5888d01ba05fc92a93cd2166199c06f80131db2033c842803900ca4e1408486e320b208cc204915f093e44d437084190bd21ebc300850b097e49b444187db2336499292fd14b111a05fc92a93cd2166199c06f80131db2033c842803900ca4e1408486c91c5638b404f87eb0fd248943719265041a416411983ed05ea102414992398fa6210c16c488d819e421431a91690c7e4d8206ec0dd22d205fc33493590d1d1f462f087ae81bb4e1406f9255019e421431a87d100fa3f0c8af888d022e142496984bf019e421431a817f24aa4f34859866701be004c76c8039270a238406e91f71e1249b426b91348fa3457c3e8888c91730bac87847d1822e495408a80d50fa1223606f9255270a295c09890f08fa3033c92a8117022a43c406882eb05de0fd416640dfa4aa05fc0098ed909060c7c8a5848901be45a218fc08110b9037e0bf86692471033e0bf80131db2033c06f848310ba452c24491690cd2192434740df819e05fc06f914b052f19cc42e8573240d037e14b80df27910a5e0098ed9052e3e1401b80df22d219240bf9255279a42cc0329385223206e405087eb10160c7c00c8145044e12d6182815c863f05fc92a93cd2166199c0098ed900ca0a5c7c28037270a44640dc80a10fd249ac23a853f0dc6416419d87eb23ee4dec06f9169019e069418f913509464d8218fc64900b60c7a251c52525950c7e2519282852f037c8b4864902fe19a402b93ad044e4dec18e832902fe495471781df26f20f8a06fc0131db24e1425a831f01be3e1402b93bd064a45cc1138631052d037e18f84b502fe49549e690b30cce110c0098ed900ca4e1401b80a10fd61fa4935847501be0c9c8b986311225037e2ec80131db200dc8fb927f019e05fc92a93cd216604243648e2b1c5a089c00b805b00a6045489a8f09022e18cc90093bf0a22003406f431f896a05fc92a93cd2166199c06780131db201949c28e2f26f61f447c2803701421fac97e91f71016239493f92cf22e62234319913500b6089c18288b903be0c7a45cc0131db200dc919814502b922369c280131db212d49bd87d11f0a00dc489431f802e035418f82268fa3033c9c2925500263b649de814b22e618c4489803b006a44d478480d1246512d60098ed9096a15169c49118896b004c76c84b5064a4e6c7c244b5834e4db47e184b50a8722347c244b5819e004c76c817f24aa4f348598065270a015c0a582270c5a1482067c0131db2495403e8fc326d6033c8af42978caa44d40c1c03b1225033e0098ed924aa02048a5925f22d212240bf93cd2166199c221807d1f8601949c281090d9238ac716938d106e416406780a30fd61fa493584750a8a150c0c180df226a127c0898a5681bf47dc03281fb007618cc3e8920124da12d42de84f90fc2)) (q (ReplayFast.packedGroup 6 0x4e560239394a3ff09ac8ff401380e6004a9c8c5bf2759128e1fb9402808b011425152a980b24aa2949c2712721236e042929280e301c446d54c788224b1a931c80524c501a602d8068a7fb0fdc9fe414d84f60532837c08720dd3f4602d8fd0a98b1044a1754c38b7217ca98bc5d7262d212e2ed884aa983178420b87aea97f0fa420f479f8bae17c22ccc41505f206541cb873f06d90d168c687a30f3e16641a28862a71317a420c901d074a06549c4921aa97b07c42fa54bb85c610eaa5cc5f1071e1e82a5bc407230552d62f484190f5d167e25985bd0b3d52ce0ca841506d152c638e8792a95f0fdc20894109c5b0fe47168330a95b0fe41d782111c5a4882a55c07f255552a635d8796a69b1cec9a6521b8832486a26dc07904d2030a266c04d04e650021e1c4cd09b616ca1a8c1a302b90d3e1a883c3069d529e82581e6a94b17642889433a866152aa51c0390c6a244a275c06509d5528624c947ea93f01dc0a581c50349527633986daa9370c4c10654678c9a519aa4cc2710665525e15088cea92b0cfc11a549389aa1af2a48c0c10186075c1435295804a4a5297fd35d03724bfc416535d8c824d72a47ca3f02b62892a46c825269e0622a45c63324d951862479460a913123ca445205a40a1e2aa44c4d5048d0b0e02982c2a90f016ca0053878ece1db43ca488191024e1a161c64f05860892a42c6710dbd500615c9400a2eb194c8ba54838ede0ccaa40c64904ea1a3a3f6c7f90fd9209e4138f54a8ff04d402480c2a5031904023928124c951f6126809ea8f7020c1ad823e8b0b16142b892eca8b3093c03644a18c9a013c2509458a8f31f0c21d54778c2a188c36051ff8cde47faa3ac74306d949e60ad9278a8e71ed43ca54718e2a1e52a37c1b9061a2b5aa36d237085151ae29f9464a8d319a436d52e9a5fa23949745467893e135429a8466a8cb019c23a54638d264a22a30c64d28b1517e30c86c0a8bb196c342545b8c9a127ca2cc4d508d5515e30c86c4a8ab125442e545380c606ac04d54518982122c936544f8a7e0cec9abc06303564d5aa26c66f08d9512e2ae836ca893019c32e8633288f4cc404f48c38b960fec46154458cf6021c23654438846510642b8870a87f1e0434c85b2a87b07c451241a1833a0684018543b8526042ca165439882a179c0d181e6a86f10540ca81e2a86b179c0cb81e4a86713d4a18c7e1116550be2f3819703cd50b620686d9234150ae20a819f03c5201e2fa8123100e234aa14c50d09c93b168928ec5090e44eaa13c059115549e62df870b0f1a49e48de54258d2a12f29f1c3e927c5508e3298228a8431cf42f287ae918b16e48b488c483331d1c0cc541f8b8e17843db8602a83b24a43d0541b8db20b62a0cd17b0f414ff62e393fca82f210416954158cf20902a09c293121150461db940f8f8610e291ac7bf07ee171c91a8794a81b0fdc8fc540b87e60ea421c540980fe08faa03c293045a0b5248dc86120de0daa454c8a9123506660cc836ca80b0c1c431540388261ee421c4f8d8d9e3e32a00c64f04494ffe16c86f709f14ff63e291f8a7f717043c553f985264f1a9fbc6f90a39033e37d80cea7eb0fcc21c537d8f7e4df29f9c86310760aa29f8c3ab08710efe1df8348a7df020c11f47e9876a1fa29f6d06321e64fae3278222a7d3102c92a483f8526245448e8841107e23bc16a82a9049e1b9a9f3c84105b14f9611186530c9e1e629f1c29305554f86044828aa7bf1aa49ec53dd8b822312262c4b309894f6e3e088b8a7b3101c9ebc6cf0bba452a9eac69f0f3122a6454852aa7a705f42a653d1884221b49e7d18d24a94f2620387a0a4ab177492a530f881e4c3a9dfc5030a754ebe8af892ca75b0fbc385878891db19842a64893a2961ba42cb889311d94e763e180c8a73704b406c5397840a1a7c166537b81ea4dea9c6c38308414e269e6836ea70b463492a537b81de00c29bcc2e104220a129b6c2f906654dae2d484e6915719349af47e5900a1e2218bc3170fca22aa9b0c23906d14d662109329922e1e2a98bc6cf22954b2e1fe87c10b8e1e52427c3ef109e1e22941c675048149fe48a91fb09f1497e126908ca4ab1b3c3d15249876e10d291ac4130bc210e43a887aea443084419851e391de1baa1a5c22d0695466e25984f8a32f05bc19951838da2452a8b9c3b701913e367c687a290b3211c42c5169923e457e45085eca297478c3d148939126131289ac40f073e10d288cc5e3234d43c696a82a8879b0bd411683cd108e0b52446c7770e5a0bd44465085881e4212859c40f07ee42161cf8438a07319dc9764fc38bba3e162598ed89e131b643d1484f909e0c5a76cc7a3113e13e2717c3371c5b0f741634e2b88261efc21d48b98e3a1e52432c865125922d638d8794911b4a843d248838a5e16ca435c5dd08e61cb4288854890971cb43d0480b87661fa617280c88def212c4514661916a24b22a2c86b123d150e32982228a7712f42d944b5923a2254262449d88a2130a24bc40f0726460a1c6c05704410a5e324822284ff088c110860f002a11b20bfc085242d059e207839d08710536324804d0449039624e922081bf4e9c187838c801b4ca400640dd80fa465a009c667046500360098ed9001a017c031806500ce3f0c85992492295003600682972295033e0a68302801b) (q (ReplayFast.packedGroup 6 0xbe439f83e30e3e488419794e706d60a7439087170cea18ac00e81728f57548c04b87ab2365555e17d814b065d1eae2f484190f52079c0be87aaa36721c421347ab812e1eac438ca9b06fe2da23d5c871011e084404b87ab160e0704044809505161a3466047ab90e2023c04b87ab23662a6aa91c117012e0bbca9151ab8bd2041ca5a81e703d21b24393817d021246aaaaac3eb0f1135a63a3901c812f025c6b4917f2a1b0fa45994d699ad20ec438e9545012e555410892212a560f5ca86869f27b1543612283fb022e1e648d885a12a19555604b879b022e0bbc5a386d10dc23fe2aa9c5db29615546370903eaa5301a419a54f18e4205bc19a54cb87f2532c1974097974635a408b87b529e235a41fd87b52806025ca9486b70d62041ca5a84190ce21cdc8e5899b0c5535a604b8ba09acf35a46b387d2a7a71c9c9e9554fa37e05eaaa1c217066954de2859002993b318c1168c9c8d9b0a6436682d8aa670f6416655298efa1dec66c55178d921c9ca7340978762025a784c5dd1e11536e0e781e682c7536c497415f90e6107a002c163000a057aa72c2032a214dae2d0936a812f025c9f0c3eb22fd025e04b8ba29f3b1e04a99471f87f2087c38f8330868b0d1416a47e38fc60492483c1931f3902d603a80c2812f045c04b82ed0f060c143cd80b5120d423e35482930551241e08b850d1fe5025e08b95430bd210648e480968f57540c1f595170849025e20c85e9022e1eaca7286c92a061e0c182879b016a0fac9f08c51084a21cc40188ef024a1bac04480970cfe423c5d947ab883217a4a738107120e1d4c3a5873d2a52539c17787aaa7c310642f4950307f21df4aa786c929ca54dc91d886d10e6210440188ef05b60b641488b6907c608b42fb831d163a049433f93e0aa6f553c91d84190bd25394a8bc86f231e0fac08b9517066a08441779536aa9f10642f494e7020e241c3a9874b0e7a1b4caa7952984220a2ca948334aa9f1e0c08b83050f3602d428682ef21cd52ee20282db297648eaa6cc41929b155361fc83e3065e087494c554b843e1c7c19a554387f20be4aa1554989124422a9fc853108208b41be953eaa8f08441435545843a05ac19a508f84220a2a2a2c22d211d13169ee854509893c8679094092115550e20b877d296606541f1921b0536550603f8114aa7f0d2c1e482d2aa732d1c1168b1caa6b1bbc440553183d20344a7e552f912e21d2a92c08308d9546e2f491a6a82f101491d8293282e21b2a87c0d529f953be2e494ee898b170435684c4a5df06840f34ffb8d260b1a05acba3016a544a664c5b3121312e4a7e49078646241c03f921a8f571cfc39d82412a6d1ea6483807f25dd02d69e28ba316b2542ca9787a90f561e9c36483eb2a1e0bb48f28cc92a06109443988ef016a19fc34686e725061aa45fa8c032a622eaa05ac3eb2a061094437918f0afa16244848ffb2a46539414680b5094a12a427084e5097203f2a72c15d120e4b8604181ea9ff70fac2da878b0d52546c7f74cc985da120c19d82f906da0dac33a808308da092434695251ff524261f58cc9124221dc91d8bf51212316a7fdcffb1ffa3fd4377865b25c25172664d3fb182a5394664552587d65494490887724762d1aa87c7ab0f4e54d4a87553796d22d1ca988b1caa1f0fac3649503084a21b48fd886f231e54dc43988ef07f215f42c4953905de0844910952b066a0beca87953d859a54ee34f86e8aa7354e41089522aa730fe4a958331066a0b1417d950eaa6f1c0439087890b2216342df8c63021613e2a9ac2f906da0dac33a808308da1d849105533853a0f8aa98c22d06fa422aa97c589296a1cfc409552d8b6a46faa95c3dd07a60cc2a94d49f03cd549e0f391c10349549638087210f0e1e2435485bf1835548e58e8a9b07123fba440c8810089548601b951f83720974489551d86620ccc02b8224903f207c43a551b98060dfc56055198d523052a8bc7010e421e242df8b94aa2b17045c65513820e1d54a73551185f600c28f1d1e310e5543e0288172aa1b03fc0f4550ba9ae2d623f1c7e310e9332666493dd183554260299324aa0f042c61e5503880a540aa82c22d1fb9540e2018c3caa0303448e14161a9960cda008c01102c153fe14d8114a9fb079c0f4807d02295166a2c90a6a9f701d4953431987f20c6421548138bd21064a5a81e703d21cf403e8812a9f3009c0d254f780ea486aa7ace6b1fba53ce03c823ea9af1db41d794d6a9e30bb47ff54ef88b61382a76c2f11ffd53aea5a9485020d53a610e82c8a9cf17a420c901ca9cb16fc354878aa9c7463c1f593faa9c30c6416644c581c61312a6fc7692969537614e869ca9b721dc21148bd8e66230445e54d982124bbaa6bc2ef1ffd535639f94b492130fac9ee890912420f14a69c877084920c60298830a7f71a9c9fd54d18712109aa67c6a92075533617c9220a9970f7416654c98e721d0431554bb908221b2988c2f92621460e2069182a6e709849b9447d8eee11f298ec641263952c62068f08a9431044a5d549b8ba646eaa2ec63128b9514e31f949a8333105c0cc527987de49e2a08c3f7282150ee2ee943aa87b07cca1e5301806e514a004c035001148861fc92208ef30544980414983b60522378c7790de1148e0d685229097102c425540387f652c29d6c07b2941) (ReplayFast.packedGroup 6 0xcc41f1820505220aa2438c3310c9e547226cc287051e01e4904409789b2045cac5959907f62ccc5a382932a0e2ddc04b950d080a56bc212886f23e60bb47f7887105f21ed41988ba3040a224c9ea82a8ab5f045c59987950b9a040c5c680e32b55224e2da85cd171a038c3558892ab5b012c0b955ab85da3b9aaccc4d9022e2ccc5a38ba12a0e2ddc04b82ed1fde566443894d9282e105c115958eaabf2ccc5d086a907e20a4c5d1840d0da21044ad582d91086211c8c7892b2abe1e2aad5c6d10eea0fc414981092b5646341a2955316d254dc5cd55ab8d5256a647586e8868b10344208344aa0f0fcca838b4709b22ccca1d8ba2aa8705acaa155a7880e1092ad2c7bd29a9541e209950690c70a4c3ba8b690812218aad0c5d923f622b427c859b0a99567e20987bd2815567648b8424ab370bb4accc7c91ffd562e38e958aaad30be4ab4541b881a506aacbc0931765562e26c8b4717422cccabfc10b2aef1b4c3ee5571882207a2aafc58d0f4554de2f381a303d54e76204840d19453fce20891ce9d2709648464e91ab3e0db273fce911cfe09647494a21944239b47ef82552009282e3348a0a89b33fcc1d784d92abe0914ab8939d16ee045c7f9922105f221c4a9b55758a1e40baaa8c10b0245224e20686d11125497e25480c6993b32745f15047a08e416c92f8ea0a08f554412a825b208d3b662ee8ed8aae34e7404b8b769fe73fcc9ce9596aacb093c7ef4ff389b2557c12281170a163fcaaafc71d09b1553e3bd94b5020e17a4338954eaab308fc845539d87564e72aa8ce81049e3a3aaa6c3f9043a55faa7fc41108714e7626c87c3273a13641fc843907ae0fe438e940305720cc29ced39d09b11eae3688b4689b3136420c87ab29fe554465d55058e020cc2a7fc41109b153de2428ebc93cf0be41b444d989b2279c1d783992aed279e3d594ff189213644f394f70732541464954f78f5653fc5e683af09b13ea603b94f69ec33d840d58fa8aa0308b474754ff87561362a7ac1e700fa07a295cd2b903c54cee6798db904ba370298ac25926394aae6dc8da104a233ca505c66b20391bce1ee82c489b31eac4f386f309b20fe43d584351412282cab844d98de6084426c92ab051e19bc904807f2ae94aae1fc84350de613645048a0b022e01e4955931503c64ae4a7f91c2a62b4cec10883f92aae560c2f3931503d14cee10883f900960124ab2531583424a64a8052ab89b20fe421a93152556324c62487a9285e32ec65b872d0db240f2379c4d907f210d45058117179a35947f786f305f20f8cad08fef0de60be4041846d0cde3fd412c825d1f9639ac10e933b2ab11bce115824129ea19bc12e8ff489b30fe421a8c491412282caa68211050e136464982f906d6488433586f30c8a3e7431544d987f210d462484d92a9952b602480c089b3084414381170d1a3fbc7ee8ff30682143c7fe874d295a54ac26c91c2aa9b0fe421a8a0b022e2f34a828d651fde3f74649825105f20da473580772ab2063caa649e793ce562c1cc82672aed3a5eaaf8e96ab17279c1cc95992b16279c3d583ab1892324c116811707622bbc0498e692b361f3c03b8017003256740d25599875e279aac5c9e70f560eac5e652459bc6389412c8d9e93cf562c4f39599163a045c17c92452b430db40f1959f8cf201fc236524585f20fe40ca819f2ab2491497182ad07c633b46b5825d1aed56664f3958b2aed541e3de8438a01314742d94c9f993e095c1288fc8993f39a41258e669443288412982511ce928867f3825d1cd1279eacc8c9f07f210e41fc82f91f3a0dacac7871f0e821d2c36e833103fa0ab4a6483e31442279c3688d7c993f5664acf94c528165694ad38c9f0f7a30f465186d10bb652c449588030dc2541cad0900904a20492ad3d5a7298a319ca0587bd18da212c49588ef2b521b843679008ab5331b437086cf0dd6094c7f455a7845a502c3de95a18dc21b4c7f4559fab16045cad08acd176630f404983812b3e39b2ad0d59907f2568421c95a52b4e2b940498e691cda094c3b48e74ab4f08b47348fdf04ba1da47f355a5ab162c7218ec31d07c5568e99e92a6ab43562c08b959fab36556403b82fb017e069400b959d8bce53f2acdc1e3237301d48dc5599ab16565e08b82eeaab30fe403b9559017d56568508e9704ae4142ac9d55d233a3c22ac8c2591f91556610e9558ab1f0be439f836aaaa3312436887c92aa1562e16f958aab1b1a34145558b8f562ddaac4c6a71961561e28e943eab0b555cac1c077034956064018124aaff0124162557d882610e2abdc08320ed55361fc83e32a9a05ac94c421f843e38b2abcc079245955de11f94092aeb020c0f1557185f248841fc871f0e2e55c2955c07925554c5603c9314aae7012c19a55719f3a18aca64823b06d54d860cf93609037214c40d47ab88361eaaab7cea529e6424aab6c17d03d5557636c955caad71d0cab4c1a306d9559e0be81e6aacb470c1ee832eaac71094ab0c86d231a3c22aafce8d049e3b52aaec10b05b54f86201837f08451eae3d593e11741556ea1c8b0085a70b4c1e48348aab3012c1975523aaae0692a6bd4d707120dfc5e254d795ca0df455751b3a51e1c423d5d1b30f551ea62f484190f5146ce08b94d68f572e8ca918211012e0fe43be85e90832079c8e595570f56))))) (q (q (q (ReplayFast.packedGroup 6 0x81c9f686a91741150e2a195de90d3446c9f5906c85470fb4151830f060e21a22a1cb77166658ec14c8097040e533c1fb8fdb0a864fac3c954cf8532081c04b8fdb27d6533c5d0443787ee103c21b43cd8da20a4c1e6563d87ee22d2b1dc249053158e61689092a56b1b8495a5637985e0ddc61e5635a31a576ab19c3eb0f1549d633b9274921316a448451bd82b646f23e9c29307da1f4ab18c6d923351366307864f09b15876370867cac3715cc287560da31e4feaaffc40f073610e23c3d18f0f0e0c2e8f987d306160aa2a8cc6a907e2463ca8c95e78b261e2aaa7d1e50d26583aa8cc29307e21dd48f987d3060e423aa5dd4bb199a1aac61154bb8d4e5462a54c3fd29515106ae09441069d51c61f38b589acf0ff4a38486387fa0f8a14cc29916390aee11382c88533218cb0e960d0532359c04b8b5907fa2e845a38b77247621bc8c79391172a17a41f2811727f62e3415d94bb16d20ddc3b68feea977469c1d1961b1fdd0aee97985e9079e0aec15e94fd272f035c22d4d67a96a1c9c2f48b77168e101404b8b5907ca0f3ca6a8b692ace22f2664c1530b6526560e681e6917b0ddc9cb445b8b9213a422d84e690f3193c35e429985325834b0e809716b22d1c5bb95ff2bfa2da41f38405083e21b4429884108321ed48d5484d88321df48e5954f23f11c2601380210229145e39f901c8533218cb06961d012e045c5ac8b4716ee2e841f58405084a21b4437884110a6463c9c893fb172a2e3414c8b6910f21d54a7386c90b9217a420c877d25e6042416c829107c6145c664429997422ddc5a38097022e0e8c39f94e70d920a640ca921b06de042418ac22b29750a6620c8b4716ee0fac202842510da2104a7386c92bce0cec437918f109a2d644cc89950bd21e6cb0d92f32016359c0848291053252ec3329531062a1c2445e562f896e16ca43cc5c9081217a420c877d020e52d4364872710f205f490d810905b20a441f18517287e521245ec7051179116e22d850cac5b0dec1a6554f8d62553aaf9c3f505be104c3de95f286030c041b54163880e058ab15c50d205d56c63b08244909f187c31286da83171c2c2df815b109d061e2ed95b0800f062c0038186ac5350e465b56278e360912b0ecba32c3a025c5ac962587ce45fab11c15b172958861bb8ca0ac3f0fbc9fd561dac1a2ddab0dcb5916ee0e1454d561983fa07fc14356178dc243dab0ac6e1223910de3e1839f086d22d62e588b4abcf0f2417995e6a4931044924560dac1a2c72b09c6cf0da631b2b08c7c32be5583e30786dcac1b4a7443151d18822474294fc181253d0bfe17f836cac170fd421d560987460daab03d601269958162c4850cac07120c28656018b9a1ad4afdc7190f2135a620b8d68abdf19b4315486390c62ccaa5fc71b0f21218eaf78863012e57ec5ac8b4716ee0a4c20295ff297e21b4979884102120b6436487b5020d57fe1bb8b692bfb1ed4a6a55fb812e2d64af783ed168e2e8c5bb87ab052657e43bb842510da463442083452aa60b645b48b9b021254de20a9536abf310142068cbaabef1d443c955f5822e0ed417555f3876a10daaf7cb1d2bde218a8e4c6d129620b642e891c8abe34e7461e840b18d957be1da87c32bdb0fdca7f55eb8d1a0a32aafc4170e7e505e3de87ae90c72e8458e955f16ee2ccc35495df07de505c5b482f506ee5704436886f231e1e2c2c98863168d505e5bb8b332bbe0fbc08b83a32bd61f2439f95ed032a486c1b78109168e08aca0b55ed96ee2a6c1c282ed1fdd57ae5bb94d52bd345fc5d145178a32145c18155e3a4b60f8aaafd55f1741223620486d10bb62232aafd5e32b4a557aaf3c36b04560b52af1cb1d2bc62ccaaf2d3910b02306aaf1d5df2bc61ef4aafd55f168d578e1f883b50eea2da417a8b472abe0a4c20486a9020e4bcc364810905b2210c8f9918f0fa6359c8478593061e1e3294fc40b0e5a4a7c425486990d224843c353898e7e4e22748d437032a3a44a5943c5858a193c1e24eff9dfe4b7483143c5809a089a16dc6d122390b5e16d83c505ad510e32482c8a72f510c43c431587de1e1c9cb8314abc3012c0b84c3780b630daaefc09716b15776aee8c770706324aaeec37906fa31faab2c019004202fa802d565200922e61fd88b8a81f21b48c695db17451c4e64995c319751c3e1fd83ab281d181e38986070e1d576e2039254abb30fa41545499a9320cdaaebc19f2435575631a820c85570fa415555d3802a05caaddd2592b75574619980570661573e015801d01f957361fd87230b961e62ae5c04909b516b62e484e90b5a14f2ae4c69f27ad571eadd804d065d535ea6b8c9315de0e045e655c58b1e1532ae1c40b27ad5706201841eab7f1f24865416382c61e8a96ad2d50f0d56f62f2901cab770cbca8e8224ab73193c35f55b18e5a1e92a85c19f033600c2a39c3fb0e3a51ca04bd5b1012e0c14a85432b8b920caaadbce751cd2093c73355b5802a0452a85c1172a15565eacb8acca4b7035492d55b395ca024c5e255b18756025a3cbc5cd0f2e1abcaa7556d821255b27d4cfa901814f5617c93d4ab5f0fa421255998e02055c8de556b882a55aaac5c5db0e5a212c288818111d94f0ea8e93c3065d547619786530665541e20a836aa7ab10541025361810a0692449c41526c11fbe17c87ee840b) (ReplayFast.packedGroup 6 0x5674aaa434b88120d2a95ac8a10be91f8e3f18426a567174c2a45239803e53e20bcc021002a05e23cbc4190f2d46c62e594be9fdb0d5c0f543cd88160fb43bb83cc9e0b1b44a034f0185260b5277fd2dd09c93bf6a5891d527f51f4e17a87d29d971aa493c48bd80764bfa422c6c322c10d8e7e882290c9e13821abc15d07c50aeeac48cb8855f57745e28bbb06ee2f3214cd6211919059e20c94d5284206920aec363108902f620188bc814b059c08b80a505320d5c789899b132e0abc05e85e9020e4bcca5a841903ce53d40ae801729f905760c68671120e521494c80d1267a18448d882ba817b0abc14c83571e26059c2f491a7020e4bcc0ae8419022e0ee405e828d0d1a1434a988efd1d3d02f614c83571e260abc08b80bd0a1a43a2157c357022e059c17780a5055e52d408386710bd21064a7a92f307f20844ad142af86ae045c14c816705de3c4c1dc84190bd2079c8d3810725e60574a5a80a50efa2d6442282af1dfe0ad47f6828b0d1a1d34286806d1e020c3c782811f1d953c06780811f1d553fb60b3829906ae041ca5a8f13022e0bbc05285e9234e10640f388451dfe0ad45ac83b9017a0714286806d22220c347c04eff88321e3214cc2991ffd373600b95b49027104cb05478d9f3a52123adc04d017d0a6614c8249022e0d5c17745438d6e1c643c9435782ce045ca6a8357076e204a1abc167014a0fd4abe40a586ae150c6e68b1d022e059c17692f3020e3c4c2f491a702ba10640f394b50f1a02943ad81cb0762411c96e82231fda580428540a586ae150c6e68b1d022e059c1768419020e1e340528eff07f6500c3cb869324213bfe58e8b331dfe2d62052d2f3020e3c4c2f491a702ba10640f38b3324720fec38e9403066a1e5c0e280a5208d48e65ac95dd040e414a7f6cefd1d49373608b816706ae150c17692f3020e3c4c2f491a702ba10640f394b51e26045c3ac83b9051a162405991a88f2f1df48e58796983f1abcb03435782ce104c3c683f70efa045ca5a81070bd2128c979843b03ce0d5c92d82eb07c60e9c422c1510df51e360b38c1f0f1a52d408388450762059c60f878d0bd2469c6e64845883217a43be92f3234e079c92d818d108937365998ba107e21dd40b3810725e6057408486c9022e0bb45bb8b4716d2540c1498dcd2196424c19e9238908b0ffc95946fb8df60c0a3c6cc1f02ce104ca058b5917422ccc60f8fed02ce104ca5a81070bd24bcc39386c9234e079c084817d0d520fbc3ba8b4716d20a4c20482f5256a0b642c98843108a47cc8c78857211e1e34187834ca56b102495a4fed983e45cc08b829904920baa60fc117183e106c7898299049253b260fcb771fda2ccc0b384130bd2079c0be92f30212045c5a382eb183e10ec1f98b589fdb2ccc0b384130bd2079c0be92f302120e9c5ac8b47183f041c36494b50e4e0a4ca6a8b6905ea102416c88451536215cb1643578efa0d5c1af83e324b6486a3d5c6d321ed059e0b38ba2830f1774085963082cf4b340b38c1f1fda1eac5a383fd278e469c5b48407030e5724a014187880e51c45ac8377084221b48c681870aea2e6a9e3c5a10ba247e48e4c69f296d307e60f91c89fdb3fb460f8f12a59b307c5bb52b585260bd41f6923902364f1a60fd2b502ce0fdc5a38411081a10ec16f8c1f2166059a95ac16707ee104421d95f52bd9059e0b38ba0a33b0fa49e8416782ce0dd48ce840707d64f42389d5610841059e5d0871302ce4ad4af8919d259a1b84367911d022e2d1c5b4837702164f5cac98b591e62459434f822b07f20844a7d958d0a194b3608b82ef2b7e2da41be8b1ca33b045c0b38c490da24674370960522c94ad68ce8167022e0654a1b9439234e04242e886e10d9e3f1c96692b505de092420387a3125623bc3f0884706762d1c5cd955d27ae13ec2fb806f0d4a11cc11a52cd82ce46740ca91a70dc21b3c7e385d10676045c62495f929624f5cac992b512564594352806f05de23bc28682490dd6120c11a471382ce4b349f68712a7eb2354425471398121aa438952cd82ce4674a1b8109259a4fb69ef8b32a59b4b3460451c9822e0bb495a4f858bba1b3c7c2519d9fda059c789488d87d60ddc9c8891724e1059e446816707ea104421d82df073e57c460fcb69168e2c741169592911b059c1fa94fe85b7467416b416785b60edc0b38ba090d30a4c446416788220b6ca058b59082210e41f2816705b653144348bf5183e554c493918f2bc921a65b491c9168d059e16d84112816045c1ce819502ce50dc06483d1296601fc175811504d2005c01381d90b0205e216dc2db17422ccc354886927da2d641c993f4a7db2e844348b1d16661aa418293ed085e42149fad5c316d121a658e8b330d52104421c83f316b2081c434838715350b6e20882db16b20e9e1d393f4a3931b443bb86a905260d14ad442dba3922da41da8b3317421aa45a382db06f62a6a8e4cba116661aa4208839b168e103414982db2a32249c42191c885b70b6caa7911aa5df179c9774fed9746577cb128fed16ed565e12a90929fdb150c1fa8fed255b0edca7f4fed8a860fd4b1d841108720e7c14c95971cfa53cc9568fecab2f565cad986d1045a40fc9418feca99f102c0c352ad968e08b45b445438a8658ec08b841b29d93bfe10390631dfe088cb0092aca7db)) (q (ReplayFast.packedGroup 6 0x4bf423a853f0dc237742788d2500fa04c496b9343034e0024688569f84c65a8c1468dd9257a5a7ab51c2751b715a863678c54ad3f377437295b91bb5514601a862f28a14bae260926c910b005402b8d41110a4baab4ecda91b4a369ca448dacad37019448755b98f021decadc56998f021df4a4e56978f021dec3728cff2b730ae4adc520d891648326abc06508961e043bf877d03fa5a14315862d2d2e5a64b4a94951aad5a663bf877d2d315a5e3bf877d2d2e5a66b4a8e22ad2f1dfc3be848b1bea5a562ae8748ad2712242458de6a63f4c7cb3a41838c66060ab40cdf7090e341a954c4350f91348e70284851be91d0632a92a884c7098cb44427b8f921dc2131cd230906098c13bc55f02fd098e139826304ee348c13d8249090601343a096931e5a46a42b085372d015a4e24196912d1a46a23a0c483009a0f6c1ef874106d6527c8d496812d1a5a466fd84851bd55a362d583db2d1d5a06b418483009a0f841ea83df0caa3cb423593130a3e0ccc11480f905961a7c2508e152d225a04b468da91a7e384c1a086ef257e0c449bf47418e821d547044741890612143a096850eaa37da3a0c7410c1e01341f083d507be527c3a78333045236ec6df84a103c20b2ab48c62f0c6259f470984a11c515a3e09781e884f709ec1398dc09a4709ec1398d231b815a262d583db03cd348e124826304e609dc69196888acb19dc2b28748ad1b36a40398dfaad1716ac1ed81e89a471b8c6d08db925ee353c6918dcb068241646de935389364d4a691c6e31b724bdc6a786e30efa0dc42b081cd1b7a416419d855b1b8e13c46918dbf025e4b5ab44c27304c609ec12488df1b82368432f92cf1b921a1431993131b755a1e3aa8e24ad0b1e043bf81fd0892195431556838cba197c6d356819bb612846eb567f9bfa37b42438cfcacfb18cc3188df2acf701e40268263018559e691c94fcacef1a9c90256758c661214969567386222202b38c43305d13f26adb825b04aa3f22b37c6d108f959b61f886a924094f6e1fd85c727b5505e2099416acd7178c20881e6acd30fe47ce86dea6cb01dc0259364ab2b045c2844007a5ce001a746d59504a2092c7464c738a4a31cab33c24b2125599603a80c0acc704c4286547d807251f2b30c2b700d1027601a811f0139542615b9508a523199c9485579867655e27efc3131ecd3f367e68fdf049a39b2b2fc047041d4a3e947820eacbb10640f35419880e176ca0c851aacb72184837836897fb13041538bfca09f413c7458eaf04963a52827d65b04ae0944827565ba0d6093484d55d38042574ab2cc3f70f254bbe20892eea4c70f9c3549262a9c30fe41ee94e0acaf0bd494f565587ee1f1421d519785f20e5c8cb565187d61aa499495aeabe31f0ca0655bf8e3a57c295cc6cf085246c6374889391de233228cd651148646c452884070a321a7c98b4519acaa0dd428c95bf0b6e2924b288a430bd657348008a3f07a20f3c1c18377070a28e45208a25234e224c0ca85a92572116ab2ac5192b7e16dc524871b048a28ecb288a4307d246c452893d1880e4f428d8c5b71492146449989352b7e307e3da91b1183e52d2b29d2370be959462db8a492c7a1462b27c377084158f63e1963cac9b19b4976469d8d5e1a72950c77705264a84a5848a9a7221c2c454564b881a52e2868d0d109161224866558f8732563aa51c25b2945150e1fe8542ab9704ccae55543875a550aa8ac5bb2a293c262068f08a8a7010ca2954a187ea5282b24c03900d914860398520a5af01f496b4ef780fa3bda37fc6890dfd48162dd92049237021448d5647881630d210fc645043d59162db847cac87157cb125641880e10142018c3eac7f16ec4d0563ba7ba2ca2b18c21d00b953c61d894f0848707fc121419182ca0642794c53506653b36766811d1e515896042847eac43007c00a80fcac1719ec31556079d4e121475450d1a1a2121c86c50fda1fa121c881416182c211a2b02c78b231e101cafcc86f084157d67508e9b090a3a72af8c3fb0f3157b61eb83cf066157962eb8407248d577e2fa95dda46e109aae4c14f02e5570e203847c8a3316ec52741698a3205a2adfc5b9148d56d604a81c09feb39ac7fa82551fb956ce0b98334ab4f3cb415b84e481f703ec0b084e4ab4716e42db8c568a370facad341918a360642acec24708ce20743288334ab2719143248330ab1b07bc54355898c8e4d7a65ac5bb0b6e32d2abec5b90b6e2e220b0c05b02c15586a9582cca973175ca5c554f83fa07fc14555118cf20c8ca53509983fa4262a7dc0f7006105a617d816883230bec0c854578c1e515a802c5bb0b722e3a441d0051f9914ce2998882a9f32dbc0f98a44a9db2c4c0f98a38a97f539c20c886103cd51c62dd85b7172d42660ff82849c5f0fe471750698c9a119a02ec16b00b9302e2608c0aa09b0fa41f58b349d1301ec02680c29d0707140f34e7f9d124134741824f04b639fa826ce8904ba094c73f4e839d0609548244e899d12413412582571cfd413684c824d1d593a26834904d04a23a22846c5eb287a3c4c521416187f2015402c81609d1f51c4845908d04ba3a3aa38d4711d42094c74c547184aa094486153ed8c3614724f3c07d00fe279a659c5bb0b7232ca9ebd1cb2a220f8a9e3c07b02814bfe48b8426a12f08b484b52cd87d6) (q (ReplayFast.packedGroup 6 0x60c00481490912019c12f88e525fa36fc9d98d651a1e06ec04e41838012098412f8db882930024130825f1b720524244865d04921dcc1b3803b065a33840c181b904290cb6319803b0492123c19689130076122432e87730372337410ad67511c2237c8fb926b042a522ca3285bd0a2214ac25985d926a1123e329877f0ef61c9428f967523ce08521b3c00904be36ea13dc77f0efa19e41b3874884f31d3c6fa41498012097c6dd824900120984244806704be1fcc47292fd241a36e4004825f03763592004c00904e205246d0423580ae4d9a10dc48500890526131800904e2052467942158c66122c99f414982920024138821509160ebc6dd8dbf1fa2076e02d83e107aa076a10cc62f0c6238a470994891c050856124800904e2052410a865f00ca36ec01d863304323724342863311c223948fb92fd267e0114906851f1a6e069c02b832502ee052c6a781af1ac90866319877f0ef60c9c32987250a3e48048f393ca842b0524004827904e209243c085b10b5616940fe84490caa085410c92751b9651746e487631b9d086610a96851b7a1fcc6e4875126fd08566df88e525fa019410a93b31a1e047c6b24215813e00d49d98d0e83b74ecca2d82ca8293002413c82711b81002613183db07be5a24b4f80090292076c1468dab2d0e0dac71182191bfa085402d821b091e08d46a0421b8ef61df416f84911e5a14d42bc827a842b112cb438e2306821e042d8877f0b4a1df40fe8ded0436085415c82b70c5638742748d190ce6130461c8e1f0da2326a10dc0851c461dfc3bd848f1a8223a411a8e210032085c10d87250b0215b40d2448f8296157c0e49360846b06e4474890d1c420c14a11421984925a7c00481db1b56052413196871c464d0441b92fd00ca11c411a8ded2cfe00ec10c423583b60024b4384710efa5874b424219814206ec6bb41db8d1207f432480a304ea0524b4f87810efe5a1431581db1b7907763b48e0883b70f6c1ef81db090e1d641b58dcb0d1a27ec1a087691b69076e3b48df6829300241318cfd04ea33ca051c7810efe112caf74009ad3e5a24131867f051a123c0048cf119ee028c67c855f010a098cb5192068197014c15b8129256d028e13182492cea18cc2428073121e3414220865f03f6336c0be87730efa238446f88e523ee1b8c9358233257e11d419d833d0a7e17642ad8d0109e213b436b8ce719f6235c03e9343026204542898ce5019601043eb920124da16f42cf88bb029201143784009891e098c33f828d2d3e5a240be82490ee6028c221865d00ce1224004803b0c6659d448988e111be23940dd91f70dc649ac99f926d08ea16f428884b30bb2076c45d87df0a9a4d046af41db83b6077466f81fb0fad0026244865d1b4a08d46fa82190912019c32e877d11be2394371926b25fa4afc23a833b0a7e156c6f884f11a4e01f49a18d131ade06ec0044235a68249f411a40a3891e5a240518de71b2637aa11ac65f0433477cadc8dee81475a7cb4482490c66122c0518d0d043247dc470868527965a0c0468db284330924b44969f014634342458633267e147c11a92fd11ca1a149e5860b1b620864b398d34846b0924b44969f014634342458d21123208d46d880451a6908d624586330efe1df40328235241a0cec0dc85651a793486319848b267e147c12496892d3e028c686814b0432019411a920d0676069c0dd8d730abe4d8210cc14b00ae1e042d885ab0b4a07f46d38db30896218493a8589043205da686c48b0c660f6c1ef87270cb60dac34288e111be47dc37193411b4e36c404280451a6a157c684c14b03920692051c48b0c6600ec12487810efe1dec3298d090cb61a1447088df11ca47dc37192fd267e49b49a0851f097e1c9410b8211065a1b1469a8dad0372514405080a31a1a018408b92b71a413426329848b0c661e042d8877f0b5616943bd81fd1a12112c31592750cae1a1447088e523ee4bf499f89190a3e0cb43924d098e9e381248ccdb31a96019433ec1b9241914863178912891f123c69284892d3e0924290867d123236c43b08db492335a143388db30cae18c496786ef11c223e448c8f2d093e36a248cc51f0a6e1c441888d348cfb11c4b42867f0cfa1d3c6d886311b52127c9d98f2d1a1a14dc01a93a11a691486692848f2d0a098c33f828d2d3e5a24b5286710ac21d3cb42865704920f541ef852129323f4415c82b705c234746858919034e342248cc4890da62462685c035006e342a68ece37276a351a684c48909e25a9c96788df11ca4b5c97e8d1d1a1206e400456a78dca38a2290c4890296072429b8f2d093e384470984f10c6234a403e8520ad4b123c23896850cfe4dfe3be961c9a4b123c131867f051a5a7c6788d250ec2341a692c0732d0a098c1248d030c625a94796851f0a6e33a41888d251a0a4a5c377937ead4b127c67d4d258ce23492247d68504c619fc146848f19f25a8e3398d25ad2e3402247d69f04c619fc1468451ad0a56e42288da71bfe019431786e51c0219c4702890f09063cb429b85351a7a23a47014451ad0a195422487810b6216ac2d281fd24ea19cc2288e390dca0032228d6850ce611447138daf0c5e019448784831e5a1d0429a8d4711d238da228c4510dca5a74706848f1e5a1d0429a8d4311d238a2688c48900ca1df446f88e524d6) (ReplayFast.packedGroup 6 0x59f400788809073003cb3e86e5060a20e419288818e8256e469b8dbb2a6a372241cc0090016022440895b92cfa1d02408c77d26761b3c4e44027801200741138305044a003c6f68e210dde22046a0869119fa009c406ce1d0fe756e46e046918952074c06240278d3e16c42d2877b0efa38946e086010f920b8c15b8d771a3213a408f80268c1b198c393800b0886003c00485ab07b61dec316864f0ca61d0437286911bda38847128dc10dde1db46ec8d77065a1ca467e803b0376183444387f30ff707240f3460d8cc651ac30647f3a3ee235c93686a712b11d06005800f001238746f78e290dde370c71a876d1bb635e4b398d430dae5a5c394c4a903a61bc609c80c68daf097401d81bb1225183639383db07be01c42788d531a5601f40e4814b034a12ae236836a8017129c005421984a24d02013c9410d4e24ea005c0270432183425580090112003c3be800b0dae4aac3b58dce8daf2f6c3688bb08c1b0024324938b0432371c255c6d50a110866004864927165a2c0988dc7001e1df40eec6d32d41009e2d583db004e5a3c004802709560772013c027029b56e46794027804e036600484ab029a03640eec0c70b0e143206cc3e107aa0862013c7691a0d003e06c800f001230dc2418f2d25821832007c0d9001e077406c80270ed25a0236ac0090b621694adc950909d118de00485b10b4a138c16184e08c1b0f541ef87212905036606c8027001e120c004967f19fa01a461b82471e5a0a8418284bf0a3e382c9d985371a32350468580059aee047c0da80ed000a20343fd40d9801e009c30584831e5a15e406c460bad2633e42428cf68b3f35cc2448cec81b3036400780272c0611da2b2d5b90869156e789908d149911de67d84891bf5036601385ab07b611dc244848519ee036467d4477801e009c2d583db19f237ec2458de701b3036411bc13103d1086609a8139059506460088246804f0f6c01380750b56060e03b81ea81b300240ed8068804f01340078009004e18541138483018a030c224968d09060f541ef96910aca1d9470540278906002402680c507aa0f7c0138183186d009e0048483009a030c0c88027018a0f541ef81fd2706075c06c937b2786088206cc009009a120c06285b107c2030c0c8821903ae4e0c3c083d50b4a1dec1ef80d909c604b411b95c72a3a1af41654219a8fe04bc06c41918012013424183df0b5e07f410c400f890600241f085b107be16bc0fe844b001e11dc0268e8900f60644099812d01b2086610c80308323120c00784770012013403d80c51d12112c1f085b103fa36fc9d6812f01b200c411b8191245108de00483e107aa0884113864f0595086697d938302a9060e9898564801f08dc05184830012060c6f682471e5a0864a4380111c3a003c31b85351c4108660518dc0802300242d885a5290e5984273400f8306028c11b8ded0caa120c0f08d19006a5a143398e1f29123874348800900d207f41318dab03f616ac22585a50f0216c493a8e231e5a147c12384bf0cae30dc18282a10e8214d46a08e210dde1c4447b8901001e1f3440880950021003e47b88fb0f9a1fe400780e8830708dc24182190d06060a228c08728a9060e225847100121e042d885ab0b4a07f42ad8655186e5a14796826324ea0c14339851f0b3e060c7088e390a6a38dc377871111ee1b8c9868d931aa9060e0fe865504c611c400486e50306521c2288e350eda376a2cfd69d0dca36ba2add6991be21b94295cdef2b7236ea10cc23708e2120c10c967d0ec237da10cc009186e3cb4390821888ef08dc67b848319f65a143398d01001201a432a80a319fa0f841ea948903c25a5c165423788961e042d8877f0b560f6c2d2877d07be07f4220852b0c66122c2ad826324ea18ac32b86730b3e017c042808100f611dc675837319ce33c46828d01068e0b440fd8c3b187e08dc36a8729271d167e295848b03fa156c241859f0efe1e04225862b0ce63404b4b8cf28b3f07f4225800907c216c41ef85af009a3a2411292fb27060554018937b01b204b40978dbe8acb4e0c0eb83328ab714ac24584830ca6193c307863308820f6c1ef83392692017c042808700f633ac6788cff1a06339c32f96991a021a44168855b1a0a1d741b483668ab707ec37783470c1a20e411b452b8146120c2958cfd00f64d2400480a30a5633f4241807b009a3a2422583e10b620f7c2d781fd044a4bec9c1815500624dec9cd8dc0814707f432480a28a57110424180091c1614ac3b3875d1c42388c31e86ef1b26354c031855b26d236ac1a386652d32159404092171b8204c42b7850c8acb34ac6d581fb0efa387c1688237187e20cc36a88d68ab71d741ed83df26320dca295c4831b26376400483db07be354c0d9809d1b560da4128833f06ce388c332888504a21dec0048bc7154a24342c0830517824d2c3858e2086cf1dfc3be86772d2902769b4944b20dd0026004809d06ce097c6de448f80c606cc906436783fa0024131864f0cf6097c1328dc11b861e043be86e50db6371a196ce211bda388c6a086ef2ce5098e3c0877f0896582a04ec263013a002412f8cf284f7158413d42619e5a14dc794409d8012097c132809d1b810856b438e2282931e043be907a813b002412f82490cba12240a48655013a477c0c1c7810ef6370ca498dbe813b)))) (q (q (ReplayFast.packedGroup 6 0x98e33d86771b5e5a6c71c414d804e1b940204053801216ac1ed80528083002c0208dff2b7236f2020c0a3101a1e043be949d001e00241ed83df008256e42958def1c4e11040a6849504c638a4161800d0eba1574b2d836685871df45ed89b70cb2517437788df04f31b2c3e64263ab721d8471a414dab7200240658cff0c1a09546d6867b101e5a22065c49902723a22020c1fd0082032c131864f1b85032e00485ab07b6368412a814d00a71264b478e88808336ec0208633001e4e646e34041801e002447091f71b860b0c6878041291612fc13c40278f021dec31b84ad001637ec0518e0b0d22002cb4c8dfa8017002400586370cfa19e40138d1700a608946df877d019634a427891dd1c21009e0058637004e198c2388e0b087a19f433c8e0d00121e043be86a3071a0c946eb82531b521b9483d8e108d47130470985a50ef616bc69f853d0a4a30443548cca8cfb19f46df4679801611c47058e0d0cf21a463728e108cf3002c33c86911a2d19e60058e0d0542198c2388e0b0c66009c007878107c20f543be80db0082130424782cb10fe41ec3fc8da904aa094c67d8dd70cf234a406680e9023635d221ec7810efa36fc33e8e0d0dca384483d8da904aa094c67d843d1bad1a4615b8dbe8cfb1e043bd864f05721b1233cc04d03ae23c2331c00b1bd5009e00580271bd5194e93586e3088607ec82c92910e561cb43e68bed0d462f82013c02708e3002c33e40278cf2009c0ab800b0c6e00242d2877b0b5e11c4329853d1c26149433144718016382c33c86390016003c00486911062345c238848e8d23002c6df4679801618dc3c0877b095b21e47064471a3ee2384b3a40278012009c02b800b0c6e11c400784ad0cf2345c33e84af17a2130470694011b7d19e6004800b0586383433c8dbe8cfb1da470d4679801618dc238800f00121dec41882b70c9212bc5ec8bd10d5a2ea2256c00b0c6e36fc2568d17056e04cc08144ad801618dc01382791c1a00249de8e130c7a003c260848f17a247dc47084ad2cea382a331cbe50d4e2f72247c04125d509e63c0877b10f108569b281e6830701d40c140279a7e002e10a8679095209e400586310cc6009c00787730eaa338c6fa8de10cfa3414b3a88e111be23948fb926b25fa123a33cc00b0cc6009c00780090ef61df410a86010cf21d5433ecde104ba20e4682467997b22f6c5eb85bb0bae17b446388c9231a463c3d0879d077a0cb6372878a842b09e400586310cc6378c6fb8d830dae00242d583db0d22341a005c0270016085213cc027001609e4710874f1c4509e6013832d0c6609e4b3e432d8cc6009c00780090ee616ac1ed87f311c2237c47291f724d64bf433c8ddf19c237cc196848f0d22340a247c65d00764cfc247946524da14442ec84b30b7a22c233cc663004e003c00481fd0ca64ef4408867d1bea374469d8679095233dc01bc067006e06e405046798dc61e043bf877d13762f6c31586790ce236946f886d9002519f600493bd0b560f6c3a78de11a9619f43488d048fe71974331800f0fe62044342467d80ce19f2408c663004e20443a78de09023097441c874f1a091fce0078ddf0d0a0cb612e82531a0636c41968dc88cc7009c3ae876d1c8113b6276886688f307bc2f7432d895204e4b3d4027801e1e043be8027065a11e43318df10ec21db4b3e907b1021198e196876d08f20cb40138663001e0f542d583db0ef61df441c887b0c021f2421a81490fe6368c67a825503ce3444b3a47f38c661f3c3f98cf090f718cc43d48398b560f6c00486918d22079a23cc839065a009c393800b08e2003c00485ab07b60f7c2d78e1f0eda376444286911aa6159c1b68478910b376439383db07be33f40a48dab11030dac128926690730cb40138727001600241ed877b0efa0f7c300876109521f243b6857d083620e470f8e2119fa37640a48dab06d6094410c8341106a2f1c5e08fe10e160e2a41cc32d0eda1df42548761004e1e04b3e8839110241ec6f848818f021df483d887b9a02377436b8d7c90730cb43b0967d0eda009c00792bd1bba1f3c6d748119b4a1f3c6e847f38dae357a3e7c073121d05360a68cfe8a5718cc317852a8e83045c2c184bf0a151a4602684a925f50cb6013800b1c4a38f46fb8dcf065a38d43be91dd0d211ca60eb86f08d2318cc00780090d2220c468d84c1291621ec8fb926b11c201c49698d5b0e521d04abd8db48e83094c12a8de31a0e04e43e747298f021dfc00e804d2512341c12a8db48d2300240198041044a0adc68d432dab72373a013c027065a1b946e795b91c69159602b93aa865b009c3bd877d0c021d843e4876d0aca0cb2306cddb04ba33fa196d67d0dca1d02013c7270016009c307800f001238943b0876d1bb20cb402b82250fe61db43be877b0c021f241ea83db086a38743b68dd90efa1dec30087c91bda00242d885a505c61ca415b8d770a1a33f468c84e90376047c2c484c1146515961ea83db0ac9009e00580090f021dfc0fe860d0c564a5400e8225004e1a443b08e248d231b943b38009277a002c41c88110d2256e415b8def1bb6350c68586332a3d20e600e84a901861d8409c8dce8d2300244424027801207f43bf87810c560074113929500160f541ef80270dca20e444083330d22221667f95b9102122063728305064a) (q (ReplayFast.packedGroup 6 0x27cc3728dc6889f1b142278cdd0b4a1dec226844902623384ae784e88d8b188c3bd86150d8a001422584490a5637fc6cb8def1c6a1da43b687611c3a376c7148ce3861e4c52227c77b0c461854225844f0d8a14ac6ff89f31c4e13c4696444f889a112c66e85a5095a11242278ce309d237fc673844b13e6380428684a70dca37f2227c5ab089a27cc2d2877b0c4618542278ce51a5e1afc6968d310ed21b946954ce5889a33742d2844919c613a46728ce787aa0f6c09b84350eda10ea672c00513e613c46cc8cdd07aa0f7c256802f003a143471e84a709521db43b08e1f1a02377419885890afa096c0bb8d1c99c71dec670c6230c2a1afa66ec77b0c4618542d28449089a337435f84e093af0a9c4eb4cdd8c461dec30a86c50a563832256c7c7004a00ac25687e919b912b62c3856f005e0094256839f12c30694b3544ad8b0e160c256861d0c2a00bc012801d0056104421c83f5044a090c3478e7f12c126362fe85c5131a261a66fc5e30c05337608a94c699b7093494046878b7e14440ad88a883ab0754343498d889611242c1856f0af226044c9898d08a611cc88f4ccba116093c86149f9880e102c4fc4c9b881611f2503cebb140e3b0a61dc7b923f930463dd860294370dd49d14a07890a3b524efc6230c2a281c360452b8a56277c3558a1a97c30b8c5f04be5880a10925f0c3f51c552f768d885f497a344b48a1848522b12f06305967e910f54b43bd888697631f0c8424ba98c46185422684492b9e138c2728a078b9a1afa4fdc1ef126927ce311861d0dbd27061f59246937b188c015843b07c60b8c14f49b7894e1a3a324c649020d2566283902e9283188c30e86df2a2524ee2db898c921b112c224890d1d8a121448cc4891d69244e3b487592969243e3da94a8921b112c224911f03b644ea47dc8c70bd923c60b3965c91d311cc27948c5913217b245dd237084522c60f88948914f1064a1048878b7616e450d4885882e17a40f394b506be0322440c415032a4e8a43fc50d220121ee36f81068fe71fcc87e8eac90f31c2c7a6485f8606578a41cc70b1fad204639393a2901f1a7c274480d8a1640a2402c7650ece3ab23fcc419285d0cce38e83fb06651fceb038489091643e23f2c44d08921aec07c91ea8f9b0fac3f2477387de20149c84753a25a1304783472b87d64f82394c2f90726103c1b446cb8baa2312351c41127e11a462c18980864f0ebc108833483ab46fc1ef83db07aa001434881d50ff600146cf84491bee113c6a6853d064d075619b81d506611a462248df7000a0f541ef802f003a1b2c28f85250d2235340bb8331000a367c2258e09089237dc30e802507321dbc1d78e25245a1a8c98e46cb889237dc2258e09005e009400e844f0d9614f42be8171000a367c1ea83df060a0cc43b783af2702389468386d584b64c72365c0051b3e0f541ef861d004a1a444f9833107321dbc1d78e25138248b4351c24f1b691a460028d9f005e0074182831302ee3532343c44d089e38fc2d9467d993e3f3233cc6230c2a113422484e109c60afc35f466b9192463c9c84663882e563a329c5d7279119263a994e68c73144450346378d563bb2306d0a909e23c7a295c6a70d52275a256c025003a123e06087e9018911c620893c087174a5c1a0925d071511669d3885f071510f6af6923e864f149418989f285871ef4a504263ab0223320edc48b29ed06460c88d7503b640ba130c2e104220b220edc5ff0bf646fa0c8c6010bf217f46c191be829b149422c40d986b23642051c60f28bd02760ad8b1880d301e49c0405380c600e40d982570141010686895f4804f0fc435485bb0f15004631c848e801f051c939400b8d26583c35e4009808e4802002c009001630dc1ea83df000a003c24f8260801f00440078e1280231d8470d400f800a002c0048c3707aa0f7c38083330a6e4dc40088dbe800b002c004865508921e043bf800f251200140138e110dca3834a438dbe804f002c007878108921dfc32a92890eda38f4005805b28b61db400286e51c6900160059685001e19bc0048069000a076c705400f8012002c034800f03b636fa007c75d0012002c61b83270ede0014013849f0eda003c3948d06801f00240058c37064e1d743b78005004e1db46da876f000a0024005849f001e095458a40278012002ca4396850cae30dc182800f0ef61df47098da9032200447068e150c621bbc252849126e233ec6fd851f04aa1c4432988f6800b00240058c3700d2598432a8565060a0a847058d411a32127c41c803d048e3cb467e84bf0a3e0012005c00b004e010434f809d029a028c6fe805319f9028e05180d919f1053604e8027001605346fe82630ed63822131c00b04c61a1c0058dd50c9201043c0877f03fa18ac1618dbd0c92002c6f380090daa20c44de84c11a290b0e00481fd0efe1e04324862b003a00bc0159295001609441218da684c7003c0048263290236f2131cdd507b60f7c335866f1c0a22046d3414d804e16ac1ed8d9303cd02760a68027013a098c005883919f1098e02996991a0102760a680270016027470080410c5e002c0078e090292369c032876d1baa243c3aa8e04813b053404e96990eda38f204ec14d004e01043179699092a19fc007800907b60f7c6ee825d04c6229c04e83691aaa36bc5df83431aad) (ReplayFast.packedGroup 6 0x4e46f180051b3e0f842d883d50b4a0f7c12481d1248a092c6a6832f1b6a0c34ae5807923fe346c53e8e35059a13a45fe8df692cf386c09c8de3000a367c4c08249248a092c6da95cb00f247fc53e89669303386c09c8de3000a367c1ea83df130236d413484db0096353419793a49303386c09c8de30456264c71282811301264e6f180051b3e18d432f868511c2237c91286e31eaa4bdc6a68d5b131b012c03b81c50181261e03c8269270526064b6897d8eb239024b6c3db07be1c9c1b5926683a309240028d9f03a2378c12b824b1a0e36d403c938283a309240028d9f1b9e0744683825b0ede38920e8c1d10de2386a4b3cdf71c6a00146cf83e10b620f542d28d1b059a13a41538c0a9293007416582c701a2484a4a0c4132b790f4e1ee83d3065d24ee00e80f129f524d649a8f8f1cda06ac7a149359e6a39240d48e5c8f43027458846918d562cca276c3e7271912b6ad894a8832319fc2fb401d8d2200740c8899b1282269c2ea95db0b0224b449d915e8897176c3bb85110b6e17b4463918d115a1e843ce8549078e13b20c8c587003b12b44cd801d089606444be81ed1291112e22589349163101c2eb85bb13811eb68c68f0889c30f9c1c284228897112c4cd84ad92820074256897d134e101c2fa93cf118d112e4c684e113e6544c2f1856f089646fc4c984731c02269c36c896c8d2300744be44e18d2213840c8899a8c7317843d644e18d2200744a084e113fe18e44f988b1205118e600e8941141a175c3bb89f30a0222c45008d7b0b72530c259847d118e219c2be89f9140a50e431c44e192821a4427085d11302269c4b384070be24e1446349678afa24ea49cc4070d9e11f2270c69109c1221e2dd966e89c3250449c877b237e17342ea8887118e46342704939928224e446388d3231a21dc4b395db13d5259e784923b144524e62ea963f0be5221e44385f28d231a44256899a916300743678a0c895b0074458897c803b2504256899b0baa0074256899b275e13823f2c2e3249100be3e19172803b00bc00e84ad133616ec2dc89870fca2682311d4db29fd04069d794b0805f25044d38101005e24e43e1862292730074a548622901b1f0ca5441018d9e00bc25689f3101900be01784ad0202266a017c4ad133653144a0802f12da269c4c99553295e24b4b1f915e8c4712b44cd963f0c45243604981248a57103c2954393872648fa468c5d72961202e206966e8c4f3c94b1c90f68c3b3fac81e82d11e2d0076256899b003a231c8c68627134e175c30e46278c4e27cc012c7b9020d0076256899b004a007408085f48cf31ee47434627803a0094256899b020226844b381d58baa59b2080c9fb12910076256899b12ce175400e8679134100761fb87c3004a189c4a48411020207544f9801d020e10e421d89a7137a1b3c09c88d11f1206d476e4779877a4952313c6271282269a313c4ad1336189c4b385d72cda58f44d04627928212b44cd893b0c4717542f788c7231a269c30ed4b112d918563e194028a570e4c9d144499d2e093412d90ae87671de41f14243a0f2332c1258e9284531034950402f8bae174c50f402b87ee5842012c589004a0404256850c804b00ac405876900560ecc05b82e50c3a1854012801d051e0a341149287241100ae31387c30892189c2198025005e00740158243020204e430a8225095a266c311861d0d7e25044868e7f209e1a3c280852a8c4f2504313490d9356271c4e489af0ea71aa4360c5d72305189e2248101026250dc08086a3076e185430e8627295e1b04a628749136e1dc2360c6150c4e160439246a387e61a8a224d1730f861624256899b0892274c50a85d50cf316ec226d169004d112630a861d0d1e04042258449008204bc0e69374820304042c4844c820304045d48941020211343608753089600bc0128449026604a4257957126ea11c42d081a50ed242cc33c475393e6269c36790e689c3269c784896c889b260430e8615089a138448689390d1d13865d48100889b04045d481010d82188c30a844d089204cc09387531e3a138467286be92731da43f4475382021b04093801d25f64dd2360c44d0892138c4ef84e48203275c30e86150d821a3c1da875328ee1b04080826b21c904063a994770d82040414090e4820324e4224875328ee449c225913d13ae0a1476382e5090e040249cc75328ee1b0413a90e48d83188c30a86c10ea6275c2258449227a449c8a8848502024394225913d0892449c2428615005e009400e802b05ca090c11294591375040650789d3003a00ac0808f0312711d4e4eb8025003a00ac6718cdd121a1d4c67082e5235210449524ce199c633823a9c69f0a56007430a82250ea5338e67189d70c3a1854295868f19cb0fdc208961099c71a7c4eb861d0c2a14ac34782750ea71f0c3a9806c99bb274c3558a0e93af188c30a844b003a11243608cdd095e275c036822504e64394670d2af13e6439a4ebc6230c2a1b043a987c30892112c66e86230c2a1b042958ce1227a449c8a8876d0ec2442c671915c8ea70074224802b22c204143a989d71e0d338631186150d82338266ec7690c4618543608cdd19c314ac8b04cdd8c46185436087652cb11b16767824d2155113e20686d902163b620eac5ab0b4a113c3b4876503a9113e3bd86230c2a1afc2278dc31b82))) (q (ReplayFast.packedGroup 6 0x2f62454c5bf1151260629b923d0b16052c2b3497d80a61dec3be87c892db013c2344967800a375412c8d8c91cf239c1b6823e91bb18b46ae48d9a4563d52383c00511b21c1c6c448d9800a09641298d84917b0ddcae048618096071433348379c26375c6a885231a7d1c1e12c824f1b4518b66b5830f1afd13ae701830f1ba9115e6e8830f1be501ce029876900e50e460028db91b0e0c3c6e441d1800a07446c48d9b062234ca0e8d27b061e0c4c69c40739b8200740028d9504f2376402987810efe0f6c3be83df00e633f412b803907220a2c6d5806508ae07442758e2306d60d0494b89b3179220cc91293a71c4218b431586730d9e387a316c77b178e00146ca80390c5a192c93286a91c3913ae6d580051b2a00e46ec825710c2354c0d9833f0e96037c710445784f237640298073072236ac0028d9519fa095c145896d0efa476c5ed43918b560f6c0f383910abe41ba1c8c08303fe00146ca8cfd0072376412b8dfd00ce07441c881a701421fac91293a70ec238821c8cdd903a233f4275845683a300146ca8cfd0072095c3bd877d03a218043b08d770f9238840dd841b061e0e449d344eb800a0f541ef870709d64ec4198874d80b22602275c0051b2a37641ea83df065e13aa383c0051b2a37641ea9557029613aea378d4088af007467e8dfd00ce00146ca82570b560f6c6f68bc1117a35040a584571a32014401880d103d1115eb458e0b026235dc0dd811f146101ce13c85ab07b6115c275807320fe07a2039c0051b2a37642d583db1b56092c33380190096013c6a08ded26ba209437187072b061584711929700e64d4c6fe47079bb200146ca8dab04960f6c1ef833b06d641644308dfc8ccf01dc0608539825a07a2275c457000a365413c8dd900a60f541ef8d5309d60c14198832f2762012c6f686670c82011c6d5824b00de083441286e3252e1d2c71144eb88ae00146ca82791bb216ac1ed84eb061e0c347108d41009614e4060812d03d514e602580210a71199e134936289d7115c13c84eb04d21bc470544eb9aa637641ed83df06d236ac19f8ad3036235da22bc1cd2d110dc6032947c86cf04cc99b42d1800a18d43188d9a84f31db40294219800a366412d8d0083f35a4470541d188ee382a004c047244a08348fb800903f211043bd877d03a21c1c13c8cc481571b4c3678c6880a7014c0558e2483a3011c8fb922500121c2c106405380a61d741b382191c12014c2d585af1c820744683848905a2356c2b3854711ba2f5422b8db485a3086470481d11a0e122416880051b3e39041b3863506e236d4969848900ce00146cf80390cba237c47286e324d64bf42759465013e14fc085811725ae34c21b8c0051b3e18d410c8e0900a61df41ad837108af099c6e74371891219745ed8bbf0e5a4c84a3241d19b9e014c0eb81d11c350d9e02980051b3e16ac1ed825b1b9e341c40b81e885a3014c2d583db29b5086670d82191b26356a10cc5ab07b6559a0e8c27d0de1060e09a94ac81571dbc029cde30156341c0e883671c4a014c16880051b3e18d412b803909124b4c47092250305014e0028d9f06ce389431a81d100a6378c0558d0704ae390432d82192632382424494a325a6069c0d981b911be356c6a6926b0296115ca32421986ce39043b88e251bc600146cf80ab1a0e095c6da828b043225b4419848b244a37dc7aa93b11a990d9e4be801d03a2014c6f180051b3e02ac683825700721e041ef85af0eca38fc9d388250dc608646da81ff0cde1bfc91641d183a20d9c704906f0cf60f6c1ef964328e90d9e00e81d103fe1e043bf83711c4a19bc315836704d6373a0c1c18304190dc60028d9f0156341c6f194a30376360a0e8c33b1bc600146cf80ab1a0e095c01c83db07be36d41b5836910c2199a029cde3000a367c0558d0704ae00e41ed83df00a60cec0e883711b6a0da404286679c1241644199225274e38fc3a681832baa38921b8c5ab07b601fc97043679bc600146cf80ab1a0e095c1ea83df0c8a191cac98e3f2d020c3c5dc41d187b60f7c1b5808306d9014e6f180051b3e02ac68382570f021dfc2d585af00a6021c0418e091ab606cc0e88e410ace0d0c2a38bc3192a08f4b408489252a191c71241d1810e382468380051b3e1d64a518e2480a7014c72081d105a30d9c70441d19b6a199c0298e411bc600146cf80ab1a0e095c01c877f0efa1d3c71f93a7104a1b8c009935b1ab601f42b08d310e920b443388e3c80a736d402f8de3000a367c0558d0704ae00e43c0877d252e20cc91293a71c7e014c03e80851a6238241b884f112da38f4a34828a80a7378c0028d9f0156341c12b80391b6a017c94b8833244a4e9c71f883725fa356c029837103a238221b8d3272d0107462d583db010207aa055c0ab1b9d060e0028d9f061e1d3c71f40ab8156060c1408e25132636d44b38e1b0272378c0028d9f07b60f7c9b78d4d1eaa209437192f71ab607348d48019009e37dc2428e0906e2157c1b581a48157060c1408e25132636d40e889671bc600146cf83d507be008400a80ab00f601dc7048d5b090a23646fb8833264e48941988f551a9a260629b8176830716ac1ed818303a2386c09c8de3000a367c1ea83df1302030a4c9c1d11c3604e46f180051b3e0f541ef826909b626060258d4d065e0c3458841d19c36) (q (ReplayFast.packedGroup 6 0x45c4dd839d05e126ee12481170036008c05f89bb081e10bc4a2809319da472a4ddc11704920bc24d9c9b31f990a0e7f781ff1fba07f47e581ff24d209341418e6a936f092408b81ff0036008c10181fd06ea327c4d9d4b3017d084e17a962c816702cc1098284935f26bc72f8fab03723cda4d7c9af1c9e06cc7b349af835a06ac75549ab8822178ca7a966b298e1dec1fb93fd0f8a595421c87b3076526862f18666933717644cac47309f5264e2f08c1082f705ec3d749818ba61b5a4bed583003246a24b3c3eb26521092483c4730a95207e2f087bf08261eba0e1c1c3103e108a3d6c7ad10d9000647088df244a1b8c9328001257d00762f192c7003a079a473c5e10b8e1ebc0bd87b08583101ca5c42b385660b041f1409b80c204740dd809a91b30d0c19f909090c33e9c1a08f9e906f1e542d087af23960f823fdc0d100a200723e5c3fd1ace150c8fc86b1042905ee33891f90d2605ea383c73f29811bfe04092168daf16dc2f846d58efa10648e043df8a22174c2a543d587be1dec1ea8005065e1c92333c5c50a06180a316c3f728f118ae33a80d90481182e328879881bb1a5406984bc803b007406e459f803a307a29ec01d25dd13ae00e94e488ef00749eb4459803a542a22bc01d120d0f8600e934c87230074a31438b803a53220d0c01d034105b600e816c85a300749bd4295803a3bda13dc01d243109e600e86fe8433007494c417b803a05ea10ac01d0c5500c600e80308413197c032863504ae00e410492bf042a02841bd87cb2795085631a93308413197c31a8257240507e6202884710e610820f5c247098e40647968247097216a461b827702d248cc04081e483a301d40f2414d825e02d20a4c14b0392157c9b0841511b609ec065c399247d01ce12f944480a709cc065400980a61d84104814900e609e400481eb00a605340e882190c1507462d583db042a0f7c00283d506621c1c14a414d85a207e430087070cfe00141ed877b0efa0f7c145828702721d5428787c906d612fc20d838b072207446c48ddf1a723744021945323da05321c8c67f000a0a2c14383db0b5621840f341d1800a0f7c1ea83310e0e16942d7853d03a20e446998d351a9234ec023834108b10e4600281b725b236146c58d9b068231ca1c5c0051bc23674691807b26de26846a5420984f201cc004867f000a16ac1ed838b009e0e44143820903cd0e461c588192d110e2e00283df07aa09e4198807300121c1c33f828b2d1209ec14ac1d1162109ee29b81c9261107e60fc821984ee5a220fcc67f0b560f6c6d4847703f2013c9898219041209ec0e9883684f711dc33f81f92626013c2d885a50ef61df413d8295018204cc17287c90af20db645584e708d10a5600283df07aa11dc33f81f926260cc4010874d106d09ee00283df07aa0cc423b867f03f2013c062802102e220da10cc4770cfe07e400285ab07b60a1c40c81e68413073433341eb83d6014c1048dbf00a6180413c81eb04120f6c1ea877b0efa4aa2104cd750c02598a0f5c27900e6002402987610eaa1c1c00281eb0836357c6ae8d6b1a3e3604316806b071507ae3b082d1000a0f7c1ea833107b61d541b587070ef61df46af8d5d1ad6347c6c08d7f03f6197c316806b06821bbc94b8c7113da31e463d88330a36489446b886f274e082414a91f3007e23d20a4c00900e619fc13c80050b560f6c0f481e729ea05241458287039a199c09690a282f346b45b7414984f201cc004870716290026039867f04f200141ea85ab07b64c640bc800902924cec14781eb010608fc10c8435234e2f2c4c98aa903e22f5a10cc0091ac907ae00480730cfe09e40028149051e16ac1ed83df11ce01fc0f541498b560f6c4ca800902f2014c13c80730b560f6c0f381492632001410c82492d1609ec6878d871b7a00fc31a92d311c248941068761072109ee0249188843301e42d583db08da4bec063881900925a3c1f083d5000a0b1433f85b10b4a1dec27194572561002613c83db07be002403c826911ce5a2c0e6907e801309e4004817900a601cc98c8761000a0f7c1ea832f03a230ac3be8c852d1209ec041836d049241dc36c821886db00141b68dd51b1a380c7028d3d11b251721b6c2d1000a4b4c470922506da33bc67a8f5519d10db636c81491a3a3772004c05304f200141ea83df130e00243b083308013167c029827900e605e41b6876126320b4400285b10b5616942d787fb001236246c5920b0dae33ba004c5ab07b61feca7a951105a21b5427584570cba259c67a8ddf1bc2096ca2e88e111be05240048ddc92cf0b4418786d71a051b5656b89671baa33d436a8dd092cf09640dd8cf9263a33da3fdc67f000a4b8c6b98d5d1ade18b498e436d87b60f7c02c853726be183c2cf923d0042052c904875506d9167e2d583db0ff505e6029827900e64c6433f800507aa16ac1ed877b0efa0f7c2d7897d133611dc5e087610c020cc43e4859f0eaa106c4b38059130214dc0e4935f06da183c0bc920892cf00144d584891baa36344b38d3d03764b624d5c00519de33d467489a784b226860db92d893370f6c1ef807904d2239c0e688190de207e24bec05312fa18046df497d87aa09e41ed843512f9264e00283df07aa09e40298761066201cc3bd86010b0e15bc2bc847715522f545e98bb90d0e) (ReplayFast.packedGroup 6 0xe14a368426824326744cb85bb08360bc40b880bf07d608040fe8121084e21bc8c793fb2c66260c34f893d01f20fe41664121928a07fc101837507120dfc090895f12e60f3cb0486630e4e1d0c4d19419131d02fe1788945133a07fc49981ed017e265c32988d310ee1cac213851b12e60e144d1866312dd02fe4ce82f1017e24cc4a281ed07d6106c312861703fe26dc09083f90d7e24f48bf89a30cc61eec4b9837f223502fe499894503da0fac20d861f0c2e006c0118375084e21bc43a918f11424fec4c18653132e26dc1d7895f017e024c4bf868f0ed613fc767497f8036008c05f81ff03fa26ca329c1ed13a10bc64e689c912e626744e989330eb2194c17880b9016e25fc4af868306fa1d5488a46538ca626241d889d512dd274e4e9899d139225cc4e68653131216fc20183eb03e651b421246538e4e100c1f5841b03fa53c44db896f132e0ddc17a842110da46344298653069a268c4ebc17d266927362c089cc93a316ec21449cd939225cc4ce83eb131216fc4e689a313a21c043c48915231a212c2ba898e93a326744e689a3131227244b981fd13aa25bc1d895ed0b0e27444cb49d588060ddc3b949d38b0e265a4e8d42f131e273e396844a939b189430f89cb8dbe539a4e4c1ff04060e94a5949c38eda1da4b0c417182e225124dfc5bb28d926f63b58ffe83170bd40c549b18b7655524b0c17d0a95256e2eb87a292af1ddc14986d10689254e3ae94b4929f1df420c91ca929b2284214494b880a491a46cc3f12ced21864a588d910c23e8246cc34711b2422a4a5d0c911b23e9a43cc1ff03fa418cb3390ca8e4b1c944ee86a713a920e61d584348e4b1aa43558a188dbb07f4831462983fe07f431496190486257a314c7690191123e20883f7239505c64cb81f112f102762c389450036161c4db87c70046160c2478587013a15e400d802d02ee15bc0b8876f0eb2272479a893503620da60db8e4282e326dc0b883b52a9d05c60118587136e00b42b7896106d226dc2bc856f0f8e07fc0fe839f210a39fc1fa89c5137e26c44e18ecb135102764db86dd0b061f1c3f489cb0b0e0da430b862903fa15e4392809d129e256c4a689571072252a04ec02d003605c430b86290e4a02744a986170036008c2418099018a4d7c4de409d8c2e18a439289c5137e26c404e88788dbb161c1b486170036008c016862902e215e42c187250182254c9af89bd0dba25124e5c9b707ea00b42c389b70f8e4214011856f12c127260ff8023005a080ca8381a4938f45ec93849b7936e0da44b7899d12f20e144b484050ee615e44c448f18f7623c24e0c87724e126f60fe8e6f1c8a4b7c73c852513e1254e00d802d02ee185c314872512a6284c4f78a1102b621e24ddc58326bd26de2c3894491e3008c01685e311e126ce7e495b71fce09347e9493d933a1aa44b148f58bba460a46ec3b9016e4262400c7bb114d1a36396821286d315e42b783690f8218a4016851d0b8e1dec312802919be17e49df43698b0625fc2c3802d0af2160c00d802301820da430f856f08fe185c9af8177128a07f44b7815b0d1a1b7604a89328d1b39347258e47090a39443b787651c920c3c72b463b9c9e3dd42438f7086d315e4314802d0ade147400d858702ee160c3e085c70ef6008c0fe895713e228442f189ab0b66280c1c28369018224f404a81ed25be1d9c73643698c4a00a44d084bc85e307fc0fe8e7f0516257a141c86d24e1048600d802d040607f4198832f0e4205ca000c1170036080c0fe802900020bc41b4870102420cc41f980fd2b55048620a863b0506022400081170d1a048440091f3139a278c149801b005223d44fa877b239603f41fb95aa8d1b042c4f1463b822e006c01481fd00020bc41b480fd1dc60c3c774428385e20a0c08b81fd03fe0a1414582ed03fe080c207875906d50da620a836903fe0bc4101874f06d50da608b801b0052000407e8eee85e30e8c141c95f0506000408b801b005203f40ff81fd1dc63b941258ee8850700041418117073e0bc47734283822e006c01480fc800300041418117004600a408a896906d2042c78843a7823239f21b4c3a312bd00060008283136626a41ba86250c2e07fc1019439082a52cc4ec836b06d225340be863b139e0e9c4e6868d07ee1afa346c20303fe0dac10081fd2bfe0f8c3a588dc874f080c0fe83f3074e1d2c198463b8e4e272c0ff8385139a198c4f089b713b64f6ca0c89dc80030dd40ff820329660a0c4d989a906ea045c0ff801b004607f419d894d000203044e8828b012a39dc7338e690416209437190591ce250e47f8400186ea07fc101950713660a0c4e584831352189430f81ff03fa0cec39f868d13c21b7436890371faa3fa4818863b0cbe000434249b78bae1c9c3a1865313b224a43ef95c52c9526ce4d98415137a26ec10089b7040607f41f189c11fee0a9c7e549c19382008c014899d0d523c549c99026937b26cc20a86250c2e26dc35f89c1239526ee08c81170c4a185c1008203136e0f8c4e086bf0036008c0fe89bd054e399c4dd806c93830fec1fb896f128a0e144bc49bd8036008c73b9027137712a406049b78c4a185c0fe877b1aba1afc1538d7893670dd40ff820329650a0e4db82829073081c41c4283822e0a0c08b89bb049207fc00d8023040607f44d949bb8492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cac9ca400f801e00dc9609032806f0d9c01b4069806a148201cc24920ed00de007805927624104318803700d202840a48e7b038a3f6401c93a7244a238410488ab001a1b9481e820b25a64084043885c8417122481084512059082629b800e838b003c29b8f2c8293028400789871ff9028600793b1208201a43188feb0a6e3cb47ec80a10e0e08247cb8e7b038a01ca050c00f0a6e3cb47ec8feb00d200dc9d89041014239ec244803920424e9c0a488251f2e1b8c97b40a19fd6003c29b806903a601cc7cb92f71066489400785371e5a3f6402c88ab001a207401b820b04663bc2039c05924b101a680580438eda411201bc00f049200dc80580431fb2096c1278e7b00d23faa021c6550ac900de124800f00b2097412c82531cf63f647f589eb0caa3cb40b78226801f27fc8198ffd001e402c05080370492097412c82531cf63f647f5804f262627ac32a8f2d044a089c15a919729e500de0219021014201cc7cb8267001e402c7fe89ff20663d3c01b90412a42148c73d8feb009e051c26d40378142010c810800f201627fc8198f4f262614d473d8f2d091200dc4138fd88143010c81080a1001e402c4ff90331e9e120c2528e7b04ba00dc97e88e5259e41043b0904480e701cc133c9ff206618d43188fd914064102039c00f201627fc8198f4f008640847fe95211cf6013c1334043801e402c7fe89ff20663d3c24880431fb201cc7968feb0a6a4104291811984ee3e5a021c491001e402c7fe89ff20663d3c0218259023239ec02793132082099c7cb8523035a3fac06f867b04d255e2133d1a9028f04e481641198142003c80589ff2066051c7f581190411051e24893188143003c8058ffd13fe40cc7a7865d0cbe19648108feb207a124403988db20de49847ec8f970a7e39ec22a8f5500c606ac0a3833b2919003e7fe89ff2066003c32e8a0d2041003e7fe8d81001e3fac13380a11fb2016c32a929300e626dc112902100fe0ab478b81eb8c562802050cffd001e3fac13381eb1cf627fc819825b014107ae02784a503ae4d8a050c0a10ece4102050cffd001e3fac13389ff20663d3ca298825269e02840f58a0f1cf507ae24182670912408426f936920de513c7cb40a19e9e514c91288e113fe4c8c819400f93fe40cc7a781fb01423f6412781eb001e39ec1388017002a015477887672082514c41692fd06e24b9408b81151e2d09c60508fd903d609c482086510a6a4d7c1b3c49f205909c64ff9033049e18d47a7922f28a508ce26b902c801f3d3c0218ffd009e1294989827d102e075c40c80c506ce26e48208f171f2e017c7789453019a003a0f5c0a11fb23ff408c8e7b04fa283a08cc48313fe40cc127822b1ffa01942449021205a046400b801500aa515477881eb104a1b8c11993930c3907ae7a7945304164104a33800c8233518400689ff206636044fa86730dbe4bb4308855913dd02867fe89ff20663d3c6c0805b0caa09c441882251de20a8401e80a109063cb41238531097e283c73d8255091240840f587f10dfe3c5c13b8119019a3e5c98087ed01d1283e24186f081433ff413889ff2066028412a8a0e81433ff402d865504e20894113831910623bc48ba904113fe40cc7a780a1141f39ec25286f183ae1bc481640a18c62019401e868511ca4bf405092e503563c5c0ef8f96941b197c32c8feb207a021c13390768fb309643ec4a05a6323faa501c5351e592806278903c93ff1da482249fb895240b24fcd26113eb1b9481e49f3802a485a4f7c46b26be27b626984c70a5a16ca038c019002a0692022c071265a01124f5c04d26c5276e1f892ff0f151c1e03789da8dab1024a9f43d58efe0f52159c00505650e4e2f486d484db0decb2b4235881e0e4a034c26d00d1071e0e382348c831904b2f44d18f761c1a06ec4d101b921f635994dc8933126443e49e3800a365a4f0c0051b0d0c2e20491aa854f0fb418542a3854e0a8a4efd4f52a4d0d163bb834493bb17747c6486987da21a24edc25329290586834816093b30ae4ad349d588123c1205ec3e70179136632184d88633001418c49d3881a55724e6c3f1211d26de0029372936717a4a5f421f8c86087a426c3fd109919e61fb841302f71ee40bd8678933b1ed445a498f88261ef4a104295a6660a54979498983e617d24bfc4050b1a164427c93ff11460f04a6948bb917617c2473c7b711cd218e3bd886292e71b4c81f48dd813a23740b846dd83fe1b74849824f21d921ee312861f10f50006000893292df47147f549638e3a09124a7c3fd059900064c7809d091e26243bd8201040625a400083e3129e25fc4d14001891e25e404e898912d2101408b83e507fa0fec21282ed0002258c4b7886f1ac2358c3e98972931f02744cb4989932e07cc4bc453b8a3a14ea4c1c52d1f9d02769ed809c891f1dec247497f88020f3c2eb91832cde1a7c2db900113111f361e7820103fa0b843e682cd026607fc0fe876912be1db473f49458da2570a478c9690da2268a3e6c42d0832194a3a1c6d11e1208b416d46538d3e25e49ec89a28a370df421144ff805253f2178c6d327fd048638087cc817f178c0f3402d817e0bc44ce83eb083604844db88f112d2268c368802d1222260a016c01b005a07f44d0876d0af21d84ad94121933a265c2dd841b05e205c44a2812112de) (ReplayFast.packedGroup 6 0x38b414e871700dd10ae1f095fb08cd0f8626a9068874f0fa4210438b832a50dc0ec8111022605b21b8c5b90f3d000620983f70b9a00021b3c071265d0d8612287c886b31eec31c4353a3b24952190c6cf22e10c4e7a182d196a22a4c0ad8b7e853f0c4c14ad1b3041909f6325869500dd05ee3188710800300040bd427b800219e213cc001052909c600087fa84d300043e5401d80020072133c00111cd08ce0008948844b000449d42158002167a105c0010a79080e000845883ff000422b41fd80020f820e2c0010715068600081a082db00040b641c380020b420c8c00104f505c6000827880df000410a4031800200c2011c06f267100060b8876d000207fc01181fd04861da40b8c02300021b743b7887881b31cf4a7340c3881a4682050c1ed0385027e28081428047257c0118001138600047ff40238046257c4bc83b5004625e40008628805b57b47418334804700b404f841b12be2374000c0010c4a187c30b81ff03fa008c17282e301860364050817102361afc34781c50e4a1404362806c8143030c312861f0002008c36f82e305ca185c4d489ad0da6123c35f80a11389036606186250002008c17186170272123c35f916100461044000813901b2008c171848f0e4a04cc30b86250d7e139c2d4853881b30004011812d1e39030e312861f0002008c36f82e305ca185c2198431085a123c06c86bf0416080c09c81332396185c31286bf03fe16c40c880c2841727144d489ad0d521b4c71391ca840707fc0fe82018ed239fa0c8c4e70e4905c62478022813b1aa40a64023813a008c3da887a829b16ec8c9409d934625e4203809d029a4c5c4cb414d93461b3c34f8979013a268c0a68171132e008c8bf95c307ca0f9c2da85b7200256fc4f8414d829a161c504814d13461b3c427800103fe080410185eb139227944fb8f09125623bc375867f041626d4174822d216e08cc3e4414d8046064400082e1109e0804101895f11e2194c43182250f9a04cc0a6419193460004aed82e912d224ac10588ef0321082e05b820a849b0fe43f7409d813a00b2119c7cd10c5089e149941a844b08040fe894e84170ee4aa742099d1a4284836824d1d6507ae3ac811a838b07fc0fe90b5210e093476d414d83fe07f485b9089049a3b720a3c3f127ba1ab4878411b88923a5c8288255210504662eb966c81fb1aa48c940d98b4a472a014c5bb003745a49c840018002006c011c02d12f1006e499800101b210c41fa86170c4a1afc00d802901fa008c08a893d1e5e3c2c08d903a81b310448e585ab09fd030e4f18dad0496376a050c6a922e1027e000802c810f3c641d38ef280d726f47fa40538b9a1e62023c7c12605010e10e84ea80730a340268286806f0d941b083e2802708649a3846c80231da4817400f801e40544ff90330022120c242848b204240b473d80131ffa4c64029896e802727fc819800f202a00442458e7b205a121481080131fb2014c7fe40138086402c0088483001e40544ff9033205a12148108037091639ec03d8ffd263204e47f5936f1e9e3d5441286e326b60462008d02d001e405400989ff206618cc01c90210cba47a40238e7b007240840338013001e405401d806b013e27fc81980110e82522a035c9ff206600e4810865d001e405400992e88073125400840138072003400980471cf5004e0098feb049227fc8198d8104ba096c7fe900b00d63f62023c9fb0021004e4ff903304aa093c73d80131fb100e67fe801113fe40cc01c8feb04aa27ec73d403993fe40cc01c8fd904b627e473d4039849227fc819803920ee27d201cc24913fe40cc6c0801f002a01fc03c80871e2e39ec810825d20164a4c01c82ad03d500e694982250c1e1844120829f01b100460088e7b008e360412489ff20663ff412e900b04aa3fac12d8fd900d600343729045207a00e494180152ce20d4c1ac9293085501ae32782b92802088c00b80150642249430c829f01b208fa023c047205a01ac77889ff2066003c80a80111cf600ec47091f7291612fc7fe81370a1101ae4ff9033001e40540088e7b007623848fb948b097e239497e806b20424b948168f17067219ec7f580652b2a027a035c00f202a004473d803b13fe40cc033967511c223948fb92fd2916027c25f81170411011e007901513fe40cc31992d30d0a408401bc9ff2066197c50240119ffa27fc81980111fd600dc81080471fb209a432e807927063d3c03587d9201501ae0088feb04d21bc2023c1472cf500de502801193fe40cc0088ffd04a6402c0a39336802300dc7ec8011001a004e2668ffc802300dc7ec804d001e40547fe902d04e6014c09c814d2042295c0618f17002647dc0088ef1056e5882009c8330216004a01bc9ff2066093c01b88e1038900de01b9021001e405402389ff2066093c8fb92252916233c25f82a10416237c3718227001a028c816822b09320ce478b806b0141089e4ff9033049e003c80a8047244a233c8fb86ab2915082e4ff9033038b003c80a8633279500de007901513fe40cc127931f1ffa051c948853f13fe40cc7fe824f001e405401b827d2016011c0e2883323ee522c25f82098a1240b20e2c9ff2066416497b833b1f2e05260e6897c806f3ff40079015008e27fc819824f205a04e41758037292d02867f5903d0c3a4e7a01bc82d244e)) (q (ReplayFast.packedGroup 6 0x1c923e6c4b101b6116a3e5c4b109f11e463c88a988f3f274408588c710820b5a3c8ca4b0f7a1e4408347999f3a3fb438483028f2307bc3648b450baa2744085966d118e23345988841100623bcaf982d7024a1bac12a8b1a8ef31ef435147458702425a392cb9d15321c94525474187de59da392c1ef0b762d144058b9e8e23036caa8470791a224b445085d70bd91bc617c8e908dc7502411f808326e91b7636c84428d8b1b8487a46bf880e4672349c415085a03449634685882630ea33dc7bd22e519e620593168cbf0424a1646598db23f0a133c3fd04cd194e00c851c8c970ec4aa5462ba56a247a314c40722fa52c2311c5e308220fdc3e2862313551896a548d8f0489187e20383e92ac5185e463918d0ef259da2b3c671267a500a295c5bb2ca1149e1f5891085a7214c4208403045a0b4a046c6770119148619d87a910c114561fa87e489ff0b8c8b9408da40e0234040921a89fb028c99e44df8bde07a2246c4170e8a4072228c7b5114d111e35b87988883539c28a85e90882486a222c6a913b509e620c827888870a4c06144418ace15ac18f42dd88321d1cab441cf85ba073c4c884df0fc224aca1c93e912e90b764d281cf13220b744bd8443091a11044cc4443891a26640f887f9128d11062fa88c723f64bcc0848443088a175427a42dd839e2644246899908e24cd422087b9133e16ec2ea82dc88831584a5a42dd839e264416e856112810b76084848d13321b242218445118a13f20e7c44305ba25ec22089a5266a05f40e785e9282e1ef40468e0688830b744bd84410c3e12344cc87770c2e11444ba8727295e0654295899f12e2149c2c0898a839f0b744bd861f091a26642e9844109fe1dd44cf87b90946073c6ac42dd888e0b7422389a5108e24ac784896a888f12344cc85d3088e110c222933525e605f4084943287971c9c3da94b485bb187c2468999088226943bb840708a2185c3938975032a0e941b7822b12ea50dc084896b0db214841e582dc8c3f12344cc85b71316160422046178bb6111c22186168bdf044c08880308a4f16fc29345cb8f6a02922d2c1ff2669110622089468a53044ca1544418a7e110429485d30b4a06044c589750b9625ecb1e899f0eea16ecad289a508a21c9c2f744518ba6111c22192b308a21f7c1e3941c8bdf25ec1cf85bb02fa0dbc2f685bb0eea111c2218445118e219c2be906f1ba606c46b845cb8b4a06044ba84150a5205f4221933503c626942038109233d169622085290886111c2e9854b0fbe232c45b8877131616944bd81f10b56267c2e589a5080e1e7c2dc871b130a0914ad789648b97174c22184470a961f7c46585a512f607c42d5899f0be216e410a89848b5716ec2f845a58b4a16aa2d8c5cb04f516ae22184470ba6152c3ef88cb0bd916962dd963d133d14a6246899889231f240524441891a26642db85a50bb61ddc22084470b6212442d584ff114a14a2248c51f0a7e12342208443092237a46f284950b15124628f853f091a110c2f784911bf117be24f851f0a7e12342c545b18b4a16dc2ed851f0a7e17bc46385ab091a11042218d71092235b22d2c5a50b6226922d2c48d1332169430f89a48a5306a4294461f83e21ef44bd45a5891a111c22189990b4a2692248c4910b1516c608386c9296a1c9c2238443088a17642a488b30fc2536427e45a58ba61b5c46388ad13ae152a1a7c22d069d12362b78991091a16942218445298e16c4b35461d85264ffa30bc40b0e5a15243ef941c8b6305f408494a4891b12344bd45ab888e11143bb85db10cd1146223844308a116962bc898a8a6312dc03744ff888e110c27f40a1812a0282261d2f3063e26ca246c48d0a62130c4c285c50a06264c4d245538f762682246c587091a24c4298894309a224dc2f184470886111420c88010f761ec43e8893f0d921c9c2ec818109e650c42a9452f8f8252a2246c5310b06161c22185e3091a14bc268895103da1eec40085b1205d14be4ae89fd142e50e420a8a1d0bb21692246c5830b0e130c2d5848d0a1225543dd81ed205d12362c385ab08320cec2e2848d10e614bc1f283eb04ce267a246c8910f7612322d5c58312ba285c0f6809506fe16ac3f1448d8bc6160c22186030ade16c44ae848d142d16c620c92f3266a53d491c817f27264382297c4030b0e14bc21245ab821627a22d2c44708861114246888f23f622b427a956d0a9511ae97692170c1e005423545218eee111c22285208a4f110422393910e16149a228c451277512362208443012a1232297c1ed128d130e261852f0a622692297c7b7020e52d433886df0d2614ba261c4c3133d167e36485658f76041a261c441088a1a9c2e083eb27f6247444a84c28a5f041c34c862108324cd43be94b50bc6171ca1f879123821584297851c8ab327cc234453d87d61b4c4884539830202f229ac2f92ad514c62039255113e137a0ccc2f9072e0662291c40d1db1148678485dd10c913fe22888af0a95137e2ee8443088a1b3c27944db8f82178c2e38602899b1b3c76c449987e64a32247c10b080a07cc2ea897f248e10a41e093e7118d1166380918f1361115e22b9133090e451a22bc48b0912448a227c80b0b22113a228c445088e2022224d3911152247c2ca88a10dad10c636c8ed8885b178c10181e6843f1a241089181043e) (q (ReplayFast.packedGroup 6 0xfe43a1951309864bcc20c93350a1a172c3848dcd2a6225744ba471993161f6c18287430a7e17ac2b685730e32143c0b087550ec21db43b485f52056403c0079003204a2324377865b231e26a41a1c8f711fe23e49358903244e238402f873520320d0c2af8f92935318f428c870d2c661a9c52349a58806101453549a387d659da4cfd44514410586233865102c1266606b85b2931715b44c5499788062b1a4c8d51705ad262e4c587db0e86258c29a94710852234c43b848f16922cec2ba872b1515262eabe87430852231c8fd898b091e24e45a5498b8baa1cf497994e70212123c364919b168126262ea84b309e9261e28c84288fb715cc3ed49858b762de24bec5b716e525ee24290228fb715b43ed431f8e7a4bcca73831f0ff24064489897a8fb71d0c4be84510aea12b43ed497d8bd614343a1897d0f9240ba4bec73d114e4bcca73831f0ff205d480c8f4505a21da44bdd02512be12247d48e7292bf406481284850912403c0278e729203013c8e347198bd655d21b0c73d0e960d82223c3fd0e32111a3edc1750bd614fc287895f1e8a1d543e487690ec21db4168800f0f06409481590030cb618c437783110e1a23dc48089030fb61cd47aa8343068201b47c98fe5048e59ec2af81da84330864079803092f3523c52449759e5a22ac166497187ce252a4b7c6a72c6511d62ea919a80bf1214b3a821b08ea51941248f4500be4e0c7394525a2ae45547bc91250a4a18f4377829e8b970d4480c800f204a400c8078fe50c66172a3c6c69901ae12f2067c7af0f62033c3c6416387ce1b3c1c281628a6b0e6429a437385f20dca359c6b90d6601ba10cc219006125ae2dd85b7150525a620384e09233098c2fa431d800a0c720edcec503b6246488f4965880e1034b23444982b6112222bc457140d21f6a1f887c8433086490748bd87ce22f24afd61b205d074606091a903a125761ec94f504312556a0481e892a30bd44a7c22d0691250e10c83e2914b1754014488f881a19620c5c37b031521e61bb89c68e871d0c94e857521191d0ea1c888f211a53b43fc943502121d0c0f98b7b16be21e459e4743911e4234a1c943502121fe4a768a3d14821d0c52842db8db20b6c784488fa87253142388109131e223c51e8a39148221e4528488f821207bcac68a8f15162a7c43cc22d0bae52c436882da8acf159c2f587cf000e52a449d88a48acf1f3ca6a841f08261f3c00383f70ef617a4a5a810724a225042b3869b0f31213610891c305921e3ca9547cf800e1f0c20f47b7871e23420bbc021002a05da2e5c4850f9d107e2e5841f1496161c5ba81ed1531107e00385cb16ea21e420f80070b961edca5a81070ce2171c42685e32c02160c10a873703fa4cf425b943f0ca614749aa91ea90f34f6c4a1888e883f172c0038a4b16ea4f6c4a1888f09a24f6c3e085c7083e161c54c441f90f2250c4a4841f10e6200c5a2884d116655424a4c37f070a31d24a3c3fd116925062a181fc926716dc2dc8cc691bb040c4598ef28b97292c4a08cb711ba250465b8a4b012e322c1f38933000e25042e58a4a92870f9c5ab494196ea292c2478b44927f056c0df493d8da64b4237cc6f902a6147249dc5b9171524de3da8ffe926745fc66a49318d6e1ac4037492587461c74a6648f186fe577a473c5b9101523962ea810b11bf1b4c8cd48dd83e62e6a45fc6ab0dd1001e0038b9c915f1b441498345122918261fa82df23a10d7e34f91ae800f001c2c3835e800f001c304487b8d9e0272304cb9b0c122dd452581f30b7610a443d88c68c130d7c5ba85e9234e292c0f988790c11222622e84e48c130fac4df8424800f2e6c1af800716622d1452586a928261b045c58609173d001e1af8a4b07ea2d140d383b7249253fc16f87bd16362e7c368840d11a224ac42388ef0dd61a0c370810b13a6467c45f822d2522094c0ca8889000e3eb2181c8af0605236e8ea939091af1a7c22d48bf968a2d9c1168b1a914b22945cf460988221ef42f49417020e1824a4294fd2a62184434c801708b616249af9428916f0ab415a83e291672e2c0718b30915f186c31089ca91531a9c3548c12914b2e6c4058b44913f1a644ef435f86be2e72448c0c71cfd0d7e1af8a98911f45fc5cf487ba31a576c5cf487988062d9a433c5830a1112667848b9e86bf0d7c3928b450932292a329c65326bd12660f6810b247621cc4018125012a12620e7c1cf117d213e0e788d68faf073c3eb4831839e3202413c29b0405209608586d310490d7e1af8b749027025409244998b062e021afc725104e1c942e285e3298e59ac084835f173e1b3c3ee8b3107ea177403e8411168a53f4a98918301ae035491c869f254e0b2c274800505be126461b435fa98e59ac03e8109082217147f187bf103e4df436487dd16620fd4409843927260d7c91c48279716531c0848827173e1b3c2ee84b32336133444d83bd2c19209ea6381091fc61b245a288258d4e244437483c1077a4662392c72517350a9e8c787752c660a9c937481787d6101420f886f0eea5944354829324c60a9e2c982a68fcb009c3f2891e8ff70e14aee47ed8812084a3f2c8a11311123e369848e8e4b1c945258b9d1e2616ec5ba8b450fb30fac3c8c5d512950d2e17a834a8e4b1c945cd4187830e227c784409d87e20272392cb9d0f22) (ReplayFast.packedGroup 6 0x1f0c45c49c5a3e2009a4e1c1ef148d24fe1bd893e92b30dfca2049458b7207c449c48c587d20f9c530463781c618da23ad1610d4e2cd21dfc6c908e9089e1df898f044d224e369809c8fa71754178c4b305e11d6e44985ec8c3b1b4c30e43718812501a113c7d306e2089c5a043718fa62e42113c7d306e20efc113805f0eb628cca1d8abc8eb711c408485d703de2514149875b0185089e1df847102121f4c4628f091256211c113865b165923162eb900502011f4e3e98b4b077e11c408485d70b721b3c46249518da623123e9c3bf08e204242ea86d323361f8446685d50f3b16e42f6465b88220b8c316462b83de28f22b9c5d7275e1e7225acb5d12a22c82211c40d0eee1f4a1b8c3710ae60efc25a8422887710ec80245738ae60efc2f5850b131e270a30bc3f505c644d225ac371077e185c25a95a32c7a196a25ac6cf193612d230bc5d7077e103436c87a312561f84405859108e2042427c44b5a87230e221dd63d2af9108e4c78c5e86e310ec2dc83bf0c560dc425a80e308461aac4c792b918dd108e2dc8422896b18ac2b9805f08760efc4c784b486e318ac2b9805f08760efc5fb898f17f2175c30b83708c5715cc21d83bf11ce18ac4ac898f00be1b0c2f587db2c36409a4acc0e30216201a315c8e700be263c3158958896b12d45384959950a4f7453345738ae625624afd4c30da6231c8fd847492b30efc2f5898f0822179c23881e7033a256428386e10ed2157c2f7902912be07724e1c6e10da640a24e0c6a70d562b0a4dbc2e5230921c61eb887088770efc3e189b707ee10ec4dec5eb0dc2142c8b286cf0da62d2a21dc411087526e683a919a936f263c1df443ba05e0d9e21d813108e10ca61f483eb182d0b4e1be82d28397072c1b3421f875e087a18ec329063925063da8940885b1054216468d88161a324b4c1f112d10d861f383608acf017c2b3430b88320c2a41bc7b5106d0a8e3ba82a28d1b060434649b58da259124d4c1090185251602f8a64928716ec1f588ba924b10142038c5e920716e45a048ff974a2c8459b8b6d16ba555410883af05f20fe4a8248e396422cdc4928b6c8d5b0b841ca8211247e08ec47144b594be29bc47f8a72884723649ee86ad0b2e12d21dfc9a912060efc2118943128a317c62e865b1596101c2eb85f311a621dc270872b185a14d461c49458baa40142f988c7231a3c245c84943884626a448183bf1286317432d8acb0baa17cc46988770e5630e42208c57089214d46164943884626a448183bf0baa40142f988d310ee48ec5c744239352240c1df842291ff175c46c442391fe250c54585b90baa17cc469887716922d2c4d683eb080e0b042708423082a068c3938a1b1671250e2dc85d5128a268c5d248ff8b7217542f988c711a647ec43b88ff128626b45454943928626ce91d917916d5250e4a18a9c935b2d243958b3a93571014ad749a988a2240c1df89a916822e4436c95c30ada55f24d4c45112060efc2dc85d50be6231c8c6898b0b7217542f988d310ee10144a28a9f09c22d7429a899fa2f22db24c5d5db169522fe36988be91ff179c6b495370d9223fa4bdc6ab296d25ae0d081e691470ddc1f389c111450efe48181f1152a2a2c2ea83bf153a0fac4a18efd153d250e06c86c90a4d0efe0f89439151e10142ea85e7152a114454f86591e120424494892f03d2079442b887707ae0f3c1df91c920010efe4a183bf151a0f9c93843bf928605f4202863d075e2a1c210822d077d25761f4927092870dd41bb863d151924461f8891092171754462c8c508e9240e481890b01b24bcc364810916e22de42ea919b0d4e47ecad4490b920632cc5bd87071679240e2288b7b16e22cf42dc870691ff042423a47db8d4e309a3adca810da229ba3a1d13f22a6121489447358eda1da4143444183461d1c22047198eb63fd204ac04d00960f4caa6405f80be531439a856d0ae61d0c04a871900be263c3e1896b11fe17ac063850d08e250e43b694090fb523fe529880b14b91bee37d894291c71b7c14e8ffa91070c3c7ef475b8eb649a2336c643288517962f28d688b9719b414640958ae602522abd09321da093c831424b9106092c129959084973f4c1258fe6812b02543a185ca841706cc722409580be1f0c2b694710ed21db42b98575131e0fd43a18411041610d42f5850d0dc20b7c4ec80c7205239cc97181dd012a23fa105c05f0ae600243e1856d0bd6173c4718dcd041501fe03f80750519082e20885e703ce082c06b855691ff2a844058ab291c711c402f48c18b4216a4274488b8c1e4c1a3edd0031ce609447f24731842254ac8e14719a53a017a165c2cb0c9e0b1232dc5bb0b7231721b0c3ef16f10d0ea9784f8863f25ec81a405f8e6a15cc02f85eb0fb6258c3e483610e8617ac286831f16dd017e2f587db00be15b43e487830e3a15cc1a1463d8e3a1c6419943438fb60c143a1853f0bd6143c0b0902b201e18f43aa876d0ed2003c80190250dde196c1a1870c80bf15cc2f5850f0e861cf4007879b06c21f6c18282a10a7e15b43b0876d0ed205848159025201e1bbc32d8731120a242c46091f7244a222c471864100be01b480c82111d12267c58947358e8615cc2e54719aba249621b0c7430ae60d842e5c5eb2c550d862f587190fb6258c3e485e50ed21db41b085730ada)))) (q (q (ReplayFast.packedGroup 6 0xf62f48419282e1ef43d492f3266a53d439394a10fd204440be80711a1246ec2a6822112261d743a781051ea2144c7ed824b20863bcc01e863f053d1ab611380cf17151a5e2dd96328583058c06782c103e256945b842c182c657f40678227200a0b045c5815711a621dc5c78b7124762d0230ac73f29ce198c33a82f9082e59a2160d5a502c7033c5c880cf0c2a058c15980cf044e0b045b1863d8bae102c39686ad0b1e52e2160c697195d058e067861502c60ace0f88b7082c7185441f877b019e10540b183fb05f21fbc1cc82b316e255f431e88110581058e2eb80cf16e2058c5a94697927624e230ac83f019e089c438869716c61f0c35186148d2f175c64b93e9125a2284b1e89330bd90aceae687230d2e0cc4159921091bb1f0c351487193ca20fe067887103e22dc40678227107e175c8028b8b16c623669d7884a907f21c406785d7200a270c5c7883f0bd921c680280cf044e2e2c0ab88c7231a23440678b40907f23248c780270c2e2cb2413c6d1107d1ab6425818111d918de49487df237518561368b528be306048dd44e1a942009225ac2f503d5129e0c0872d237511e68f791ba863b21c430a43198e1646f20dec3f9082a0e6417c936d2ba20cc47ce871f063a071425a41578ba617c2067c1bd06321ed4067815703e2089c23c81070d921aac5ee44798f6a07c459885d32986231c469885310ee57f4a5a8b270e4e0dfc2018181239a4f821a7c39526d90c660678157044e0c642e985b903e24134b3b894b16910c660f88b31069e2e72067c227037a055c0f883190b7217ac06785d30be2234c43b87b529a240bc28585070952127c2538495022e120c73e9017206a408c01d9448819f1ed44a383fd083217a4afe8107296a20dc4a480cf0ce20a1499e95f71edd0c660ab81bd044e0c6423c84e107f216e42e981f10be2234c43b84191692123ca6889b3149e2c7c39f86ad29cd13862dc85d303e22d244b88b5a88f3174c413447591a621dc5b588bd16b50ece20284e0863307c42ea94c31192463c5ce85b912dd055e1138157022e11d420f847903de06f42f583b3063111d60de85e9044e055c23c84750b62045c08187bd03de16e42f5850b1dd6386470b88b301c6174c59784b3261511d63de81ef022e040c2f5850b0d8618dc23a47ed8bd21064a8792f288f306f40ab81170b7207bc2b385d308f2231c8fd95130d92045c2b385d329b2466a315c1810fd90ece28587b5205d055e0de85b9044e055c979810907662dd42e9895116790ece1d981bd0ba64cd40be92f3021217a42dc85ed118e1ef4a0b81070e4e1b24ad043b3837a089c01289d917390c662dc8318869f175446c40258bd21064a7a933525e61df41fb80250946496c1d943198ba617c4464918f2c762de2142cb5702b62e4a0abc157050a06f411385b916ea4bcc2e98b3d02122542142c1bd044e23fc3bc83f508261df42dc82c3149628fc52085d303020bd42f4933529ea17b40d288c711920544429918f07c6587c3158a4f03d61ee49518a3883d710244a7415791c60d3c46e81bd044e055c20c85e92cf24cd20abc3f9037a16e41138b750ba617c4465808f16be060499a923900e20a1417087a916260e040e081bf0112055c0f5831912170ab41e943198bd210643be94f508ed07ae20c83190eda07aca5a428587f21ea44858211075e0a1241bc3f90efa1ed438e94030a861ac441b490b8f5216e45ba85d30be2231c46591fb011e242c5af8b1307020704044894512263a3a4a2c76d12a5242e0be8181243630d408488de850b561414248dd8ef206f21a7c8e3037a089c1a785b916ea174c2f888c71192214c456918f16be060446e87b5128e52d439391bb18fa084c2048b3c869f089c0de88e3121625141a74941a96a1d3c4a086b10f250d3e2dc85d30be2231c42985e9147e57cca0b8a3d148228e4393818106f60d3a4a2c2c30379242e1618a4a91ff56940de48e3837a1cfca7386c9037a16e49798109121523765a7961f16f10f568bc8c05135630fa197c2f9072a08441979599244106f611381bd07aa23740f885b9173e174c2f888d310ee2cdc4d58b4a91bb16e446e8b9f0ba607c42f888d310ee267a46ec8dd173e16e42e981f10be2234c43b833b0542534447181f10be2234c43b94d11192463c18282a111fd239617c841510c60a6c1fc8f9d13c523765a581f10b7210145cf85d30be2234c43b84e116b9209e0f889a2896b209c98843d5928a06f625a88dd16f5004e20a839905f21c7c1fc8f9d038a4e8c0cd819f02fa48fc1248093037a055c9b6832f0e420f5410e80130fdd12d625a88dd11c9253e1c0894e937b06044e548e5844e29440f788e5173e2cdc2e988d9174a1f0c4de48e594a207bc2dc85670ba611e446391fb11ca2d2a476c72d11d927961fb8bb091bb12d44f28227149607bc52587cf0ace23724f1c3990e3a1c7cae881c504064e8a25ac9e313d22dec2e985b9082217b446388cd10a623bc4f58b6d03022db45a588bf08122cdc1fa82e3086a0dd41d583b5096927ae5a588bf0c2e2cda4f4c9e313cb174c2dc85418bda231c464918d23f60f1e3bb84b30d9e474c92a84f30a820f1c40449e3844e2e7c11385d7168a16e408049db90963c2459d49d98d962cc248cc0931231275e2ea91689397024c1c081c09393) (q (ReplayFast.packedGroup 6 0x17443488c6d0c461b3c49587e10b1226546284691a34e1744a1b8109052650b45d14659884249c42038c6c897357f422893350bd2106c0b585cd097206343da85812c0252d408387372b0e07f225cc4190bd217343bd89df096e1ed4b0081fd2969057ea86815f2bd1114ea8684b9234e174422944b9961219642ed955a82bf106c0b585cd28e6057a246d3770919057ea86815e806313942738463097200c20afca9b168e2d64202951b25e61b4c5b4810925a20ddc423815e8cb32b343148b0888a72e8c3148b46840b2ccc22987b50d560fa420d84bf02d61decafe8b6908060dfc210886d10de214c8f98451083252d45cd87270302084c1a68b5905e60fec38e875d0409114e2298ba28c47576c6364539822202dc1d0c16503b10e2e05b83a10715149e1f58377054e57e20b5c16b171912768d394370ba226a223ac20720bd05ae5bb816b04ce12742938407168e2c74368837d08ea2da2293cb1d080e2d1c368847516d208b49e883c105aa211c49595da88eb11d4a1b4523880e4fd224ec26702d6114c17080b7080e12740848f84893b148c0a044538d224f62178c6d121ed05ae133816b19760bc45e68c490da653643fc951b196e324c2ec822d0a710bc60b5826705e20ef465d42f19976302462482932a36324c20487f925e60bc465b416b84ce114c0b585270939177e169837d050514e616b86f711bd149e3538ba0893b127466c853d18d912761de8ba107d617049fd891d112a546ca819359055e4bcc99a8113022206340ff81c3015a087402e84b30939145e2e09358877b0ee41de4417882e145a1dec2e125e64cd4a8d87a9022604440c683bc8a471624283445382d60d9c5d143bd816600c21b3c7b507fa25021a2c417247e4e8cabd901c82d7099c5d184b30bd21fe497991a70212540c5cd8b33168e176430e416582ca05ac01842b3866a1e3ca6542679536099c142856f152a1f1c31180070566176c3518a9d0a463bf454542b3868a2a7a14fc5c70f8a180a142c2b3053e099c54d8a95298e04241b3828485670a7c1338a9b077a0acc1b394c70d8627044c78ad10dc21b4c8ad813121dd0d9e20885df07ee171c3e283670c050ef64c78afc853f099c54d82b308a50a163678285053e0ef47e1429f8f364fec48a91fb053d148e1f78a8c88a7114c1338a9b0f8e188c3618a9513820c863cd86e106410a163678285159d114e1338a9b0566099c54d85e32cd6188c3e385830fd22a542bc86c3153e3f8c40f955f0ce25214038861108d21a3c5448a97150e1aac54984530d0644ba21dc7df0aa110aea02891484cf2a545488a9b04ce148c2938a9f08761b8435386cf08562b3a293d2f30f76200429c883f0212041c20f85b5153a1b244b784b30bb249fa291c3450da6149c370842b0cb2061c51a442b8f82219c8b243458bc64cd420c84d1100259e2133c3451536099c545842b0da61b84291853d1539196629e8b0a8a474b2c3e093db0ece43dc88e82e10be110ae20a92c7021210aa133ca9b0efa4bcc99a84190f7613440898267020e52d40b3873b290a0544b34829d07c60f9454585230cb20ddc18546598a7a2b72185d27110da2104429830a8a4714f4573447582123f0a215ca8b153e101432c43a7abb62a7a1a2ca9b068a0e9c5758abb15920fc42158af308af177477e442b95920f2e97981092aed0e9e54a8a9b068a14f45454345868a2a742e385e30f82219c301434587962bac55e8afb15960fa43d7840505262bf4368842b15c60d144368523074d10ae5659439082a2be496385db13510f2e54883cb15862b3c4e08405052610ac9ec8b0a88572b3c40092f316060bc608485d905e10f2e3e093db0af2160c2f185c70c061ebc215869f0d5647e455a92c902620f2a215c5e30b8e180c21587af0dc205d421d84750da604c409c8f892592490c16887951b261d9422b485990824bcc08492d0907f219c4c947af8f76178441f83cf1f221ebc338874f267a011a41fc5c70f7647e43ca80a30e9e4cf41ac48278bb212cc47448118bce25aa3d5c8ef117d1cae4c780068dab2a3c3968a988d5b2b9c3968b028be317c41be92228be32a941c18ad28b632a3c1be8a868a371b5443684050a3515362b786228a73219ca0f452386ee4f6c56c4513a6e20b3219cd21506724f1a23ac3cb08772b249ec8ad087971b843d542c1881a209a159c7c729410a7ea6381090bba26e2142c4b30a4500ae172802a849721641b84105971e1aa459640cf8206033c159803d020a0fec1608163019e1ab42e987b528e62674a5a85b50e4e092a110c5e908324cd4a7a9522820b040c06782b30d5a401408180cf020a2e3c0ab88d310ee033c3958b70820b033c1608b62820700f43bc8162807b00f41608163019e089c1108103083e0f2c08241038442058c2f480cf007a270c16082270f7210ec2d8941702ea1c9c08185d30497055c46388ad16c617c45c441039496159c14288b302063b82110c0cf007a270c16082270bd61c945238b53200a055c465808f16c62e3c0c0818b06f656d45c4857d16f900f61608163019e089c01e87b509c252d43938b8b020b0acc5a98b630a722dc201ec163019e00f40f88b8f16e21ef408394a10d920274596403da00a058c16080cf044e1ab42e98157118e234c4568877007a2dc423a872b16c5) (ReplayFast.packedGroup 6 0x1b0c124816b0f92069c022911b077609548438207191a321c63f8c8f17f61704b02425584920e3414b88151f0e45ac76d81ab04aa3f141ad90b484ff092414b881504fe459c76b8255216108f6437918f10da463401293dd1e12336211dcec11da6121475c4129981204a4658415587a2055201fc91304a208f4172802505c202a44a282bf266a00fc3d4823b0646539c3d4877d0dbe1a6c1ff8036828f3abc80381b51ed500fe0b58025297617a41458fd12216051c0d1819f082e4bd425781db007d08f64a28251266a009416282e30d8652ec97982c7047a0a5c23d904e858f2fa45d58bdf17661b4c488423d847a0814a92860f04450b1601282c50c924cd417485e90832282ca92816b005e537c1288945266a10643be815d0f4e22dc10442c5804a05ac174802f128a4cd4162819f058e0c8c83b94e6858f4cd4128894502d60ba4012802f058a067c0d18045057e10643be8e7f186e22dc0ae94e725ea1fcc257803e858b094499a84190efa1ea473f88b702a2057418142bf82624bca159d33508321df4219842f25e652d40838285a4b60d5a128c12d25e508f611e825104a6097474a4251a15a09447684205840a0a1412b82591da10a16757825b22250816835908104ba3a2a017c205005d08fe09c806c847b444c75782552135083e3538c8c840b2fa43538bde808b011437b8bcc828f1c3c1028c7e8253312465c8293028d02a617086c2808b0e1c1c48c7e807f33046288cbd0a7a32aa017cbe9179a2eec5ef8bb3080a0fac1c28516804b009425680250cb604a40178025050a2394054804516d22d1c58e822d007e55bc84993ef1ec100fe45c85a128061c74472830507fa0ae419b803f07ae2552100c4a70cc2533a094c0a9004a0a14472802f034e011446195d3047e2da4a01871d060a2d1c58e822d212600fe15c82bf05421e0c85c8efb20a218fc01f820f105623f438686ed0dde24c485d87590ce219dc08d90a5025a04e430640458252009414280450a3e00bc0d380a911ca535c38e83050f062da4a9c876d218e422c303845504825054337823f29e6020c47b90bf0cae43248618e991f4249ac2a3848928c904a60128285008a573438e82b9058a009401781a7050a2394022856d0f6a02a4a6b8b1d16d21db4ae682b9057e147c38e830507fa0a843c1833105e60bf449882010252115433794f30afa14dc3f98cbf253e330a100c6b5045a4a7c6334129a13e3be4824863f0c0e00fc9474045805e069c0548025050a2394a6b871d07fa2d1c5b48b1d045a04a4100804526e211bc22386b70b420b1c1ec823c808b00941fe82850152239438e802f034e535c5a38b1d16d208b4094820105660c6c192845504825054337823f29e6020c020876d218e42f47d08f5b217e011486443258eda422a18dc173064a0084aac42b3804a0ff414280a911ca1c7401781a729ae2d1c58e8b69045a04a410082b3058b1db419a42b3834e05cc17d876d0661080600a80f5043a08fc162908b07ba1dac19b804b208d04a601780250152069c14288e50e3a0ff410095bf0b420acc09482b706361db414295bf0b420ccc1eb82fb09bd0c6e9b881a729ae2d1c5b48b1d045a05cc1928021047e426c84a8ef909822e32094c12924b20cdc19a83d705f61c8ca70412983ce0f64166812903c90ace1428201004a1c741fe80f5043a0b343b6952a8403009414282bf057208043b682b28403009415c82b1005e02a414288e5163a1c741fe877b04021db4af64201834e20bc18d8173002a012c11f82008e6303d4a74423d859238bc07a823c8e4753d40e1432782524bca11ed25903cd02a6142802f034e0094170871d075e0c9c910873105f603d40b988c32b9a1c8c170884d2442070c17e80a9126208f49bc4285804a196c14247af80e21b1a387c37f070a31da142c28516ed144e8348512850b2d64017838507ce0a140128b6906ce2d1c5d189c727d10a165bb8285005e0c762038b47063a2d641f38712850b57f45d1402f804a12b4012828502d60b8c01744a78bb6129a05bc2f9286e06542948397022205940ec80b72b8d1a367e88efe88f3176c346872d030211e237bc38517750c761c28b5882bf0894018402582be52bc012815f0dee0eac1fb870f0e3a0c723c7c78f037606c4731478f9d6206bc7d643cd8b9a0fdc357402596661bdc012815f0dc22a6c4f296132c7a05d45ac96231a8a2d1c58e8b5917460f345b446f782be1f0c3f44025804a057e0af8b768d6b31b4651822d17d51abe3e19387087100964c780248c47255c64944b98b9a2722102c37b192507f6a5a81070e6e52142c0958682bf2ccc25c815f2a1a540c0fe8b69040a0dfc8d1420597462d1c4ab8b6883fb08142e684190bd212e40af81a70ef61ed422894b52c0207f425b89de840b08145c644b9840a057c5c685cd082a5434afe8ba3168e101c368829324aa24ac497884710ee0b5432c822b06ea0e145ac95bf247e1abc35a81c483ef3f449f584e882bf12e420d816b02be173437b950d0e761e3c0fb8c6d0c461b3c49588ef2a7656fa0fbc305083605ac2e6873b022e0a4c5d186d12c6a20ec47595bf0d3e4f8caec86e7007e096431a820d1052208c0fb478f96b20ddc5b4473ba81e196237bc4b915361a46a1c869119aa319c055829309391a46a1b8109234e))) (q (ReplayFast.packedGroup 6 0x17ac3e486e112e50a5e14d920e84ff09fc14b82a9974a0a9e4498b36852f0a5c2eb8581054751c4080429783e22a7c0f88a9d0ea62a2213fc405052e187c13f4297966a221c59b427f8a562e92104c5472045067e4e88ba4832f065c0f98a3d04fe065c0f98209147e07cc20d8519033e017c11e823f083e2904528872d04ab1b442b9419f83e6106c2f58a3b033e29441768254833f0a4c20281f30836175c0cf841f0db23c240618929125624bc08487df108e21dca1b82d512ba290419f834129360a162c08a4884ff065c0f98a3d032e07cc104827f147e07cc20d83f9149e0fac1428a51083217a43f695310da60d7c0a6428583e6293c1f5823d1482017c003841b109624a43ef828529da0844a788a490b1221aca7c428586fa148a13fc19703e6293c4498a3a833f197ca1a4197832e09fc2b38285052e29a4472823f0a322694535819f14e50a5e142827f032e28fc11f851910162942142c27f0ace065c2478b3912c6239411f89032c822cec0cf8b4a84ff065c104841b05da09fc51e8a3f0bd628ec4d5886d231a234412a8a5084ff065c104848f1672106c17685eb04aa2c8c9188b4a84ab0fec3da879721d21624287419f8e5a52e20cccb3710962c9a0cbc209032e06642b385d3033e29e453485bb07d6252a0cfc48f1671066610481970332298453c8a69004e245c4d541998412065c2478c3103aa2fba0cbc197047a07dc0cc8a3d07d6159c2e985bb129506661f585bb0ace174c925894b08062cea0cbc19f04aa2d242dd8599032e297c4d29650832f067c2cc841b05da09545a48197000e174c926966d08062fc20cbc3b10332065c39e852116750956202904d084a21d4450848f130d08f61fc83b1082a0be4440871f1f3a0712104c41b211a0822110d16912dd08261048a8b0442082411e848f145a258c51985b9101628dc11fc419106d08f6110841b04120bb449b848f146e28a42eb83e90c51088610482211456083c51a42218412123c5678ac511622b441108ab50ace18544cb924c8443106c4588ad10b765944b3684450806174c1ba8ac705ba107a104c0cf04121734110823d14d2258ca398a5f246229ca11ec2210412033c202823d047e0ff435d94a920021ed453b89b514f508fe202841b05da2314212886d231a234449b8a7a847b033c2e6947314a21014368851908f9088610480cf091e08844b18b388443123c1048b39019e17343bd83fb0e3a51ccadf869f297a577c46488d306ea47cc43b822117f20f541f493d484431734adf869f080e4c5a104c1f70b7608241078a690442297c2b3818f02ae29ac4648459037908862dd85eb2ca2009c4d2891f0a6a22840ab8724841f16ec3ec420983ee0fac2dd95e5091e08242b3805f031e52f4aef88c906ea0e248c789b10e02083c59c81bd07f22ebc1088220841f30fc0de8c328413123c0fb87e5164507de527848f1691067e2f5841b2b35063e2e9840307d616ec1bf88ba80a31b1c028804b027505ae3be8419020e52d49798285266900de87695971d49002e5ac800b006e0b94171802502d62cca0b6d2dd03ed05ae5d08b47163a2e8c1038f09107a2732005c03705ca002c171802504a20afc15992f3163a1ef408393cd02521a341044129a67a183c8f24037806e2dda054c3ef0eea1e1a022c18f05fd00de5ac8037004a2e8201bc00b008a0b8407c803706ea0e0c1c282af155e50dc8d381950222044c098812d0b4216a40ec816d26d6138c2c49426806f01140058037080a2d1a01bc3e70ee610844368853006e108443680a90e7500de39d933502fa0afc12885e908321df41708b47163a2e542e484b516d2067c0cd848d02be1acc15e82b10572282c1f1803706aa39fa054c2e1266a05f454d951b25e604245a38b1d05a62da2022c0a905d201141bb8385083a04a45608c032a360e2c8d39613184a306c2e888db0f4504a61c2837716d22a6ca8d8690808b2ccc1f38b47080a49c4022886e815302a459983850252101491d951910dd04a6b1b8acd2a36114a054cb33102e2d1a01fc2930d521dd401f40458d520a4c153403f807e0c1c15193f8807f1dd49f9830925aa0aa2017c4e524821184298400b804a00fc005802f05c60b945d58be917762f7c5d98beb07da115a017c03f004a00bc6438c7f191e083c9ec402f807e00943e4816b001600bc17080a9297638cc7188045070a30246588c49197632e409483ed27ba0a4c206842a808b0094a5d8045182a3334658832918b6249432c8293040b0a9c4374045804a011465c8c2318d6300411e8658808b0094a5d83ef0b8209fc3c58915124221dc32c8c091892188c65d400b807e0094102800b05c6308c5ff8c1517ea30941f784568017092401f802502d601140058c8d190e31fc64783eb0b82083cb02400b807e0954124816b008a00943e4823f223608fc124816b008a00943e4800b2c26447211fc24902d601140d383bb047e0fbc13f8cb127a2333a11fc02519720f9c11f427f87de17043c589151242463443b8659189232ecaa9962884ab05ac01282bb07ce08fc353831d199d08fe124816b008a00949e88cd8840b00fc01282a10d8652ec12a827f040a32346438c2f191e0fc416093dc840b009415094bb0d86081c84384330ed208fc102427f8492088c8ee961304fd095601282a12976) (q (ReplayFast.packedGroup 6 0x49647f78f4101860c740dc8262866308441d782870c924c1410f431d94fe224c53140c395e2224c55d406b811200f407d85e908320bbc15387a925e64cd4a7a87091b9a46e40d2805f211a1754061871900d64c9433e42a787321cfc1a240c3974e59b45e74089807a0224061809d054e0c74194817d0822473c17189b7298a23742c0947106620ccc602889319490cce1998c1d1126334a199c5d30bda231c42088ad07be11cc1998589181d0cce369889306e22fb2198cc211126335a194c411239e0ea49ba8111022604b41d0431d8b022374a38870686372dac4498b26854f2dec04e85750b022d7c5ba89cf16e5030e01e80c3011108d64508897230e17b2061c0c30822502ca6287cf282208d45d282a70c1208f45908b6d045a29442089411174a16eca0594c50f9e174c08586d305ae457c42442a78b76174c2268b36846b1044a08940b298a1f3c107c5811e120e3c2e994710bd9030e5bd8a430186017c5ba823d16be212c49587e10e5a1b64085844b13362dcc2bf8b6e818750ec5944089807a022410780c3153e3c24493918f07e6104446e83ab153a10d401382e31511030e10780c307e6104446e83ab174a10d417182a68187083c2ea840d082226dc1f988dd075610d417186d91e1224a4495892d10ae1f7c42388a1018607ac58f8b9d166a27547808b6b045617b411a87290b1e4f4a0f5c5bb0bd9030e208840d0bce14d423881e7021205f406192d107922c340f58b26841f2a440b1831b0b9a083c5bd431b96f20b062dd870716f5022601e808884c7042c131842881130b0446e808885832a445bd80cf01121734107d5bf0d3e1b02044c08915220224107831b1485083e5bd808981122a7c15d8a9c811302242eb8f09125a228416040898112017c59b8a512afe2e92044c0070ba60eac5288ba503de16ec0ab88c7119a47ec401810b041e2c8436987dd132a04943cf8b37170e022411582df2bd50c6e0f7844e85fb293c0138a3a858317d42f681ef0a31083e0f78918832f24b445080538baa17b201ec03d00a62ce201ec40500a6083c9798109007a065c5a983670fa60a4c592403d807a083c99a818d0ff217a40cb81fd8f6a17340fe4197832e00f410780530baa546c3698b4d266a05f4979810916b616ec3ee8b25077a0b04588420f80a6083c5ae85d51e1224b4450879d16a50b565a683711621083e0cb803d00a6083c3708b5d0baa3c2436c892b125a24bc42387e1114221dc2ba8b5705fa0b5459282450e36407c5aa42d5880a0fa4149895d0452127416a833d16990bf62ce8e0f09e614042398b50841f014c5ae82bb16b500f6029820f007a2a32107c2fd041e10140298451151a2d5c10a87b503e2174c5aa87970b6e0f94923420f80a62a340f8820f16b50c262eb86d10d56452a17ec05316ba2a3417e8f08860f224c55b42f98226575a0c7c5810efa17a49799335031a03eca8985cf26ee1e34804405380a6065c0c78575168a175418392f30212160407d94712a2616242f686c9167e0be44634307968a027459d8b4b0e5a112c17fc58116850be68fd8994831f014c54581f105f22d142e982ff01f62d240c785ab1676232430a918f004e2c8a17fc98b05fb0e3ca5e42f983e214d417c8451169226fc4d642f983e22d2c2b68b430b6e24e2160c2d311f5098628094ee83f302bc0a1409d882a0be4a1b8397032a3a44294853880a7065c04e805281f70fec20c871d0f6a20dc07d409d813a08fc04e812187f61c743da80fb8f26041c3cb84fc813b03ec9799335022207fc1d8809d2a8a1d843a794b4813b4cd4979811103fe02b4084951b0f52106c1d8858128e2244ca8991950d920ba474785d50bda231c4208121013a2c32090c40525a22eb207dc0fb019e048429e8a948243033c54e40fb858203e41fc85e908321df4202861505fa0fac07d820f03e24bcc99a94f50212044403886d3029a11dc34f829104c20b642d881f881f70fac2dd861501f2101406c86c9041e07c49799335022205340d0869f0e62098415f85b1024203ea17ec615153a2dac0f888f0858f0b7454e42c1880a0b0416381f105bb224c54442c7880a083c160ca9d03e2413454e8425056748dca5e429b8a02044c2f78225111109fe0f8818e84ab066c0b440b7883254dc2f282dd0e8e068c1b983952799014e0cb827f00a602dc4b182e50aea1604abe8b9f1722174c36985ed118e47ec4138589170d02de02980b70bae258c2c088d12afa4eba05bc96311ca033c1138a950daa16e412a405385820fec05b8b370e3a15d42c08b9f1732174c2db8053172217b43d588cc80a7014c34f86d30eb61ba205bc2b307f602dc2ba858105362cbc59389cf16610a6e36888d1125e21dc4958847080a0a4c14d895d05aa1aac5c48b6317160d0422542b38b9a0accadf42c185820b1c172c0cf153d0b1e2e695bf153e2cdc34f81f113560b1643986d323ad0b061fd871d0582033c2eb8a9512f62a22160c05305671a7c14dc405262d09fe13f8197083617ac14d82b3076208f45b687c90dc21b4c87b911d05c20df459042b385660aee2dd8706856715d411e8581173a2dac4e78b9685370a6c0f88a9f053607c413f81970bae2a741f582b31dfa2a52159c3eb080a03e44688927125e463c43b86971362108434f870104c206f42d8429b8836) (ReplayFast.packedGroup 6 0x7f413d951b00362e245978b43041e2d920fec27b0ff2546c00d957d03fa2d145b38b8b1662083e204829325e604243e941fd8baa4cd40be92f30212546c10782d90bd607f45b8420fa66a05f49798109041e0b6625985ed118e47ec45684f92a2e526a107c00108362cb41aa820e84f7006cabe82d9298a0c24a1b810904f6175419285ed118e23248c691fb06af3c241e38b408613006cabe82d9298a0d5c5b38b9f17162cc45a2840b06110d5e2ea8325275e276a192cb91166e1b2c18dd4af17490b6600d957d06bd09ee5cf8b8b111e2d12107c3ed16822dc45b1837724e1006e16b801b0b6e2cbc2db8b5528e216342da8591041e2e642f492f304f6004c084897d080a1872107d471041e52bc4be420f8b6e1644203831b16ca083c5c982d928690c6e2c8943705b304242188012841f164c434801282432de40f98a4e80370484000831b064a4bcca8d94af0212006c5978893172d006e2ea801b166a4e44369820e8037175400d82930baa2dac369840905b10c96a57870705510c6e00094af06e10486090831b06562cf218dc31b286e546c192431b82420b5c1ff800106c20d5c3be92f3266a10640be818d06e2101418d82f506ee10844368853069a1c9ca738373a6ee217a1b8c5d5169200a45a1412186be4cd43fc818d02410d7e1ab9437064b04242ea835f0baa0c949d78340864b175459b8b4b0526101436982d9864a0b621abc00106ae2cbc5b98b9916ca2d0c78483e92c820ddc46a43578baa0d5c1afcb7b02022cf21abc5d506ae0d0449688a1203d0d5e00083e72c8217545b6837708420d568af887486833c244c5433f83e62dca19eca5103e62dea19bca9f03de294207ec3f101f90cc62398988865f1f6c60c431d8a5a0f0a183c1cd26690c0e280925285af0c1400042d58b722a5214ec53706690a3625e8cc884c71d9419a420b835a082a10bc2172ae502367df9111035a3e02042c085011902e6309860f0e91027e59888931739022636b8b9280d703e4164403d8172027a009c5b71685000601e8001002601ac0448c29295e30c413180270a2a2fba131c03d0002004c0358089185252bc61885bb13ad022659e84112b3e52bc04491ce841f08d448f406b8026000401e8b39167a52bcacf8411281653143e785d316962d242dd806b047a236459d406ba95e567c0354013807a00040098b39167a23743bc841107e60eac21a808985c601ae5a58b2310f62d22009c001167201ac00082630026058c5454013951628f40f784b907e602242b3820f1192232c302808f03de2d2c5a4863d0b762cec00981bd161e1c841978b4282332d2c5918119169102260f780891691098e3bc806a841f07bc2fa408983aa2c8a035c001007a2cf202ec9bd161d000601e85eb00ba022403587f900022d3c0fed335031a17a4979877d0f7a4944a578e870b021e342e79008824317a40fe406b811201ac02e81210002089c3de94a109c2033c10740c38962203a000c089024217a4000806b00ba1ef4a5080c2841f0c1c56e408980ba2d7436c812100ba01ac370808907ea104417184350c2e0ed43718b110a8a2d32044cb5d08222c94784892b108e1b64061802b07ee2ec416a406b811201ac02e803d041e2d3c1fa951b266a063420c85e929ea4bcc3be87ed1b9a0f8c37d830284731ef4956420f80ba2d74044805f00d600f402e8b4f295e083c00342318ba60402044c06b00ba00f40448a7514c252bc4498a788187030c5924089846201ac01e805d169e4cd40be94af298a001c2f484190bd61ef4a0b81070e4e19c4364953129fa1b7c09484bb0472116c04442398ba651c413185ec84630174592943b16b902265928b5b28262d4a035c06b00ba0224090818f87ea17a4aaf92510f7a505c2f4841902cb1df4a75829d0f31048602e803d169d030e4498b5a80d7017451f805d007a02242f48b4f2abe1ef408386c900d62c940618b4c80730a3401c91a88113017404440fb9b9a5992044c06b0bea231c8c68f0916b901ae54681ef147d017601e808900d60484acf805c811b023497a94e680bb17ac07d933525e604440ff80ad043a063420c85e929ea070c02e8165285e1df41d8818f29e2192caa294cb08ba1c5c32983c281f74cd4979811103fe02b404e87a9076203ec489919505d23a3c18e8bce824301ac044959f024200f4044806b0b021fe420f8599148608fc65a85d312ee2dcc5af8b7902161b4c20485ed046a231c48f884911e647ec16b86cd05b21ba437584fb133608b411883c10c5e4b4c3c488e10e06213a090c08900d6567c044803d024102de11c811480d7022401e806b25e604243bc833d016e175430a83310da62b7c553822d05ae0c9611a8848816f0cf41fc8779266a4bcc08884190bd253d405b861506621ea403884eb1f3a0c94a7540b7867a1de499a92f3016e0364453835106620c965af8b13066e0afc192433d8ef20486090832a864b08b41c0832521250cc630a87a905c20cc219bc76d0e890cce34186ea86572de44498b28863b224c5d3406b80d61de404440c38812030a131c8c702165682061c2930baa042c96893ff109216444a6406b811217a420c877d007a03ec03583af25e64cd4a7a94fd02121c246e680d701860694331841704561b2416b908d256a2122061c05f044e0cac176897d211a))))) (q (q (q (ReplayFast.packedGroup 6 0x28942478a8a81a302dc02e8a90816f0594075801b0ace07dc1aa85bb060a05741f385d30bd6063c109924b240a252c201869f04422cec06893890e7e065497983a5016e0dba109c94b147907de182801b01d605740fb418f949209ec5a1416580ba03ac00d856706120174182801b01d62de40aec4190f6a57f41fe94b50e6e0592068c0f301a24e5a081c22700be006a02ec00100ba1ee420983f7060a52d42518685266a4bcc0b5815d0ea2218c3d9965880bb000402e81030f7a263c5a294a1013d040e0c7810300ba069c209877d0a7e084c34385e90f7a5354a0b810729421fa4a7587270d921a644ef85c906e22c645b2824b165d084e2e9805d169217a497981090da608d442d87bd29aa505c3f48b6b0e4e0d2c58f405d8e56063c000821303de0bf42dd82d702ae231c4658853011e1ef4a6a81d505ba2c8c59d95f300b90b7620985e90f7a5354a0b872724a218ac16e8b2685fb1cac0c785e9042607bc0008b490f7a5354a0b85f516d61c9c46382f506f610240c087e6842700042f4818f05ae104c3de898f29aa505c9288007147a1c9c52084090302084c42a918f05fa0b761fa81648587116c36987ca831f0b7416182dd00020c140c741658bd2059216ec01b15160de400d82dc86f3006c54e424b84960d2e1bc834a854b104415243cd85ae2a4459e8b7b169e033ca6a94b5042a2d7c3938b730302102449f881b04250efe3bd8a9116f6033ca6a85e9020e1064a7585cd113d0eee90b817f0102078a1d3c15b16e50e3621d889c86cf020409d426d8b3613ca130c3430ba607f41368b49174a2de43698f0902021044495892d0b221f8411a84f30212460c23981e90d3e2e142d4826084db000c00085d303fa58f4b138b7b167a1b4c594826d1e1204041498b5f12561644a1684150a521f8408484f303d2078c23985a903360e345b74357969609b459d42d985b22cda1a1c00303e20004198c7fb29790c961c281f1080a250a001c00300010b1e1d3829b864a266a001c29b00060d9c3c180eb15222a2c16182c685370d9c2e9802906ce000c20c85e90efa0fbc2dd85d30a7e07f40758a8b152e1b4c2e491930d3e4bcc99a94f50212021414d8a8f13be0eac2588342853704440cd82030536057c2318a93057e04bc489804080070d9c00185bb01d60cc4214400386ae000c1b343a78afa2dba1d0c3f505c652840fac76d0869000e29f81fd01d6045c54881f510421fdc2088a9f0d9e1e0c25f81170dc22a2c163889307ea0b8c30b80f92942000c21a86d50eae3c321b3c367074203ac54e43a18bd214fc0fe85cd042a1ed4a7581070c4212dca1f83930a390e361128302871710441c5436786ce10440758a9d07170f340fe436786ae03ac54843578ba603ac54f83a70d9e24ac3f083570b2216dc2798a9708e615f4549435781d6065c1d34331918e46345458f09153d0b9620a807083fb03ac06782271532174c16a8a950bda23248c788c723f60004545961f03fa2a7497981090f6a0b92178c5e9082d0b961df810683fb033c1138a990ba6040417240eb803614540fe80eb00022cf41788b7b25e61fe408485d516ea257c5b883bb16f20c261aa858116e50bc60fe8b3d01d6239c4688b71125a0eec4508985085108865a48741168107f6075801b03fa16ec110900516920cc41784221844207f4075830912060cc697986d3021225fa184c221121e006a110c1fd0b7200041dd8b910442240a0fec0eb000207f42ea83e70b02252c1b841fd83fa0d9c00d4221871623420fec0eb00020f9c2ea893912962d2a075c01b000203ac0fe8b71167a175411092f30212237c44d918f2c3e0d9c5bc4221967a17542dc810116f507f600d81fd0baa4bcc084951b00020c241b3822116922dac45188de8613546c00080eb16820e345b1888d0b022e220fec5d501d607f4110800107160d045c841fd871a16e42ea800101d607f42f685d5118e0e848c6943909322d120fec5890b7217542f685b90baa000446388c903fa46348fd8357286e2e1c084833081d712fc1c6800101d6546c2ea8581061200a45b9430980021e0c18485bb00a50c2646488d3231e21dc1d583088443170411040318b9200c20afc5c902bd0f569dc8512877b10541de43c7800a22da18cc5bf06310b5606782d48207069c0814297800230ba079c0f3052d058e0d38162819f069c06743bd872e1bc21a9d33503b90a5631f829483d71b3c1a940ed893e27ba075c01b01f20e343c181170542069c2f587c90dc207ac0fa8b3d10421b4c3fb8f0f000703b400180ea83d71604000838d077a17540f5838c877b231c464918d231e0d049c88b98871b006c00083bd16e22e3c5a0838b11a20d9c5c8438b968210141f3892d125e228443b84ed071a2c5c5b1838b2afa014a1dec01b00020eec1b08b791692175436982f12a364bcc5b58109071a08d443a42f196921b4c2f587c9174a1b8421f8f0905e2140449582e1170a23bc1998b1e877712b400d43a191a621dc463918d07420d04a588b3c87430e845bd43ab87ce0e320fec8d310ee231c8c681fd13b60e861f3838d16d90e3e354904e871b100cb27435f8d5233421aac66b13010c9644c805286132dac9c88b6485b32d741038b208037160400d427b83e6252a0aac5a702a9083e43c8f0883fb2dec4258b5e8037) (ReplayFast.packedGroup 6 0x499a92f3022207fc084951b0f52002c04789450002540c2c080b3055e1dcc64e8f20811f000499a92f3031a546c20c877d004a0ffc1b99512811300042c380250f920004005805f8002584cb0b405d81024bd2029c001092100ae26b93b88053000414c40278002029200dc7c104d1004e0008ca3030e3262001c6a90d4e301a000c013000207c400d802715161eb4009800103e2006c0018a9905ae2a34a1c83ab151d009e00d8013000207c40864003804e004c00081f10005009e00d8013287a000200dc013000207cc075805d14a214640cb95da800300ac00d80890002017c047809100a601742ea841107de058c0138b452872179c23882a500522ceca7a8109022206740d08b430816277426682250b92118c061402780be023c048805307de01740b185bb0f063c24493918f27221e2c34f80b7013e15b40138b2e816f03e417194a10eda0b3a029c5bb00ba0aec1ab861700a627145914091811e01745a584110f060572047c01300be07bc02e8337057628f202fc05d153e175c02f8a8a81132cf4015805d0581017e2dd8100803700ac00088a505fe006c2dd80eb0f06017c003823100ba00044528581173100ae047802b01122de400981ef153a006c3048b1f16922344368892b11de0ccc2c48b848113004c04781ef022e00ac04894af011217344f295f1151e1a7c33c40898bae2a5404482d50a81024604781170026423400d8091016e12b45b840b7811e045c009908d0036017c20f802b0bae1502048c5b912fa036c5b8408f8056023c5278b790d9e175c5a488d1125a02445ce80b708e102462eb805d04c20a8a047c02b011e0e2c04840b7821208d2048c51913ca29040cb93e8811f00ac2eb8a4305ae2d3c0478b5f167a1edc468892701222ca421185930bd902460fe80db12fa17b2047d43916ea00ac2eb805d167a09844be8100805701745d28013005607bc08b805d067a52bc54f402b80ba2e9405b805d16f60b5c02e80eb153e10441fb81fd0b9a2d74406963d0f8600ac0ba815727ca0b647ab4089819e040c54c403982e200e2009c0d1011e2d240008091002611245a1805d1696045c04484110bd61b8408c86cf0ace017c2be850d167e11cc1dd913e81230244047808901a228f45a486cf03aa16ec64d8b230c2e2cea047c05d0112004c0b185cd07ee1044357408980260004048808912d20174436918d068102260688b3c802703440098a8b003603ac2b3401381a22a2c2c0801301a252bc047401381a22a2c00180910242004c06880010036036c0a680890a3224e20a6c091000603440af8a6c82430344481814d127229b2009c12100260246068809081132d242dd808882bf1604009414d81a2240c0a6401381a2004c0008b3d0113175c044414d8bae03440008b3d0113101c044412181a2000c51e40d181a2103436c895b256a24b2079c195249d036e02e85eb0c49034600080f3029a1e0c22480d1022e036c00381210f0601740cf88cd0216200c409856b170d036e224805d01b62e62068c0d1029a1e0c02e80b7082205761d082a882b30fd417181f481b7045c02e81630bd6174c2fa810b0da6231c4038bdd23f6036c34f82c282af056c5cc414d829a034402e963d1749053607981a700020c140ba805d1732056c37086d31e950346079800101a20acc1d940f380ba2a7c0a6800101e60fbc0758159082224240ab815d003603ac2b385d30b7617ac2f99205119a1a7c401871108b50576075801b000203cc2b383550241056600080f301a20fbc2dd879082af03ac05b414d81e6043400081fd0f06040c00383550b02048602e8b9881e7017454f800101e60f9cb298be4821b017454f40f380ba0c6c068c05d16f502de02e8a50812301745a5408f80022d241aa8b4281130f9c925405d800202dc02e808903e24bcc0848b3d0baa1b4c047898516f200a45b9856d058e2dd2047c08900ba02dc0d381f10f361ed422883be811302dc04783e7011216ec22480910ada1754068894b168903460478089016e0e142dd844507ce112404880d1019e174c0ab827f064a232459d8b23231e0bc490287890d921a7c38080f30afa042414d8b3e81231e445a140898112023c06880b70ff60d0c2148b9d0ada51c2044c08f01a202dc0678451042a1fec1a185d50111023e02e80d1016e2cf40908361130a2de42248b7306561754214920511921a7c35286a1231e1e243808705011e15b45ba408f80ba02dc0678429118e47ec07c86d30baa023c08484f9053612c41818b6e811f02dc02e80cf0852232c04788c710a61b4c4bb921b02fa03cc5af857d05ea0dec31584090e5e0d245b781c1037e073c117829b0122056408687d681e703cc90d80f905f2066c101815f08c60afc2d680570591048605b81a700ba1e6c3da8451079a2dd2068c05d016e069c068908d0661034620c805d016e069c97985e9211a063c1b08b79089203445b940b780ba02dc090908d00062a2c54c845128722a742b68a91151e223454b4121816e0174075801b060a0574090814d03e62294142414d816e01740758305003605740908a43114a160419f40d1948617ac59e94fd2a621b4c41280d7029a235c5b840b782ca16ec06880b70fb22a2a0b2c165000602dc54c84511539063e2f4841929ea4bcc99a87b50e12059a0b2c0d1016e)) (q (ReplayFast.packedGroup 6 0x53ac4d08671064618442c186a30fd215e4111868f08ce161c351816b2b4a1fa4042826102ea01c4062815b128a03220adc2bf085e39fc3d0863b162902ae2c186e1298e04240ad8411020e0eec3e389a1294202ac0b186d10bb6110c01b41638d860844369914908e62e1a055c6c30dc202ac5ce88a922e1041e2bc8b43020e056c15489a129421b0c14f822106420abc0b18b4a855f0a7c15489a1020e5284110858704c249e43518b3885531f1c083429f820e2d240adc411298e178cb2a8131053d041e0ad81070af231942b78c610bb6311436795db125224ac3ef87e10552160c62742a988e6266c27981090b362584921415b8af24cd40be92f3021215bc0838c610bb2154c62b84b305521eec0ad94b509ea1c9c1c64107820e15bc5a2416390022d12083c511055e17640b186e1020e16f425982bb16961ddc36795db124e20243008e3a8577058c08384b30b7a1b842ec8511055e2d2c3bb86cf2bb6383c43242b3880e13320b1c59f055e058c99a817d25e604242ec80b30b06507c979810920fa0aca059c0b32862266a159cc53189a0acc8cd4163a66a05f497981090a0a058c25994a508e62cfa0b1c5031681041e2ec85110a7e0abc2c385e3020e1414281826118be313436795db02c608044948c390fbe1054ab3854a820f178c15d810703cd0aee20a82bb16961b3c1008b3a8577161c545410782fa1b8429f82af0576317c4d085830f821da413b8c5518de041c07f84730b7e0fac48a832d22750aee15795db12521f7c0598583167d0abe2f182bb082a50e40f392c7188e05f408484d118961b843bb86cf055e310c2818583188209dc07f42af8a2217642de84b32336529444d8473055e202215dc587159230d4163933505750b1e61a858715920aec16389a1188652d425992f3021205f42b08c47294a160c2398c40858f1eec61a858715920aee625856f2b16311a157cc410a0a383a154c5830af2313a0b1c47318b1056e2398c60820f463445695db016631a2050c5e30f82171c301877b0ade1d9c1d19387008e0f3c96489df01ae1324a12403782c60b1c0b1856f03320284597803702c62cc434382ae814315e40b1403782c615e40b1856f165e06641828107166e058c2f18b3105762a240ba815b08f22c9c20a81e903ce160c5958687166a171c2a686031652101c1f3838501423dbc51d835b0ede0e8c098812f006e2c320ccc1630af22cbc15481990ade2cc20cccb27020e2cdc0b1819912521f7c25382c685530b4c5948107166e2c9429a8b312bb6058c2f18579165e10540f3817d12521f7c2c182a885a72c940b182c38f8e1a8a083c163020e1efc20c82c306ea10e41f98b2509a22c9c1bd82c68587058c16182c78b0e2a22161c163020e48d459a88010ef215e42688b31164a2cbc59383ef0e160bd418c815b062d041e59482bb151210643be81630bc607a40f394f516461eec2688167020e2c9c0a8925b06fe0b0618583e507c50aee2c381628567538c44d42af8f822cd2154c0b316550a6e14d8581039d0a8e3de802685370fc43c585bf02990a660138120850b19f4a2692e284431aa43538bf2835b3ee488481ad1ef1085649a821506d2396a10ac1b91e6a3cca108c32f0d560d7a0e0c221042a062c14b418f8422063c1c781c085073b240d78fbc828f051c1418e77036e394a141c1b903763d2213fc6e104d2443213dc3d10de509b6976906f0b950006000962284d30004b09426780021ad2005c00100150096000802484c30004133424b800252ea11fc00129ad025e0008096847b00049ce42358002540a118c001158108be0008bf4844f00045664221800231aa10ac0011879084e0008c768423000465041fd80022bfa0fcc00118c507de0008b9a83eb000457741f380022b6a0f8c001160107be0008ae483ab000458441cf80022a6a0e2c001160d07060008c02837f000455741a180022f9a0cfc001177506760008bb2832f00045d5418f80022f120c2c001179905960008be882c70004599415f80022dda0aec0011705055e0008b8c829b00045ca41218002293208cc00117c504360008cd882070004612410185c207e207fc473227d03ae2ec87a5125224ac3ef87e104da152206dc77f0f0201ba00dc5c7003503460e280f2819f0f3c0c240c380022d1a052c00116d1023e0008b58805b01ec23f40138002182404783f904220eb408b823d29e2004c9799335083217a411f8193031a029404f80c3005a1ea4953875505164c1480e40c38bd21064979877d07f2084438087170e9653f4953851d203a035c34f85b30d9216d437491910f0902de3b08d09066902ce2ec8511120d027e0008ba0802700041088609012e08f408b808f083e0fe41d680910bb6259405284910e3a258caa1952b2c26142c00987a30b121cb449588ef013e03fca9e409f875a045c04f87551d99027eaf68335131a078a048c0011745004e00080131879023e000942f075a0844af687f90e3a1242044c001163900a60008b77000202242c3800b004a546c99a92f32a061ea40be8109022207fc0478c8d18d600a465083e70da60a0c000884105a64b445f48c23077202ca047c00101124cd49798109031a05f42f4841929ea161c005808f19160a5c36985d90a7a321c1128581007a3224641851108e6266ca18854a811f) (q (ReplayFast.packedGroup 6 0x1e8402d80ff1e8e04ce0dd8e508233391c0dd8f3c81ff1b947be405b9ed21b947b640058bc60b8400282b7055a0ad432a805b186e043409e8111023100be07582e104c203e42e28503005e03fc00282b9055a0ad48fa934526d6016c61b810d027a046608985ef08ee077c0b489ba81ff03ac13085030b8a03e407f84e301ce16a4170856f0b061da405581190266490c09686ff03b504ce13b92fb03b5046600a921703b604b496382e503c903fe01780eb04c203e417082e301fd0436096881903c903fe13089a10ed2178c28185c50ade264c2bc85830eda1b8493b935f001204f400a9217015604345598aad15421b6407f410da6be005490b81091cfe4bc432985b30962043c0868aed05662c12087ceab2a92419412d9102821b11cc0868e8504ba41ca086c25904ae3afa081c5f125b62b52017c0eb04c2140c2e280f905c20b8c309860f0d7247d49a284e7005e4dac32a80e70eda03f41308651048a119432386550c1e10b412081e7003a2064aa58e7f15462a945588aa11556223455340fd879e54ca07bcf951cee06ac7a440f1a03a1d5c3d8404380860f1a075c589008903a636786d31895039e2d19284819b4bb481c867306b1032e3e088b4814f04bc9794057806a53543b687690ec202ac17c82f110ba1cfc19d879b008a50e42c5851f014e02b486c90df21ba42fc34086ef0e66241447c817b06220c3c7ae905700ae09e2053d4d50eda1da43b0873f083217a40058251057e032c1a281db04be0a72035c025013d014639680ea806b01ac20880350016011405582690dc2029c066805121b60eec13b82a480a31b84134800b08363fe487584850912434c8738ea3094204bc09a876d26ea0b3c86280511fa23d7c4d3905e819b1da4053c6e104d200d400590f680d700d40058061804a017e3e4805e806b09a401280ab006a10444db8099018601ac03086a901fa163404dd18301210186086806102c902661f9883880d7030c17181970206018619989231e1100d6012804501561f24370809b006a00dc012809f02be4f7c0484035897e1b8401287c901f23c3c03580250f924594150811705c204c409c8f311dba0334030803501d21fd43ff810f014e07d404c8184814f029c04c8088814f07540df868302b5026e2839164808b04643708045023202ac2c380f1014e026c20894c5136e502c1d4832905c60eec3b4876104d20724a94816a813703c408c8587004a1f2404d813104d2459204dc1190b0e00943e480ab286a026c00a921704d2453c056c47303ed026e2c38119004a1f240229435076203c405380ab0136064c0c6817f039207fc056813d0a0e483c10c826905d20f4c76e914f04ea12248b640ad804a04dc11281c30496211204dc587023200943e48045076203c4053830503c607940ec8269079e0f640b7911d013604dc8b2409b804a1f241348edd1e6240fc08b8f0f027a00d40668507097e02b4124809b01ce1faa056c4bf1e1e0ba4150897501d244e446087fd280220b43209088814f029c05681cd03a604cc096819081e301147f980f0808b04642c380250016011405681cd03a6075c13486e100d610449ba843503ce05542f740458b0e002c08c80450dc203c608c858704d204642c3802500d71f2487b40458b0e002c08c80ab082253141dd80450a0e050c13486e1227e3b2424384892252454c02a929a808b02ac2c394c508220eec0058119004a01ac07b80f901e207fc9ba81e7025617bc2d085a904d21b841b183b70b0245cc3aa8769008a05ac14788ab02c501ae0558587298a10441dd800b0232009409d8143022209a4370806b03fe17bc8b9876902d6135420883b70b0245cc1678f2d0eaa0a3c02281638dc621840c7406b8156161c08c800b0dc209a40a194c508220eec012819d00b6016426a806b076e45cc92481d90ed20f940ca828f0dc6058c747823d02ca067c0cb90c51b8a00fa0cec19d02d708ec0b58489090e44c20cec76922e505ae8a2848b224104662c387f90232002c33d802882334bcc08885a5266a07240be81090bd21064a6d83072a361ea43fc80ab0b0e1de42c0951312261b249bb91951f9e05ac74781a1016604620b5d2f3022216942f4877d064e0ba4b1883f9043a242c16683c32b39058e117819d08ea0a5a0add5db124617da055c15d010a2dbc0ad80ab02ba03142a9826082b7057405584d116c2069c0ae810701564cd42f1841929ea1df41bf87bb0f6253ac0b3869b02a20b02055cb8702ba041c368816b015605f4062816302b62b842b7857915ee2bd4a67872d0bb618da0b1c7c10ade4f6c2bc87af05a21b847c4415b83ba056c5c3815d020e1014606871302b605ac0b141dd82b605ac0b1815d02b62e1c08386d102d62d840ee91b50a4615bc5c041dd8f824b2c3b3961482d7056c5c3800902ba105496381092232041caed85dd125e1b74a16887705220f049388037152609341c28b5082b705740428b6e8157057404285e303ce0d4c20a8579015632b4648815b194e32a4100858715d102ae0ae80ab018a136c8da8b870bc6079c20a84012bb624bc43b84211526058e1bf8b6082b715bc0ae40ab82ba178c0f285030156031413040ab83ba1b84097813101563a8c0d78fa4818b161c0ae40ab8dc207747fc40858ade531c089966b01561efc7f1881f17c2) (ReplayFast.packedGroup 6 0x2f4070857102f103860708b87017a20040ae40bd817a2e1c08280e18f0646d48bf40bd970203145498105015629143c191b502ba106426887bb0aca2d84a5a86c90ce2100c0c093e106fe1c9c436886f10e602f44ac885323e6463c4778b51069a0f2417982f701c259a459540e18d521114155926f0dce57642df80e1049e0a52082c41b015603140bc40f98ad211a2078c097024101fe03f8232816b182404485890a2a182407880f9073a546ca1b86e104d2373405a850d0ed209fc764825d22a503e60788515298a1f3c30483f5076e08e428680c30dc61b84134910d2152094c13386d123b2554a078c02709fe0482077c6e12139034634e80d081c7029411680c280fb4cd403e92f28177023c1f3815e816f469c78940b38ff23c4a058c6ab020902b60d78e528153171c012409d836a06bc79d409b9cb206a4732406b874e2d3a032cedb0dca3b72030c46720d2182a02fc2491121015e0bc831280830dfc1c28212807b089c0e081f8806b038c01b4031822e156c04b402f8d5222bc3c540298d921f72005c0a900d600bc00580c3006200d4354802907d607dc052803d0122148c4ab837f122a0a6a01ec06b005e002c06183cb006b0c140cc403180160c140178199001602740e7803500d61aa4061840507d60bc436480310f16216448a4031804a0bc417c800b005e01ac2df9515029a095411281290062140402b4035806a163403586a90136030a01ac02500ca1f2403586a9018610141f5802f2ca24d640dd805700be09a437082e901763b72014c0c3005201ac01a86a9287202941bf82c512b900a62ba81ce801700bc01b806502be002c01e806a801701ac354800b00ca00a40fa822703e650e420282930a4e07ba005c0290016019401287f900bd00a6035803500ca00a40e7815f007b1aa4061808f070a1014149820512b900d601b802f805e00140328060805f00bc01a80eb04c100d6017806b2a2a02a401e823507d600d434f9633124221dc0778420806b01ac01780a9006a069c01e87a9046a0014032804106ea08fc10f9546808354541f593590d4e055a01ec0a9005e01aca8d82610c2a00d61f595150186055c04784050d4e0e149ac402f8152001407c810d0222042401e806b07d6030c0208143006a02c405d802f01124cd40be82030bbe029201ac041000a03e4061810d0222042403583eb015600d42618419266a435c0be80ad0346204405281010bbe0222020c0c3000a03e4369803d039e04340978501001202ac01a84c30bd203c4059814d016e19a44f680408167001407c806b0a0200d499a817d083202ac06186d3021a044408483eb0b7e02cc8c981f70d3e015c40880a50e622234047410d827e4bcc280803481e317a420c80f105e24314077c37f014902de2f485c901f24cf436f869910fa14b4274403d807a0112017c1cf005e0222054c15f00cb009404f80650f7a1de400594a1110a00dc061806b25e604243bc80a908120292054c6a907e20a4c49e808f1086463caf380a880cb02dc2088091018617740328159006d02dea508091006e030c2ee80658d52460a021c69909cd001603292f3000a002c1fc811308324cd4075804329d6059c17d8f9c80870194002800b05c217a497981130832044402183f9064e022415387a904a202dc32493050ed61d7cab040b7928a39fa032c00501d6073c17182e1000a0224012809f02be00be1c483eb27a20242002c0050da6041a002c58301560b8401780b7278a019400282bf0ade419c12881da816f159401740658b064e2a017c5e30dc2001401780eb05c202dc03280ef21fe44a409c811881df06dc0d881bb1ee63ecc0868eb880cb02dc370802f01d60b84032813901de44340db81b11efa3ef4086c14b00964d942bb817281df019409c86e1000a15bc2c180ab24521dbc3a14065816e1b84002802f01d60b84086806501de043c28280aa821f1e3c241810f0eb24ea40998eb1036e39543b285790ade052c0b981752ba6069410e843c826706ec243910480cb0b8401786e1016e043415081331d920a0c85481b51efa0194241848704ee44fa032c065022e02ac2bb81c719b601b2099c6e1000a0466098850503ca02ac3b7810f9b2605aa086c10d28f60a0c09881e4821b1e3c9f78365046e03be76481bb221902de37090290dc2180481f405b893648a2002c0eb0bc6001409b81310a06141496381e52592091c1ec80fd082a0f548e3856900e1001605b876d016e178c2bc805b000a00bc1708583021a1dbc2338469276e0584307801508da046c3d08f80816f016c002857901fe193405b80ef022203f496340ff8b06119a05bc5e30af2016c002802f05c2184c30786110c8e194425e80b70a5210b4a1c81bd08da006402c804f08be147473f87a1001216cc2ff8f80816f193400285e301d602dc07a80fd03ce15bc03840b78af2016c2c1846880b700142f1802f05c203e44d0810d0ed204f4088811300b6183c9e286b908c2119423680fd085a007440881e70eda051c05b8e7f01fd016e2e2899300b501ce29b807280b703e417085e3021a04f408989a10ed2001401780eb0dc215bc2bc85830eda1d84004935f242e006402c833500b6051c15883c30a3a1bf44d782bd2635016e07f8285021e016c09982590231043e16881b7021d04ce099805a81ff)))) (q (q (ReplayFast.packedGroup 6 0x10340448121039e024c370810b03d6274c1298f2723723ac203fd5a500fe021406182df0242038609e803680ff038421b809f022e569404885dd073609a406186e1021655fc20691831e4650b401b81eb0d3e1c2414883f50cfe01fa0b4d0d521c204047524165a032403c04e902482bb3b3c080914281c3002c0904007839e59ac0e780e1010a153400340e181c21f1c0e740e181c202142c1829881c3043c0bf80e1010a1f1c28680390f7a1b3c370913e81c305f40bf810f010a0a64a63810901c22a7c36786e1229d03867f1881f0d921c9c020943101c100e654f8031807209840058121044e042c01e81f10bb2057448781c5004e1b4c3de81f50ab600c491d840512fe07cc436887312ce4b348fd88030d3e1c2c27c81230f9a07f20aec15d007208c20b0c10f2045057601c800b0242057406281c482bb544c9798029821200a201cc4190bd253d40f392f3007a1df413085c509a2160c3dd899300e206944ef923913421f444a28913272655047d4815302a212dc01c8e8f150d00e63ae803882b7030c0c3809082ab055c262803682530c347bf411f820a15e49af40a181e202845de837b176d028696d80a081a747749af406781a6019a08ed02500ae403a03cc0791cde39d404e8e7082270124026827a80f301e48088101203501e608c80572019019e26584bc807701e42c4907120b601e403684a91d02127c82a849520ae019c0ad803b0cba0474089403b807618cc90682610fd612fc094411d80f201b42548e811f96047c08e81b5035e3bd40aa8f1a82b701e403684a91d0241c482d825d02c101e603680790b0e059482a807920e2416c0ad905702323a040eb81d32626414c7a99061066a0c44047415b82ca41540ad84c709a627843f8906f20e205741449047011105760b2905502b6131c26989e10fe241bc26b9071009e01ec0ae949082cb01e42ba907120b6015c740809d00b6415a0add07120b6056c740816520aa027482b80790aea016a0b2c07902b63a042c0896c82b701e4838905b0232015c82b905502b6058e2ba855882b7160403cd07120b601e4740811920ae05ac03c907102c60a24823905b1d0201b402b905502b6135c77a8165035e3f2a0b2c1bf0a063f2c08f8a2682b741c482d80791d02015c82a8261276e056a0b1d07120b601e4740811902d101e603c8161a0a61db4831407980da05941ba907120b601e482a809d20ae05bc98c817880f3058c0b2837520e2013c25084d720ba0b240b98f9b258a08c40bc8079018200940b0417984860a1c0df417389ae013c0ae91a882c741c482d826102de415c04e9055276e058a0b7d2c502d709dc7cd416586ea41c482d806d1f96059413081b1036e3e6c7a993b726ca4154143809d02d34c6482b4165a0b6140c063828700f24c640609057009e027482a41639ea606dc7e541618d5207120aec02509aa4174164809f0d5200da094d1f70251056e0d58f5282b300549af41559ea609c47cd4141a4521bfc0a041478bba1b7209fcec922a6046489f4051821e014209ed43b012104de3399624819f0f641e280ce826702748954129890649b202bc48b00ad046624480568203121c02b409d890a015a04dc09d013501ae0358a90819b00f406640f581ea0402039c1c900e504362b186f8810b02140054107820e002a01fc3f1007d040e1c4838506fe2ed2078c5f102062a9a06cc1a9036e3eaa01ec8010ada00f2020c4fb0b2e13da01ec0f1083250bc086943900824cd400580d925e60d440848121114e03144c7873d0a7e1e6c05981750002003c2138f3f1e8621b40fd86650ed61d8c4208f471e9a08d401e86310dde1b34418410d931e057a020c041021903c64c788010232048405980f08233200400540ffa3c648ea074c2e9000a0bba06ec7cf083e503400340d78af217f42fc916e80c303a40f680608153266c02b40618d9e1b4c539401b81520ff400d80250c0247e435885f90a060184097877b258e079420a81cd0ade02f491c828c817b46dcac1406181ae02f4012801b0a0602a400283fd0ef618042fc91f90f2a1ac403085b30a661bd47e7851d029e0764055826081af15bc01240bd81520ff49c3406181ba12f406b813a80370ff40549387004a4f6c3e089470b0e14bc13083fd0ade4b2c2a1801b000a01843b2800501fe069c0ba812906ba160c02b9229023202f2094cbd10b06015a030c02501521a242b787c10b06015c0308bd1245209b208cce8f0f41035601280d4822b015c18f9016822700ec319848b288d04463269276821f11cc02b410d83de0ddc0f94105895e076c02b40d58242025c06a88dd1e2503561fd877b020a0e5c20a87ef286e03544f38114820b030c2ba8121004e1f3ca5780a50f6a0244368872d020a1b143aa8026820b0484176801305dd03862a885950a9d03163da8026806b28fc01a8b52803f4bb430d8619003d02f67278f7109163de200fd217003e008429d40ab926a08540d8820a81430e046384001839e0004047405782ba02f45c293db16a215e40558a450a9a161c5b78179152605d41c280570ece028402392cb162a4fac063809325bd02f605e8b6f02ba03840ae81051702031454986870219041605e8b6f02ba50e45b094c515260414086c57916fd041605e8b6f02ba062c070c2c316a102f60ae841b0156) (q (ReplayFast.packedGroup 6 0x7a44cc8202831b098431086950b663f3cae480d9835a03640c5cf75030f02747b84185816a471a094d5ff081e462a04cc8830251000604c800083034c0c00040418082000205ec0bd0001035e06b800082ff214400040f981f200020bdc2c30001039e0738000817f02fc00041798d2600020b9c993000105be31c800082db10b40004047808e00020b5c4d10001007600e800082bf2684000415d8cce00020add66b0001055ea63800082ab1614000414da58e00020a3d2430001050e9648000828317ec000413f8bf2000209ec569000104e62bd8000826315c4000412d8b860002092c5e10001048e2f1800082431f04000411f8f76000208ec6030001042e3008000821317fc00041038bfa000207fc5c50001028e2c3800080df19fc052811900ae433200dc0a30036222a021c0010cea17141c8804300dd03ce0008583000215bc07940f78d9e00e2079c00104c2140c002814101ee3a7c86b811901e503de0008583000203bc1308503000a002491480f30cfe435c04e90cf0bc602d407b92b1006300c437040f7863a22aa079c00104c2140c00290e30ed22682078c579000103be2b7800081d71f1c00040e38b060002070c0010b06002206ac1050ed201a2068c867000103367d78fb5013a3ee2050c0a101e1032e339807ba42a001403d8366818b1ce418040c3ab1202d6002804f016902ee73981b11d5502de8ee92b0816b01540a140b3837606dc0d88ec31eee26347db40b1aba64dba056d0e1013a4352054d5db0d9e4762050c1030141029674d8e9d013a3a8204fd0bf1d32046486140998b8a47d2005c5030015025e282800a812700140a14091a272453c0808edc811f39247b281011ec5022613081bb036e3af47ba804b2cc9017602e90ce80d30574896405380a6449a02ece9f0202435a029d13d02023b1a028cfbb204e06bc76340418c02059201fd0fb1d56015c884403d8ede098a01dc0571d8d00de73e90170202408a017c10f22990016005802f0076010401f86e101d600bc8b28005005e002c2bc9029010a00f40744005801600dc01791650f82041c20280050ade160c3b487550bba458ca5b8051082a4b1c1dd812d027d014635686a9157e014455c4041805e002c26d803f0dc200bc00580eb153e40a404280e90bc600142bc80410cce00f63b6910d007a06c40db80af1f7a49647be40418d8608448ad403f8da6041a017c1070da6002c2f1813103d20f6c2818505008a4b2492182bf0dc204e404280e9000a15bc13080410d8600bc2bc803e8083178c2e387c1019647e43ca80a30e2a09f4240403fa06e3b5c0dd81af036a445c7e08f832ba605d41ca8d08807b40a40dd8ec88077094499a85650b0600f426880cd1226161c9e28071023d00de00280370016021401d803f25e61594a0f81090d921f745bc403f810a2dec083840d0da2021400585e3000a00dc0a3810903d210545af856f0b0601445ba403b800a00dc08380850016140c15f8b7116f61aac47a402f816200da001c00316f100a607b8029036a06a47304029815a3ce2013c11d1ce500961e7923e80274ee44b681428003002c0128091000204840098097017645fc0af4025804e000401280a525e604242f481210026025c047815f070a073c062873f082e03cc061809f0d920c52013c121018a009c0008025014a4bcc08481210026025c047815f013e030c2028773029a11043f182f107461b2402e80ff0afa046443f4027824200040af8013012e023c0448383084e21cc4018025014a4bcc084890d2712073a012c0c30002057c0908013012e023c45e886d10820cec08584190bd2009c0448025266a53f401e9238804f00040af81210676004c04b80bb0a36038c4c84025834e0484000815f0026025c0478249021622f443988ef100621b48fd86d30bee049409186e900d20102009c1210002156c0098001011e02ec01280b303ee4bcc084951b014a030c0af83ab10da47ec3698589015100960008027014a02dca1b85a10ba2042404880c30002009401b80530dc250b40ad82db088e0a440ab822b01a1009e048800102be083c06140138002057c090855b01861014012803701aa004c04f8089077a0fac052837d004e1c4c0484027824200042ad8025006e004c1de80a502be035404f83eb0112030c99a92f302fa04242ef402580160484012813d0185009601280a52bfa0bc49798029013d0096000815f004e027c06a8025011e04841bb80c50d7e0242013c00b005e0482000c0850242009c3de8000805f55fc0614001810a048406180e10122000406186d1010a048401384330076029405a82df039e022437180e3070203ba000c00b02420a8c000837501921f0c04f8091007602940618409082210d404c83e507ea023c01b803f0b2600ba000c0910822002c04c81210822030c01d80a5011e055404486e301c6422c1db81cf0126540406395652bc23d642be800082ab18b404f83ef0076029417a80c3076a10d41fa80371b6e08a42c6802e822f442487d809d220101fe04e8ea88077002c08b807f0112048424b808f02d6073c05a91a7261e00dc2d085a907ee081c04f803b02da05520b5c07f0112045c0908497011e0e1c04981a7073e3a6492f90c0822f569403f808501860bac05a8299287207dc21980912aa624ac42380910da2) (ReplayFast.packedGroup 6 0x17e051801701d603c40bd817500a200a200bc0eb0006032402f83f5002e0baa02fc0eb29fd005e051815b01e205ec0ba80ef01c603ac00b82770192000c003806f064609ac3b8805f234a37340ab405f81c601e402f81b7036a018c402406f81d6028c07880ef01c2040c09f800300ce055c20889090e12277c2d993f70251019e00180d0802f000c09f91a90292005c20794fc80bf02ac13b808f00f206ec7288e4b013a393202acb1303da2a1a029d1a50ee1010e75591010232442200cc0ef00de04dc03388190032008e3b68052803303c4037806700f6006402a80d28033019c40c801901e201cc03780a300f63cb401491e123ba008c021805f150d014607f805080df024c075806f01d24ac2014c2610047008c014406f81e2024c3b681410012019c0379069082a07a41e18fcf25e20312049c06704ee2064029407f8b661204086877080f705ac037c0ef00f601bc073876100f601bc073806701e23cb4051807111564d7c0b9876d01d601cc8ee833501424b0a03dc06701e203fc23480a300e101be037806701e2028c038836c80df019c078805527724d7c3098fcf0012048c267401980ce2064078809300aa4d7c3098fcf277201bc00484cf024a050426e801880df157cb12860f0095019e033806f039a4d9403d826104ee01240b281b7022e51ec0e692f9009a0014078876d00fe0e6407781ca80ff155c3d0407b839a09dc037816502be4d9402480f3036e1db408b406fa516019e13b810480cb397c7dc80571f5d018e03f8ea680a745648a181191d9d0146091811c8097000c05a935e807703fc08e402f817e012c88480bf03624aec7dc40299d56033c739402380463d9c0dd8f44804706d40dc9002801700a4005802300a603c404580ff2b1201549b5811d0ed200a6011800b1d8e454408c913c8047002c081810b000603bc01780dc801b0384081813f276e016429b84c701da0404309800d029e04c428e4015820604fc2348467002e184c308898300cd003602c95c8801700a4005800d002a3b44085806501de419a00ac27700ae38740818003004d0036014800b00764542005c015001a0144011800b22a1008e0118051801a44bc014c0ef2c9900560068015225e59349d48028802b11ac07c8015242a183c09e8466805304c403782608047191cb26921d002a04f49af400d801a3adc07780ac801b01ec006802308d6002c05385371ef606ac13b8fba804700342af802300160142011d3b700510036052800b015202b429f813d0aba157c796800d1f7601b4b24931900c618d412d90a7068e008c4198835244a4b9c106935703120c147bd81450e9902b607880a7a42e029c97640a9826204e40aa9217014f183c0ac40a584c204e40b1400b820604fc263800b0202155404bd21725da00849f6407ba24e042c89b406f9f62404c0d78eb680bb12944b64045800a4cda020c00301b1006e00180050082438a00cc003000a0064323805c803300148ee808521e5002e0968108800703c4051800301e600640058045000a006c09d878d020604fc085876f0eb2040406b812723c1006e05280038216006c00280970016000c233816921ee438409784f11e49006e00c8045000a124c90f813a8033042c00c800521d9006604b800b0006119c002806f0032006c07a406f80de025c002810b00f602b2037c0050152042c0424003800a029c8ee810b000602143078097020e45b48b583e100de020c8a3812f09e23caa083c005014e47740858003010a183c04b90f307c203d603780ac810b43b437290f68007042c0538045000a19fc32186450cda060407a8085000503d632180a98216001487940038016000c054821081973f3c08040a7a78a544a052c0a70dc101ee0228097019501be022809700f5019e25e8100808b04fc0818097008a019c30c806f01de4bb2041c0f5228e448c02b8ec280df042c0374045808a025c08580ef2c9a01be0028121026a025c0b44045820216bc0908135012e011403c87f102650116077810b008a0404095806f02a64bcc0a686e1082a069404180050c4e041a037c16f008a03cc0028097026a0484052806f035e3e8a0b7c101012e04ce97692170c360084078851c824f4ddc0b740f581ea027408c8eba81af03c407785af01ae3f3c05541218016025c0f093b90c2204b40338109827e14b4080c0e10b65011604b804481eb3b54080913281b3001487440cf836e393a05fcf79036e442204ac5ef01790206a4f804b082a066c26f404983163de2020d0d7013a433a016d15502664502013c14701021bfc3ea87f08033025409086c31116012401389010542028c07880ef0eda1da43aa876104c2031c124802d008202fc9b780c101b20064019804d017a01b429288cf105a489c0448f67221e43ec10d9100811309840db8187011102fe01080772b5a0362013c1211116042c05180f10eda1da41309069020a009c01f9643037606c472f40958a1201260858121000a222c19c8185000a0484361888b01de028c3b6876902821d5408280bf002a03d402480950226033c0f384ab00e1033e1e780ce817f06143b4810500820504084876d01e2028c00281210d86222c004818d0d7a063c05f8147079e0f6409382ca831f193c0a081090eda03c4002800925f601dc39a8613000a529c82584d91f9e))) (q (ReplayFast.packedGroup 6 0x3a009c0010eda0102008c05b019a06a4024400d8002000c3b78105001a038c0778012801f0144130400d800600043b7810501c609da005c00301c600043b78022800b000c000876d205d000e00180e301de03c4081813f01c2007400f40038006038c0518005000e03ec0a34005800a0384081813f000600043b6876f01c603bc05180f1001a005479683e10056002c00b800f04c2131c00c801113be495c07e82ed0109006609f800300021db43b780a3074610540f3835b02360154513400f802e000407880e30ece0f840238f2d00061db43b780ef0146026c008835b07320e8c007811b1f16015403140178002038c07780a301e20e7c008815a802b00043b6876f01c6020a007c06b03da25e2006c0010eda1dbc071800d0105002600080e3014603c406383af00290016000875d001e000c3b680e301de028c0048017018e0ed4002841e802f0024000875d001e040c001876d0ede038c07780f100f20f8400280dc8013000c000876f01c603bc05180f1000e01e4008839f00110046081813f00e24d7c2348613098e032a004c00301de107c07180010eda0582003c00101c603bc05180c707460522000c0e300020044085801700320454008800901de038c00c801b0996001c001841f0216028c078906f00b609dc90b86ff2072574c1b7800f0156021c017401b8032005c0048011027e042c07f800101c603bc0788101012e045200cc0110006001c077841f01c6043c0108019014600c200cc00701de0044001841f01c6043c07780e30012004400e80170216000400c801b0043038c00880030216002400e80b3220d006e05180f68033006c00c401d81c2000c07f8277004d006e8a28057224100668a7805b1db9005e3ac801929ce03bc07180112c9a001c001841f02160004051801b003a453c04880171f8e151c8bb401d80c203da00bc0090022000c07180ef0146005a00dc0ef01c60024008964d0eb2001c001841f02160004051800f006e001400bc0c701f6005c05e40198012004409f80ff0cd2006436d84b70202004400c91e1027e03c47e792568033038c0048011260a19a43ac813f021603fc00080ef014603c43cd812700721b7c25b943f09d2035c28e802103050046008876900a2002200bc6890d16036c09180ff02a60544b178170802b05dc9b740118002038c008810504ee038c077800100220414009c6ff028d004600980110002038c077805b019a045c00a80a301de038c000805b022e00440668013003202bc00e814b012900564c6801c802703bc02d800701de028c00980f3083d004e071810f01c6004400080cd0032092403b811701de028c8a1801b21ae1d84060814904e600b4019833b01be01b2008c01100ea05f40a3401181460044071801301e652b2009c0110012000407180ef014605fc90b811701ce1d84079802d26de031c0608049042e0c4454640118002038c077805b022e06c40b240098002038c07780a304c2002400a8011002e040c009805b007e06cc05d401781c2038c077800901e2048c00f401581c609dc004401381c603bc0048ff101ca028c07881032ba600a2008c0ef0022038cb2680088023002400080e301de03c40088065027e040c070801e80230024077805a80130044071800100ce1da40348011014609843b480670012038c078804101620232008c0670002038c0b280e30002019c08b8009014609840d880cc8013019c05182610002038c077801300ee00548d480c702922634a56804d082a005c00e87650eb20a04004826f06d601b40088113013200d476f401d809206dc0b240118146098407181b70022059200bc0e30146031c00081170ed20a048744015802603bc00a81230101005600080e3002e005408b40178002038c00b801502c9005e05182610002038c0db8049002b1da4020401381c6000406a40098eb21d9401e834f04ca0092002c2091f31000600080e1020604fc08580e301de03c4002841503ce05340048015098e01fa004c00301c603c46e69588800b000409f800301c603bc05180f1000a0074ac440058146038c0008003027e0024078802b07c2005c796800701de00140098dcd0002040c08580e301de028c078935f234a11a43b884c701720e4c99a807d02cd004e0f4814702860f5c07e80712b760b9c050809e8013013c0e840058002042c07180f11e5a03bc051828b000a051c038832300a50016085800301c603c4a5587711b9a4692000c0e301e23cb40778123000a004c0008009266a047c03d94b502920c8c1454009814603bc0008123000a002400ec0711b9a0792004c0f1014603bc071801d0002048c00980050012005c796800726be469445584690c1e0cd401d91dd008653d407e82ed2561010e060804301424824145403b8c26048c2678fcf0a3a1c240f2401d824600247968059276220749af88ab0c26007427784ce803b03fc8fa801d2bda05d2000c00501c603c4000401381c603c43b4803b0115000600084151b9a0532000c8ab08d205b40bc8000800b001407180f1002602d445580c30246057408f80b7009500be01c872d145d005e07780f101c6029a003c15b002e03ac05180ef000e038c078805f02f605d409181570822032408e8439000a03fc1e880c7029225b448d828102ca045c044802e80c7296452d870b14a9) (q (ReplayFast.packedGroup 1 0x3bc07880a700150006002800300021dbc07180f1008a044493b805d01fe05cc05b4005800a000c000876d0ede038c07780a3001a004c00480070022) (ReplayFast.packedGroup 0 0x800501c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38004 : (runProg 6 (evenMask 217) (s38004,get4 s38004 0) p38004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h64 h78 h79 h80 h87 h103 h108 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,(R Z7435 u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨(R u108 Z2478 108),Z6588,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z127 65),Z3639,Z7552,(R u65 Z127 65)⟩,⟨Z1034,Z4875,Z1034,Z1034⟩,⟨(R Z1817 u103 103),Z5606,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2634 56),(R Z6794 u24 24),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z296,Z3849,(R Z7697 u40 40),Z296⟩,⟨(R u93 Z1293 93),Z5042,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,Z6016,Z2069,Z2069⟩,⟨Z2946,(R Z6984 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z522,(R (R Z4152 u14 14) u78 78),Z522,Z522⟩,⟨Z1421,(R (R Z5151 u14 14) u78 78),Z1421,Z1421⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6344 u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7271 u40 40) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3470,(R Z7459 u80 80),(R u65 Z25 65)⟩,⟨Z930,Z4708,Z930,Z930⟩,⟨(R (R Z1628 u24 24) u64 64),Z5498,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6664,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z165,Z3686,(R Z7587 u64 64),Z165⟩,⟨Z1095,(R Z4938 u87 87),Z1095,Z1095⟩,⟨Z1857,Z5700,Z1857,Z1857⟩,⟨(R u56 Z2736 56),(R Z6823 u24 24),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z374 u24 24),Z3879,Z7737,(R Z374 u24 24)⟩,⟨Z1344,(R (R Z5087 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2145,Z6120,Z2145,Z2145⟩,⟨(R u124 Z2988 124),(R Z7107 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4184 u14 14) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R (R Z5185 u14 14) u78 78),Z1447,Z1447⟩,⟨(R u109 Z2313 109),(R Z6404 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3234 u64 64),(R Z7332 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R Z7486 u80 80),(R u1 Z42 1)⟩,⟨(R Z984 u87 87),(R (R Z4756 u14 14) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5532 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6712 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z189,Z3739,(R (R Z7635 u24 24) u40 40),Z189⟩,⟨Z1139,Z4961,Z1139,Z1139⟩,⟨Z1943,Z5781,Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z6852,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4044,(R Z7773 u40 40),(R Z404 u80 80)⟩,⟨Z1369,(R (R (R Z5106 u14 14) u78 78) u87 87),Z1369,Z1369⟩,⟨Z2203,Z6212,Z2203,Z2203⟩,⟨(R u124 Z3034 124),(R (R Z7190 u24 24) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4288,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u29 Z1470 29),Z5356,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),(R Z6472 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3302 124),Z7388,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R Z7509 u24 24),(R u1 Z89 1)⟩,⟨Z1017,Z4800,Z1017,Z1017⟩,⟨Z1755,(R Z5566 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z6774,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z259,Z3794,(R (R Z7659 u24 24) u64 64),Z259⟩,⟨Z1239,Z4992,Z1239,Z1239⟩,⟨Z1971,Z5942,Z1971,Z1971⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),(R Z6916 u64 64),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z483,(R (R Z4128 u14 14) u78 78),(R (R Z7811 u40 40) u64 64),Z483⟩,⟨Z1400,(R (R Z5128 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u108 Z2225 108),(R (R Z6301 u24 24) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7237 u24 24) u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u79 Z768 79),Z4366,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1497 93),Z5389,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),Z6528,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,(R Z7413 u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3410,(R Z7440 u80 80),(R u1 Z10 1)⟩,⟨Z905,Z4534,Z905,Z905⟩,⟨(R u29 Z1564 29),Z5459,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2493 49),(R Z6600 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z141,Z3647,(R Z7563 u64 64),Z141⟩,⟨Z1038,(R (R Z4906 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1828,Z5633,Z1828,Z1828⟩,⟨(R u124 Z2663 124),Z6800,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z300,Z3855,(R Z7706 u40 40),Z300⟩,⟨Z1311,Z5050,Z1311,Z1311⟩,⟨(R (R Z2079 u103 103) u120 120),Z6032,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2964,Z7029,Z2964,Z2964⟩⟩,⟨⟨Z536,(R (R Z4162 u14 14) u78 78),Z536,Z536⟩,⟨Z1430,(R (R Z5158 u14 14) u78 78),Z1430,Z1430⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6360,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R Z3181 u64 64),(R Z7289 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R (R Z7464 u40 40) u80 80),(R u65 Z29 65)⟩,⟨Z934,Z4736,Z934,Z934⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5510 u87 87),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6680,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z173,Z3710,(R Z7608 u40 40),Z173⟩,⟨(R Z1117 u24 24),Z4942,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1862 108),Z5711,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 Z2749 56),Z6830,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z382,Z3883,(R Z7744 u40 40),Z382⟩,⟨Z1350,(R (R Z5091 u14 14) u78 78),Z1350,Z1350⟩,⟨(R Z2158 u44 44),(R Z6140 u40 40),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3011,(R Z7150 u40 40),Z3011,Z3011⟩⟩,⟨⟨Z566,Z4254,Z566,Z566⟩,⟨Z1451,Z5317,Z1451,Z1451⟩,⟨(R u109 Z2319 109),(R Z6420 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3245,(R (R Z7342 u24 24) u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,Z7490,(R u65 Z62 65)⟩,⟨Z989,(R (R Z4761 u14 14) u78 78),Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5537 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6753,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z193,Z3759,(R Z7641 u24 24),Z193⟩,⟨Z1144,(R Z4968 u87 87),Z1144,Z1144⟩,⟨Z1953,Z5797,Z1953,Z1953⟩,⟨Z2787,(R Z6859 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z429,(R (R Z4052 u14 14) u78 78),Z7787,Z429⟩,⟨Z1381,(R (R (R Z5113 u14 14) u78 78) u87 87),Z1381,Z1381⟩,⟨(R Z2210 u44 44),Z6224,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3051,(R Z7197 u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u108 Z595 108),Z4312,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1477 29),Z5362,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R Z6484 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3314 u120 120),(R Z7398 u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,Z7516,(R u1 Z99 1)⟩,⟨Z1021,(R Z4813 u87 87),Z1021,Z1021⟩,⟨Z1760,(R Z5576 u87 87),Z1760,Z1760⟩,⟨(R u113 Z2602 113),(R Z6780 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,Z3823,(R (R (R Z7666 u24 24) u40 40) u64 64),Z270⟩,⟨(R (R Z1249 u87 87) u120 120),Z5002,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z6935 u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z495,(R (R (R Z4134 u14 14) u78 78) u87 87),Z7835,Z495⟩,⟨Z1407,(R (R Z5133 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u108 Z2269 108),(R Z6307 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7242,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4419 u87 87),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1502 29),Z5410,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6537 u40 40),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3351,(R Z7419 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,(R Z7447 u80 80),(R u1 Z16 1)⟩,⟨Z920,Z4562,Z920,Z920⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5474,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2507 113),(R Z6616 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z156,Z3656,(R Z7576 u24 24),Z156⟩,⟨Z1042,(R (R Z4910 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u108 Z1846 108),Z5653,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2682 49),Z6807,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R (R Z7711 u40 40) u64 64),(R u79 Z328 79)⟩,⟨Z1323,(R (R Z5075 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6060,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),(R Z7071 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z542,(R (R Z4167 u14 14) u78 78),Z542,Z542⟩,⟨(R Z1439 u60 60),(R (R Z5164 u14 14) u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2299 45),(R Z6371 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,(R Z7298 u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7475 u80 80),(R u65 Z34 65)⟩,⟨Z954,Z4741,Z954,Z954⟩,⟨Z1647,(R Z5519 u87 87),Z1647,Z1647⟩,⟨(R u49 Z2524 49),(R Z6685 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,Z3719,Z7623,Z180⟩,⟨Z1125,Z4950,Z1125,Z1125⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨Z2769,Z6835,Z2769,Z2769⟩⟩,⟨⟨Z389,Z3975,Z7755,Z389⟩,⟨Z1355,(R (R Z5096 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u108 Z2173 108),(R Z6168 u64 64),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3020 u60 60),(R Z7169 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z571,Z4262,Z571,Z571⟩,⟨(R u124 Z1455 124),(R Z5330 u87 87),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2325 109),Z6440,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,Z7357,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,(R Z7500 u64 64),(R u65 Z66 65)⟩,⟨Z997,(R (R Z4767 u14 14) u78 78),Z997,Z997⟩,⟨Z1712,(R Z5546 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z6758,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7646 u24 24),(R u65 Z221 65)⟩,⟨Z1167,(R Z4978 u87 87),Z1167,Z1167⟩,⟨Z1960,Z5816,Z1960,Z1960⟩,⟨(R u56 Z2796 56),Z6869,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4075,(R Z7803 u40 40),(R u65 Z446 65)⟩,⟨Z1385,(R (R Z5117 u14 14) u78 78),Z1385,Z1385⟩,⟨(R Z2214 u44 44),(R Z6264 u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3082 124),(R (R Z7201 u64 64) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z605,Z4330,Z605,Z605⟩,⟨(R u93 Z1485 93),Z5373,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6496,Z2382,Z2382⟩,⟨Z3320,(R (R Z7403 u40 40) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R Z7531 u40 40),(R u1 Z103 1)⟩,⟨Z1026,(R Z4824 u87 87),Z1026,Z1026⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z6784 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z3830,(R Z7680 u24 24),Z277⟩,⟨(R Z1253 u120 120),Z5010,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u39 Z1996 39),Z5980,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2916,(R Z6944 u80 80),Z2916,Z2916⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4139 u14 14) u78 78),(R Z7845 u64 64),(R Z506 u78 78)⟩,⟨Z1411,(R (R Z5139 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u108 Z2275 108),(R Z6313 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3100 124),(R Z7249 u40 40),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z796,Z4442,Z796,Z796⟩,⟨(R u29 Z1509 29),(R Z5419 u87 87),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6556,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3359,(R (R Z7425 u24 24) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R (R Z7453 u40 40) u80 80),(R u65 Z21 65)⟩,⟨Z924,Z4614,Z924,Z924⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5480,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2511 113),(R (R Z6627 u40 40) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z161,Z3680,Z7582,Z161⟩,⟨(R u29 Z1057 29),(R (R Z4915 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,Z5675,Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R Z6818 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z3875,Z7725,Z354⟩,⟨Z1335,(R (R Z5081 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u109 Z2116 109),Z6080,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2983 124),(R (R Z7081 u64 64) u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z548,(R (R Z4171 u14 14) u78 78),Z548,Z548⟩,⟨(R u124 Z1443 124),(R (R Z5177 u14 14) u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2305 45),Z6388,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3209,(R (R Z7306 u64 64) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R Z7481 u80 80),(R u1 Z38 1)⟩,⟨Z970,(R (R Z4752 u14 14) u78 78),Z970,Z970⟩,⟨(R Z1655 u80 80),(R Z5523 u87 87),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z6696,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z3733,(R Z7631 u64 64),Z185⟩,⟨Z1134,Z4954,Z1134,Z1134⟩,⟨(R u109 Z1906 109),Z5745,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z6844,Z2779,Z2779⟩⟩,⟨⟨Z398,Z4012,(R Z7765 u64 64),Z398⟩,⟨Z1359,(R (R (R Z5102 u14 14) u78 78) u87 87),Z1359,Z1359⟩,⟨(R u108 Z2178 108),Z6192,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3029 124),Z7183,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z579,Z4275,Z579,Z579⟩,⟨(R u124 Z1459 124),Z5342,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2331 45),(R Z6452 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3294,(R Z7371 u40 40),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3577,(R (R Z7504 u24 24) u40 40),(R u65 Z70 65)⟩,⟨Z1004,Z4792,Z1004,Z1004⟩,⟨Z1737,(R Z5553 u87 87),Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R Z6763 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3771,(R Z7654 u24 24),(R Z244 u77 77)⟩,⟨(R Z1172 u24 24),Z4982,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1966,Z5868,Z1966,Z1966⟩,⟨(R u39 Z2807 39),Z6876,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z462,Z4113,(R (R Z7807 u40 40) u64 64),Z462⟩,⟨Z1391,(R (R Z5122 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u108 Z2220 108),(R Z6291 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7215 u24 24),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4346,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z5380,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6512,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3326,(R Z7409 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7542 u40 40),(R u65 Z117 65)⟩,⟨Z1030,Z4836,Z1030,Z1030⟩,⟨(R Z1812 u103 103),Z5596,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6790 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z3843,Z7688,Z289⟩,⟨(R u93 Z1281 93),Z5023,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5996,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u113 Z2933 113),Z6960,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4146 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1415,(R (R Z5146 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6332 u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7266 u40 40),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4472,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5430 u87 87),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2466 108),(R Z6569 u40 40),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3375,(R (R Z7430 u24 24) u80 80),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,(R (R Z7436 u40 40) u80 80),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4526,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5449,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),Z6592,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z128 65),Z3641,(R Z7556 u64 64),(R u65 Z128 65)⟩,⟨Z1035,Z4887,Z1035,Z1035⟩,⟨Z1818,Z5612,Z1818,Z1818⟩,⟨(R u56 Z2647 56),Z6795,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z297 u78 78),Z3850,Z7699,(R Z297 u78 78)⟩,⟨Z1304,Z5045,Z1304,Z1304⟩,⟨Z2071,Z6020,Z2071,Z2071⟩,⟨Z2952,(R Z7011 u40 40),Z2952,Z2952⟩⟩,⟨⟨Z528,(R (R Z4154 u14 14) u78 78),Z528,Z528⟩,⟨Z1424,(R (R Z5152 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6348 u64 64) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3158,Z7283,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,(R (R Z7460 u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z931,Z4732,Z931,Z931⟩,⟨(R Z1629 u64 64),Z5501,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2516 113),Z6668,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z166,Z3688,(R Z7597 u40 40),Z166⟩,⟨Z1101,Z4939,Z1101,Z1101⟩,⟨(R u108 Z1858 108),Z5701,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2742,(R Z6825 u24 24),Z2742,Z2742⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3880,(R Z7740 u64 64),(R (R Z377 u24 24) u40 40)⟩,⟨Z1345,(R (R (R Z5088 u14 14) u78 78) u87 87),Z1345,Z1345⟩,⟨Z2154,(R Z6124 u24 24),Z2154,Z2154⟩,⟨Z2991,(R Z7114 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4186 u14 14) u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 Z1448 124),(R (R Z5186 u14 14) u78 78),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2315 109),Z6408,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R Z7337 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R (R Z7487 u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z985 u87 87),(R (R Z4757 u14 14) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5533 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6748,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z190,Z3741,(R Z7637 u24 24),Z190⟩,⟨Z1140,Z4964,Z1140,Z1140⟩,⟨(R Z1945 u40 40),Z5782,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2784 u120 120),(R Z6855 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4047,(R (R Z7775 u40 40) u64 64),(R Z405 u80 80)⟩,⟨Z1370,(R (R (R Z5108 u14 14) u78 78) u87 87),Z1370,Z1370⟩,⟨Z2204,Z6216,Z2204,Z2204⟩,⟨(R u124 Z3035 124),(R Z7191 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4290,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1473 29),Z5357,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z6476 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3303 124),Z7390,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R (R Z7511 u24 24) u64 64),(R u1 Z90 1)⟩,⟨Z1018,Z4802,Z1018,Z1018⟩,⟨Z1756,(R Z5567 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2589 49),Z6775,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z263,Z3797,(R (R Z7661 u24 24) u40 40),Z263⟩,⟨Z1241,Z4993,Z1241,Z1241⟩,⟨Z1972,Z5946,Z1972,Z1972⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),(R Z6932 u80 80),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4130 u14 14) u78 78),(R Z7813 u40 40),(R Z485 u14 14)⟩,⟨Z1402,(R (R Z5129 u14 14) u78 78),Z1402,Z1402⟩,⟨Z2231,(R (R Z6303 u24 24) u80 80),Z2231,Z2231⟩,⟨(R u124 Z3091 124),Z7238,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4370 u87 87),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5398,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6532 u64 64),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3337,(R Z7414 u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,(R Z7442 u80 80),(R u1 Z11 1)⟩,⟨Z906,Z4536,Z906,Z906⟩,⟨(R u29 Z1566 29),Z5464,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),(R Z6608 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z146,Z3649,(R Z7567 u24 24),Z146⟩,⟨Z1039,(R (R (R Z4907 u14 14) u78 78) u87 87),Z1039,Z1039⟩,⟨Z1834,Z5638,Z1834,Z1834⟩,⟨(R u124 Z2669 124),Z6801,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u39 Z310 39),Z3856,(R Z7707 u40 40),(R u39 Z310 39)⟩,⟨Z1316,Z5056,Z1316,Z1316⟩,⟨(R (R Z2080 u103 103) u120 120),Z6036,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2965,(R Z7030 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4163 u14 14) u78 78),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R Z1435 u60 60),(R (R Z5159 u14 14) u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u108 Z2290 108),Z6364,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R Z3182 u64 64),(R Z7291 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R (R Z7465 u40 40) u80 80),(R u65 Z30 65)⟩,⟨Z936,(R Z4737 u87 87),Z936,Z936⟩,⟨Z1637,(R Z5511 u87 87),Z1637,Z1637⟩,⟨(R u113 Z2521 113),Z6681,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z175,Z3715,(R (R Z7611 u40 40) u64 64),Z175⟩,⟨(R Z1119 u24 24),Z4945,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,Z5712,Z1863,Z1863⟩,⟨(R u56 Z2750 56),(R Z6831 u40 40),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z383,Z3884,(R Z7745 u40 40),Z383⟩,⟨Z1351,(R (R Z5092 u14 14) u78 78),Z1351,Z1351⟩,⟨(R Z2159 u44 44),Z6148,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3015,(R Z7162 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z567,Z4256,Z567,Z567⟩,⟨(R u124 Z1452 124),Z5322,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2320 109),Z6428,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,(R Z7345 u40 40),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R Z7493 u40 40),(R u65 Z63 65)⟩,⟨Z991,(R (R Z4762 u14 14) u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5541 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z6754,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3760,(R (R Z7642 u24 24) u64 64),Z194⟩,⟨Z1145,(R Z4970 u87 87),Z1145,Z1145⟩,⟨Z1954,Z5800,Z1954,Z1954⟩,⟨(R u56 Z2789 56),(R Z6860 u40 40),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4058,Z7789,(R u65 Z434 65)⟩,⟨Z1382,(R (R (R Z5114 u14 14) u78 78) u87 87),Z1382,Z1382⟩,⟨(R Z2211 u44 44),Z6228,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3079 124),(R Z7198 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z599,(R Z4314 u87 87),Z599,Z599⟩,⟨(R u29 Z1480 29),Z5363,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2361 109),(R Z6488 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3317,(R (R Z7399 u24 24) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7517,(R u1 Z100 1)⟩,⟨Z1022,(R Z4814 u87 87),Z1022,Z1022⟩,⟨Z1761,(R Z5579 u87 87),Z1761,Z1761⟩,⟨(R u113 Z2603 113),(R (R Z6781 u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3826,(R Z7674 u24 24),(R Z271 u14 14)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5003,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1976,Z5968,Z1976,Z1976⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z6938 u40 40) u80 80),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z499,(R (R (R Z4135 u14 14) u78 78) u87 87),(R Z7836 u64 64),Z499⟩,⟨Z1408,(R (R Z5136 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u108 Z2270 108),(R Z6308 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3096 124),Z7243,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4420 u87 87),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1504 29),Z5411,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z6540 u40 40),Z2435,Z2435⟩,⟨Z3352,(R Z7421 u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R Z7448 u80 80),(R u1 Z18 1)⟩,⟨Z921,Z4582,Z921,Z921⟩,⟨(R u93 Z1583 93),Z5475,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),(R Z6620 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z158,Z3672,(R (R Z7577 u24 24) u64 64),Z158⟩,⟨(R u29 Z1044 29),(R (R Z4911 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5658,Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z6812,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,Z7718,(R u79 Z331 79)⟩,⟨Z1327,(R (R Z5077 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u45 Z2095 45),Z6064,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2972 u60 60),(R Z7073 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4168 u14 14) u78 78),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1440,(R (R Z5172 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u45 Z2301 45),(R Z6372 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3206,(R (R Z7299 u40 40) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7477 u80 80),Z35⟩,⟨Z959,Z4742,Z959,Z959⟩,⟨Z1650,(R Z5520 u87 87),Z1650,Z1650⟩,⟨(R u49 Z2525 49),(R Z6687 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z181,Z3721,Z7625,Z181⟩,⟨Z1128,Z4951,Z1128,Z1128⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5723,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2770,(R Z6838 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z391,(R (R Z3978 u14 14) u78 78),(R Z7758 u64 64),Z391⟩,⟨Z1356,(R (R Z5097 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u108 Z2174 108),Z6180,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3021 u60 60),(R Z7173 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z573,Z4266,Z573,Z573⟩,⟨Z1456,(R Z5335 u87 87),Z1456,Z1456⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6444,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3263,Z7358,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R Z7501 u24 24),(R u65 Z67 65)⟩,⟨Z998,(R Z4785 u87 87),Z998,Z998⟩,⟨Z1723,(R Z5549 u87 87),Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6759,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R Z7648 u24 24),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),Z4979,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1961,Z5852,Z1961,Z1961⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6870,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4082,(R Z7804 u40 40),(R u65 Z447 65)⟩,⟨Z1388,(R (R Z5118 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2215,Z6272,Z2215,Z2215⟩,⟨(R u124 Z3083 124),(R Z7203 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4332,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1486 93),Z5375,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6497,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3323,(R Z7405 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,Z7533,(R u1 Z104 1)⟩,⟨Z1027,(R Z4825 u87 87),Z1027,Z1027⟩,⟨(R u39 Z1770 39),Z5591,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2613 113),(R (R Z6785 u40 40) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z3831,(R (R Z7681 u24 24) u64 64),Z283⟩,⟨Z1254,Z5011,Z1254,Z1254⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z5984 u24 24),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2921 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4142 u14 14) u78 78),Z7846,(R Z507 u78 78)⟩,⟨Z1412,(R (R Z5141 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6316 u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3105,Z7253,Z3105,Z3105⟩⟩,⟨⟨Z797,Z4444,Z797,Z797⟩,⟨(R u93 Z1527 93),(R Z5422 u87 87),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6560,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3363,(R (R (R Z7426 u24 24) u40 40) u80 80),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R Z7455 u80 80),(R u65 Z22 65)⟩,⟨Z925,Z4616,Z925,Z925⟩,⟨Z1606,Z5489,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R Z6628 u40 40) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z162,Z3682,Z7583,Z162⟩,⟨(R u93 Z1076 93),(R (R Z4916 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1853 108),Z5679,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2720 113),(R Z6819 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z355,Z3876,(R Z7726 u64 64),Z355⟩,⟨Z1336,(R (R Z5082 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u109 Z2122 109),(R Z6100 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2984 124),(R Z7083 u24 24),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4172 u14 14) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1444,(R (R Z5178 u14 14) u78 78),Z1444,Z1444⟩,⟨(R u45 Z2306 45),Z6392,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,(R Z7308 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,(R (R Z7482 u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z971,(R (R Z4753 u14 14) u78 78),Z971,Z971⟩,⟨(R Z1656 u80 80),(R Z5526 u87 87),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2529 49),(R Z6697 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,Z3735,(R Z7632 u64 64),Z186⟩,⟨Z1135,Z4955,Z1135,Z1135⟩,⟨(R u109 Z1917 109),Z5746,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,(R Z6847 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z400 u80 80),Z4016,(R Z7770 u40 40),(R Z400 u80 80)⟩,⟨Z1360,(R (R (R Z5103 u14 14) u78 78) u87 87),Z1360,Z1360⟩,⟨Z2182,Z6196,Z2182,Z2182⟩,⟨(R u124 Z3030 124),(R Z7187 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z582,Z4276,Z582,Z582⟩,⟨Z1460,Z5347,Z1460,Z1460⟩,⟨(R u45 Z2332 45),(R Z6456 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3296 124),(R Z7372 u40 40),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R Z7506 u24 24),(R u65 Z71 65)⟩,⟨Z1005,Z4797,Z1005,Z1005⟩,⟨Z1749,(R Z5554 u87 87),Z1749,Z1749⟩,⟨(R u49 Z2577 49),(R Z6764 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3773,(R Z7656 u24 24),Z247⟩,⟨(R Z1173 u24 24),Z4986,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1967,Z5874,Z1967,Z1967⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6877 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z4114,(R Z7808 u40 40),Z475⟩,⟨Z1394,(R (R Z5125 u14 14) u78 78),Z1394,Z1394⟩,⟨(R u108 Z2222 108),(R Z6292 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3087 124),(R Z7227 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4350,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),Z5381,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6516,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,(R (R Z7410 u64 64) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7543 u40 40),(R u65 Z118 65)⟩,⟨Z1031,Z4837,Z1031,Z1031⟩,⟨(R Z1813 u103 103),Z5597,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2617 113),(R Z6791 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3845,(R Z7689 u40 40),Z292⟩,⟨(R u93 Z1286 93),Z5027,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6000 u40 40),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u113 Z2934 113),(R Z6970 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4147 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1416,(R (R Z5147 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u108 Z2281 108),(R Z6333 u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7267 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4476,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),Z5432,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2467 108),(R Z6572 u40 40),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3376,(R (R Z7431 u24 24) u80 80),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,(R Z7438 u80 80),(R u1 Z5 1)⟩,⟨Z883,Z4528,Z883,Z883⟩,⟨(R u29 Z1555 29),Z5453,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6596,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3642,Z7559,(R u65 Z129 65)⟩,⟨Z1036,Z4903,Z1036,Z1036⟩,⟨Z1821,Z5616,Z1821,Z1821⟩,⟨(R Z2652 u60 60),Z6797,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z298 u78 78),Z3852,Z7701,(R Z298 u78 78)⟩,⟨Z1307,Z5046,Z1307,Z1307⟩,⟨Z2074,Z6024,Z2074,Z2074⟩,⟨Z2953,(R Z7013 u40 40),Z2953,Z2953⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4155 u14 14) u78 78),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1425,(R (R Z5155 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u108 Z2286 108),Z6352,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3179 u64 64),Z7285,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,(R (R Z7462 u40 40) u80 80),(R u65 Z27 65)⟩,⟨Z932,(R (R Z4733 u14 14) u78 78),Z932,Z932⟩,⟨(R (R Z1630 u24 24) u64 64),Z5502,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6672 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z167,Z3707,(R Z7604 u64 64),Z167⟩,⟨Z1112,Z4940,Z1112,Z1112⟩,⟨(R u108 Z1859 108),Z5707,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2745 56),(R (R Z6828 u24 24) u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3881,(R Z7742 u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1347,(R (R Z5089 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2156,Z6128,Z2156,Z2156⟩,⟨Z2997,(R (R Z7117 u24 24) u64 64),Z2997,Z2997⟩⟩,⟨⟨Z562,(R (R Z4187 u14 14) u78 78),Z562,Z562⟩,⟨(R u124 Z1449 124),(R (R Z5192 u14 14) u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2316 109),Z6412,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,(R Z7339 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,(R (R Z7488 u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z986,(R (R Z4758 u14 14) u78 78),Z986,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5535 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6749 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z191,Z3756,(R Z7639 u24 24),Z191⟩,⟨Z1142,(R Z4966 u87 87),Z1142,Z1142⟩,⟨(R Z1948 u40 40),Z5788,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2785,(R Z6857 u40 40),Z2785,Z2785⟩⟩,⟨⟨Z406,(R (R Z4050 u14 14) u78 78),Z7783,Z406⟩,⟨Z1375,(R (R (R Z5109 u14 14) u78 78) u87 87),Z1375,Z1375⟩,⟨Z2207,Z6217,Z2207,Z2207⟩,⟨Z3038,(R (R Z7194 u40 40) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z593,Z4306,Z593,Z593⟩,⟨(R u29 Z1474 29),Z5358,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),(R Z6477 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3306,(R Z7391 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z7513,(R u1 Z91 1)⟩,⟨Z1019,Z4804,Z1019,Z1019⟩,⟨Z1757,(R Z5571 u87 87),Z1757,Z1757⟩,⟨(R u49 Z2590 49),(R Z6778 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3799,(R (R Z7662 u24 24) u40 40),(R Z268 u14 14)⟩,⟨Z1244,Z4997,Z1244,Z1244⟩,⟨Z1973,Z5956,Z1973,Z1973⟩,⟨(R u56 Z2841 56),(R Z6933 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z488,(R (R Z4131 u14 14) u78 78),(R (R Z7814 u40 40) u64 64),Z488⟩,⟨Z1403,(R (R Z5131 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2235,(R (R Z6304 u24 24) u80 80),Z2235,Z2235⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7239,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4378 u87 87),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1500,Z5401,Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z6533,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,(R (R Z7415 u40 40) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R Z7444 u80 80),(R u1 Z12 1)⟩,⟨Z907,Z4552,Z907,Z907⟩,⟨(R u29 Z1568 29),Z5471,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R Z6612 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z147,Z3651,(R Z7572 u24 24),Z147⟩,⟨Z1040,(R (R Z4908 u14 14) u78 78),Z1040,Z1040⟩,⟨(R (R Z1840 u40 40) u44 44),Z5645,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u124 Z2674 124),(R Z6805 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u39 Z316 39),Z3857,(R Z7708 u40 40),(R u39 Z316 39)⟩,⟨Z1321,(R (R Z5073 u14 14) u78 78),Z1321,Z1321⟩,⟨(R (R Z2081 u103 103) u120 120),Z6052,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2968 u60 60),Z7032,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4164 u14 14) u78 78),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1437 u60 60),(R (R Z5160 u14 14) u78 78),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2297 45),Z6368,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,(R Z7294 u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R (R Z7466 u40 40) u80 80),(R u65 Z31 65)⟩,⟨Z941,Z4738,Z941,Z941⟩,⟨Z1641,(R Z5512 u87 87),Z1641,Z1641⟩,⟨Z2522,Z6683,Z2522,Z2522⟩⟩,⟨⟨Z178,Z3716,Z7618,Z178⟩,⟨Z1122,Z4946,Z1122,Z1122⟩,⟨(R u108 Z1864 108),Z5716,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2754,Z6833,Z2754,Z2754⟩⟩,⟨⟨Z385,Z3885,(R (R Z7747 u40 40) u64 64),Z385⟩,⟨Z1353,(R (R Z5093 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u108 Z2164 108),Z6152,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3018,Z7165,Z3018,Z3018⟩⟩,⟨⟨Z568,(R Z4258 u87 87),Z568,Z568⟩,⟨Z1453,Z5325,Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z6432,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3258,Z7349,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,Z7495,(R u65 Z64 65)⟩,⟨Z992,(R (R Z4763 u14 14) u78 78),Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5542 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6755,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R Z7643 u24 24),(R u1 Z195 1)⟩,⟨Z1146,(R Z4974 u87 87),Z1146,Z1146⟩,⟨Z1956,Z5809,Z1956,Z1956⟩,⟨(R u56 Z2791 56),(R Z6861 u40 40),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4062,(R Z7790 u64 64),(R u65 Z440 65)⟩,⟨Z1383,(R (R Z5115 u14 14) u78 78),Z1383,Z1383⟩,⟨(R Z2212 u44 44),(R Z6232 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3080 124),(R Z7199 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4318,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1483 29),Z5368,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R (R Z6489 u24 24) u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R Z7400 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R Z7521 u64 64),(R u1 Z101 1)⟩,⟨Z1023,(R Z4815 u87 87),Z1023,Z1023⟩,⟨Z1762,(R Z5580 u87 87),Z1762,Z1762⟩,⟨(R u113 Z2604 113),(R Z6782 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3827,(R (R Z7677 u24 24) u64 64),(R Z273 u14 14)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5006,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u39 Z1989 39),(R Z5972 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2893,(R Z6941 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z500,(R (R (R Z4136 u14 14) u78 78) u87 87),(R Z7839 u64 64),Z500⟩,⟨Z1409,(R (R Z5137 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6309 u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7244,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z794,Z4423,Z794,Z794⟩,⟨(R u29 Z1505 29),Z5417,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6548,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3353,(R (R Z7422 u64 64) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3424,(R Z7451 u80 80),(R u65 Z19 65)⟩,⟨Z922,Z4584,Z922,Z922⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5476,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2509 113),(R Z6624 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z159,Z3675,Z7578,Z159⟩,⟨(R u29 Z1051 29),(R (R Z4912 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u108 Z1849 108),Z5666,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2713 113),Z6813,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z3873,(R Z7722 u64 64),(R (R Z349 u87 87) u103 103)⟩,⟨Z1329,(R (R Z5078 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z6068,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2973 124),(R Z7077 u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4169 u14 14) u78 78),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1441,(R (R Z5173 u14 14) u78 78),Z1441,Z1441⟩,⟨(R u45 Z2302 45),Z6380,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3207,(R Z7302 u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R (R Z7478 u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z960,Z4749,Z960,Z960⟩,⟨(R Z1653 u80 80),(R Z5521 u87 87),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2526 49),(R Z6688 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z183,Z3722,(R Z7626 u64 64),Z183⟩,⟨Z1132,(R Z4952 u87 87),Z1132,Z1132⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5736,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2777,(R Z6840 u40 40),Z2777,Z2777⟩⟩,⟨⟨Z392,(R (R Z3980 u14 14) u78 78),Z7761,Z392⟩,⟨Z1357,(R (R Z5100 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u108 Z2176 108),Z6184,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3023 u60 60),Z7177,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z576,Z4270,Z576,Z576⟩,⟨(R u124 Z1457 124),Z5340,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2329,(R Z6448 u64 64),Z2329,Z2329⟩,⟨(R u124 Z3291 124),(R Z7362 u40 40),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,(R Z7502 u24 24),(R u65 Z68 65)⟩,⟨Z999,Z4786,Z999,Z999⟩,⟨Z1735,(R Z5550 u87 87),Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6760,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R (R Z7651 u24 24) u64 64),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),Z4980,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1962,Z5856,Z1962,Z1962⟩,⟨(R u39 Z2801 39),(R Z6873 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z455 u77 77),Z4087,(R Z7805 u40 40),(R Z455 u77 77)⟩,⟨Z1389,(R (R Z5120 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u108 Z2217 108),Z6280,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7207 u40 40),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4334,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1488 93),Z5376,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6500,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3324,(R Z7407 u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7540 u40 40),(R u65 Z115 65)⟩,⟨Z1028,Z4827,Z1028,Z1028⟩,⟨Z1789,Z5592,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z6787 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z3837,(R Z7683 u24 24),Z285⟩,⟨(R u29 Z1255 29),Z5014,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u39 Z1999 39) u40 40),Z5988,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u113 Z2927 113),(R Z6947 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4143 u14 14) u78 78),(R Z7848 u64 64),(R Z508 u78 78)⟩,⟨Z1413,(R (R Z5142 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z6320 u40 40) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7257 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z798 u14 14) u15 15),Z4462,(R (R Z798 u14 14) u15 15),(R (R Z798 u14 14) u15 15)⟩,⟨(R u93 Z1528 93),(R Z5426 u87 87),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),Z6564,(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3372,(R (R Z7428 u24 24) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R Z7456 u80 80),(R u65 Z23 65)⟩,⟨Z926,Z4691,Z926,Z926⟩,⟨Z1612,Z5493,Z1612,Z1612⟩,⟨(R u113 Z2513 113),Z6656,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z163,Z3683,Z7584,Z163⟩,⟨(R u93 Z1077 93),(R (R Z4919 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z5688,Z1854,Z1854⟩,⟨Z2731,(R Z6820 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z358,Z3877,(R Z7729 u64 64),Z358⟩,⟨Z1341,(R (R Z5083 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2133,Z6104,Z2133,Z2133⟩,⟨(R u124 Z2985 124),(R Z7087 u40 40),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4182 u14 14) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1445,(R (R Z5181 u14 14) u78 78),Z1445,Z1445⟩,⟨(R u45 Z2310 45),Z6396,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3232 u64 64),(R Z7312 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R Z7484 u80 80),(R u1 Z40 1)⟩,⟨Z972,(R (R (R Z4754 u14 14) u78 78) u87 87),Z972,Z972⟩,⟨(R Z1657 u80 80),(R Z5527 u87 87),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6700 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z187,Z3737,(R Z7633 u24 24),Z187⟩,⟨Z1136,Z4957,Z1136,Z1136⟩,⟨(R Z1920 u103 103),Z5756,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),(R Z6848 u40 40),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4022,(R Z7771 u40 40),(R Z401 u80 80)⟩,⟨Z1362,(R (R (R Z5104 u14 14) u78 78) u87 87),Z1362,Z1362⟩,⟨Z2187,Z6200,Z2187,Z2187⟩,⟨(R u124 Z3031 124),(R Z7188 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z587 u44 44),Z4280,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1468 29),Z5352,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),(R Z6460 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3297 124),(R Z7373 u40 40),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z87,Z3581,(R Z7507 u24 24),Z87⟩,⟨Z1009,Z4798,Z1009,Z1009⟩,⟨Z1751,(R Z5557 u87 87),Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z6768,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z250,Z3774,(R Z7657 u24 24),Z250⟩,⟨Z1174,Z4989,Z1174,Z1174⟩,⟨Z1968,Z5886,Z1968,Z1968⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6880 u64 64),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z480 u14 14),Z4119,(R Z7809 u40 40),(R Z480 u14 14)⟩,⟨Z1395,(R (R Z5126 u14 14) u78 78),Z1395,Z1395⟩,⟨(R u108 Z2223 108),(R Z6296 u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7229 u24 24),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4362,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),Z5383,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6520,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3331,(R (R Z7411 u24 24) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z7544 u40 40),(R u65 Z125 65)⟩,⟨Z1032,Z4839,Z1032,Z1032⟩,⟨(R Z1814 u103 103),Z5601,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2626,(R (R Z6792 u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z294 u78 78),Z3847,Z7691,(R Z294 u78 78)⟩,⟨(R u93 Z1287 93),Z5028,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2003 39),Z6008,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2939 113),(R (R Z6974 u24 24) u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,(R (R Z4148 u14 14) u78 78),Z512,Z512⟩,⟨Z1418,(R (R Z5148 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6336 u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7268 u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4511,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2472 108),Z6580,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3378,(R (R Z7432 u24 24) u80 80),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R Z7439 u80 80),(R u1 Z9 1)⟩,⟨Z894,Z4532,Z894,Z894⟩,⟨(R u29 Z1557 29),Z5455,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),(R Z6597 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3644,(R Z7560 u64 64),(R u65 Z130 65)⟩,⟨Z1037,(R (R Z4905 u14 14) u78 78),Z1037,Z1037⟩,⟨Z1822,Z5620,Z1822,Z1822⟩,⟨(R u124 Z2662 124),(R Z6798 u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3854,(R Z7704 u64 64),(R Z299 u78 78)⟩,⟨Z1309,Z5049,Z1309,Z1309⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6028 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2956,(R (R Z7015 u40 40) u64 64),Z2956,Z2956⟩⟩,⟨⟨(R Z535 u15 15),(R (R Z4156 u14 14) u78 78),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨Z1427,(R (R Z5156 u14 14) u78 78),Z1427,Z1427⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6356 u24 24),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R Z3180 u64 64),(R Z7286 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R (R Z7463 u40 40) u80 80),(R u65 Z28 65)⟩,⟨Z933,Z4735,Z933,Z933⟩,⟨(R (R Z1631 u24 24) u64 64),Z5508,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z6676,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z172,Z3708,(R Z7607 u40 40),Z172⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨(R u108 Z1861 108),Z5710,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2748 56),Z6829,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z380,Z3882,(R Z7743 u40 40),Z380⟩,⟨Z1348,(R (R Z5090 u14 14) u78 78),Z1348,Z1348⟩,⟨(R Z2157 u44 44),Z6132,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2999,Z7124,Z2999,Z2999⟩⟩,⟨⟨Z565,(R (R Z4188 u14 14) u78 78),Z565,Z565⟩,⟨Z1450,Z5316,Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z6416,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R Z7341 u24 24),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R Z7489 u24 24),(R u1 Z45 1)⟩,⟨(R Z988 u87 87),(R (R Z4759 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5536 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6750,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z192,Z3758,(R Z7640 u24 24),Z192⟩,⟨Z1143,(R Z4967 u87 87),Z1143,Z1143⟩,⟨Z1951,Z5796,Z1951,Z1951⟩,⟨(R Z2786 u120 120),(R Z6858 u40 40),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4051 u14 14) u78 78),(R Z7786 u64 64),(R u1 Z408 1)⟩,⟨Z1380,(R (R (R Z5110 u14 14) u78 78) u87 87),Z1380,Z1380⟩,⟨Z2209,Z6220,Z2209,Z2209⟩,⟨Z3044,(R Z7196 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z594,Z4308,Z594,Z594⟩,⟨(R u29 Z1475 29),Z5361,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),(R Z6480 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3309 124),(R Z7394 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R Z7514 u40 40),(R u1 Z92 1)⟩,⟨Z1020,Z4812,Z1020,Z1020⟩,⟨Z1759,(R Z5572 u87 87),Z1759,Z1759⟩,⟨(R u49 Z2591 49),(R Z6779 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3800,(R (R Z7663 u24 24) u40 40),(R Z269 u14 14)⟩,⟨(R Z1248 u87 87),Z5000,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1974,Z5960,Z1974,Z1974⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z6934 u24 24) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4132 u14 14) u78 78),Z7833,Z489⟩,⟨Z1406,(R (R Z5132 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2241,(R Z6305 u80 80),Z2241,Z2241⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7240 u40 40),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4404 u87 87),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1501 29),Z5403,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6536,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3341,(R Z7417 u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,(R (R Z7445 u40 40) u80 80),(R u1 Z14 1)⟩,⟨Z908,Z4556,Z908,Z908⟩,⟨(R u93 Z1580 93),Z5472,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R Z6613 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z148,Z3652,(R Z7574 u24 24),Z148⟩,⟨Z1041,(R (R Z4909 u14 14) u78 78),Z1041,Z1041⟩,⟨Z1845,Z5646,Z1845,Z1845⟩,⟨(R Z2677 u120 120),(R Z6806 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z321 u15 15),Z3861,(R Z7709 u40 40),(R Z321 u15 15)⟩,⟨Z1322,(R (R (R Z5074 u14 14) u78 78) u87 87),Z1322,Z1322⟩,⟨(R Z2082 u120 120),(R Z6056 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2969 u60 60),(R Z7033 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z541,(R (R Z4166 u14 14) u78 78),Z541,Z541⟩,⟨(R Z1438 u60 60),(R (R Z5163 u14 14) u78 78),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2298 45),(R Z6369 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,(R Z7296 u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R (R (R Z7467 u40 40) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z953,Z4739,Z953,Z953⟩,⟨Z1643,(R Z5516 u87 87),Z1643,Z1643⟩,⟨(R u49 Z2523 49),Z6684,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z179,Z3718,(R Z7622 u64 64),Z179⟩,⟨Z1124,Z4947,Z1124,Z1124⟩,⟨Z1867,Z5719,Z1867,Z1867⟩,⟨Z2768,Z6834,Z2768,Z2768⟩⟩,⟨⟨Z386,Z3886,Z7754,Z386⟩,⟨Z1354,(R (R Z5095 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u108 Z2165 108),Z6156,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3019,(R Z7166 u64 64),Z3019,Z3019⟩⟩,⟨⟨Z570,(R Z4260 u87 87),Z570,Z570⟩,⟨(R u124 Z1454 124),(R Z5328 u87 87),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2323 109),Z6436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,(R Z7354 u40 40),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7496,(R u65 Z65 65)⟩,⟨Z993,(R (R Z4766 u14 14) u78 78),Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5544 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6756 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z218,Z3762,(R (R Z7644 u24 24) u40 40),Z218⟩,⟨Z1147,(R Z4977 u87 87),Z1147,Z1147⟩,⟨Z1957,Z5810,Z1957,Z1957⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6862 u40 40) u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4070,(R Z7793 u64 64),(R u65 Z441 65)⟩,⟨Z1384,(R (R Z5116 u14 14) u78 78),Z1384,Z1384⟩,⟨(R Z2213 u44 44),(R Z6248 u24 24),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7200 u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4326,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1484 93),Z5371,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2381 u78 78),(R (R Z6492 u24 24) u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3319,(R Z7402 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R Z7523 u40 40),(R u1 Z102 1)⟩,⟨Z1025,(R Z4817 u87 87),Z1025,Z1025⟩,⟨Z1763,(R Z5586 u87 87),Z1763,Z1763⟩,⟨(R u113 Z2605 113),(R Z6783 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z3829,(R Z7678 u24 24),Z276⟩,⟨(R (R Z1252 u87 87) u120 120),Z5007,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u39 Z1994 39),Z5976,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u49 Z2895 49),(R Z6943 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z501,(R (R Z4138 u14 14) u78 78),Z7844,Z501⟩,⟨Z1410,(R (R Z5138 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6312 u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7247 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z795,Z4430,Z795,Z795⟩,⟨(R u29 Z1507 29),(R Z5418 u87 87),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u40 40) u44 44),Z6552,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3357,(R (R Z7423 u24 24) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R (R Z7452 u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z923,Z4587,Z923,Z923⟩,⟨(R u93 Z1592 93),Z5479,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),(R (R Z6625 u40 40) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z160,Z3677,(R Z7580 u40 40),Z160⟩,⟨(R u29 Z1056 29),(R (R Z4914 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1850,Z5674,Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z6817 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z3874,Z7723,Z353⟩,⟨Z1330,(R (R Z5079 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u109 Z2115 109),(R Z6072 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),(R Z7080 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4170 u14 14) u78 78),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1442,(R (R Z5176 u14 14) u78 78),Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z6384,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3208,(R Z7305 u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7479 u80 80),(R u1 Z37 1)⟩,⟨Z962,Z4750,Z962,Z962⟩,⟨Z1654,(R Z5522 u87 87),Z1654,Z1654⟩,⟨(R u49 Z2527 49),Z6692,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z184,Z3724,(R Z7629 u64 64),Z184⟩,⟨Z1133,Z4953,Z1133,Z1133⟩,⟨(R u109 Z1905 109),Z5738,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6843,Z2778,Z2778⟩⟩,⟨⟨Z395,Z4003,(R Z7762 u64 64),Z395⟩,⟨Z1358,(R (R Z5101 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u108 Z2177 108),(R Z6188 u24 24),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3026 124),(R Z7180 u40 40),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z577,Z4273,Z577,Z577⟩,⟨(R u124 Z1458 124),Z5341,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2330 45),(R Z6449 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3293,(R Z7369 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R Z7503 u24 24),(R u65 Z69 65)⟩,⟨Z1003,Z4789,Z1003,Z1003⟩,⟨Z1736,(R Z5552 u87 87),Z1736,Z1736⟩,⟨Z2575,Z6761,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R (R Z7652 u24 24) u40 40),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),Z4981,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1963,Z5862,Z1963,Z1963⟩,⟨(R u39 Z2803 39),Z6874,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z459,Z4094,(R Z7806 u40 40),Z459⟩,⟨Z1390,(R (R Z5121 u14 14) u78 78),Z1390,Z1390⟩,⟨(R u108 Z2219 108),Z6288,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3085 124),(R Z7214 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4336,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1489 93),Z5377,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),(R Z6504 u40 40),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3325,(R Z7408 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7541 u40 40),(R u65 Z116 65)⟩,⟨Z1029,Z4831,Z1029,Z1029⟩,⟨Z1811,Z5593,Z1811,Z1811⟩,⟨(R u113 Z2615 113),(R Z6788 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z3842,(R (R Z7684 u24 24) u64 64),Z286⟩,⟨(R u29 Z1267 29),Z5015,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u39 Z2000 39) u40 40),Z5992,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u113 Z2928 113),(R Z6951 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z509,(R (R Z4145 u14 14) u78 78),(R Z7851 u64 64),Z509⟩,⟨Z1414,(R (R Z5143 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u108 Z2279 108),(R Z6328 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7264 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z799 u14 14) u15 15),Z4470,(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨(R u93 Z1530 93),(R Z5429 u87 87),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z6568 u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3373,(R (R Z7429 u24 24) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3437,(R Z7457 u80 80),(R u65 Z24 65)⟩,⟨Z927,Z4692,Z927,Z927⟩,⟨(R Z1627 u24 24),Z5494,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2514 113),Z6660,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z164,Z3684,Z7585,Z164⟩,⟨(R Z1091 u87 87),(R (R Z4920 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u108 Z1855 108),Z5693,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2734,(R (R Z6821 u24 24) u40 40),Z2734,Z2734⟩⟩,⟨⟨Z364,Z3878,(R Z7733 u40 40),Z364⟩,⟨Z1342,(R (R Z5086 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2136,(R Z6112 u80 80),Z2136,Z2136⟩,⟨(R u124 Z2987 124),(R Z7099 u40 40),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4183 u14 14) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1446 124),(R (R Z5182 u14 14) u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2312 45),(R Z6400 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3233 u64 64),(R Z7320 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R (R Z7485 u64 64) u80 80),(R u1 Z41 1)⟩,⟨(R Z983 u87 87),(R (R Z4755 u14 14) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1658 u80 80),(R Z5531 u87 87),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2531 49),(R Z6708 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z188,Z3738,(R Z7634 u24 24),Z188⟩,⟨Z1137,Z4960,Z1137,Z1137⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z6850,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4027,(R Z7772 u40 40),(R Z403 u80 80)⟩,⟨Z1368,(R (R (R Z5105 u14 14) u78 78) u87 87),Z1368,Z1368⟩,⟨Z2189,(R Z6204 u40 40),Z2189,Z2189⟩,⟨(R u124 Z3032 124),(R Z7189 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4286,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1469 29),Z5353,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),(R (R Z6464 u24 24) u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3300,(R (R Z7376 u40 40) u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R Z7508 u24 24),Z88⟩,⟨Z1016,(R Z4799 u87 87),Z1016,Z1016⟩,⟨Z1754,(R Z5558 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R Z6771 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z251,Z3793,(R Z7658 u24 24),Z251⟩,⟨Z1238,Z4991,Z1238,Z1238⟩,⟨Z1969,Z5902,Z1969,Z1969⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z6909 u40 40),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4126 u14 14) u78 78),(R Z7810 u40 40),(R Z482 u14 14)⟩,⟨Z1396,(R (R Z5127 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u108 Z2224 108),(R Z6300 u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3089 124),(R Z7234 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4364,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1495 93),Z5385,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6524,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,(R Z7412 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R (R Z7545 u40 40) u64 64),(R u65 Z126 65)⟩,⟨Z1033,Z4857,Z1033,Z1033⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,⟨Z2628,Z6793,Z2628,Z2628⟩⟩,⟨⟨(R Z295 u78 78),Z3848,Z7693,(R Z295 u78 78)⟩,⟨(R u93 Z1292 93),Z5037,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z6012,Z2067,Z2067⟩,⟨Z2942,(R (R Z6981 u24 24) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z516,(R (R Z4150 u14 14) u78 78),Z516,Z516⟩,⟨Z1419,(R (R Z5150 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u108 Z2283 108),(R Z6340 u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7269 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1552 u78 78),Z5438,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u108 Z2473 108),Z6584,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3382,(R (R (R Z7433 u24 24) u64 64) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38004 ok38004)
