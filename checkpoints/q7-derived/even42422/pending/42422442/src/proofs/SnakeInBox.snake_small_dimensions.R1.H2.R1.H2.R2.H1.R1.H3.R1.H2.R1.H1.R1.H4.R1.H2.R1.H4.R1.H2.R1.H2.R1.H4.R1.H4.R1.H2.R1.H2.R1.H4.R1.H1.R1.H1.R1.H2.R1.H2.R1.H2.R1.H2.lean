import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s35106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 116559775957036) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 85221547401228) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194287) (lf 7231952417295469838350) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 12214255651) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 139652339056726) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1062934733740933134) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 972878680488017976) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14161436819) (lf 1135039055815114819) (lf 14161436819) (lf 14161436819)) (node (lf 516157) (lf 9371720695450234617886) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 1071957876786708536) (lf 16980386013) (lf 16980386013)) (lf 141304224686305)) (node (node (lf 352291) (lf 900799095412162576) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 9371846803936382615596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 1071986464089030764) (lf 16443547813) (lf 16443547813)) (lf 3244337))) (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (node (lf 11745452175) (lf 139649654702126) (lf 11745452175) (lf 11745452175)) (node (lf 12396644407632368042000) (lf 1044920334828765192) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584161873) (lf 1153040261795479572) (lf 7584161873) (lf 7584161873))) (node (node (lf 79174300680324) (lf 17046683683) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702591025301) (lf 864783491727163420) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 1130534358286712852) (lf 6510288981) (lf 6510288981)) (node (lf 7047159865) (lf 972885277557784644) (lf 7047159865) (lf 7047159865))) (node (node (lf 1237015) (lf 131951059927056) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 774711499985092648) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 1130533261996294212) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 125906229436549) (lf 10603446300) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 7379517380278345973806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992018976014504) (lf 140754334695542) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 7583686673) (lf 123157516910646) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610181) (lf 738675560435449868) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 8707691955289546227748) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671497359) (lf 900814488306475052) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407855638) (lf 1144008871808172060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 828752501791981604) (lf 778323) (lf 778323)) (node (lf 114852565098911132447113276) (lf 140753058463824) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 117658348609682) (lf 6641584550441164013584) (lf 117658348609682) (lf 117658348609682)) (node (lf 4094009373) (lf 9371810772940340330536) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 138004547862608) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 3825541129) (lf 94568603549726) (lf 3825541129) (lf 3825541129)) (node (lf 48933166948361) (lf 1008905279020564532) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930637) (lf 972852292208951304) (lf 68727060930637) (lf 68727060930637)) (lf 3490125))) (node (node (node (lf 9740205152083120300038) (lf 864770297789153296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1098963530625744908) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461493) (lf 8560262117887677497380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5435957257) (lf 900825483422752832) (lf 5435957257) (lf 5435957257)) (node (lf 3825655861) (lf 117653516156956) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 1098968479434702884) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 1153056760107286632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399830) (lf 783705505100316688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 9297942734051098345516) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 1098997066737025112) (lf 7047258181) (lf 7047258181)) (lf 3522845)) (node (node (lf 3154485291) (lf 100066832859176) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 1135017065582264392) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413930598572) (lf 7969822179145682452492) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490135)))) (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 1062952877763674276) (lf 138550008840236) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1826959) (lf 698139315229851656) (lf 1826959) (lf 1826959)) (node (lf 17114718383) (lf 9076680867865308987406) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 138554572243056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384919) (lf 1107970730014720014) (lf 14564384919) (lf 14564384919)) (node (lf 139654554599606) (lf 1107986671322398776) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 46732801122323) (lf 86871082516496) (lf 46732801122323) (lf 46732801122323)) (node (lf 516123) (lf 7379517371482252951582) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 1107986673805738040) (lf 8523620447) (lf 8523620447)) (lf 1157564759124345056)) (node (node (lf 88253503491431971867082756) (lf 954842291477512208) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559293) (lf 1080958476085723180) (lf 17248559293) (lf 17248559293)) (node (lf 7986815079) (lf 1108015258624950299) (lf 7986815079) (lf 7986815079)) (lf 3391797))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 16040583343) (lf 12080218164) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1071941932593037320) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 7231862349700968775702) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 94567664820356) (lf 5100822556) (lf 94567664820356) (lf 94567664820356)) (node (lf 9002857885867424759972) (lf 1008898681950502940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 140747891441684) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693418338057388088) (lf 8707836088069808390212) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47830836371463) (lf 774698303697944592) (lf 47830836371463) (lf 47830836371463)) (node (lf 1400987) (lf 9297933724652820332584) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 1107993270875504708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3482023)) (node (node (lf 12282355881) (lf 12080021532) (lf 12282355881) (lf 12282355881)) (node (lf 125358554284229) (lf 9371846805035894243374) (lf 125358554284229) (lf 125358554284229)) (node (lf 7449976939) (lf 1152998479547695112) (lf 7449976939) (lf 7449976939)) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362444817) (lf 109964048269376) (lf 4362444817) (lf 4362444817)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1153022670682914852) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 900815587818102830) (lf 11745222795) (lf 11745222795)) (node (lf 135802505339063) (lf 1080959575597105180) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608356753915930) (lf 90165322481691) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224653533) (lf 1099009158747635792) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 237595) (lf 6420241635954756255760) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 1080956277062467624) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 138005084799056) (lf 827427) (lf 827427)) (lf 3195157)) (node (node (lf 12416524453) (lf 105563719991326) (lf 12416524453) (lf 12416524453)) (node (lf 57729796874249) (lf 9371909858729212428340) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016382146554406048989228) (lf 8707836055084459556872) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244369))) (node (node (node (lf 110512261111941) (lf 1080943082922860560) (lf 110512261111941) (lf 110512261111941)) (node (lf 12148170899) (lf 15033172044) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206549) (lf 140747891376140) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980596) (lf 1153040262869221412) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731940489) (lf 1135012667535679552) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542185) (lf 1080981565829988380) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 140748495478820) (lf 1810525) (lf 1810525)) (node (lf 141304358953151) (lf 1153056760912593012) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8191210140077751713934) (lf 9297942718657935556624) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 140751985139800) (lf 7315693605) (lf 7315693605)) (lf 3490079)) (node (node (lf 11745452171) (lf 116559507521576) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 9298239987019668127816) (lf 1663115) (lf 1663115)) (node (lf 69826438324271) (lf 972854491232206860) (lf 69826438324271) (lf 69826438324271)) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 1062952877763625100) (lf 105564793733166) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843418185) (lf 828747552714588168) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 9076861011850404134926) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 42334217707533) (lf 14362001443) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740181) (lf 783713199668314140) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650839) (lf 1130504671472320532) (lf 16577650839) (lf 16577650839)) (node (lf 7986913369) (lf 1153040264211398712) (lf 7986913369) (lf 7986913369))) (node (node (lf 10182981059645083369476) (lf 98965710602256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564861) (lf 9371846796239801221150) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 107762542051396) (lf 8523603999) (lf 8523603999)) (lf 1157564758318907584)) (node (node (lf 88255274414894044026257412) (lf 7896161305839299887120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 8855446056262632734764) (lf 614467) (lf 614467)) (node (lf 7584161833) (lf 140754334613612) (lf 7584161833) (lf 7584161833)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 4362461229) (lf 131953475846196) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 1107970729612066824) (lf 16309199059) (lf 16309199059)) (node (lf 140753663541484) (lf 972859988790345750) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 25840603750407) (lf 900806791725080606) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 810742494416699420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008925627905638600) (lf 882790749182656534) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2072827) (lf 1071975465952673872) (lf 2072827) (lf 2072827))) (node (node (lf 10256777044239291965458) (lf 1008885487810871312) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548349) (lf 7379508369780556333096) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 140750642700356) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178761)) (node (node (lf 1491112) (lf 622620) (lf 1491112) (lf 1491112)) (node (lf 125358554259588) (lf 8855446057362144362542) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040943819) (lf 9002677715489687502856) (lf 16040943819) (lf 16040943819)) (lf 3342661))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 7583834153) (lf 123158187999296) (lf 7583834153) (lf 7583834153)) (node (lf 134704738771155) (lf 972862741059141644) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389566549) (lf 9076680879959936892964) (lf 8389566549) (lf 8389566549))) (node (node (lf 9346855575561) (lf 819754092724666420) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388631) (lf 900819985864507420) (lf 12282388631) (lf 12282388631)) (node (lf 2056413) (lf 972867689868099620) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 9076861052532334362712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269899) (lf 7379472327789397770256) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 9371909852132142661672) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 17180876880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211543)) (node (node (lf 15637881001) (lf 117658348077086) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 8855337975369133785142) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091621) (lf 6051171644292049518604) (lf 139104396091621) (lf 139104396091621)) (lf 3375445))) (node (node (node (lf 109962438189188) (lf 10603749406) (lf 109962438189188) (lf 109962438189188)) (node (lf 16308920467) (lf 117661971955796) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 1130493675953225742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 9076843009546522525732) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 116553870311491) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719541) (lf 6641584558137745408030) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 101165472284728) (lf 6510321693) (lf 6510321693)) (lf 9445881521099197104318)) (node (node (lf 15101075601) (lf 9297969740255699828752) (lf 15101075601) (lf 15101075601)) (node (lf 12819292335) (lf 819749695282135084) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 1130533264412213352) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (node (lf 44535388872717) (lf 1080980466318344268) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 1153040261258608652) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 117659421818926) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418129) (lf 85221278613512) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211025) (lf 9002839851673342902292) (lf 7584211025) (lf 7584211025))) (node (node (lf 81000834017446539126980612) (lf 16107044899) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 1080950779503951900) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401685) (lf 1044920335634071572) (lf 5973401685) (lf 5973401685)) (node (lf 7986683961) (lf 1153051259327840312) (lf 7986683961) (lf 7986683961))) (node (node (lf 116558232961156) (lf 9664299024) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056381) (lf 9372026940224896368670) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 1130522266879852612) (lf 15101321375) (lf 15101321375)) (lf 3195139)) (node (node (lf 99517145063557) (lf 8855401004873196158992) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115943860034904130) (lf 7084360467899201519662) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108474212521) (lf 140753461534830) (lf 128108474212521) (lf 128108474212521)) (lf 3522875))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 3154452497) (lf 109963377180726) (lf 3154452497) (lf 3154452497)) (node (lf 16309182611) (lf 698136016963354636) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 7231952429390097743908) (lf 7986913395) (lf 7986913395))) (node (node (lf 87420906365067) (lf 1134993975838007326) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508503) (lf 963864884028997660) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866671304) (lf 1062934734277804054) (lf 123159866671304) (lf 123159866671304)) (node (lf 2072701) (lf 1062977062656868432) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 6641539514444890226704) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 9371756729744811786280) (lf 8389140541) (lf 8389140541)) (node (lf 15101305049) (lf 127553751547984) (lf 15101305049) (lf 15101305049)) (lf 3293449)) (node (node (lf 2751766537) (lf 16107044892) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852101) (lf 7379517383576880857140) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 7969822176946659196936) (lf 1941613) (lf 1941613)) (lf 3375437))) (node (node (node (lf 9740061023700435124228) (lf 79169333723152) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11216124825265393434640) (lf 13422395464) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510599237829) (lf 1062934733606715404) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664576213) (lf 1071946878650286116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361898505) (lf 864791188510081078) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577388695) (lf 109956263641116) (lf 16577388695) (lf 16577388695)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 9076861061328427384936) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606860) (lf 8855211853688846254096) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 9372080988917983051816) (lf 4362592287) (lf 4362592287)) (node (lf 16242262244) (lf 1062968269717995608) (lf 16242262244) (lf 16242262244)) (lf 3391773)) (node (node (lf 128104447385737) (lf 139648580960286) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 9371954895824997842998) (lf 15638012041) (lf 15638012041)) (node (lf 1135039063399416036) (lf 6789140486433576091660) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539285))) (node (node (node (lf 2885804043) (lf 11677319203) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579221) (lf 139652204838996) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 972862741193359374) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1153056755543883812) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 139646433067075) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 6420241643651337650206) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369933) (lf 1044936279022436408) (lf 8389369933) (lf 8389369933)) (lf 141304359002305)) (node (node (lf 123158188507280) (lf 7822239221555506102288) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114325167) (lf 900814488574951468) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 1130537662458789992) (lf 16443613413) (lf 16443613413)) (lf 3457325)) (node (node (lf 59926403915789) (lf 100067101294636) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 8855401042256591503444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194347) (lf 7231862345302922264590) (lf 16175194347) (lf 16175194347)) (lf 3473761))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958091) (lf 698134917183275016) (lf 1958091) (lf 1958091)) (node (lf 17114718443) (lf 828740402130911246) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 131956428636256) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384979) (lf 1130533258372415502) (lf 14564384979) (lf 14564384979)) (node (lf 135805995245751) (lf 1044936275599687736) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7748434236364146507923) (lf 1144046255204073539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 6641611579735509680158) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 1130534360702631992) (lf 16980353237) (lf 16980353237)) (lf 141304224686273)) (node (node (lf 417827) (lf 7822320286348798918672) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 954857684640301100) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 1130534364192292972) (lf 15369543845) (lf 15369543845)) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 16040452267) (lf 100067638165556) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226405969936) (lf 1130531058946473992) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 9003056024455457079316) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 774698310208405636) (lf 17046683715) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460757) (lf 900812289282998300) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385289) (lf 1098963531162615828) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862825560) (lf 1107993268392165444) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 30238650327059) (lf 138548129792016) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 7822194198753371848744) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 1071964473856475204) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 1026919682631073957) (lf 11274616860) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377215173) (lf 7896026214343152943150) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108407095464) (lf 5239505895649074839560) (lf 128108407095464) (lf 128108407095464)) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 4362444841) (lf 131953610063926) (lf 4362444841) (lf 4362444841)) (node (lf 48933972254741) (lf 1130493675819008012) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 8781478931584518651940) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 94563100811308) (lf 11745239183) (lf 11745239183)) (node (lf 12416639155) (lf 810743593928343580) (lf 12416639155) (lf 12416639155)) (node (lf 778315) (lf 1130504672546062372) (lf 778315) (lf 778315)) (node (lf 141304224719085) (lf 1071986461069115472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117659959222418) (lf 7379454313390888255504) (lf 117659959222418) (lf 117659959222418)) (node (lf 8389107757) (lf 900812289551695912) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 130852286480464) (lf 876645) (lf 876645)) (lf 3162383)) (node (node (lf 7046897705) (lf 95668115193886) (lf 7046897705) (lf 7046897705)) (node (lf 57729259970569) (lf 1080962874132234292) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 1044909887320621064) (lf 68727060930605) (lf 68727060930605)) (lf 3539277))) (node (node (node (lf 9740205152083120300036) (lf 900799095143424016) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 1130537656284774412) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 8781623046772594769956) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 79724190736521) (lf 954868679756505152) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 123151745384476) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 1130537657895387172) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 9076870070726705397868) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399822) (lf 7822203192758487072784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 9371729710346070769708) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 1130537661385048152) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 11745468587) (lf 105564391079976) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296242312) (lf 1144024264971223112) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1135039063399366828) (lf 1153022669072302092) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3277145)))) (node (node (node (node (lf 286727) (lf 3211625) (lf 286727) (lf 286727)) (node (lf 1062944631225090188) (lf 139649520484396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1958031) (lf 698140414741495816) (lf 1958031) (lf 1958031)) (node (lf 1144046262788374702) (lf 972855590743834638) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 42333143932939) (lf 622627) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 139654083887216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650899) (lf 738675560972320788) (lf 16577650899) (lf 16577650899)) (node (lf 135805928128694) (lf 140749837041720) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 29139004465157) (lf 92368640737296) (lf 29139004465157) (lf 29139004465157)) (node (lf 1007679) (lf 819741998700740638) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 1130538758749208632) (lf 6510338079) (lf 6510338079)) (lf 1157564759124345024)) (node (node (lf 88255274414894044227608610) (lf 963849490866470928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17248559289) (lf 1135001672419475500) (lf 17248559289) (lf 17248559289)) (node (lf 7986864231) (lf 1108015261108060268) (lf 7986864231) (lf 7986864231)) (lf 3424565))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 16040452239) (lf 116560312827956) (lf 16040452239) (lf 16040452239)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 738672807629848598) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 116553870237724) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1134999473395925020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764553) (lf 140754333892628) (lf 119311441764553) (lf 119311441764553)) (node (lf 1693417238545760312) (lf 9076861041537218084932) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 47832447049751) (lf 819734300642738192) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 7895990182247599030312) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 1130538759554515012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 12215238824) (lf 12214255644) (lf 12215238824) (lf 12215238824)) (node (lf 116561655931012) (lf 963865983540887598) (lf 116561655931012) (lf 116561655931012)) (node (lf 16040960235) (lf 639585919246123016) (lf 16040960235) (lf 16040960235)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 7583834157) (lf 12885524544) (lf 7583834157) (lf 7583834157)) (node (lf 102762974726248130400632900) (lf 1130511268005314572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 882795692287361060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745353871) (lf 95662612439086) (lf 11745353871) (lf 11745353871)) (node (lf 12416639127) (lf 1135002771930857500) (lf 12416639127) (lf 12416639127)) (node (lf 1827037) (lf 90170356006948) (lf 1827037) (lf 1827037)) (node (lf 141304224653501) (lf 140753461166160) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 253979) (lf 6641602564839673528336) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 8265096200508301541416) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 135250333057104) (lf 876647) (lf 876647)) (lf 3277077)) (node (node (lf 11342749833) (lf 109961766567966) (lf 11342749833) (lf 11342749833)) (node (lf 57730333745161) (lf 8855446060660679245876) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091627) (lf 1153040260990173192) (lf 139104396091627) (lf 139104396091627)) (lf 3342673))) (node (node (node (lf 110512261177481) (lf 1134986279256612880) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308936883) (lf 16107044940) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 140754333827084) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 8707908128071660404772) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 79724123619464) (lf 1080973869248479299) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 1135024762163740700) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 140754334023716) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 12953313425) (lf 9371729694952907980816) (lf 12953313425) (lf 12953313425)) (node (lf 12953575599) (lf 8855247897879028072492) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 140751984877656) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 15772016811) (lf 117659019165736) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 9372026963314640552008) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 1062926485121794060) (lf 69826438291503) (lf 69826438291503)) (lf 3473755)))) (node (node (node (node (lf 548883) (lf 3178861) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 109962840309806) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 1130504670667014152) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211053) (lf 6789140490831622602772) (lf 7584211053) (lf 7584211053))) (node (node (lf 24740957888517) (lf 14362001475) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517816152213) (lf 810734797835190300) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 882790749048438804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913337) (lf 8781695115361749106744) (lf 7986913337) (lf 7986913337))) (node (node (lf 117110136283283) (lf 100065222246416) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 1134993975838081054) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 107760394567748) (lf 15101321431) (lf 15101321431)) (lf 1157563658807279808)) (node (node (lf 99517413531813) (lf 8855391997673941401616) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 108807456308923179341512744) (lf 1099009161364930670) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 3154485265) (lf 138550545711156) (lf 3154485265) (lf 3154485265)) (node (lf 14295916691) (lf 1130538755527983112) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541480) (lf 140747555340310) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9961448974183116652550) (lf 86866519416862) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1499191) (lf 819749693805658140) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 85222218137622) (lf 123159866687700) (lf 123159866687700)) (node (lf 2089211) (lf 1098997064119550032) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044238822162438) (lf 1080943082922541072) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 7822230227550390878248) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401323098192) (lf 140754334285892) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211529)) (node (node (lf 1491118) (lf 14227767324) (lf 1491118) (lf 1491118)) (node (lf 1761481) (lf 9298167915131978907694) (lf 1761481) (lf 1761481)) (node (lf 16040943787) (lf 738665111048454152) (lf 16040943787) (lf 16040943787)) (lf 3408201))) (node (node (node (lf 22541129293831) (lf 3539327) (lf 22541129293831) (lf 22541129293831)) (node (lf 7583637521) (lf 131954281152576) (lf 7583637521) (lf 7583637521)) (node (lf 119311307530389) (lf 1130522263121756172) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 972867685371740196) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 864790088998453300) (lf 1140973581) (lf 1140973581)) (node (lf 16577388723) (lf 1135007169977434140) (lf 16577388723) (lf 16577388723)) (node (lf 1810587) (lf 1130522264732368932) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 1153051261475323992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478020865789331144716) (lf 774698305845559312) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 8855446054063609479208) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 17181925456) (lf 1925349) (lf 1925349)) (lf 3227927)) (node (node (lf 15637749897) (lf 123155906297886) (lf 15637749897) (lf 15637749897)) (node (lf 13490495625) (lf 963870381587398710) (lf 13490495625) (lf 13490495625)) (node (lf 132507057823917) (lf 639588118269378572) (lf 132507057823917) (lf 132507057823917)) (lf 3391829))) (node (node (node (lf 109962438246537) (lf 11274838056) (lf 109962438246537) (lf 109962438246537)) (node (lf 1089971177462849682) (lf 123159530176596) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9002984002601856041108) (lf 1130504671069667342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800691) (lf 1153049058962374692) (lf 8523800691) (lf 8523800691))) (node (node (lf 5570207763) (lf 117653516156995) (lf 5570207763) (lf 5570207763)) (node (lf 101717107974313) (lf 7084306415907579953182) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820749) (lf 138001057972280) (lf 6241820749) (lf 6241820749)) (lf 9408965512754617893054)) (node (node (lf 12886196368) (lf 9371756716550672252944) (lf 12886196368) (lf 12886196368)) (node (lf 12819292319) (lf 9297978762848117375020) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 1071984265065775208) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 3020201997) (lf 139649252048936) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 1135023662652096588) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503584177088541573166) (lf 9076861010750892507148) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 7449468943) (lf 123156980039726) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192777) (lf 137997836746760) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 972858889278717972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 81000834017453136398098436) (lf 16107044931) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103916265447573) (lf 1144001175226662940) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288983) (lf 1130531059751780372) (lf 6510288983) (lf 6510288983)) (node (lf 7852597337) (lf 9003083065844430651448) (lf 7852597337) (lf 7852597337))) (node (node (lf 116560313360530) (lf 116557896908816) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564851) (lf 9372080983420424912926) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 1044942876092203076) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 125906229469349) (lf 9298167898639304491024) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 7896017207143898185774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789159081) (lf 140753864188020) (lf 132506789159081) (lf 132506789159081)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 7583686697) (lf 12214435894) (lf 7583686697) (lf 7583686697)) (node (lf 1089988771796639890) (lf 698139315498287116) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7852679251) (lf 828752496758816804) (lf 7852679251) (lf 7852679251))) (node (node (lf 96216999387275) (lf 810740295393411107) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258007) (lf 1008900880973791260) (lf 65424633258007) (lf 65424633258007)) (node (lf 778333) (lf 1071941933532561430) (lf 778333) (lf 778333)) (node (lf 14020088513050675347548) (lf 1071984262045827152) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782145171) (lf 7822131135164449013776) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 7896026211044618059816) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 127551604064336) (lf 17248821469) (lf 17248821469)) (lf 3326217)) (node (node (lf 7046766629) (lf 16912449564) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 7896026217641687826484) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478797) (lf 8707691939896383438856) (lf 68726792478797) (lf 68726792478797)) (lf 3391821))) (node (node (node (lf 9740205138888510980100) (lf 711647910458277904) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11216124835161132335120) (lf 116561655005256) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 134705007239381) (lf 1130533258238197772) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664576181) (lf 1098968476817162276) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435957263) (lf 100060658950198) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651925142) (lf 1080973869248479260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1130533259848810532) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 9003083092232709718120) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 9371720687753653223440) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 6641611587432091074604) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 1130533263338471512) (lf 1876069) (lf 1876069)) (lf 3440925)) (node (node (lf 128105521160329) (lf 94569274638376) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 8855337980866691924032) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007368016167084) (lf 738667310071709708) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359063))) (node (node (node (lf 5033287691) (lf 11677491246) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864371) (lf 123159664394326) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254355) (lf 1130522263255973902) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975260759) (lf 882806687403638840) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12013707411) (lf 963886874261880899) (lf 12013707411) (lf 12013707411)) (node (lf 101717040857256) (lf 6715389548831227346974) (lf 101717040857256) (lf 101717040857256)) (node (lf 6241755165) (lf 1130531062167699512) (lf 6241755165) (lf 6241755165)) (lf 141304358904033)) (node (node (lf 123158188507280) (lf 8855256889685120040976) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114325151) (lf 7822320301741961707564) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 1108013062084804712) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 90673421238057828838834188) (lf 105564659515436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827885064449117683724) (lf 9371909876321398472788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192090799) (lf 738668409583337486) (lf 132507192090799) (lf 132507192090799)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663119) (lf 1130480481410842632) (lf 1663119) (lf 1663119)) (node (lf 140203773485231) (lf 7969822180245194080270) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624270987) (lf 12885426211) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 138553498501216) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967054551) (lf 1098963530759962638) (lf 14967054551) (lf 14967054551)) (node (lf 140204310192311) (lf 1062950674377605176) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220629) (lf 1144052852273938499) (lf 1220629) (lf 1220629)) (node (lf 499739) (lf 9297942726354516951070) (lf 499739) (lf 499739)) (node (lf 138553499295956) (lf 1098979474550980664) (lf 138553499295956) (lf 138553499295956)) (lf 141304224555201)) (node (node (lf 1351717) (lf 8855337954478412857360) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 963864884029259820) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041038983332) (lf 1099008061853302892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195187))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 105565196386356) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716473473078722576) (lf 1062934733338279944) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192107241) (lf 9076861015148939018260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 94567664820362) (lf 86865915133980) (lf 94567664820362) (lf 94567664820362)) (node (lf 134702322458773) (lf 92364077334556) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 1130537656821645332) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862825528) (lf 140750642348100) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47830836371475) (lf 139647641436176) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466523) (lf 8264916056523206393896) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 1098986071620747332) (lf 17114587295) (lf 17114587295)) (lf 3416479)) (node (node (lf 1026915284316102788) (lf 11543085084) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111478853765) (lf 7822320302841473335342) (lf 117111478853765) (lf 117111478853765)) (node (lf 131957033337000) (lf 630578719991365640) (lf 131957033337000) (lf 131957033337000)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 3020234769) (lf 138550679928886) (lf 3020234769) (lf 3020234769)) (node (lf 64327403610133) (lf 828747552983023628) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 9002839860469435924516) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 963864884029186092) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669491) (lf 963865983540641820) (lf 135802102669491) (lf 135802102669491)) (node (lf 778267) (lf 882795697320525860) (lf 778267) (lf 778267)) (node (lf 141304224719069) (lf 1108015258624950352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 117659959279767) (lf 756683907336044560) (lf 117659959279767) (lf 117659959279767)) (node (lf 8389107741) (lf 8855337967672552390696) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 138004682096720) (lf 942181) (lf 942181)) (lf 3244303)) (node (node (lf 7046766601) (lf 98966650126366) (lf 7046766601) (lf 7046766601)) (node (lf 57730333810761) (lf 1135006070465986612) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722466349) (lf 140746615816200) (lf 62129722466349) (lf 62129722466349)) (lf 3178833))) (node (node (node (lf 92918464454789) (lf 900799095143686160) (lf 92918464454789) (lf 92918464454789)) (node (lf 92487031301390908245950482) (lf 14227767372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 1107970729880502284) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 9002983975657512042532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731956877) (lf 963875879145463872) (lf 9731956877) (lf 9731956877)) (node (lf 4362543159) (lf 138546787221532) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 1107975678689460260) (lf 1663131) (lf 1663131)) (node (lf 141304358953199) (lf 9076897092324469669996) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671546511) (lf 8264925050528321617936) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 7379508371979579588652) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 1108004265991782488) (lf 7852630117) (lf 7852630117)) (lf 3408159)) (node (node (lf 11611234443) (lf 109962437656616) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8855392028460266979400) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 882782498147827724) (lf 1957999) (lf 1957999)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 1062952877763674252) (lf 98967723868206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783528078) (lf 738675560167014408) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 140747018469390) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 622659) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593222676) (lf 139654889193596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134423) (lf 1130493676355878932) (lf 14430134423) (lf 14430134423)) (node (lf 139654554370230) (lf 8560262128882793775160) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 46731190509573) (lf 94567664025616) (lf 46731190509573) (lf 46731190509573)) (node (lf 417835) (lf 9371765731446508404766) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 140749837656120) (lf 8523604055) (lf 8523604055)) (lf 1157564759124213952)) (node (node (lf 88255274378863047984037892) (lf 1080943082922934288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 9298113870836938735660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 1108015258960576620) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 117659824472116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 1098963530357309448) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 7969732112650693017622) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 25840603766799) (lf 131948912074780) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002839869819446395028) (lf 1144006672784883740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 738675561106538518) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 1044953867785797712) (lf 1024123) (lf 1024123))) (node (node (lf 10256632915856606773254) (lf 900799095143366672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056347) (lf 8855220874082240544808) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 140750642249755) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 12215238824) (lf 12885426204) (lf 12215238824) (lf 12215238824)) (node (lf 125357748953220) (lf 8855401021365870575662) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906726091) (lf 7969633025762309292040) (lf 15906726091) (lf 15906726091)) (lf 3227973))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 7583670289) (lf 116561118134336) (lf 7583670289) (lf 7583670289)) (node (lf 102762974726248130400632852) (lf 85221547048972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 7969876235535350530084) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908618) (lf 1080959575597105187) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16577405111) (lf 1144009971319816220) (lf 16577405111) (lf 16577405111)) (node (lf 1810643) (lf 90168208523300) (lf 1810643) (lf 1810643)) (node (lf 139104664527037) (lf 140753998102608) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302683) (lf 6715389541134645952528) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 8265105207707556298792) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 138005219033168) (lf 843843) (lf 843843)) (lf 3293461)) (node (node (lf 15637749925) (lf 10603823134) (lf 15637749925) (lf 15637749925)) (node (lf 12101532535098593321028) (lf 9298167918430513791028) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132507057873069) (lf 8781695088973470040072) (lf 132507057873069) (lf 132507057873069)) (lf 3162451))) (node (node (node (lf 92368641532036) (lf 1143993478645571600) (lf 92368641532036) (lf 92368641532036)) (node (lf 12282388627) (lf 16912449612) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 698140415144149006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 8781695104366632828964) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1204243) (lf 1135017065582231619) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 1135039055815114780) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 882806692436803640) (lf 6510321741) (lf 6510321741)) (lf 9445881521099734106302)) (node (node (lf 15100797073) (lf 6715425569931664982032) (lf 15100797073) (lf 15100797073)) (node (lf 12953575583) (lf 9297969755648862617644) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 140754334449752) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 1053937981860438154) (lf 123156577386536) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928551710733) (lf 9372081006510169096264) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584177088541573222) (lf 140746884251660) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468879) (lf 11677564974) (lf 3154468879) (lf 3154468879)) (node (lf 62128917192781) (lf 882790748243132424) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 738671708118220820) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42333143932933) (lf 15033172003) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322573477) (lf 819741997224149020) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 85222083919892) (lf 1777753) (lf 1777753)) (node (lf 7986815065) (lf 1153049060304551992) (lf 7986815065) (lf 7986815065))) (node (node (lf 117110136283269) (lf 105562780467216) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 1144001175227039774) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 138001863278660) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 95119098552453) (lf 9298113855443775946768) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 9372026947921477763116) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 1130537662861443182) (lf 132506789388489) (lf 132506789388489)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 7583686701) (lf 139650057355316) (lf 7583686701) (lf 7583686701)) (node (lf 16309215443) (lf 140747891343368) (lf 16309215443) (lf 16309215443)) (node (lf 140753663525096) (lf 9076861016248450646038) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9961448981879765196810) (lf 1008893184392585246) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 31339772796951) (lf 900814488306286620) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311374647496) (lf 1044920335768289302) (lf 119311374647496) (lf 119311374647496)) (node (lf 2056435) (lf 1108004263508508752) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044239291965446) (lf 1134986279256293392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575917) (lf 8264952085320225423400) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 118757658394704) (lf 17248821471) (lf 17248821471)) (lf 3227913)) (node (node (lf 1384489) (lf 14362001436) (lf 1384489) (lf 1384489)) (node (lf 1753288) (lf 9371954891426951331886) (lf 1753288) (lf 1753288)) (node (lf 15772246187) (lf 8707601867903835865096) (lf 15772246187) (lf 15772246187)) (lf 3424585))) (node (node (node (lf 40133315338247) (lf 9663963152) (lf 40133315338247) (lf 40133315338247)) (node (lf 7583834129) (lf 138551351017536) (lf 7583834129) (lf 7583834129)) (node (lf 117112149942421) (lf 1044920335097200652) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 1044925280483409956) (lf 7852433461) (lf 7852433461))) (node (node (lf 44531361898509) (lf 98961147322420) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819292311) (lf 1144014369366392860) (lf 12819292311) (lf 12819292311)) (node (lf 1827027) (lf 1044925283906158628) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 1153056759033544792) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164980977407000588) (lf 7822194185559232315408) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 9298167911833444024360) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1044953871208480856) (lf 1990885) (lf 1990885)) (lf 3277079)) (node (node (lf 101716168319113) (lf 131951999451166) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638143177) (lf 8855401025763917086774) (lf 15638143177) (lf 15638143177)) (node (lf 139104396091565) (lf 1152999579327774732) (lf 139104396091565) (lf 139104396091565)) (lf 3424597))) (node (node (node (lf 1138699) (lf 11543085091) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 882790748645785614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 9076861023945032040484) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422740499) (lf 131948912148547) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719529) (lf 9297915704756752678942) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369941) (lf 972878684984377400) (lf 8389369941) (lf 8389369941)) (lf 141304359002353)) (node (node (lf 15033680016) (lf 7379517363785671557136) (lf 15033680016) (lf 15033680016)) (node (lf 17114325175) (lf 9371765739143089799212) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 1130534363923857512) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 7315234853) (lf 95669054717996) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 1080981565829988428) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584177088541540398) (lf 1153052355886694412) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3408225)))) (node (node (node (node (lf 9799024772) (lf 3162479) (lf 9799024772) (lf 9799024772)) (node (lf 61026049810447) (lf 131953073193006) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750363153) (lf 972862740790706184) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194665) (lf 140747421122580) (lf 7584194665) (lf 7584194665))) (node (node (lf 95117487743115) (lf 16912449571) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973625493) (lf 774711497837576220) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 1062934734143586324) (lf 5973401673) (lf 5973401673)) (node (lf 7852597305) (lf 1153055657374416952) (lf 7852597305) (lf 7852597305))) (node (node (lf 954862087049461892) (lf 117657408552976) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 6641602578033813061672) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1130531062973005892) (lf 17114587351) (lf 17114587351)) (lf 3227907)) (node (node (lf 99517413499013) (lf 9372026932528314974224) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 8855247898978539700270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033566408) (lf 140754334679156) (lf 131957033566408) (lf 131957033566408)) (lf 3375425))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 4362461201) (lf 116560447045686) (lf 4362461201) (lf 4362461201)) (node (lf 1744981) (lf 1130484879725854732) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 7969822192339821985828) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956875) (lf 810740296400142376) (lf 9731956875) (lf 9731956875)) (node (lf 11437260579666835947542) (lf 1080958476085461020) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 761939) (lf 1107970730551590934) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 1099005860212703312) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782210711) (lf 9297870661063897497616) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 8264961092519480180776) (lf 4094074909) (lf 4094074909)) (node (lf 17248821465) (lf 138004279394384) (lf 17248821465) (lf 17248821465)) (lf 3178765)) (node (node (lf 31338833158153) (lf 17046683676) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 7822320306140008218676) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 1153022668803866632) (lf 68726792478765) (lf 68726792478765)) (lf 3440973))) (node (node (node (lf 79791760605864921497911300) (lf 774698305241579536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11216124835161132302352) (lf 117661166649416) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 121510599237781) (lf 1071941932861472780) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706483601589) (lf 1107975676206120996) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140957193) (lf 1080963973643788342) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 1135017065582231580) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1071946881670430756) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529086) (lf 9076870068527682142312) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10551816850382935736334) (lf 6641611572038928285712) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 783720898263105580) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 1071975468972752984) (lf 7315726437) (lf 7315726437)) (lf 3473693)) (node (node (lf 1044936279962452104) (lf 95668786282536) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502109321) (lf 954873077803089992) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218402152620) (lf 7969732107153134878732) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408215))) (node (node (node (lf 9597722763) (lf 12080021539) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 131955757547606) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 1044920335231418382) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 7969876246530466807864) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161191059) (lf 1080980466318344259) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897448) (lf 7379472335485979164702) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389369885) (lf 1062950677531951160) (lf 8389369885) (lf 8389369885)) (lf 141304358904001)) (node (node (lf 15033958544) (lf 9297978747454954586128) (lf 15033958544) (lf 15033958544)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 140753058881640) (lf 15906676901) (lf 15906676901)) (lf 3178801)) (node (node (lf 95119232770189) (lf 109962706092076) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 9372026971011221946454) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734831) (lf 7969732108252646506510) (lf 17114734831) (lf 17114734831)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 846771849111306380) (lf 131952938975276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1958111) (lf 698136016694919176) (lf 1958111) (lf 1958111)) (node (lf 16040943791) (lf 1153022669206519822) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 139653010145376) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577667287) (lf 1130537656418992142) (lf 16577667287) (lf 16577667287)) (node (lf 139654554599638) (lf 1098979471933440056) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 29139004465171) (lf 9663905808) (lf 29139004465171) (lf 29139004465171)) (node (lf 1007677) (lf 9371756724247253647390) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135)) (lf 141303419248833)) (node (node (lf 29140078370853) (lf 9371846788543219826704) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 1008900880974053420) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 1130537662727225452) (lf 7449944167) (lf 7449944167)) (lf 3309875))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 12819226767) (lf 109963242962996) (lf 12819226767) (lf 12819226767)) (node (lf 101553901350691461164236816) (lf 1130533257969762312) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419363565) (lf 1153055654958497812) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 94567463469188) (lf 109955995164700) (lf 94567463469188) (lf 94567463469188)) (node (lf 6936804533563976614036) (lf 963862685005709340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210438565960) (lf 1107970730417373204) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1693418338862694456) (lf 8560262135479863541828) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 30238650327047) (lf 756683904920027152) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056371) (lf 8855211866882985787432) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1130537660042870852) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 1026919682362613892) (lf 11677319196) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377182341) (lf 8855337970971087274030) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 7969624018563054534664) (lf 1925227) (lf 1925227)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 7583670313) (lf 139650191573046) (lf 7583670313) (lf 7583670313)) (node (lf 51132995510293) (lf 1130504670935449612) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 9076626836764408348708) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480971) (lf 1135001672419401772) (lf 10671480971) (lf 10671480971)) (node (lf 12819308727) (lf 1008901980485435420) (lf 12819308727) (lf 12819308727)) (node (lf 680011) (lf 1130511269615927332) (lf 680011) (lf 680011)) (node (lf 141304224719037) (lf 140753326932048) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 8855193839290336739344) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 9298059825442386935848) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 134150821412944) (lf 827459) (lf 827459)) (lf 3326223)) (node (node (lf 57728185999369) (lf 100066161770526) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852041) (lf 8855401024664405458996) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792233005) (lf 8560262102494514708488) (lf 68726792233005) (lf 68726792233005)) (lf 3211601))) (node (node (node (lf 110510650499205) (lf 79169938022416) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282405043) (lf 14362001484) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 1130538755796418572) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 9076770951952484466724) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956873) (lf 1080969471201927232) (lf 9731956873) (lf 9731956873)) (node (lf 3825655849) (lf 139646433067036) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956932425629850) (lf 1130538757407031332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953183) (lf 1153056760375722092) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819095695) (lf 8855220860888101011472) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 810742496027377708) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1130538760896692312) (lf 7315693637) (lf 7315693637)) (lf 3440927)) (node (node (lf 15772000427) (lf 11274911784) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 9298113886230101524552) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 7969876222341210996748) (lf 69826572574767) (lf 69826572574767)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 8707709974640019669132) (lf 100067235512366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1130493675550572552) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 1153040261392826382) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143965709) (lf 14227767363) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973740197) (lf 756691601501437980) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577716439) (lf 828747553519894548) (lf 16577716439) (lf 16577716439)) (node (lf 7986913385) (lf 8707836081472738623544) (lf 7986913385) (lf 7986913385))) (node (node (lf 46732801187861) (lf 95667175669776) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 9298059819944828796958) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 140754334187576) (lf 6376054815) (lf 6376054815)) (lf 9482770506746634698944)) (node (node (lf 88255274414891845003001860) (lf 1143993478645645328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 9371900847131911159852) (lf 565315) (lf 565315)) (node (lf 7584161865) (lf 1130538762238869612) (lf 7584161865) (lf 7584161865)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 3154485289) (lf 123157382692916) (lf 3154485289) (lf 3154485289)) (node (lf 14430150867) (lf 1130537656016338952) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990184) (lf 8560172038198548529174) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 25840603750411) (lf 138546787147804) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 783720896249823260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493385) (lf 1130493676490096662) (lf 123709622493385) (lf 123709622493385)) (node (lf 1040507) (lf 1062968266563715152) (lf 1040507) (lf 1040507))) (node (node (lf 10256777031044682629126) (lf 954842291477118992) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150015983770) (lf 7084360464600666636328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 140750642962500) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707)) (node (node (lf 1425576) (lf 13422362652) (lf 1425576) (lf 1425576)) (node (lf 1026937276696404100) (lf 9371909855430677545006) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906726059) (lf 1152999579059339272) (lf 15906726059) (lf 15906726059)) (lf 3293509))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 4362412049) (lf 117660629778496) (lf 4362412049) (lf 4362412049)) (node (lf 102762974726248130400518164) (lf 137998105182220) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566579) (lf 8560172045895129923620) (lf 8389566579) (lf 8389566579))) (node (node (lf 1187857) (lf 1080959575597277230) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 900818886352863260) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 137999715794980) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 8781695132953935151192) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269907) (lf 7084324422609508073488) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 8855401018067335692328) (lf 16980091061) (lf 16980091061)) (node (lf 843811) (lf 17181139024) (lf 843811) (lf 843811)) (lf 3162391)) (node (node (lf 12416524425) (lf 116558836432926) (lf 12416524425) (lf 12416524425)) (node (lf 14564270277) (lf 9298239976024551850036) (lf 14564270277) (lf 14564270277)) (node (lf 139104127639725) (lf 9076861008551869251592) (lf 139104127639725) (lf 139104127639725)) (lf 3342675))) (node (node (node (lf 109960827576452) (lf 548892) (lf 109960827576452) (lf 109960827576452)) (node (lf 16308953267) (lf 17046683724) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 738675560569667598) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 9003056033251550101540) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1543675923) (lf 1144024264971190339) (lf 1543675923) (lf 1543675923)) (node (lf 4362543145) (lf 1144052852273938460) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 1130511270958104632) (lf 8389402717) (lf 8389402717)) (lf 9445881521099733975230)) (node (node (lf 15101075615) (lf 7822230214356251344912) (lf 15101075615) (lf 15101075615)) (node (lf 17114341567) (lf 9371756731943835041836) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 1062977065811017832) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 1417261) (lf 131952670539816) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 963886874261880908) (lf 59928820162629) (lf 59928820162629)) (node (lf 110621361578709332567834670) (lf 8707836057283482812428) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 7449468971) (lf 116559910174766) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 1130511267736879112) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211049) (lf 8560027921910960783380) (lf 7584211049) (lf 7584211049))) (node (node (lf 42334217805837) (lf 15033172035) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 86866519113756) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 972862741596012564) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986815033) (lf 9076861034940148318264) (lf 7986815033) (lf 7986815033))) (node (node (lf 98966046916740) (lf 109960827043856) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548443) (lf 9371909846634584522782) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 972885282054144068) (lf 17114603743) (lf 17114603743)) (lf 3187075)) (node (node (lf 125905692598437) (lf 9371900831738748370960) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 9372080991117006307372) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789388457) (lf 1108016360619688046) (lf 132506789388457) (lf 132506789388457)) (lf 3506491))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 4362461225) (lf 105565330604086) (lf 4362461225) (lf 4362461225)) (node (lf 14430134419) (lf 140754333794312) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 1153056754604359702) (lf 1990771) (lf 1990771))) (node (node (lf 9961448981879765196806) (lf 1080950779504255006) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424767508531) (lf 94563100622876) (lf 65424767508531) (lf 65424767508531)) (node (lf 123159866687688) (lf 1130531059885998102) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056427) (lf 140751984590928) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488019) (lf 1143993478645252112) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 9297969753449839362088) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474265) (lf 138003205521488) (lf 141302345474265) (lf 141302345474265)) (lf 3260681)) (node (node (lf 3825541157) (lf 15033171996) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 828737103596027912) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 9664225296) (lf 40134926016521) (lf 40134926016521)) (node (lf 11215908652483279650832) (lf 139650862661696) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134704470319253) (lf 1130531059214909452) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329169461) (lf 1062939679261327396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973577) (lf 1080962874132160564) (lf 1140973577) (lf 1140973577)) (node (lf 16577454263) (lf 1135012667535654940) (lf 16577454263) (lf 16577454263)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 8781713156148537688168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020038606868) (lf 7895981161854204739600) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 9371954888128416448552) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1130531064315183192) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 128105521160357) (lf 138549069316126) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270217) (lf 9371909859828724056118) (lf 14564270217) (lf 14564270217)) (node (lf 139104127590573) (lf 6051198665889813790732) (lf 139104127590573) (lf 139104127590573)) (lf 3473749))) (node (node (node (lf 1006739467) (lf 11543273516) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 138552693194836) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834291348) (lf 85221681266702) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800631) (lf 9076897052742051069988) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570224147) (lf 138546787221571) (lf 5570224147) (lf 5570224147)) (node (lf 106115288703145) (lf 9371702681051725103134) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 1130522266074546232) (lf 6241820701) (lf 6241820701)) (lf 141304359002337)) (node (node (lf 15033958558) (lf 819734302119346192) (lf 15033958558) (lf 15033958558)) (node (lf 12819226783) (lf 9298023798844391161900) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1099005862830047336) (lf 15638241445) (lf 15638241445)) (lf 3391789)) (node (node (lf 7315234829) (lf 98967589650476) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947140) (lf 1144031961552699468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735787) (lf 6789140487533087719438) (lf 140203907735787) (lf 140203907735787)) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852366) (lf 138550143057966) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192721) (lf 1130522262853320712) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194641) (lf 9002983966861419020308) (lf 7584194641) (lf 7584194641))) (node (node (lf 95117487743109) (lf 16912449603) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 810740295393411100) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 1071941933398343700) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852466233) (lf 1153056756886061112) (lf 7852466233) (lf 7852466233))) (node (node (lf 116560313360516) (lf 123154966773776) (lf 116560313360516) (lf 116560313360516)) (node (lf 1564827) (lf 7379472340983537303592) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1062957274601717828) (lf 14967038111) (lf 14967038111)) (lf 3260675)) (node (node (lf 125906229502117) (lf 9372080975723843518480) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9371756733043346669614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033566376) (lf 140753998405750) (lf 131957033566376) (lf 131957033566376)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 7583834159) (lf 117659958689846) (lf 7583834159) (lf 7583834159)) (node (lf 64327135158293) (lf 698140415009931276) (lf 64327135158293) (lf 64327135158293)) (node (lf 111830139851395719213236274) (lf 8560118002699601379364) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 96217938927759) (lf 810742495423397932) (lf 96217938927759) (lf 96217938927759)) (node (lf 11437512784544570728498) (lf 1135001672419213340) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 761931) (lf 140754333909014) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 1108013059601662032) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100066162565266) (lf 6346436645261274316816) (lf 100066162565266) (lf 100066162565266)) (node (lf 8389107765) (lf 9298023796645367906344) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 129752774836304) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195149)) (node (node (lf 57728185999397) (lf 92369580261406) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 8855337974269622157364) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930564993069) (lf 7969876220142187741192) (lf 59930564993069) (lf 59930564993069)) (lf 3457357))) (node (node (node (lf 9740205152082650513412) (lf 810727102260609040) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124835160998084624) (lf 131954818023496) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 134704738771141) (lf 1130534357749841932) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 140748494864420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5435957261) (lf 1135007169977540662) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558581) (lf 116553870311452) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1130534359360454692) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 1153055660595642472) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960965571011592206) (lf 7379481334988652527632) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 8855220876281263800364) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 1130534362850115672) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 1400875) (lf 98967321215016) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1080973869248512072) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135039063399415980) (lf 8560027917512914272268) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3424599))) (node (node (node (lf 11476770955) (lf 12080144436) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 138552827412566) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856315822162) (lf 1130531059349127182) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204310421719) (lf 1153029269094957112) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12013723795) (lf 1080981565829988419) (lf 12013723795) (lf 12013723795)) (node (lf 105565532881064) (lf 8855211861385427648542) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101305045) (lf 1130533261190987832) (lf 15101305045) (lf 15101305045)) (lf 141304358772929)) (node (node (lf 303139) (lf 9371765723749927010320) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 9298059827641410191404) (lf 4362592313) (lf 4362592313)) (node (lf 16443547845) (lf 140754334580840) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 130303739125925) (lf 11543347244) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 9372081028500401651824) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735727) (lf 8560027918612425900046) (lf 140203907735727) (lf 140203907735727)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p35106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x400a10cc2b32036394c34c869f1cbe397472d82d905a60b5c2b986411c56156402680610e661cec39888390f3620dc40187ab104a1d3c10c854d054604cc23c901f076a009c80e42a38c82333c66580ed01de385481284570916123c27385b5065e0a8c363866888af190434386e707ce139c22b843a8433169c72e8e5b0c8215cc72f8ccf1996408423c848b091e04d4099801101de03dc07a8e15204a139c2d88e590026184c66685510c7e20ac41f884d0be217b410c85110dbd409623490238d8a199a810c6870db21b9472c86130bd9407e23c8499076a0e7c80ec3d11c95406e1ea83b5091238ac02680610e661cec39888390f3620dc40188250e9e40661ea83b5090e39742448e2b20320acc15c81b103a238ea80cc3d5076a121c72e84891c5611e480c8e3b03a206bc2d282130c1a180472c85a90b1617c280cc04d0d2604cc72d8e5f002600442b9859d0c1a18a472c85a90b1617b480bc6730aa1405602283db075d404e3148e5ea02300f47cd500f8a7a12da806c4b7201714f472f50098bb6401e2ab8666a00b097412b861303de395c72f86c30aa5400e1c7856b08820e7a800c0c31bf53ffe320857f0ab13ff6221839e9ff714dc7fcc4b9076612ca7d7c57f08be3eba7fbc03d1f893fd601280211bb53fce3f887389fe300d407180a29fdf15cc2d1402f82fe00ba7f6c48507693fae333826b0bbd3fa601c80708e8b20b43a24fe789120ed27f2c019027d3f8e41187549fc3076c158c3e100e50ab6158831305593d1e29085fd0dd519be1bc8f468cd7134426583750ddd178e17482ef1449045e07c81168bbf19bc2aa866a8aa7178c2a985de8ef320a43bc445588aa139a7efc6410afe19a2164c13701fe0abc17c42c585920b141974fd986e60ddc0d94fd79392271416f89c69d0f3a1c7ec8fd71d593f7607c81409fb7154c3054fd99d0e3a0a7ebc69f1d792b8e0488ae29fab1e6c408418d82fe00ac0fc818c9d0f3a1c759869d1d013a1e350869b1d0d028e03e80a29fa71acc358870c9fa319043364fcf86d63d327e6c8530f330c3c3d387988f2320cc3c84fcb8cf219d45234fc98dca1a227e3c209042207940504fc580fa02827e1c15101413f06218864a85230a4408b4fbf83ca00727dec267065d25c67de89710ca225ba7dec6530caa26527ddc05d0edf1dbc7dcc8390e651e0641687809f6f20dc3984ca59a0e0a046524fb5821e19446524fb38ca22cca7d8c44b10821f5641987d49f5f0f7401d83ae8c8f156435a864709cd20f61ed859c8e4b20f439287f50a593eb619b83809063210435387278e4e20c235dc4ef0d753eae1c7839c9f5305fc0c64fa78b1e245a35dc6ad0d753e8635a8fa09f4b0e3c2b083bb07393e8e7a187709f43190c273402f8502158c017818e9f3f078c04180cc9f3b198c3694f9b81f20462054c52506f61bc2052c0a5002e02a27ccc6b30a3a1a143774f978cbe19642ac46db8d5e19d436d4f958686171c35f4f938ff61ff43d146d58d660dbc28b86ff0dde0d2c28086d5097f16ac7c544018a2e3e4a1fdc3fb097e10027c9c6b30dfe3e461b786f09f1f120479987669f1b0f9c35b85210c061bc418e85b69f171ac436986d51f1319042bc85588237046c00c811e8e3701141d54719802a1c6c38c4f878a5e1b847c2c8490fe53e0e1bc86f29f0315d41d44f7f8aee07342d04f7d859607440d8474d8ac60632390c7210e993dee24383b49ef30b647b34f7784de0cba744cf771d023a0c34a8e889eef3ddc75686991d7d3dde35086971d693dd607c81428de71acc3794f73808e00727b8c1e3040d3dbe41c87489013202440ec8371039123624684e69edb160c02383ac9ed71fc43d74f6990721dba7b3c6410d153d9613a82f88eeb03ec19747238e461dd2043c151010d3cd6794839e957b023c0488abc8fc7208c3f147639e6a1d8a7b1c19500393d5e7ab87629ec31794116472f8ec61cbc3f9852e9ebf15f42ee4f5d81fe04fa7adc6091eb3032c1164f5790961fca7aac195040d3d4e19786490d153d463048f4f81963d360f1822c9e9705bc4d04f499e6e14ba7a3c6b30a4218243784f458f5a3d0e41687408e97208c3a54817905a205a7a0c6410ccd3cfe35886d49e7b20e43d54f3b8fe61f6e42587da9e731d643fa4777907e1dda79bcef70fe93cd6425883a8fc31ff43f04f338e4e1f7a798c7af0fe21dca797c3491e393cb63c588330eb53cae0f18f148ddb1acc3764f298f5620e44054f278ca60cfc35e4f258f1620cc4204f23840e0cbc0c2826105113c863958844904f02242dc8f1c8e531ca44134f0b86823c2a78fc84910753c6e19e8f1a9e3b078c1064efd8d5a3bf278dc6ad09fa194c35e4f199e060e0278bc79f0eb320fc3ac4f1583260d341034789907e1e22789c49908561132788c42b09013c3e1478f069e1b041432684709e1713f42e186be9e13099c783c1e3069a0cba782c14909fa055a781cef70f3d3c0633c8eff84c60b0277ec4fd0d7920062b9859c8f4b15fc1d7472d8e5a1e9238bc717100215423bdc84b0ef53bee07c801c9df310bc2384ef7907e20f277ac79d1de7212c3b14ef190a21da63fe87689093212c4244eef81120832776c34d04111d7e424884b0f391cae395875e8a670524278833702ad14c629984bb0a613bae2db832909cd) (ReplayFast.packedGroup 6 0x208441c882d10061d4c00845378a123e1a110c005076e395471d822103a6168c2b98e5b0a6e1a7c72945379caa00141db85a30ae6396c71d86cd0d263972110ce3b1b6608846d98e53204e394c72a80050782392c1db8ccb199e0ed428d902109161ebc2ba85bf1ffe16b427384651f01088672a8e3b0d9a3974110857320b5088600283b71caa167471d81c1204638ac02686cd1cba0ae481b83b508f208846fd80d700b21cc441b87430e9e04cc00680b304361d22110c005076e395471d90230d9a39741da84830a36333c66584050816139c82d8ccf199641640d9822704423e0c72f845b0a6e1b142ef8feb0e1a0d1c197505b8d26396a82cc45b1cbe14dc3628feb05b60da41ba870c902b20e440a5057807601c282ac0b320a720dc3a15051905a2082827c1f70ace0fd4818504d806e01c280ac5752029412e0fb83f50131412601d806ea08f06bc822c0c300e5405623090148f27212c3c9830e802315440088132a0871d544118736a083145429f503b8c821a1a3a0c5710b5618942ee40059caa00146d98741019e0f640e98072a03b00dc03747af8d3e396a3a0c0051b6639541ec903b03b63fbc81585a50b46396c725860d0ab615c41c78e5700e2007c01b80351c2a376c22483f5073e1ebc3d687f1105a20643a081f70b9202642d48077203940ee1ec81d300e23fbc01b903aa07f118c25c4477806e01b2239c473099a11da81dce151c76396c1568285144d40a62cf855903d617ec116501387ea07dc4ff4fb9806a03a40364863806a03a40374749a02639621efc1d307be40a2029c8370e9d001672a80050e92014c363c1d12056392c2b386c71cad1d2671d81c12076014c7dc8e530e9238ac8138491076a0f44725856b1ef2396a3a4c0531f72394c81b804d00be1ccc41c8749204e40dc029855b019e218c72585670ad6395c72d86410ab216d470a844301de044413a80a50b9e19a27dcd0370ab60f543669023076a168c72e8e2b08f206d402682b900be1cc441b874f1f7204cc72b869301de159c72d8e151c96118c80a439d88c2118c1ce8e4aa07b0b3c17e405380a640ee06e8ddaa06316a42e4502d8542046a80cc4790d19405e077813280a740640da81b1056606bc1b88053199e332c0e0824f01ae38ec6fd8f7d059a0b0c03e82211c56397419783872062394c80b847d0f5220dc3a7813301da03bc816801ca0630f545245019a062397480c804d1c563df48118e3b0d32394a77dc03d1df540e629c845d0971406680c9037803e009c72590358aea40ca811c3d51fcd406606e8ddb10c6392c02f8733203220e48118e52a0331cc441b874f0e761e6c41287331072200c1ea90191f72395a80bc07d1ca6405c725804107a200741da8409086e124a415c571105540ce1e883aca0631b34729900501ba376c06b8dfb10c6392c80b87ab10721ccc8188e2b009a017a818c2d9092240c2802c0dd200a376a810c575204140160119004a06305940a2502f8a36139a816c03d1c29408e3d59017804e0e3c06e8ddb073e110c802c5b51c29218e2ba882b87a2004a366c3d51ef516d601e80cf01ae3f146fd42d7807a0282009c0410759001672a800505ae06d42ad859f0b460f4472585670026395a1cec56b1cb50b5e2ad839d1056394c16b86c7204e38ea247c645065d0b5e1ce806100261ce43f887830e6620e43d5855b073a20ac7298ccf199616741e88e4b0ad6396c32085590b5616b42d78e590d9a0b4c0d985b50d12084c245848f06f2401437884e706fa086436184ff0e250b4e16982d7065d1b362ad86cd0cd20d342a9482b87aa20aa1cec55b1cae15942b38e5b1c9640ac1ce8e5310c639740e886991c75218e1e883b50a3616746678ccb091616fe3208fff07ce17e4273863108ca408a1cec3d108be3e02002ce55073a00122d0c3d10b410e761ce8571036a16fa1cec863202e39740da902b1c96394c72b81b103820acc71d8f7d1c5611f41ce5017836a405c0d8502b87a240a62ba85a2873b01341c7802700b61ccc3988839106e1eac3a79003073a0e7c0998e5b07ea10f422180ed1bb6385401e82a10239405e16681c11c75218e72b81b507aa0ed42d185a51fde122424385751cb638ac72e8e4b0c7201341c781af0c1a084c3008e590b52162c2f8881f104a20e43cd88030e8e15440078863200302cc80040059caa001480b86c71c75407672c840b1bf51b1e2b886c6a02f405c729901d204f1a6472e406180c20004031502187a2167280ed01d1c76074480fc2cd0361407680b8e53203a000402680631c561ccc24882d910721eac2da501da02e394c030873310721eac2b8869f1cbe396c31582190b3a10f41e88e4b20370e3c013839ea02f0f547dcc5711057004c2ce46c783a216fe009859e8b4f401c2ec42198c821b0c33340138c56397a002ce551cae406c72982191c763df40e88e2b036206bc02682b3059a084c0308e5d0e661cec39c873108fa20e43cd87f1106e200c3d588250f061d3c0998013002200140e886911cb6397c2b98fef0b3e0f4430686291c96096472c839d0b7e162c80b85ee8433395c10c85a7036518fe3ac87648bdb07ac19745b5876a1a2c1e886411c960a8c72d45a79cae406c7298ccf0d321a7c72f8e5d1cb615cc3208fc90ab207ac1f385b688af3ee43d542a3804e)) (q (ReplayFast.packedGroup 6 0x1abc36e46e38d5e1b8a36fc6af0dbd1fa63568f0a8f4f1ab479346bd8d5a1af235fc6ad0d7d1b8635786e08e870efc3a1476b8f4e1daa3b0c7a70ec11e5e3fe87968f831ff43fd479b8ffa1f023a3c79b0e8d1cee3cd873a8f7f20a43df47b790521eda3dac8330f691e2e419878a8f2b20fc3ca4785907e1e123ddc83f0f751f3642587cc8f1b212c3c647c9905a1f2238fc8390e3d1cfe41c873e8f0f20dc3c34715906e1c522a8c8070aa11f9e402855089931fbc26447e58fd213223e7c7eb09911f363f284c88f2f1fb426447958fce1322216c7cf08591e1e3e6842c861f1e5c18747858f2a0c3a132c78704c91c7e3c28264802b1c7c00a471d8e3a005238ac7150029333636185792011332e35a8fc0831b15a40c64cc98d663d1a017c1bf005d27963598f908207053c081464b8d6a192a375c6b30dd51bbe35986ee8de31acc37845b78d6e16da369c6b10da51b4635886d08d9f1ac43674169829a05a236bc6b10dad200e1a28efc8ea714843a945ef86ea3e62054c6b30151111e0e78cce842312441678f66800b17bc71d8063000a08444018e52842317bc223420b84160c541084825899e1032408c6010c5d17be2f788111ca517be03187ab0bdd208603b80b28e8700c43a1481180c600143f88e5d10221a3c72f88211cb5208e1eb8fed076a120c20184e708b63fea410c7f107ae073c1da81af090a1d4c29e838b09720bfc331870c902338ec00280631007332c3f8c3d71ef5004e2bd80128fa70dc4784475581f21d523d5c1cf203d1ce60e187388eab0b640a1474f85860cba1eec03b07ba01c214dc2cd05f9047e14d811e8e9320fc3e942198afe0864361843d1fbe09d40884743871e15847fe4467859a3d9a22ac46708a90e7e1c7839e8b6b1b9434340d181a20172228c2d9036501ee2bc821880c716d46d9807b00c6114471584910bdf1d3c0024451800a0f2c0e2804d0e9200143a78005038a0f2c39d879b08a206cc10988251022001434d8e5b1cbe19047e486891cb21b642c386170bde150c2c94451800a0b343a74447888e00121cec04d0eaa410c80b40638b6a00146d9807b079607141ce8e2b05961d0c3cd873b1eea3854011845100c51d56011805e8e871d0c002439d800a0f2c3d58e150eaa0e723d5c04d000a0f2c0e2802300be1d5639d879b0e871d0c3a7c6951cb91d0e41287548b6b001403d84478d4238ea064c0c900390e7600281c50b6a0182110c1dd13c901ee7298db3000a01ec1db83c31c96088424388031cb90886729807b076e403203dcdb31ca608841ce8e1500f638ec011844688a3035c6fd816505960512223ce53044236cc00281c513ca376c02f901f0e7639743cd8811104101ee72980050d3a1a5c72d8e5d0c82121c345807b05b238aa096c2d9036101ee0028ccb004600140e2804d00be1cc441b874f0e861cec3cd88110e6620e43d580ef1ca6333466486710fe237ec0d88451035e035c15983cf042604cc0968e4b0a1e0e3c2b0839f016610ac223807b0fbf11fc26487df10661fa21cece530442208c71d839d090e3974002868f1cb6397c72ac2a107160bfa1cece53104638ec1ce8db2904300140e288209bb701347158ccf859606c2411ce53000a208c2438ccb8d2e3972411ce53000a1a7472d8e5f08c614f425947f1800a0ed41e7840b1c963964258c5610b0e185c2c94451800a16346678ccb0d3a1a5c72d8e5d1cbe190434386e70dca396430b8b450c5e1bec2bc84b10ab2114422d85ad09cd0886002858d03ba36cc0e282211c560b2c24481b3076a051410980cb076e0f3c0ad8dfb1c96012c06b8027016e01747db8742873b208c1db839d1cba1fc48058ff88fe3001423187f0873b00140e282cd0d1a06cc304866f1cb214f42c38617073a12ca411c005038a333c6659039076a146c24384831cba139c2c484031cb2185c72f853d097211841ce83c31c950e76002843d08c20e747258593071e009c79a45b581ba16d46ed42219b660134002858d03ba071411083b7079e392c013805f0e761e6c4088825104239742438754904300141e78e4b0ac20edc2c485930d1e183430e86171cbe396c72b8e590af2207e2d586c30bb11d5600282cd03661a3410986090db239642c386170be908866d980050b1a077411082b303660ed428d84871cba1d4c3aa83c31c96200e40180050d1e396c2bf83a89007001422f87f18d1e396a3d7cfd50e751d5633b8a628ea718247c1474980be401403047398c3a164a110c04d000a07146678ccb0e72385401180ef076a146c23c848302661d54411873700be01641e180d71c9637ec20284e708b2088239cc005076a121c72e87390786392c230871a8e73001451c82f305ea06a43478a491426396c72f823f08c6297c25c87010bbd1b1e02c81f70e7209643f887828b7f1cc402c445388a6139a29cc40909cd088629c84b8802312441da400b81ae0162002c0111b66088472a8005076e07447f78e5b03620b3472e8639035e084c1ef85a50b461b1c725860d0c0215c41c78e591cae162c2d485f1103e209441c879b10061d1c2a8800b001e1a447298fe1019e4002008ce5504423df4715804d000a0edc0e88fef1cb606c41668e5d0c720acc0d78213076a11e481585a50b461b1c725860d0c0215c41c78e591cae162c2d485f1103e) (ReplayFast.packedGroup 6 0x10bc81743ad9bee03a471681851da237cc10581f3075a0f4c71643ad9d8a27f41e283ad1db138b675580330ade37dc0678ed101ce03a47088ec51be60ee40f983f100ee3d12715c0330ade385c1408e298f621c8c0c74e1788860e7a6fcc1bb036e3b647be8e969bef37dc6f980351bf23b641ec806e9bf33b446fb8df3006a37e470ac6a11d2d37e60e7806c9bef3b446fb8df920923aaa6fcc073011237e470b81f31cea07540ec8e151d2d385e03789fd0072082a70ac6a11db1384e2b78fa91e620e7a6fcc3b91d8937de6fc8e111bee384c1e983d91d563b64762862107e22634403862e9bef37dc709c0df1d8937fe3108ec49bef02240e58df69bf715dc0d881af034e1f4c0d24df99bf2034c6fd4dfd8b06069a6fdc3d31d5640047624df981a6022403780391bef39d41058ddf83e624326eec2311219376680a8eaa9baf00cc2b1859310163da47d481ef1fe13746071806c97eb0edc1e78eab1d8a185441e4965876e0ed241fc58d1d8a06cc0d882130ea606d440880e10c420974212837d0a4e1c421cdc03107351f1606181ae8f531ea43e281b2905308ac0d94807845606ba3e2c01d026e03323d4c1a90196051222ece15106d114e22e8452823f00141da811f0f520f646ff83d71bfa033c3e28806901310f413a811a900f01b401a80df1ba11ea608f83b5076e00141eb83d907a637f46ff8df90f521f160e786a11bed1ea67dc8dd10e1f0fc47158836823f047c1ec83b48dcf08042d78e628b6b0da41c645438a5a1e543fa44218a863ff2161c267054d047e1da83d7076a1c3c03380050b6a073c7dc80db199e06bc10987a90f56073c0d7875303620b0c1638ccf1fb20ed41e980051f72036c1db84210dce100c20386010446021c00e814f10121f1407e811e8f8b00143e288071bbe0fc45354809800a310c6738caf198e0fc423e8bf4823f0cbc2738387023e13fc0bb48078f8a375c3d687c91faa10923e2ce511c5211f453e46e7842600140e78fb901b6390c3e28e4f1bbe00b437347c5839e1eac34a869b1cf2395473b44218c42393c6ef802d08411c3e00285b5039e3ee406d87ab076a0edc23b806d003e00ec66781b1035e0b1c16182130e1e1ea67268e611bba38b403b8837009e41543d4470f8ea6084c06d8f8708423e0c3738dd70f5a3c2441f46e79bbe0fc43e244218c1a1884403883919ae33546ef85ab044639cc19783f108411b2e1378cca8b6b0ed41db8005101225940d881af06e2084c1da83d3076e00142da80cf00ce03a43738cd719aa393c6ef802d07e23f0473587c50806088c30386090c02021c00e826d065e39cc210c3890d961c3c29384210bb21f1c2ad8f3d1f551f16736883908461f1c3e28f3d103a3eac2a185410be11b9e1da83b7000a18843508e391bf63f246ec45b592ca0ed41e9800508ee384c7278e1701b6110c71f88290b6a1b9a733c1eb0ab116d62da8e729c7f385c71f8e6f08e60ab47334e1388ee06bc10980051c261a8434d86091fd93e0e30089209c8708b419181e9003a040c71ec4d509ba10324b2c3b5076e00140358965101339347308e3d0ac2188440449659052390c71f869f01b639bc7398f090b6a190473688390d161a1c10d81a912ca1bec4b34e4390521a8434d80db0c4239247228fed1e1216d436c84251c861f142c3821b1f053f667ec8e689f0f38a472880b788fa247205ac0b7000e02d2373c3b5000a20a41e981af0426384c71f8e171c9e1a7c2218e6f1ce6190434386e7081a1374267846f1235384e350869b1c8638e47098fed0b0e18547c38742a0030fc448c4ffd843617c27fdc46b076139a629181689ccf0a144b74e658b66398e03f81ec9013070c34b869d1cce399473486410b6a1a1c73186d90b0e086c2fa88090b253fb6414903b1c8939861eb83d91cc13f7e41b83f11f213f5624d8a7c9f93108c72b88369f83159c03b802d03ee3d1604c8f451f553ede0ad8f9d8a4e05da7ccc5710c4a167a7cac3ef1f493e4672b84229c9b0f5c1e98e4c9f0f1b643d48f83903a17d21cdc44307353d2e1ba832e9e8f149c0ba4dd78e86375a79ac7cd0ead375e41b8dd69e4f149c785c38b02f93c2624d891c9dfb0ae423e8a3e9dd718043184e718226040a41bc02d106d16d632085b48ad715ac1cf446188c20eba72fc52306e605a238ec71d01650eb601d85750759397613382a89cb702040504e598c52167238ec7450e39395e3e487ac9ca718845a24e4780ee1c623d2c46b0f4920a64148e470d2a38fa725c52502d138ee1f88faa9c571eb43e4862108453856794883c9bf738e41f88dd89bb720f42b0803110163cf41cf4db389362972425c3e9081920fe3e48424907b15842c948398c421864736483787e23e92419c3f114b120b62bd83ac90531a643508e70900f188430f8e6a900b18942ce474b8e960052164c0f905911ce62ae87388ffb0f6c82b47fb8d6e3baa2f1c613209d0a461be85e281f703ec148474d82fe1d323f7c6ad1f291b563588f9c88031b5420046db8a1a1b6a3f6c57510791fae7a589ac82af05240ab415d829605720b1c14b02c51b0635686c0831705fc0c5419182fe06420c4c17f0311063e0bf818e82b305240ac41538292054a0aac14902a90e661c7839887370e3c1cd43a1871e0e820b0c14b02c1057e0a5815e8dbb))) (q (q (ReplayFast.packedGroup 6 0x46f984210eee39d43d4c5630b0e185c7168e4e81a3008402580d08eef3b8c0068ed90c2e1ddc76887a91fe6203c2108ee3001a3b642c382b1107a164c755855b0abe011c772845f17ea0eba3bbc7770f523fcc40784211dc6003476c8587056220f42c98eab0ab6157c35080471dca3a5c14f81c9034d208e0e48cce8f5310840008df3056207646e785f581ba0182242c489079e0ed2241c047075d10860068ed9000707640018dce8167121424184e68003003476c81d91b9e0004001c3c91d890006771800d1db2161c15881d91b9e000473a85630c2e164c4078ff30bea0182000c001056207646e780031c22012c02f80031c223b8c0068ed90b0e0ac43988ff3103a203c30b84210b25000e072803f00fa0004771800d1db23b1430a8587056207646e780e10c5e251c4c283b31332000c7688bf5101e3fcc02e804d0f5238d2001c0e10c2a018439a87c909361092000c1d91b9e363c6c58001003e000c0128027004639d47558e251d8a208c4b28e111dc60ac40ec8dcf043602cc3a2873500c125962c18405081211541d8482383b203846e747a5901e3fcc0304777801a3b6430b8ee2801b07646e7800d0beb038476245f38ade385a2dfc0450f4911961fe82b58f7e1f3a006c00d05623b8c0ec8dcf1b1e362c76282b50002013471a90231da20f1c03087330e6a119479e8f690f923aac2df8e750be600fc70a8df28b7f3b140ec8dcf20463b441e38e390b7e37cc712807d1df50ad6771800d1d8a186415881d91b9e363c6c582b51c4a008c02c87310e6a014c3c085f5076e25941e383bd08f23b447559023090615d471a853901de04cc22c82b3075e06cc0208047042637cc73a871f83e609622facee3056207646e782b51c4a008c02c87350f921ccc7b48f3d001a3b146c78d8b08ca3aac70a8df30b7e39d401f85f28b7f07646e780230ade063c70b8e4d050e3b4474b8ee507aa07447f744658e663da46c78d8b0aea0f441da84051f023db48198df71cea01042328df31dca15b472742b59d8a07646e785bf056a00940138e751d560f447b645bf83b2373c1e383bd1bb23b4215acee3001a3b1430c82b103b2373c02e87330e6a3cf43c087c90b7e37cc03e803d056a007407c8e348b7f16fc02180451cea38e475545bf8b7e108a2f9c1cd1bf516fe1f890351d550ad6090800d00fa00f415a81b3035e00740e6826d03a20b6c188831d0a9708240534539880a14e215ac03d1dc6003476286190562084c12c81ef053b0394051400d9dc607646e78e110096086c06b800d1d2e0a7482981d1016601d403b8df3036206bc163822d03c60ad401e80a68a8b108c1bfc7c90e690ad6708800d1d2e07646e78ee3053a0744829804b01ae086c05980771be606c416382b3035e3df471a805304ee0ac471280ef00b21ccc79e813308f20ed41db83d107aa390c7558ed1007e385c2b78e74853b003474b827703b2373c06b804b056216fa13bc1d91b9e007c01280231cea389403cc1d70aee0a740d3400d83b2373c06b82b11dc60034001802700463aac71290151da201e43988061078e3b1203cc1d91b9e035c10d804b20a9003e1418e50801b3b8c6c68d890562086c0ec8dcf01ae208c0258e6b0e661cc440e87350f02414c05a80b3001e003403c82770c323b1213bcf6904b209742a5833506fe144436f884d10a21ddc3c2876903f609dc0b0818f056a151438f454b8be6152c2fa482383b2373c06b8ee30436012c158802100ee208c735c1d900b2373a728c56d031d38ee1408b309c7315bc71d473d84ce0b6a1eec3d11fdd0ac677181d91b9e0ac439e8ed91ca238e46f9803f07b939461db81b503b2373c0dc8e509cc30f047684e398e7a3b6400f81d91b9e07040dc80dd1d2e39d47be80471c6a3aac026805b0e6a1f247628e1583b2373c06e861907e2108a6fcc3d50b45208e82a87308e7b07640e28dce856307646e782b107bb06e473a42b1836a07646e78d8f1b1607146fd8ed883b3076415883d710c50ac615883dd1d890f7e1eb807087bb07641ee8df301be0f7c71a8eab071e00b41f88e15208e384403b804f07be38d46f9904d00e2389401c80ef1cea05fc0f9870f8e2a1cf404c43df9be6076415883dd1d560f7c1db83e11d8a3b6406f870e87bf37cc0ec82b107ba3aac03880391cea082c6fc81f31d8a0fc459042b18562073c74b42b19cc20ac473083df01d238e21efc3df104538e66f98e391d8a3aac1f889e69cc3074c4114e399046363c6c581b71c7239d2158c1d90562208e76c88231d893956029876c966b3eac7948592904707641eb81c303b21a747728faf1d56208c1dd862108ba218c6f940e381c601ba411c1d91b1e362c59a8ed90d3a161c7728ee710463b8a59ac1d907c23b1459a81b5036e39462d185771ce92cd60ec83e10a820b746c78d8b07be074c71c8eab209a3fbc73a80331c4a0ab47728e4d05021124598877316663dac1d083b5081e12a459a4e4f805607cc7d44e4d80620a040c74e3f8b02069a70ac3d703b10eb61eb904c83b3363c6c58ed1075a39d401c81d91c2a3b640d88e4d035e1f4c71f81a49c9b385476c81d9075a39d401c8ed1034e38fe2c0869b1dc938560ec83ad1cea00e41ec807083b30eb473a81d91db23b440ea8e149c73076401c8dfa9c5b3da440585929bef) (ReplayFast.packedGroup 6 0x426e0fb83f50ace178c55b8b6710323dac7d583a1021e30240e683c31931426601c8151029e3dcc00f8c49180607240e68c4518aa0f0c2c38739189a202c79e8f94a11f42648478c58a13307cc0fb8cd8a12f0d641c05095a12a0fcc1f78c48a12b31341fa8d10a1270fc469f4e2d837638b43a65091829e054400e508f83ea310236ac503069e1b520d1c29f0345423604b8158a11715ec2bc846ca11313bc78c86bea10f0d5415e8381210b1e443d0508382720072840c5090d5e05242788794a0ff07a4116507d8ba2172c2ac507b8cb619842ac50798a1237ec7c2852ca0ef13c48344dfb86c237ea83ac4f120d241ce79c852ca0e313c48348f390a5d41be26e84d7092541b60b1906b9eae14b2834c341011a05627fdc6ad1ff53a5e061860104591fbe2768e970fdd419e37d90658bfe418a7fdcffb0d7d418e1bc86f097cf194c32a8be6a0af140482b506189de1e9a081c4370205417e1a58f3ea0bb179c82dc3670a221b8282cc5910d550a3619d818705da0a32762c1051d89415e3828f3ea0ab13e435f5053854219a27e6c6af0cee098c7e686dea09f02ac7b04bed8d5e1ab45f646dd8bce1b726fdc5091bf5412627c87eea08f1804061840ca08710ac24c8480a07716e436b503987d202f404350378d0240d62e985cd0ab13bee2868efaa0670d6c36f502f908e38d232bc33f0cae1af2813c50106a2145c37b83751e7e1bbc2e78f8a9d570d447555001813e4002805c1e301861824805500d83c6402e1bc822ca013064c15350058bce1b82800c09d00393ff61f287cc9ff71e5c4224fed8a2237fa3cdc79b07ed3f262c886a89f5f1e443b34eab8a023aaa7c3c8490dc13e0e1368f458866040a794c7610fb120d639688349d571c047554efb8cea1b7a773c34509fa16e435f4ee583263b64771c6c304113b660c982a89da3128432a86a69d8b19341554eab8baa3cfa74bc8450f8214a273cc1d51fd139de3dd83fc9ceb0d9c36f8ef102c539ce2b8859c9cdf2134736cef70f4d39ae19182089cc30c741044e5189ea194435e4e4389860ff271ac6511005389678f86bc885310a43ca4e178faa112a708c36b045919f633e86de9bff0d846fdc6770dbd0ad615a83f69be70fe46e7c7bf0eb91f863f088508f371e6c4224d8f90861efc1fe4d8b840e079c2ec4bf588da20b6022882c901315e433485570bb11686090867105b515ae2b78e4e890715d42d0400b8096002a203ce4d0ede01821d7c033001e3cc4801438781c20182001c02501ba3eec6c640018006102c0004277901e164a114c4490ad5088e1d9814283b30e7c404818e8047008c1e08e16834f0a040c440798b06120a001c1d91b9e384402580d7080e000c76c83af1d2e09dc0e88dff1dca01e471280fb1cea15dc2cf40fb837215b414381a680f3000c76c83af1d2e07646e780791cea06e407d4079808601e207dc0031db20ebc74b81d104ee101c0ec8dcf1c22035c02580fb0ee63fcc02e83b70b4903ee20380031db20ebc74b8dff1dca15b413b8fa91c9e37cc01e80031db20ebc74b81d1080e00046c78d8b13de08d412589dd13c608a4111838701f60cba1d7c0031db2101c0ec8dcf1c22035c02581c11c6a39d40128e6b0e663cf47b4800f1dca0ebc5fa8eab04ea0a042b78e251bf6046a71ac0031db2101c2bb8e15839a167a1d7c57517ea0a041418e251dca11ac02283d1075d37fe2b981d10b3d37ee0ec8dcf004e10f42318e61073d3626322827297eb07646e781c1004a035c02580590e663da40078ee5031e15bc75583d1100120fe0d7854d8fa606c2001c00303b2373c0e284071bfe27ba0d3c18f0ee63fcc02c40758086160415281a68007000c0ec8dcf1c22012c0e280d700ea3aac013805d1d8a18842b087331e7a0e7c21e87350f92109429384a11ff23b42230c9850766266222cc50708561f7a03ac0010006101c0ec8dcf1c22035c0258d8f1b1637fc03a8ed1079e0ed44c28403016603ac22c8041075501d600181d91b9e0714230805d1fe6203c6ff87350f921e043998f690d421a6c74b8ee51dce072473a817f0ac61d346c6859303de37cc2a6804117ea389403a800303b220fc6e74bf5808215fc7fd446183b2373c00f8025004639d471281c90b063a5c6fd83cf08c1101e0ec8dcf1c22035c0258bf51b12101c0008d8f1b1638546f980411c6a3b441e783b50756100c22c8df69c6b101c70a8df30082000c0da860d03b2373c72187330e6a3fcc7b487810f92203c350869b1dce3a5c77281c90afe39d41d8817f004a158c3a6846b0b2607bc712854d00ea20fe0778e35059620fa03ac71900ea029a721c1b503b201846e74e158006101c0ec8dcf004206d402e87331ed2363473a81c91eda3a5c1e78dfb8d423b426c6c5631c9d1b162c180470761101e0da81d91b9e3aac1e180270ac2017439987351e7a3da43e4839f00023b9c762843d1d5615840ec8dcf078616346c58d8d1cea072474b869d1dca160430684070bf2100c21285590a4e3e8436285049b1b3b1421e81d91b9e3aac01381b50c1a063c13a86551dca177c36287011b1a37667fc83e29b1b00046c78d8b076a100c21280b309423b426c4c0011db218a47734bf58002259630081ae8eef1e7c1c044218f020962158c1ed065d00362d981ec80033b8c158800d1db2)) (q (ReplayFast.packedGroup 6 0x64606f83f112a5001e00390910346309401c8317065208340c88d1f18b2423c69f83f113fd068e00383170652083484881911a3e316400f8c8f19b2010c0d18d6f038a0f0c1ee840b1b02185c2c3845d1a7d0f7600383170652083484881911a3e007c62c8c8f19b2010c0d18d6f0786071464080d10e663cf441b8d3e8347347c6478cd9034631bc1ee41a38aee1394194831f036a070467e81af034615642db880720510f7668f8c8f19b20f743998f3d0aee1b1c1ea81cd0b451b1e64e8d1f1ab2424c1cd43dd81ba0f742b686c71ab1323e0dc856b0ee63fcc2fa8c6f877a34fa0c8cc59003e011c01d8045211e33646128c9d037203740c883dd1ab215b42428cb88d8f408c65c456d809a01621eec5f5078e34fa0c8cc5903721ccc7b48fa91b1a069c2b68d6f19fa36140e883dc800f424418b8329041a001c363831706520834848800718de064204cc07701a60262637c1f7062e0ca4106901718312dbe22f82ae8d8f064401d81f70d8d0646601803b0072423c3634007800e424400f814f02a2313430f80e103223dcc62490950ace0ef47c88faa8323001c62680e10c3e01440c89091003e05348478c410ad206e45b787710f02097c1be840b01d605ca5b7d08f1f52310240ec0e11899001e00381912122007c40e83f3212a34e402381c512af00146c687731fe6102c0058c76903b03740fb805103220c5c194820d12a6205620580ea8c6f36343b98ff30be9001e0c890910c6e06e42b48e4f0ee63fcc3b88f4301ba07dc00f8059000e012c04c83f30f5f102c63b4637832207dc18b8329041a053c0a886371ee61b1e84a89fe8c6f07dc18b8329041a1ebc002861f171218a467443a187ea3f020d1c32509c2407c0d14191862e0ca410684e509b6134c27087fb0d8e06d40c881b9038a07041d0832509c2310462a8c450aee407c40a43a189a6139484884db09c21fec194831f0c6e1b1c0da8191037207140e083a1045a0c5c10680dd212a07dc0618952903720647b58faa902b15640d1c1a30c950e8619284e1008e335440a8cc083231b1c0da84d309b6139427087fb21220c940c883a1072a412c0dd81b71842304440ac575203e15641ee864a8743064460181f7062e0ca4106831f0c6e08b460a83f5018642844a9419186520c7c31b822d01ce424401c908f00760c5c194820d0d8e205426d84e10322412c62481bb036e346c67687ab1efa3f846948cb11a2e124c23e8ab9170a023c4ab4191865218dc8488039211e00ec01b86c70426007c18b820d032231041fa8c6f12a5064630981b5036e42542b385a9156e17244098819103620747b587230be20e840c8858b021e06c464782cd194d205662e8c2903ee00ec84c46c7865218dc1099091003e0c5c10686c7102a2dbc82581f50ad23ea43b88817202630a401d8d22a027412c2b481f50b52184c2e490a1007642525b7c31706520834109881516de404c850cc0301be3062809c039188231be06f800496df159c00f81f51f521dc440b8b6f202631725b7c567072a16a43098c6e902b007c5b78613102a300c01d80391892423c620856704b23ea484dcf690efd205630981f704b21dfc40a8f690bc60634825d04b008e00ec606504b982a00e46624b6f98ba30a40fb803b1a460fd4590806512a51b1e31b82132122007c363908f16de15a47d487710f022dc412c86130c3e350a363c3290c6e424418b820d0d8e2dc607080dd18991b1e0a8814f1ee6084c00f904b16e2184c84d86c7214142966588ced21470b2c7f2509b8c2605440a78f7300ba1ccc39a8f3d0f02428a5b8cc5d1a4607dc1fa8b21033206a40e48b6716e20b84680504b82a2053c7b980072136018439987351e7a1cfc3c090a518ba412c69150a58c26428e12c81f71892159c84a8faaa137001c850909b1a460ef46a150a198920ef4626509b8c2607dc12c877f0e7e425404c4b6f803e423c6208cdd01ba184c12c877f0f061cfc7f98059000e02643d7c3f3000918de3d78b6f0c6e0c5c194820d213541b6285906ca137423c002901787e627fa5b7d0a10c6e0c5c194820d21221ebc84d85a9211e184c2b4818d0ee2205c2e483f3212a423c84883170652083402281af140e325418b83250c5e07445aeccf1054e2d6e14089f68c6f2d7418b8329041a42443d7909b211e134c26d84e509c21fec60181af0b52184c6208569003e06e47d48771102e17247b4880b0eda014c80b8c5503a206cc84a8c45188205fc18b8325008a15d461d82a70ab20a0431b88bf16b61c5c2c585eb18ca1a045b750178b0e164c1db83c3079631246288045090a0ed40d98c3b187e11e4159804d202d2d7618b8329041a42443d7909b211e2d7462090a10ad200ec30985a9003e428c7d44b5da12200ec18b8329041a1ebc84d86130b52423c8508b5d0ad20634851c771102e31be84a85c896bb00ec0a8814d198a0fd45ae8b21043601940668c6ea14306d40d7509ba11e33740d78c5d003e06d40c687710ee63d0c7f9909b007630a406e8d4307e602640038058a137317484ccd2320270fd44ff47af862e0ca4106814f02a23dcc3d78d23202631723d7d091062e0ca410681af008600e40a8814f1ee6007c0cc9099213630540da8151029e3dcc0e481cd19da346c2c3909f0e721ebc2fa509f8792344284ec48705b5) (q (ReplayFast.packedGroup 6 0x15b407d873118c2014c7f7813303a20ae462241a389b613942068151029e00740228f73003e0c5c19281a3000a32540f9871f1efa2d7238fc1b9196615b43998f69034e40ac0e88cf0834705440a7801d008a3dcc18b8325078e068c0d981af03a20a9c31b8cd1192e33d40f98b5a8c6f0c7c19286cd20460b6a0d1c151029e3dcc06181a31bbe33720d1c3d102a2053c00e80451ee615c430c81a303e633a42afc62b0b39068e2b889590c56157c49f81b9034633422afc317063e0c940e881a9054e0e344a6894b129e0b7c686448382a2053c00e80451ee60e546018c191852412c30c81f30abe1544241455f98120c5c19281d118220a9c1408b6b0aa318ac61a4549840e17722a3cd11198a186438f44599ec6081a212cf311c710fae8518cb484431ccc7b482111a5d08660dc81c1198108460dc856a80b306d42cf4003800e01642d58003076e0ca40a78317064a13840a881470af63dcc103821118320f1460e83b5090e15641d485e10cb2192a108c151029e000c0a38f7300b207141e48c4d1fea255a02cc003029e054402c8f73028f051c1e1909e828f30641dd8c1480b3000c0a68059180630a46068c190c2e07cc0dd8d8d078a037c3b88c1d0f02097c1be81770a7a30d202cc3cb038a0f0c1e48b711a2234d46268ff5000a36343b98ff3090a15b465940218086324c06e80211a460ca418f822d18ea01dc025821b119e2cb456488cd03322e7408387190e660162068cd5d0962345a001c2210c6e07141088007028e2dc40018c0118a2313431088291882158c0128d810e661cd47f98f3d0f92203c2c985870b12317410c8487076a0f3c2058c49084a108c075839f09d60fac22c8998800705440a780031ee6001c2be863700422dc411081c5042200742a385ab0bba17640ca854901a21ccc79e8d9b0aa218846888d4f04521b0c6a34551902a251a2a4c58d1a6a0f8c7294547842218dc5b880030a8e18840a8814f003a08840e289ef14d626e40ca8097140d151e0a8814f1ee634d46a18d110c2e3d0a001c6370422151c65d80028a8f18dc11081c50422334400286210a8e33742c3845d198a0f3c52f4547800a18841088cd10c6e2dc411081c501a21ccc79e8837198a0f3c40a8984844318dc00382111b3207140a78151044234d40018cd11ee6345c2a888368007071400187a9009635742058c788443001c10886371b3218340e2858d029a32ec72786330a8e3374002858708ba33141e7853d02ee0e2c11045478b1a001c31b82111b32393c319860d16e232ec01081c5029e05447b9801d00863d0c6918c930b0e32b42c985470a92157c69286c319723dec658804d0ada03bc3998f6f0e313dee2be8199032a19a42ab85e09edf279c04589a2995b0084405880f1e7a3fcc2b68cb919593d0e01081c51e86202c4078f3d1fe620dc2b68cb919653d0e2588fdf1a85393e3068b71197600840e2814f02a216ac31380d10e663fcc79e880f19d215f47b98d9b0ab234bc41b883d045216246a386411a95366e0a781511ee600740218c95106e324a656c14f02a232b46598f73106e32c2068c02101a201740268cb91b3532ee0e280030f52012c0268cb91976366e2058c6c9b332dc430681c518a220a46208563004a36043998ff31e7a3da4407818f1b32164c6248589079e3dec10c4d998c1a071413a8c41004a158c18b84d3073e12c441e843d0caa31742c48c610b56189c10c8f8b0bbd360602e804d1b0120a60e2814f02a215f47b9801d1892007c0218c3b105215b46c0ccb9187d20a63998ff31e7a203c11484b1107a318462e85890b56319432085588c6f360461486170c6e30546018829183136060038c350c4e18dc60a8c03183218841f880df102a2632414c83707e2037c7c8481f8376363231bcc03000e0ca40a7831702a23dcc1038c0d03761ea461485ab0c6e1ebe3138c3488cf121c23346378af61772108c0070652053c18b81510f5e08446018c150af63dcc1038c0d03761ea461485ab0d3630b461a86c30c4e176a235c045022d08460e28495000e0ca40a7831702a21a8434d8695103e3dcc1038219042231846828ce100061ea40258d93190a0b344144219838a319467280030f52012c6cb840b191108460a8814f1ee60714108807b18d233a43d48d80842305440a78f73038a0844634863719d10846235864102a2053c7b9857b038a0c5c19286c30cd20a9c2a9860d0c4e366440e85870e663fcc7b7880f0b26158c6208c8b004208640778211195936660e28c5d0c6e337240fc4d309c233b46928d2f103e34a23d7c495000e0e54350869b0d2a36640e287ae9b33134c2708c11185a30d4618881f8af201ec32086c320a611ba3d7c0070d42207c7a18f3d101612c41c387ae903f009c34a869b0ac21ccc7f98f3d101e0e7c258843d1b32207c3138d9f1b02366a40fc0270ac20e7c21e8e4f103e20dc6304d999b2e366403d8d928f5f31346a180d10f5d3d0e0e280270ac21d0c1cf9003087a3d0c622883719e13d0e2fa8c3b205a318240ec0610bea2072727c02705460e7c21e8d47103f15e46c08d97103e367a6c0c5790c8201ec6cc8d6f8b56156265cc14f029a12240a04c8f8d860ca418b8ccd0bbe31be0ce82068d8f14f41c581768aa31ec439d85f487bb1c8c2a843db8ae220120d1c3db0b45) (ReplayFast.packedGroup 6 0x3e6462a437f816e047440381af0426000c0a781510136088462483bb0c4230e406d814f02a2007462081bb04423124019856106fe407c6328589107a202c4068f690f02063c12e827506fa0bfa1bfc0371876310418b8325188a0a9c1408b3100ce250208ec0030442312405b8007062e0c7c192814d03a6073c0e58c55188a310431083bb212200dc032806918760a9c1408bbf02e6189c1c640b7800608840a7837f016e06d40e781cb073a10846208c5518ba312462280330ac60eec258880b1e7a3da41cf818f005e10f413a8c3b006e0472210c00304420dfc05b81b5039e072c1ce83170652081c06f81cb044213940a784db02a2053400e806500d2086420680cd042611f40c883bb08c10e766268d111a8634e467880050f520efc69a87f10d2e352a05bc37f00060ca40a7831702a202dc1ce8c4d1a8634e430b81af003a084c01c8207000a06ec40f8a9d16421dc40478420873b000c0a781510136000c1bf80b704420ca418b831f040e424400f8037035e084c116839d01be11f4061819088fb346c6628d23084a151c84d881e873b315462483bb0739109668d81bb198902de05b839b0442068c21283bb18aa11860f98cd4884b08840d1814f02a2007400f8037073a037c0f983f119aa20e47c88fa4873b310462a8c5d187615bc0dd86210b0e376c2588443101631447b483d7031e043c551437f80060ca418f81d3035e0dfc116439b989a07cc00241a3834631221bfc3d920890966315859e8443053c0a8803b003908664c0892d012e2542108c06900ce07664938945012e24fa0d1c1f3198902de0a78151013700e400e405b8c4e353a010c2831639000e00180070652053c18b8151003a007c0108c55184234e45b880b71ae618640d1857b1ee601141038cd5193206e40f9805b013607646aa881d0e661cd47b48781034e096467c821303660acc16582cd196a35ec23e839c83b30f3c4fe409b82a2053c00e804519323dcc66a8317064a0edc1e3840f076a0ea46aa845f095235dc157828716d1016e62a8151029e3dcc66a81f3037200740228c9916e234e400f805b078e35542428cb5009a15b407d87331aee1cfc7b4845f013606240878a0080b731540a8814f1ee633540f981b9003a011464c8b711a72007c0a6805b196a20743998f69034e428c67c41a38006008469c80b71ae618646108b7118aa05440a7801d003e346c1de83f10346016c65a41a382a2053c00e801f18aa34e40ec8cd507e20ef45b8882319f2070424140b7800600846108b711a7231540a8814f003a007c00381a31a360fc40ec8cd5016e201c0758918816f16ac2be8195016d07661de84250421068e00385ab000600840a8814f06520c5c2bd8f73040e02de2ee86271af900860038329062e15c401085ab0c4a3e640e6854880bf07447cc4021800e15c40a8814f003a007c19484db063e13840d1802103a2333c0d78df9203e08b424983b50f8a017c5b881d91a6a32cc05b8d4a83b30edc0ec8d231a2e34a4658861908fa11843158d2e83b3136c2708493063e1bcc10c8c511aca0fc40ec4219876e0c7c26d86f3043231946cb8cbd07e2186402dc04d08460dfc02d4219876e07641f88c5d187e186423e84610c5631a20ecc98b0cea263a02fc4db09c2124c6018c19182a302c8508c1d18620fc423e898a8043001c2b88021076e157c0d18021186a34bc1de8d4e80b3016468b83bd1a6901661e083c71a2100860d18151029e0074003805f07aa0764010862b18d234346b481c1103a1ccc1108f3d1a9e34bc67483f100860e6c654402180be0f5418b831f00420e3426984db0a7e05340bb402183b2017c1ea84d3034605440a7801d003e001c2708021188a312462881c1103a1ccc79e900318c21b0c6478809022a11ba010c1d90346001c2b880211a2233c40e0881d0e663da41088e15000900860ec8b7100be0f540d18151029e007400f800700b2348c6768619038220743998f690432073401087c5128d08661948317040e33142a9800f0d86349202cc0070ae20ca418b83f10432357402c8619169207341038cd103e62e2210cc3f1003e086430c8d01038220743998f3d1c720e6c66e8043193d0866003857106520c5c2cf81cd040e2e242a981f30d86330434f8ce083b3017c1ea80070ae20ca418b8c11183a154461a869f0b3e30b40e686c302f3081c2a9405f8346001c02f8c03183230a460a861907e215445ef405f89b61394206814d000e0c5c18f84d300be07347bf81af036218ac06186370a7e0e340bc405f876a068c0a8814f003a007c1948317040e012410c805f204600440ec881d0e663da42a28211106600122a2ccc503e627f20eccc4518a21a64632405f84322dc426d84e5081a1c7c2a28c41187e3124026856f00be1ccc79e8f6903b115160f985448e3f02ac0a6831f064a254457e80c303660b6c3428671170217d62888e748a8b08645b8800519ba331430c83f10907151440e41a3800e15c40a8814f003a0ca418b8f7307a20114103848316e2068c38f8219105227f40f980050bea337439a86190f9226bc04b842290530c5c19282a7188230ec6228281144d1c7e0e885a28347001c18b832902a2053c7b9820709062dc41e883b508f20074022801f034631346208c3b078e06e462886cd2046319461f804d01de))))) (q (q (q (ReplayFast.packedGroup 6 0x3cf42b0801f007a00fc1cf8c09181a119c0c7422990c6000a0d3c229050e38a207dc0330ade3ea2017c02f212102de2b88805016d03460e6842480a305440a6822b019900be028802f000600fc01e804106fe001c06881a701c203ec0e882591a9d069e003802f000600f401f805101a2010400f837f072a017c20380610e663cf47b481a719da17cc66041a78006010401e803f062e0c9415384e109a611bc00f8007034e33141148ce119d218ac3618808834f0dfc00383eb034e003c0f78d251a5e120e3158ccc880f345c6688cf50ade101a1f5c56f1c990f6e488810f120d017e1bf800706520c7c0e8805f035e08b43e2890a872b0144001803f007a322c0208c930ade007c017837f000e139426d80610e663da47d481ef0e82015405241098e76018207dcd11192a00146788e2b1a6903462b884e5062e136c19286cd20460f541ed8063081a0a9c31b81b30186245c0708c95000a352c6598cf100b30a0415c8bb880ab03942064051805e000c01f803d0082014402a802f000600fc01e8041003e001c2b8837f077a016464a80052046018c2b78cb319e215b43b78e4c80ab0ef4003857106fe325402a83bd076e0ed423c8059000a1b34811856f1a9632cc077806319e2393415c876d00a604ca031c1d11bf10146001804100a203846884051800600fc0208cc5007a324c01783b7003e0dfc02c83b508f21b348118d29196201342b680ef01f61cc469280531fde04cc0e882b919d900be0288007000600bc1db8013028e00bc0018007076e004c68d83bd1a7100be017800300c6346c1bf814d212200f401f8c9919aa15bc0688407021233e402683ea821300bc00180631a36424401f8cd50ade05fc01e8c99004e0e3c1bf800700ba0e6c39981ef1e7a3da41cf8229031e10f46bb8275021e042405285790cda177c2ab86c30bba18cc205848518f903460708d3880c70104848402f800601440038151005e034400f802500c50346001802f01a242440208d1081a300bc00183950906033c848803f06fe03444058f69014a07bc3a680048907102c06b8c76872b000c848803d005e32541bf9091000600fc3d28395005e001c03087331e7a3da411480d10b56102c0028d470e9a15e40f785dd0c1a1512233c10f135d03462588d42805f000c1bf84832122010401e803f01c218842a3840b005e15843d284b1107a337464f8589080e365c68082cd0366084c06887ad0f621e04391825d031e0df47b240d1896208a43a18d9308ce0342017c14d198a324c2b18d230b0e164c405880f1ed23fcc017856d2149151e310804101c200fc01e837f000e151c6628c9318ea158c025805d0e663fcc7b4880f031e164c14385890b0e349469485491a45151e310804101c200fc01e837f0a8e05343d88f3d0e76202c02e883d009601342c48c6d19120b647f245478c420dfc2a3873300c1151e1bf87a51ed215841cf843d06fe001c41e85890a8a322c653818f04ea195465185791fa115161bf883d0b12153c2588f690ac20e7c21e800704521d0c2a5818f04ea15141bf8007062e134c6b080d10a8e35922a5ccdd19ca33842a4c5ab1f1115167b4843d0ac20e3c1bf8007062e134c3a6818f080e07bc13a810f021202942a28d011a0a34242a3c5ab0bbe01ec7c54545937212146448467190912160a689a106520c7c0258719015e3a5c4d34483803e4242031c0a7040a018a23ec7a5096111867a486be86ff001c0da846106fe11f40e281b919a90dfe230837f036a000c610842503763032230c1b508c211f60018425807e1092230c37f036a118412c8c3488c306d40dc8ce904b315c412c44258afa08140d2437f86fe108601a8002873b0c5c26985530bba15e4369437f836a01b4110c0e90005001e0038d3e80470ca418b81510142029401f8208800f05440038c59004601041948221062e152a011c22119b2347c2b7803309a60dfc640800718b20c5c0a8839d019e109461283bd0096108402e839b0e6607bc79e8f69014e0e7c0c7803d087a09d464e8407004608a467e8d591b0a177c79f814d0d8d1096194831702a200d42a54421844206e466c439d8442001c62c8329062e0824052439b8ade00cc7dd8fa886ff08840038c5906520c5c10480e501490886003821918b1071e0e38060843300fc84841d984320762003c089000d0866590808d1549084628881628347395c7d5419189fa0d1435f411d9dea0e0205bc4e509b6103204dc74b022101a60a6817480b700cc2b7839d0ad5000e0018007016e01a402d8d3903a63e6202dc003029e054404d8069189a02dc08e880718ee034c00182211a22001c2d584d306520c5c2708207073600140dd9091164200dc1088b1f00b60e5c2ee8b230af211d208ec00300d23134194814f062e05440e781cb040e0e6c00e800519e20c5c192803700ca325415389ff05022ac4047894a80d3000c1108329029e0c5c0a8811d01be0dfc0e981cb040e00740328069043206441dd81a31219064668d8cd503e606421cecf311f550dfe1bf8621000e000c11080b71f3206bc08e80df0652053c18b8151003a00e4103839d1fbe00e40d1842504222c7a1cec621077618040d18425164d0dfe0038003044202dc7cc811d0652053c18b81511a360fc400e8039040e33540f989fe823b02dc003811d06fe) (ReplayFast.packedGroup 6 0x33221dc43b09cd34be28783670cfa04ac6584d0586c63412694c3651df534966308a509a4700d41034d1f833e151268dc0190285345e0f18cd90e111d064ab85cd0e81344635a85589a0b179c6148ef120b531861be8d0518c1015e02b8c369a1b078c66c4d0986ee3c1a4abc5d312ad34160678d0103c605ec66cc37719b1340611e8a1a99fb146c1ba868519b933e627c83f30d7d33d6067817c98773c144018105187533b60a18ce984d203e41534ce586721af2670c6850de533762fe86f2898b131436f4cd98c023d6266ac4d32076001a36ec6770db9334628d83b4841f0d3410782a6999b064c1054cc583d63112660c3e70c0616da65ec08902b132ee36182ac992f17f464b4cb9866e0faa65ac04108dd32ce5df885287f7104c1cb83fa8e7f0c6c191873e99633bc40b045a18ffa16840b04cad8bfe02a264cc35b193132a682d904f0421329e1fa8e7a994702242334c498c12312264fc31b054d327635b81e7065d30a62888c28993320ec423876f177d325e29086f0992b19344934c9389fa1afa186c30d057d323e1b1816299173bdc35f4c89829e09a47834c8589fa0d1463c815699031a1416d4c7d815a0d8c5dc4c799e42200a5b4c4d716d12cf61778b3c98ef06747e2445588aa0aaa63ac667055531b61728a40967b0b9459e4c69869a0c8c149820698cb031c00e4c6184aa2a0a62ec323062a0ca461a4c5986460c5415440c5818a007262ac75505553146135864a989b0aa41558043034931261bc8f4e988b0f9c2db4c4184d2007261fcf0704d61562210c34309fa10845934c3b8c9a0aba61cc04107c530d6733832e986317f42908375206e1bca616c26b065d30a60568162984b0e8c33285849843083c1574c1d865e079c2ac4c0b869a302a60cc19f0415305602083b09823006c0a14c0d83c60d340038f0f040d302e104828f851e0cba604c52506f61bca603c6810ab1300e218846c98030d5478c4bbf8e5a0e025dcc50f02c52e761b9832e96e3064c2a482a696d3079c2db4b5d8256143c0b04b5b869a064c2a482ae9667170482a4b2d83360772593c4fd20d12bf63f484fd1e4241a2107c323041d2a8e2d7832e944f17e42ac4999832607724c5c51b0819255e1a6819f129f078c10445fb8bf6156229bc6af0a6d252e19c908888bb0eec22e494186ca40122a8c5070aa124b606983a0924f0d3476c47a983761ea2467c03d1cb523360198e12907312946d9478787261e1a216c393085909960c1826490470d0441147fd8a221ff233ec3610cf912161a284848caf13d432b42a387820a8a3a5c5230e9520ce1a5905690570d9c77988490a221ff40b086710242124a414c4ed082a14ba411c4fb2119207e27d83811e2e423240ecf6d0026081a406c51110763bcc4248163100b086c82d47fd86ce1b7a3d7c34509fa1d6477b81571d8a200a33ec50d0cf91e9628b83750ddd1dbe2888ef31092058415c86de87d713ec1f5474b86ee032c0b447438a1214b23a0c5590d6a09ac783473f84d2151a398c6fd13c91c7e290837b01821bcc00882288e331c4c33746c78a0e13c4296463798a631442734625827a397a2f9cf8f02c1026e03b80290135169e28586af0a5e14dc3f985e51de63f3c05581628adb14b42afcf850dbd154624b8f108a9f14941bd86ee8a9717f4054454986460c4c0c982088a8f08b403e801c8a8b0d3473582a889c30ce4728448589fa0562241c6530511119e0ac84218ec2211c35f44078e5e058a1f5c08f02b10e762dc8630872b0de42ff86ec84530dec72541a78392407a0a3c5791add03460728ff680bf0c1c18287ce80b3074c3fe40518af2169a017c449050e2cca003c059005e051c60e8c19034e000c003882b182a0ee40288c0701b60dfc84880d1007a30346048e2b00be30420d3c059005e051c1bf9091183a306461083c50c42000c26984e1008200f460a83e3181211bc1f5844317ca376c2c48587186230a430082cd036501461108051028e00bc6148059183a000c1bf800709a6138460c9091003e010401e803f182a30242378c0d0772110c2b78e13073e069c0f78f3d185a202c2588c21090630d2110c0e50005051e110800308423f0a05bc56f0066069a02cc05907ae08a202cc02f06fe001c0018059076e0f541e78c191842305431085612122007c01e803f181230340d38c2d0af202dc0a3880b0962164c61485890b5615643208c30828f3da407d81ef014902de003802f06fe01641db83cf182a0f5461085612122007c001803d181200fc60681a7185a15e460c8621029e400405b8c290b0e12c46ed880b087a3da40c782750bbe19b436185570c660e7205bc02f00060dfc02c9091029e400400383b7079e30541ea8c210ac2007c01e8c09007e30340d38c2d0af216ac3d785dc80b30e5400180e5005e001c02c80b71841016600180070026051c02c439580b200bc001800700260e540a38c20872b000c7e18571000600f401f86cd18623034604902318160c5c1928063182218dc15382b90502288a02cc02f0006001c18b8325072a30842b8902318161b34618909100c6034401e8c110c6e303460482a700b10e560178007000630640098c1506fe18848488561072a202c2c98589076a121c61843eb9822000c18b8325007a00fc60482a7181a077471d43959ed2)) (q (ReplayFast.packedGroup 6 0x4d40048130a1271d647c7508f867e2cca846cf8f1e42195a82bc345109a214c5dfc225177d1b7636e8cf49aab0db417d838c8dbb27b40418a2f136e2e448449057200a2a1c50d8d5507160d2436e85d520be1b44281864d067a29045348a7304c60fac145c10f05151b7619e8a83148229a436e8e1307d5355650d836d069235541c650899722415c50d8349205a35563818d54a0af020c5179057136d418e01a80a0a0af2a1419e8f1b108a1cac81750558112081a829cf1b1509413e1ad82eb0701412e3ce88491df538e633b8e3897232e44502500d8b3618d25c8cb9119e938e61b082e104c61ff44278791057d2e468068e390e062e4271cd00d1c722e441a58f2d13da180481dc1d10c6540de2dc905ea05f0fac5344ce186ea3382816c36905ea0e32814c84d0ff9405e37a854aa027043c5394f058df20d2c1c64225868a3c12006c2250019403654289b7140a020c7bd8a2e857b1e343a58121057940161708a409fef1bf42a54ff58dfa32b25e5ccd917953f96136832e9fbf18248064fd18b4220ec78d4fc38dfa19ba7e0cef3109216841918ca89f77078c413884d0eca32a27d7c57704153e963b187a69f331d844238f1a9f1f0cf427b810f02ad3e261aa8380904f0d1427e87591dee209a654c36719513df66b98f2116652d761af8b5c9ef7194c63c4f7390761e9a413c485104e1afa737c4fd1cde3fb26fec0471bf93c163ac8ef71e0a3dbe1428802858304ac28782c11f5e05827b2c5730cd13cb61b5838c85173cb41454d6589fa0d146b284849c7f0834104803f1c7d3d8601f803d054d3d6e37a8cac9cb7396c3ce4f5986ee3d6a798c6050ab1020e0418cf49c770d3c62686d69c573e6c55d4e29869e41ec5a5c2ab00860aa2041c083169535a637c866e8edf0d843b787569a8714441b38160964b0d3c33185030dad08461b38210810738ec1b580830e060d3c592838c9a4b2aec01c82a6996716843ce4c6d98da294261ac1df1ec12cf659e8a508a9b15dc2b982ac810715340418b2585ee2c92616c5570d152d5e2e3842096ab15e42ed41a183420ab2376d0630dda1474345454d8a9a28141248a50969b32cc370482589962092064c0c918692c962a68ae3940a09144f64abb854e39d40d245ed8d6e17b2554c6070ab11b6e4248d250d5e0d7c0a58ef31092084407e80ab0f26077c11640c5826e0072041c0cf02fa38ec2a68083018a06a457140c5810638ec7148245018a06a45aa40c5868e38ec1b5838d0dfa099c0678175185a0aac1548043164a350c2f281a904ce2d5c5548abb0f5e044c42680c50db638ac5a64d4383522aec08980c5186b41fc00e4b25964a38ea616c64d164b06a4592408381062d2e5c88e288577032c3a5907f210503f61b085110ffa0aec0b040839c761804714824501060d1c71d836b071a1bf46168003019e05d4065836b068e08b483f832306563164155804313da066c00e8c3501f203f40b48d430c952aee3288b4a810719340418a850c9a31e44db40838a9a020c55d4c2d819e15340524b91849a2a0a5c3c6b518592d4e01e803f05592aee5c98d6915752c967988b5495c72b8c592824d16a52b8e12282531721020e5718abb011e2e1a006c08300193d461bd85250de63d26248822895c702345714f438b3618ca798cc79155132061bd813d19013c46217847508e212ac0094f0f8fc211fa77ac43709cd3bc61558e751db33e843334ec5881a0f9c2ac45a18a220d9c77988490b4139d6153858105552e761338b9c989b0aa42be8c4c9cc319dc05685f49cbf0e341b681749cb721243fe4e5782263192186c35d0f1a0c343c94e5382260aaa727c51f02d1393678188029c971be470a4e3b8a9a38e650d8233140938ae28f813d02d138a62a68a049c2b0dbc64b4e138e56214263ccc79164d377e1b786fd071935963b08d6485630dbc6ef408589c602141f382b09bf3137c268846e9bbf1bf464b4ddb9e2e0e026d9c03d1f8d17ce33c842b0a1e17ca6cdc60320f520fe09b8fbe8a9b153467a47419f16153a2a6c741069a153417b8193107e0dac0f1838d1dca3c54104826b0bae1b0c15680d11b3335bc116483f8e820d342a682f7032620fc5418241143520fe38185d51cc20e322a6c83f0a99365e358834d18160824269829f0dad1b761ae86dc97630ec43628041040d15363a086b1019e2ec4034854c9b270b04090874a9b1b0d340ce8d229b0b001c00180238b72008a5d8c9ed0e820d346ae836d071a1c0c5d84d818a421bc43778603180d35f61a686610bae1b426bdc7030baa18b26bbc08f02a92ec611c8253176135ce1a283ea9a4b179482d4d17868a3c123a0cd250e820db46ae4cb1a06a3116622855899470d9c2888cb120b51d06692874118c30bdc41fc2f103611d066ae834d18c20e340f1814d107e064c10487411ea21c2241fc34d18c20e3468b814d0d6620fa630cc61194629426a7c3971d4130ee1a28c3a9947328c17b8d4e88cf0d1427e84669ad331e42424d65908e1b026b0cc651cd13576067817499472a140d78ca3136d356660981c31845328e0c9834d068a328c49382a70c9a04144018f211e09328e27e83450646152478a85b9194535561208a829a9f286c6a5c23913d9351e33b85f49a87147c3464d3f820a0a9a066c3451e0a1d848174017802e) (q (ReplayFast.packedGroup 6 0x43d287fc36321c143f61a08345141143ee0ac84850682282287cc4a5135d43de61881b2a1eb04540cc8048a1e73d8405350ef8cba1562676c5fd0a424374873840d07d20f9c27284cf09ba01ec37e852719da40f42fe90558e3e05da81ec6f50dfa0f541eb862f01d605dc604903d069a080482a503da1b204540534ced8dfa1bd403d90dd21ce149c0bb85fd0a4210341f483e709ca133c26e86b306f6302438f8229076640f4877862f1782422c2f0834d186233b2877c595205611bc08990ef028539c61348e70a1e3178400e8665022611d2877c375180e1bca65ac0a7022a32d2835c50b20d6057a872c20b04123f1c1918f60854b3db415250118cca0aa2572c4ef09e213b45724e858cba332a152c46f054a11b2653c113003930e61f183a30bc130761a682aa8dd30d3460e43d98e92112a0fecca71d0901ee03d85fd21ba1c7c872407b8bfa4374873852700f601ac2cd80eb0c5e30546ec407b8a4e17f486e90e70dfa01ec604817680f717f437e86f50a42103427283e707d20ecc7fc81fd07b218bc03386b30dd201ec5e08177045240f47cd82ac83fb03ac0bb837b181208a481e901118721a2c32081fd055930e613386811e8a15641a685951872029a876c0c102ed43ae3ac8822a1d3166c1f181b30d8a0bcc0ee4bc18afa43a42f041fd807e029c00e834d03fa2f02874c34d03fe067486a4c158af63052873d0dd0182439629386fd02ed41567a586e9090e4152871cf5702c14386285906b02c10a6624d84a114e10a3e14c828e9e971acc1338f4a928b10742078944841f0bf410750df839e12cc1f1448b80060ed42458538a1bb1bf486dc52702f943661e783d508ea18bc33285e0a1af13bc6725055a0aa1bca86acc41065d434e3e0852e932326441d990d1894212944c14991893612844c84955894226244aa90491329433e7b08b531fd615e42b9862ea19b08dc4f850cb89c20ce478c50c98462270a863c36320d9431620b8b42a18712844aa50c1963e128c5914bf389de13b42758bf2961f129458750bf8936280a7a2c2ab0c8231d273ac16518ca09a47a240118b36004263ace7518e942ee85d890f217b08dc48550bb847a093c4ee50b98f8214c285bc59b1f0141565c3868aa0a708f412489f4a06f107420b8a58a00b0f443174f8d8a0e11fa792c9fb142208cc48a4ca990923bcc0f1837119513a6620684e708622aa25d9c5031f1a1b3e7cb86ce826b2ecc54181350cde3c944f64bb3976604d40d84bb3945e0da474c86b106960e345d98135150627b41bf90b71e4b08ec50d437f89a640dc1bf4e9995062e4c5d989b702d6274c5438e9914363eec5424e998a2225044268ef720a52ece541813513da091c5024ac78a063e5c3694135958e19bc09a836f05ba0e341a48bb3150504d609a8a2e99270d143ac8ef7090a324c0449004826b2e4c0b58ac70a420dbc37789e50c0619bc74c8135069626dc52082631f16140c78f8a72826b2a14541813506922eca09aca831436274c4db8671148242e413182c114f619fc7cc8f250ab204d40ef819720a942e611a8a049d330dbc54182f5205a0d2c1a48a85140a3a646c04f1f8caa0a2a74cc6530b863a742bc8e98958f2b1c5174bb592823c7c5994ac7950e2b1c5c98bb51c7242ae0b589d2976b0bd45204ac7958e2e4c5da8a2f150e0d2c1c6836b06a605ac54189d30a22286c4a0884f0f222904131867705c20afa5daca83145e05ac5da8311062a0d245d98a87150a274c15e883b136e1fa45024bb5871a0dac5438a8513a614445da894114352ed619f884d1dee2ccc5344bb3940a08d450d4b9380a6247a563c053205a0da4189834b0692247c0b581a915062e4c4e98a05046a2ed456385a121552e4e5d982351725078613181e0a16f078c3a750b58ca628ba334c5810cd142ce17a82f704e542c600b806e8c8b191433650af84e60cba856c26305830d7c16050ab90761fa2029ca8304a6014a614c36518513f061b88fc0801300243b650a98a3620aa262c13d0e950c3642486af098a0c32853c3390d7d2f661af836717b107860f0833b0f093cc63228f30a10b098c1aa8f89210a0afa852c351065d428e2cb85589e4715f42ec428b867a0a2c7c74cf586ea14842ac86030de52e462e785d7180d1d063a08f3e80a733d46ae8b911e4631240294f239e46014c5c889ed0df20d24844d02d03651d062e787409e4727b40298b91211226dc7918d5ca00b16e41054f23810628bc8528a8514361acc1a4836f029a401479181df1e4b1ab419e814914820d74131879921453c8e19e865320a63c9479150a58112429409a4f7d868a3df2852c7612147211c829405380a62a1a850c2df1f113eee1b583491f75014e02989eca13f19dc72d428984c60a225a6c35b169910e621c864a9797098c5e55099a0ae1b826d4d02f01be03846d450879c1a035c6e2502f9bda03746e24bcd8ca635925e5c2df210d014e0298cf497831ad4138832e8dbb006c00c80a080a7014c6ae42bd9de621246544053936e020c517833d205e2e4402986dd069205341b581e30d620cbc0d482610eae4014520836105791b760f180830dba2f345e083451ae61d844238b3317951b7636e87570352401484aca4106c2098c15e46dd867a40ba09ac485150904c6199904e80a71b746ae400980a6) (ReplayFast.packedGroup 6 0x74042c3e91315011e191826b1889004602382a50c4e0044291814d00f6149c0428e8d0e1a0e2c1a6840307a2067c51386b504d6197422982aa810b149c7fc8047808e0a9430080850091011e1528011069a18a4291814d0a4e0f8c2018f0b008e0e8c51386b504d6197422a4047854a18a4293807b010a004431385f907c6100c78583b3069a148c0a685450e060db473480471f36141477845458e1a41ec2a249558ab2079c658494d8e1a3a347fc43d1869a4392152c08507a200441528fcf0091251620684cf07ce440226ec0c51cd10f4600885230a4e01ec3868085074b10341f385d5099e4402152c0850a4600441a6814d00f6149c20684cf09c60f9c1f482a50e060db41c583a51ff20f543178bc1206a09ac32e82a8874b149c03d80850022148c20684cf09c60f9c1f482a506da0e2c1a6814d1cd23f3c38184dd07a218ac5e083e319d20e9400e44dda1d206ba152c70d0baa4402008c0850022251429390db06da39a424484b6802302144a280110c020122008c52700f602142918011128a2554386836d07160d1c15243a799b20cac62e42a58a4639a420684dd099e0fa41528ce9003a0454237894d074e19747624955964a198c2818627081a13745fa894c928b004404285271289253626e84cf08e12516291817d0e060db41c5894d12aa17e430086291cd2251459681ae92ab103426e84cf07ce0fa41ea83cf21b218bc08a90f0929b148c1b68e690e06253420683d107ce18ac61c494d8c5218042fc83e3074625164a2865d144d25162ac845116210f46291862f081a16541e884dd099e0f9c877846c80233c9c04280110c4e148c20683e70c56436c1a38703200e17842be8b2d04d20aa2321d0d310a1157e2af852e85773e1c3f941f98a1240ca0ecc31b06220aa2024c1b30c4a0ed2008cf270a460534042807b0a4e076400886290c0217e40ee8b2d033201241a3870306da39a47cd81b304ce0aac63a86b50c8603141f4850509cd0126386907b220213342ac8fd908a23142008cf2703b2148c0a6808500f6149c206862f09ba133c1f383e90b36165c85b855922021c345f9834706da39a45c38ff9002207b46f28c51076a06a432682bb039a012408281f912aa2ea44c490fd02ae1d643b087f5108e14bc401848b8a122a320fccbf3130637040028de91d5e07e44a641d992ca07621d0cdc10916242a0eccf270a46021403d840d0c5e133c1f38b77068e1c0c1b680a50742168c0ec857712aa40dc4a243a1814a18bc734902320560edc1d982991b82242c1d081c11b9236fc6d3892d1b590e867028e7d1bc20e847474b7780f6149c880870c962309ac66545458d8a1512584c34d041231dc10640858816021256ec35b0a6d1fee3fd8ba1218e2c2483c8b108ff713bc2788adc84d3099c0d840858a4e02140ba41679882394a063c34516ed028e00c826902262aea042cf270196028c04281af0ff60772050c26703650216293807b014618ac592870d068e031c79380850142082c0ce8166814302840ce8e6b1ec10216293807b014618ac592870d068e032c79390dd0b36165c04281b28ff706640b3ce571ce90216291816502ce032c0a6826705b602140e683b505520a9c2178683204a1fea57dcb0120f22bea860c4a5122d3fae2198e709d0b09ac742497592ea442455a4975930e41e44ba495b8d6e17824a6c95b20f225325cec14d1739207e1a0881e9d1b17545924d599ab207040e28cfa8877034415340a39e8e028c86d8703071610ec06580c7069a37947468f81933206ba746c62b0416067c66685a29bcb433c0504dc78a1214ba6dcc08917bb0cdc0ac4ba997ba43425d0cba120f22ea256cc57d0bc12ad64c7840f130d26264c48ad9094a2ad256cc0911b4a37ac6f285c707822b724c4c4a515b125564aa90c30942211449789890e56208a4a2c005128a43040fa81f31bd536de2a68fea97bb107420b84a117b925160db81b91b6d1c6e4a290c512850ea67b683a90e3615fc156448b891607040e18dc6891736e40e28e8c81473c9c21d852702fa05d41a38703070a439c05181650196141424585971e8206ca245c165019618bc0ee81b30336099c16d85e10d6e122a7a0c26705b607347a082a89b8343dc6e080dd1bd1076629384b90c5e3e04883826713063a046e08ea11bd23abc0e081d893072fcc29384b921ee260c4929109881e41e44bb50078af2401c2f040a3a19e028a883c5a3220b15cc2bb82a8a1ef038406f8da6930725d44c18981130e13cc83c47ef8a121fba022c0450559376679b86bc8877439c2cd85271bb210ea86fc36906d606ca6ecc2f703ba1b146ec443b8a4e01ec873859b0c5e101420483b308761c3487b8dd895bf13c427684eb15bd10ee2dc80070332077417b90df0e1a01141a786c90d8610ec1575103a0f22a52880c34f20f61b5a0ecc3f503b13bc621d8ef08adb14242b64feb834a3faa3fdc7fb0ab110ee134843aa1ef17441d850e78a4e43740ba404780320114023850508760a9a86ec0cb035d41563fd8d1088770c9c135843a9fd72aec7f582aca07b01ec293870c99db06e41cd44e586ce0d7c523407b8a4e17f437e807b19da439c86e84e500d64152272c5fd0dfa41542fe8521081a0fa41f384e5099e137437a859b207a18bc61c900b21ed2dbe08a819916de)))) (q (q (ReplayFast.packedGroup 6 0x1eb43e480e1084534460e481cd03961adc35a8c23182615642c0869d185d342e35a86b3196933166628c2e99d30eec60d4cc58d36307c35a86b30d1e30cc65ac4870d0d19a6693869b1a310a7e35a86b1053e19a2658c38b1fa5329e68e8c8f877a34f22bbc57718eb1adc6884c5d8d6e138c19684d909a2191c6954c4588be199a610c6b10d6614f43844be18d6a1acc344446388c6199a5b7cd0f0d2e36821dfc3bf1a320eec69b43bf877e0f1468a4b158d2a1a846854b0f80d6292257dc6970d2a33da577c6b70d6a160c2ac47398e72109e34e8d8683470fbc2b381a3084d1cfe1a5873e95a7426c12f4aa3882a170402245a786b613bc2d3498d8bce14da4b2c3430b86011240dc2e51f1100b61fa802d1036178a4adc2e313dd190e284864320652536285852f1f0a1ff24a2c945130a103c4c64945883a105c5ef481194d6281c04b89b8901b29d4541849f14bd1fee3fd81c1037239023fdcdb5036e36ea2afc5090abd1f1620d841f13011d0e1a586d08e7f1c1436946c989fe12a477c45f9869a064c61045a786721d0c2b687f50ffe3bdc396854d99ca1a4c1c0446190623392135c26b15521cfa21cc4a50a6110de85c87a2886313c4483440986ce3bea202c6f90bdd0f46283849b0a590e9e19e8156874b0d942b6432989f635da15dc3771e9d031e19b80c684e309c421c42a58c0e33120ecc329000e16e418b820c83330d9c2d3407f86723fea024c3611f99011e1a68ee4808b13bc23040118022149c023819900fe027c04e804501ca05dc1b984dc808b0044293804700fe03940cc8527008e011403d8177129a343438682fd1d1a43a4024419980220664060804503b20dcc1658e6883b3149c023807b0e1a00440cc80c10a460764314862b12890766023852700f61c341a780110332030403f82a50c4e1b0c2e881d9007a00fc157831b04d60e9c0d942a5902206ca14ac33718e906662938177008f0e2c022c045008e18a43008f80808f004402280470a4e01ec38183a501ca01fa023c07b0a4e011c386407fa1da03aa023c011008a011c03f862b03320394666419980221f14023407f808e004402289990f89011e0088045069a2c440758fcf070a027c04e807f0c5e059c02389550332166c493865d07a206ca0ccc0451f9e06ba0b3c5731a3d01fe1a685b90402001c86a404580fe1c0c008852721da01fc381834f0d62011430080110a4e03ac0bb8e6502bf2e740d9407f808a102c03f40bd86ae203203fc045002203ac03f862903ba0664596807b0a4e1c343008e65068e0e1484885f88143142415d852c80ff2594022c0450022149c03f81770a460304075840d03b20f9c83d8b5280ff40f4022c07f0c56004402280c30e060d1c1c281af01422cb44ad40a18b72001c0d781b3165a099c55185e080ff0044317804500fe166c3e240858936274203fc0110c5e01141da8409080a02f406180ab02d61c0c1a380a100f6149c0728003035e165c023807f03323db400e8437010a141482a8538810b10dc0898e7108e6048409d864d010a1514284815f161e43e43d78803109a211439589c1104637fc585415f8a122b940af882b0eca43e43ab87af21f6282404b84a517c1021657287fb20d62bec04281670fea2c5429641678eb21ebc1524085a2062a6a03fc2a9054e16fc03f85051db101fe87a8ca6808b02142dc80070c5600441c280eb162238f44128703068e02840b383e3008a01fc65a4167962238f44128013076a0a544c590cf02cd0216008838501d62c4471e88250e060d1c050862f0862166c2cb804721e602141da445b95a641e4577443386861af2218c62f20560a5486780a71b6e109600d8118852b11b42378cb5052e054462e40a1802201ec29380a1084a16e4003854d086218ac0ee8199165a16e400380bd068e1c0c86f8ff91882007421981131ce20aac24483b5052a116c35b90d888631c347e98ff90d9214e4218907c8a9b00443e280a0884b01ec2938c45002218bc05080bd0a4e0d1c212859b0b2e12e425b842f008e408c738801d1ec22dba212c347002218bc05080bd0a4e0f547fc85a30146153408a801c854b208c58940a1802201ec2938e3d01d6028431583d5201e408c7fc8c45131639c41a383e921e609ac65841d982ee148c206816787d2029a050c0110c5e03ac5888e3d00f6149c7fc81d9165a07740cc80a10e1a0d3c361907d04d631440bb82ab090e1d547ec40a18b72001c1a38385052a01fc0b3801c80ff01fc83f80a1065d076600885271ff218bc075882500f61094647870d069e1b0c0518e3b03b22d4c1338177054a050c6b04c8f8022149c7fc80eb068e0e140518c8e99b30d040ac4cb18a360a94762866516a5323e0d782691ec20322645cc992091031e1a080c698ef0ce46454b158a6214242078b1498eb376c0ac43a5874a17543174c5d80fe0cba58bc5090a16141c58b4c458e1a2c947fc401180223d1a61cc57f07612fd6790904897831ebc24283231ddd2ea61ac8fac9743086c1084b77815a323a5b4cb971ae62b0214ac65d052a2a8c2ac40d781ae034c06d8da4874b0e943864b1189b2138c20643a58c52209431583a516d244024c4c0e101be368a4c1d0e30a5d01162bd86c50762401c02245f9970e289a2a2c4a514c511564c583b487a33d041da813b054b) (ReplayFast.packedGroup 6 0x1ac419381d30ae644145a38d9d0ca62cc274fc1b5005a33ac0dc904d186d3a7621784a908d901f6106820900fa3d8a74ac37104ce1f4c644815103b23d8400e4e8f86460c541534e7d93c60bac4ef4e758afa35ba6f7c2190005050600c81409bcf37bc73a8de907de379a73ac3f307ea3a826f7ceaf1bde0fc4754430386060e02738c337103539ae33a90329caf1f543de4e53817e0ddc7a646eb8a2e1baa720c33708ad38162928de09bb70da46ed4df98a1225026f9c41f131b0d944c64deb86de3c12466c5091199379641b8dfa9bc31be44f24ddb85e21cf26e8c6510865372633a894c9b830e2c0ee4dbf8a1241d26ddc02d19a6331c2208ce28e4b1c9435f4db7805a07d40024d838656360a6dac02d040d36b605f862488c7118c15345b5868e16d26d3c3610a6d36966d28da71dc21a4c74a4da78d1e1a7474f4da59d3a3ba434b8ede9b470b744cc4d83805a08226bbc3670141359e0828d1f81120552688c02d06560c641044945817e05f23e2c945082a1f1265ac37d02ed2fc61bc8bf099633e4c1c04c9f80f6325a643d0eb0fe91cee178873a98cf327c1c64c5d89ee19547894c5386a217543684c3d8b1a1aaa226cf8f1e521132619c50317eb1c0c2ea905e97e317fc1164bdf8baa253a5a4c7030da92c56781909695df0d6c57745b585e216d24a3c347128d2bee2fe863095df0ccc825904e8583098c170867905812b662a4892693073c5c0ab494784ce0bc4155492d86ca0282466c4170a5d20de7c285289033140428b86f70a7d1f2e20c8dea8f93144c29f47ad83ea03ea39fc51d09cd1cee1a38dde8e73142c1af89828c8f099c1a690088c6f2fd441146158b0635ca308c18103061e122e4c4fd0f3606422c1c08f1be515de21f87cc8abb14f4752445786b60e02213c3450eb23bdc67c848487af0fc41f78466879719340828c84875b19342dc80891ac90e7e1e48561004e3eac22b80d8858f0b1c3a742d78b5616bc116401b85ae029400d81ef023210f446640d9809603641e4805c870f158c2c9418d8686170c27786be813307cc01583f3031a3e8c04c405b87e2016a196c62f04162df214fc5ab0c150a6e019839e84bb140439f41a59a1e1a846bf41098d3a33a46b1407995f62c546b34075868a3c640c8406d8a7a32c2016caef18ea156c0368577005a32d403c80751a3a009c1f78fab01c2187c7c8407580da00b465a807900ea1eb43d8873b038a0e1a03acc750b0215dc3e4810903620b342e48d2a80db01b435a86b7034a360c2ac85811b0e00b469080270aee35c465a8079021206bc403821300ea320c07086210096017439a878104ba1a3c1be80010536109a0d2c06d0aee35c40168cb502120cac19085e50c2a06bc03a862f045a0384061894680eb15dc01686b5038a0eb46b8402d8aee00b40d2807500da309a03ac29f0d6a01d4196869b1b0e0eb63e5903515b10cb635b84e3065a13642688d5b1ac615f434786471acd0a7e01c810907bd06960168d1e80db15f463a402d80f2042401681a500720a7c68e806d01ce31fc074892d18ad0a7e01c8109053e0f7c35a86b70ab21604334429f807204241ef8c750b0201e4084829f1b2a201c643892d1f72318a14fcc750b02137c268846d196a0fbc30d85b9053e18bc6888d5e853f01e408484e309b2134426f8807053e110463d892d1f7218da14fc109035e18045f841a58d6e1ad461185590b023312016ccb5005a305c1f78c230c2217942dc81090c5e2d246ac901f053e1ce4619402d996a18442f285b900f2042401c8d770aba18bc1d683ef005a2f7c1eb83cb1ba2069462985810d36318a1e5c5e506560c841e543ad8c2217941958321075a37441e5c22d035d0eb62dc832b0632083462583f303ee2e220d2c1a50b9231720d2c039021206940f784d909a21adc271832d0c8e157465a83ef0b0620647b588371f2a319c018869507960eb461e4d77996a18442dc8d1d07de34742f2807909a2137c3178bdf07ae355c63a85811af211b4688c44117e133a634d86a11a0d32d62bb8d3d196a15dc69e86b709c60cb426c84d10b02191c14f8d4d0d2e33ca56cc6b70d622b6265acd49191f1a3c34d8d4d1a1634da3e5c6b70d623c8a307c36509de15b203ac58100e9150635a86b3059a1a221e5c68f1ac601d608486b50d6201d46fc866680f30edc1e5807902123fa21e5c5410aee0f2c5778d1c879715041e58aef0d6a1acc68c85c9196a34aa2e4c6970d1e33bc14f8d268b0716a430785c880f3150460b858309b2134435b84e3065a191c61985771846306c1db8079078a307c22f87398d1e30ba2a0c54107760f0c1db81091fd2306a2a0c1090aee323c61183b71fd109de0d8909d076904260e581cd02122bbc13b8541191e308a2a0c3c319d109de60b8d1d07923452084cc750b0204240e481cd1a7a33cc34e8d48821304242c08c74821334440e685410e722bbc63a855b036a038430f8109084601841f78ff304ee3472084c1090f951eb60138f948e7335dc2a08d11039231d42be8cff0e7203843d64d77839a347e35b86b51a3d150668881c9039a1adc35a8aef0a8235dc68fcd1f1ae135de0e681c91a222bbc2a086b70d6a109c68fc57d0ab1109e2138cfe8a83187c2a087c999de347434e8d268f5b203c7f981c68a83150401383ef1f56)) (q (ReplayFast.packedGroup 6 0x2de02b8059006200b402a80b7180a0a8c07140b78c420f2407080b681c7188402c802d01be02dc1e48cc480b300b4071805919b5038e0fa81f318b502de196881512a1015663a857f00a9015e01886b70d6215ec2f04031805a0cac18c82070026360a000c02f005a1ad4000803119ae34f468e805703de02dc61183bd01c206e41cd804b009a31fc65b840b059606cc6ba9035018618644c240b786560c640168863040d015e01780311a3a34f400781bd005e00c4000800f01c601b40168cd70372308c0da904d19363474195832109a2137c6ab846f08862dec12381f3045e015c62b8ba50c4e02dc11640e3805e00c468e8001001e1adc358806d0bc200bc6ab802d19ae15bc01984d10d62137c2bc908b1af2400c3d8872317ce063a02bcd570d6e134435884df0bb62d548458d7908822f92018c001001e00c402b8d4501c61adc3588c8f1a9215e42f040e3805a00140dd8d1500660cac18c81ef040e1d347b4880b09620f0c12c8c1a80af189c35b86b10bb215e402acd490d1e0ee2018c001001e00b419583190d6200c402a80570c4e05e426c84df006a0ed40e787ab088e0f7c24940b7806a038a02bc3bb005a015c66f81bb04b2069202bc02d00ae1eac673869500da334a02bc5870776188435b86b10376016c1c3880b1ed203ec0f785e10af2015c6eb8b1080af1584019805680ab003c000803107761584310802d0d6e0cac18c86b100aa081c2f085530af2189c05b8027038a06942c384b108ba202c621805780ae318a0d2c02d19be016c62f40b7816e30aa02ac00f000200c41dd86b500aa02dc6158147198902de0168c0f037600cc2b086b70d6212c44058f3d1ed20a6c07d818f03de17842bc8655185d0156007800100620eec2b08621005a009c07081c500aa02dc3138cdf0962202c4078f3d1fe631d480d805d0af236ec0268fe7195d02de1dd898501ca0eec3588be9005a31c41cf83d715b501560e280e1001e0eec31085b905ba1adc35886b3016e2d144c28be917d6015430581a917a20e2c1b08bdb00ea2b6a02ac4e309b2015205bc0e1038a0eec313847d09c6136463a840d0af2365405b80d1194100c663a857900da19a2000c02f001e00b419583190d621acc1048001198e3474690817f0ad207d40dd803116fe2e045bc88c1163e16ec0e78c170a820094695874d0b1219cc1ee40319a3a01b41df4001805e00b40d2802f000200b4195831904120a84018858907320ee41f78b7903ea11262a08ce6877315046a6439987760efc6858d4c8543003c016832b063208240178cd71a7a07d41f78b79037b0ee40368d56806300b41958319041200c41dd83c3000a306c0dd81bd07ea313c12cc03500e3073c03841bd9b6e073c59040318c3a159c01681bd000a0fbc5bc81f7188600c40e28245181e03a44c04031805a1ac42c98b35101600c479e8c8d07320a8421e85de837b18742b3803303ea38b2000c02d0d62350466d8d710c4200cc2b781bb077606f4000883d10163cf47b4829b031e10f413a85de800316242a08000837b00b40d2c6b70d6a16142ac40579e7a3da414d8655031d00be007802d0d6e0cac35a831903a215042ac85a504b23fbc2ba8629041200bc0d78057034a06f46c3800100da1a446ad41bd805a06f46718ce700da1a4466941bd83ea2c7c5bc81b907de0fd460d8ff1189d06966958d2700da1a4468c4057805a069468a8cc71a4207d40de8ff100ae0fcc62541bd805a331c68a84e309b2305c0dc80e1208e24fa0d2c6b50d6e15642ad8541034a35046a48d4d0c723514016800502fe0e3c2d4858b0e2e204c3b685e30f5a313c0dc8ff1183506961de83b9034a411461341a587de015c0368c1e80af00b426884df209a3fc423a805703ea01660fb8c4280af00b41938319055e1ac455b8b8317163ed45b3402f801e07442d286291621003e0168ceb005e003c0dd8d7e801f00bc74f8cab036a01646d0800f005a33ac271831909b2134419384df1fde36741578287034a34cc23a8449177a1a446b685a5035e411c7f0805712dd00be00781bd1ada00bc2318d7f0aea018a231c02f00b236843478d9d054715fc63a402f854630dc017802d19d634cc0de8d6d1aa603842318d7f204632fc026839b03ea36440de8d6d001e15c40314463854630dc6a980e1005e00b46758d33006606f46b680591b421624310883d101e0ed47f9848900ba013465f42a3805e34cc6a9802d19d6016c4318c6a805f34cc0178d7f0776354a017cd33005e30dc1de8d52805f34cc007802d19d60c64268832709be076c8268fef19560abc6ce8475005d06f602c8da10d2a35fc35b86b50ab215cc3488d9c834b1adc35a85750ab101662a0800f801e343c02c8be11b421a4c34c8d9d08c635b202cc6b50d6635fc3448b6e801f0ed40078d7f034a2dbc2438d6c801f31d4687802d19d6016461b81bd004a0c8419385730aea3674699800f0ee63dac1518d6d0d9a3f9c16d40599a1e3aa43f88ec5005a33ac0db831909a21ac419384df08c63674154805903a6413459b84751f65118e01686b506321ac419384629d8b00b467586b50d6209d41418f651b39118e2b984631ec91fc675487f116de35fa754cc751d52074c2b881af1dd61692754cea91ada35fc1e28d529d5331d46b681a5005a33ac68781b70632) (q (ReplayFast.packedGroup 6 0x1642dc80071e0e00f41354059868e0c9c01680590552360c2bc8c7480b31adc35a85590d6e0c9c1a3802d05521ac41b5838d01f21c1c5aa82a7020a1934332828100b20a1a07cc283014a0d1c35886b306d60e343848347064e00b4153810505521ad435880f9006e045433391050af235640ee829a81f30dac1a38283064e00b415382a90d6a1364358829d022603e40ba866702d244142bc822b0c5d0a7663a8347064e00b415382a90cca046214dc05916522c8c0668a9c85070dac1a3838d02e20a0a143c9a5190a2822141c4e309b21ac435990470e110a068798f61084909de1338e950d6a00b46c181470551097e09582e10cf20d7c77f4259893217ca08ec11d02c1080e27d808f052907c635684f50f2907161cb84f3089d06fe827882b0f39017602e86ee837b141c02d41bb8cfe15620dcc0891e29068e2858b768313078c0c4418f83c63d340c4cf1d1cea081a0bfc5170dfe0dbc3774179866e260c720410988e211ac23640ed8eb23bdc68b8f0d0d79038e37b834f0da5036628b85010dde017437840b78ca60bac230409b89ee043c22640998c06156203cc2cb035501c60ff8203065d017625f8f3e80b713ac2964057909a21443ac876902c6015668b809b090900ce28590e30a5500c629083e70c061032017c68b1e961a1a013c041182a0ec42bf86d6804b0d1c633401389de14242b6852d06023762007c4ef0a121c92000c00f0002004c0128027076a0c9c1908fe704ee121c16d81b30b1a00bc63a80310af600b419584d109be077411680c3203a11d429e8ff8806300b419583210b0a0774116803b018601ba017cc750af2009c3178c20804f0c9c1da848706423f9c16d81b30c023082012c01300021adc01280791ffe009a012c02f00260004016803119a633dc68c81bf18ea00943e3880b0962357c2058d3718f6188406d8423004e0fbc2bc8d5a804b00b4669803319ee06fc2b18f6901f6063c012857903ea356a018c013000200b401886a1198500c601780130002003c35b86b3006233bc0dd805500b6015c30686170c16340a02bccef00ba01c468180570f52311a038ccef005a0cac18c862719e633fc10481f507de2de202bc1bb00ad01760dd86b70d66182c5d38d030436161c3d48c731bae311a02dc1bb19e6188402d8c4700ae102c3008c7301b603a44c240579a062c442c38dd680ab163401684e309b2304c0ee81af19e618840708b45208e250a018c6a1002500be0008013005e1934013402f805e0f1463a8d490afe0efa017cd6305460efa013c10919d233da012ccf70506358a010c021004a2d9c2e08b6a804b171c2e18bc280432f145b685c5179d004e0098001001e00b435b832b0d6a0c643588025005e3d940138c210c560824851803100420154015901500ae001467982831a91015e02b805d077a01b667782831a4d01763588b47163e194c0fa8d8680af00b46638cdb077a0fbc5a14055805a0cac18c820916622c7402e83bd00aa07d48158cc680ab40ac6904021806200b46098c0f00da00846174031805a00c460981b7181d00c601681b90382330a013c6b10d6a003c000802f1eca00b4195831909a21acc26f8c750aea15c42368209004e165c385870902e2046c052802b00b227da013c6b10d6a00bc7b28c750aea15c42d2862909c618340d78455018600c40168cc3181e334c0028cc719b6070407083c70e36009c0d140318062015c02a8c2f1a4e0ef46a4405799ee33bc1e08c1280ab06dc14189de806300b419583190412137c268846d00621fec6ad8cff1a420ebc6c340318d6207d45b28b1f17ce06dc683402f86320c9c8828c74805700b40158cc319c60a14646402b994a0a0c1438c90804b004c27184d903a606bc03990470b49004e000802d06320c9c009802500560a9c431802d19ae0cac18c8c57040e07cc4fb402b804a004c0168cd719f606dc01b802d19ae05fc19584e300de039c0748c7f010e315c69e809900ee007401581f31ae203b407c8189196e1db40278715071e20b468e4025802600b466b8cfb036e0a0c1408d79193600dc03780e701d231fc62b8d3d013231d42bc8d70802700b466b8cfb036e0c641938c2303ba00941548d7905062cc4653802d19ae00c458e81f503e6004a012c02d03ba308c66b8cfb036e34f407080251286138c26c8c75035e15e48238d710c3e2d12012c3c7077a355c0128d1c8027315c0098d70804b1ad4358857f188900060008025007601c2012c001005e003c016805700aa01b40128cd703ea35c2036c02d181e07d46134025801e00bc000805700aa017431080b7005a07141e480e102f2336c0f880e3130a03941e48b45005a336c012856305ba003c35b86b31622320c30580d9071601b40d4873317b6356c5e88f690d2a42140c740e3876a136426f80e30c5d05e60fa802d18ea15fc671868f089101766db8d4080ab017402a805d0062015c0bc86b70d6a15642bf8cc4834b14f424941798c42136426f83c916fa18bc1da80e38c0206cc03682cd0596124a02ec0b700ae00b466b8d3d1ae2308c30f856901c206e40128fa90ee21dcc3c08ff304be0df402080310756017414e8c7e80bb00b466b802503720384025805d078e0ed46ab84a91fa502de02b803100b202dc69e8d711846315c30f83f301c22e244a988150c5d) (ReplayFast.packedGroup 6 0x143c12c888301c6227c27a856e81c7143c0a583930af611fc3ee80e309ee21ba2bdc6710cea228c37b87a48aeb194427a844a8adf0e3c1c983910d5a194470b87e481c70e441c981f1113e14043a4838f097a112c357864d0caa228c071887e8ad30d1c7de45678a4233722b1c1970b2e07722b0cfeb1ac10a461488e7c875f3bcc42483ae8a97138c2a4cf39070d151e27c88cc897b0e441c98794897712f425d867508fd01161a280448a830b941708a248a77140436b451786b60ce42d384ef07021a6434f8e2503f1138e27688cc89b30e2c00d44d78ae2168a267c267183912fe20f90708397072c7f4448f891e1b4a0f9c56b03e62b4a258ca3713f208c4507447d818205f203dc07b0a95112618f84db0de1111e2e0807488870df486d43bb89fe12bc29f43b1869a3d2a198ce2508110c6621784a909250b561bb83c08573065c4a7427785aa0b441974077809e01dc38e40518d860142081c26d0205095e277865310621e9a0c7c51709fe168c2cf84af0df614fa0a9c0ef057204ca016c14f20020762015c37103c600ac7a6827708fa179423681a9005a0764197834902a605b40c789f3134627c44f189df13da071e1ad85092131063e624815386e2078c23e802b005a076419783311e9a09dc23681a902a6063c57a8a8f15e2194c175829306b6402c57b418f86e2078c23e802b005a076419783311e9a09dc2f2846d03520d64805818f038e2ce445d88bd153e14443708ca30b4213f442887571076055c3b484e101de08440278056838f0d6432982eb212e0a4c3ce8fc11559063e59b8b59196604c20a9c37103c611f4015802d03b20cbc1a48f4d04ee11b40d48af3167e2cbc5508fd120162d02016c3711e9a1804044846d035200b20a3c41515b900b64f8802d13de17044f3402d88ce268a015cd110d6e0dc435a85590ae20c640c7802b01d23562015c37106321ad40c78f4d1a22051c2dc827708da06a4016802a80db03143a5402b81121364036802b022e05a457a8467151d00b618c83710d6a063c0448d110d6e3d342ac857b0ae2051c2dc86b304ee11f42f2846d035200b403683330056041408b82db0ce2054c5ac84671559054e1ac85110dc621343ac8ef702a62a941d88aaa80db2cdc2338a9e805b1acc0f78213005a2ce459b8a9f1f762cba016c02d019e01b407482570efe1e0c7b48ff301f6110c2238449000a0eec0e3447d86e20c4c136826f2002063a236c37103c61ac41a8846d2002053c7f2446d86a21ac41b881e303b23ddc0c74277869a09da235c2eb07851136087817881930dc40644071805a01c212cc35f04b101b6036844c88c714247354461821e317222ec14d1a11047e27f811e81af1bd406b445586923cb2040c3790101113e27f8e9c822f00f408b444d805a331a224c02d181d111e0168cd6888700b46614441805a33aa212c3710e9d108e1bc86ec87df289c4aa43df86662f2a0b3c57102cd0a3e016828e87bb0d443a043d786ea36021e4c51d03761bba1e3c51d078b0d2c1b786f900ba37821e1ccb10a59036637b80d887831ac485243bf98ee1e7a1dec379065d0ee60728206876313e485343af900a0842186c67706190e7e044839b89f60a521ccc35117bd0e1e19e83ea865b163c10c432b866e13ec0ab432788163022140c64d05010c961e582a686431bec2a542a38a2e419a150c33918021af214ec4ef05370ce41758b150f4d0a5e79b83d0852739341c0425982560962143c7571045016e250805a823312a408c428389de14b2140c1050d9109ae28486e084471c048204219870220d435442178a160d0c551418b90921e4c10b86e0827f129483c411f895e410208cc4ff0f9103e6342875281bb0b7c85640d78b96035c37884cb09ae3cfc18a85b681af0c4418e8f3f099e16da040c5ff0de5016606b89891b5603746e9401b868e006c02c832503b20864153405980b20dac0f18f07010204641b583470036020410282ad03c62e1c2bc80f91b32032c0728f4681f3020400d836b068e0e3407c811f040a32ea08fc36b00b21f4c7838549036103e6040836b00b23c1c0f180f902333bb40cf803f04d503e600d8081040a0ab42bc864d0b7203e4044836b00b21f4c1a3838d06fa176416b80ab01ca0464041816f0dfe047c6b287eb1356351c4de411f93ae29146a38a8c823304640b786ff120e35944cf897d1a8e24f208cc99b1aca24c207cc08101120dac0f18347170e0164644838d0e061c1c4ab85fb01063f3c2a380e516a62c244cd89310c9a16e46b2408180b21f4c0f18f150361006e0f18059068e0dac00d8c6903b20cba00dc36b03c6006c776834700b20a4c10c832e803700f402c836b1912078c2a383470b7216ac0038b87003615ec2ac401b80b216e400387d3036202040f1836b068e03e406885710ab601642dc80071e0e0a5c3e98b87040a00f464481ef071a09d41be8213036a2664074806f02320edc111816f0a761bfc74e8689027e047c0c5801b0ee21e0412b82830502380406d8e7a85031a5c1408ea685073a8c06d8e0885033bf434a8e2e844703e42b8836b133203a401e806f00b216e400387d3191205d4111874a8103078c1b5834701f215c42eb80590b72001c3e9803d1912151c1c686270a7a04640d8899901d2418c0ba80810e12149422940f986d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a22c1c4131c2a23aa227c401089e38544808869115a14661c783910c2913d668b84fd1e69126638285f3113d07c603f80e310ce21640f886890b5221aa227c585115e13ec47b42879dee1d6468b82811005088e251888e837f206c125838105ba0bac11f889f110621dc43f887b06a23a5203fc07f111902ce27e869480ff01fc44d81bf0df602cc11181191032038c44784f50bb5088e07183b4837f02cc03f828709fe12640df8223120506fe24c8287016601fc071835b0a32160c47588b70cd217fc47f842f089e2c9446b8513066606fa227c6c3089e20b436446698b061264143807f02321b5447f8aef11ad160e24c828709fe02cc111451989320a1c27f80b30a3214fc380858288cb025c23245ff893a19a224cc4991146227c2ff851110e117fe27c88710d5e0e4c1c8814b0f2e214442287a30b2715343fe458381c601fc475816d115a160c434428789320a1c44780e309eb128c4444287911e164c451807f10e20a1c44f44b588262162059c0b3114621bc33984f51d5614f42ff80e3096a21dc27d838f0722025c411875d0f7e0ffc2dc8bb289eb14f42ff849501c60e4c4448893113e21bc2c186ad09f2052442b816d10e2143c27a84bd0f4a1f7434cc67108fd13d61ac84f48b07104c2c144f59106143c09584f48ce701fc44d45ff80fe226c254888f0a2602cc24a85931146227c37d90651d5621ec11888768bb7164c44f449982da176a059c0b30932176e42b85db0b0621ba2edc0e308262222059c0b30bb613ec27988aa8bb702cc288814b0d5e0e4c1c887cd097a1e743e8884d0ffa12541c78393111e21bc22586931c8102ce24a867280ff02cc2ff84f30d32176c0ad807e8d331254447867389521a622ffc0b30d5e0e441c985db0a22052c3e687b9097a21342ff905a8af70fdc72b844a863f0e3c1c8857a8167038c4448411114621bc2ed815b00fe19cc28786b30b52227c4498501063e1bdc24380b308061baa339c5db02b601fc29e886f0d6e176c27d815b00fe12540a580e3071e0e4c1c88d510f2a1f3c3d987bf04960fdc11f861d079a19ca2edc5db10dd1a26208841910c9176e43886b70bb516a61c783910b51176e0b6885680ff01fc446886f0c1a038c44f88190d12176c35788ef0822163c1c78d13204234ea344c51111450c7e18f831701b1176e27d814b07260e443cb87cd10a21ee42ff905b1145161e1bc80d880ff038c2ed85850672038c1c7839100fe229c4548b330b8210443cd407f86b2052c071807f0b821a242c388f88d1308fc12580e300fe170446188cb20160954433407f8496052c1c9839100fe144412a823f0ce61a2443388f90d9b232c80588c28d130e3c1c884110b9119ce464886511de402c46045db871e0e4445888b3114a10442d4449982da21c2071c0e310e205b424c457b867213e42ed44998ce61264071857b10b622e428090410d12038c3808255116d15ee42b85190ce61b34280853f0e0215ea366c499113d1ade20c85828ce712643448495095a12bc43786730d330d6c33488928ce7038c1c9889f1146223c438837b01b20d3c43f809b8caa026a334c3930a1a19d47878efa8933126425784950d9a1a222bdc57b0d11176e2e0879b1665126643788570cd2126408c86990bb519a634488570d32038c43888a3029a1acc44784e10ca242344238c7910fe21dc396823d1ce219a224cc67310de1a2435b84990d9b164c44746b790ae146434c84ff0a7e176e451888d0df6176c44d46998d120ecc437889309fa0d6c0a486ad07260e442868795109a3bea34ac35b067205e414082928d1f13f41c783930ca2112a344c88702de19ce07188708bb70e3c1c884190b5116260a4858883e32184200886c81c707c407188190bb5160e1c78391197213ec2c145db9146176c446466990f61f4c44142878a221abc0a58393072221bc44d84fb1d561f3414388768bb70ecc28883670d5e052c1c9839110de13ec3ca884d0bb517fe1c783910c2618641fb45db9df6224a2c4c393072213ec04784648adf208c46244f582960e4c1c884c90ed60582222c339212d07c62b7889f03e20df4222888f09ea143c4498589023d13d644f856f03e216142ed44458d5a052c1c9839109ea11143e6883b09c111161ac85110a1e228c44990cb05ca220c07c8cfd10f608fc44d41f18bfe221c0b8885710de07c428785b683e30d1427a86ad02960e4c1c881f10f9a1d943ab883b16ee345c834848510f6111443b80890d8216e479745ff8bfe223a333c6ff114517fe08f88870be71c1c0b8886f1136178e42b8f7d111912664498499111d176e19c86ad02960e4c1c887cd0f3a20ec84b869f19c903560a58393072213243b5876102c603540ac45878a22161a2ddc5c1032115be2b785b78766224a2d4c5c10b91164e1c783930ca213d47d884e08b13221c28980e3085e164c45186fb113616241258877047e402c43d4593913e221c19c86d910561c2c3ce9097103604c416e82ef110621fc439859b035221ec11e823110ae21dc03589988b13095442b45878d5a0e4c1c8879700fe214430986e08adf227c2b7858589fa21ba2bdc255113512ee25d87e1081115be0a5850f0d5a0e4c1c887950f2e1e7c3ee884508fe19c433a88a302fe221c2a6c33906b21532071c14b092a12b42578893111e) (ReplayFast.packedGroup 6 0x17c1e7807f01c60f141bd84990d0a21bc23284f10ce20c1405b833711b623541728355193e252c10c861b11e90c1603f889e837f01fc437846509e205241c983910992150a03fc3cf078a405c44d84bb079e01fc12a849d10cd01fe183807f10de1194278838f0722105429887f50eb21eec41183f70b72223c25d81bf10de11942788503164a1b5c1a8856f117e141c1758304860f0fe42bd407f89761194437807f111a105429887ff0e5a39c427941bf90de11942788393089e14b41c881490a860c1c3ff872d06161ae41e786b3078a405c22581bf1135112e1e783c5202e1934437846509e20e4c1c7844f0a5a1fd43a4844b0fe61f6c07188e311ce197c32c83f90132238460483b30ce23e34472444f879e0f1407184650a0e113c472901711ce0fe41d988e0889f113c232850709ea13ce279889289eb21bc19b864d079e0f14232881b05ca1e843d187270f821a9c29886710a9e302437a83cf08ca180c7cb88f1082a23f2279c883078a038c02f847d88fa1892227c86f08ca19341e283cf0a4a13c41c78393087a1a2422587d90e921cb43fa8e71089e21fc4418d9b19c112f63ab87f31076121467c852e8977038c443444f88ca21bc25d86c711250fe6232838f0b1e106c1fc83cc878b0f14438422390de119427884170a31038e071889f078a16dc43784f310e205ac2f140e3879e113c1e2846510de038c298888d10e205ac3fa88570f76088a071c3c5097a038c45944bd88ca12f420b8415202e1b3a25ec46502d63fdc433841f11e9113e2db88a309ee0f1415a852510e10f16437846509e20f1425e84c9089d12f625e84f689931ab444f44bd897a1ab427a44bd90de05241c8839308ca13c42858797108a132425e864d100613d61e2889e8993119428583c5020a13d444f44bd90de0f14375886f02920e441c9846509e2142c3cb8845078a1c5c2dc819111ee21bc0a4839107261194278850b0f2e21142dc8191097a1fd426487610e5a1bb41e288231052231c4808c310562237c73888e88e2f21bc23284f10a160e441c98149092a11cc25e87f50a5e1e5c42286ed078a1c5c0c888f7081e20a447689010bfa401238bc86f08ca13c4285839107260524264876102b212f43fa852f07e62232376c3c508ca142c2db886f09e205241c98391120a1ab41a284c90f2e12f43b088450fea05642978cf911f10f1638e86ed078a140c1e783c7110d0f3e2db88a2878b0f140ad85b700be1c5a1e2c4650a1621bc278805f09ee113c1e28d6b079e12e238ec15b00be32d227bc4f708c91c6e29082b48ddb21bc23284f10dda12ec227815b0b6e017c2598d6b0e2f05dc37c88a28ddb056c2db886f08ca13c402f8575089e05dc37688a28aeb15d423246ed8a060e3c37c86731a62117c6b54585892a1612375c345113d16de437846509e20e4c1c886af029214242a184a5111242043fa83d10b6d1b3e0b588688d9b0d2c56346b78ba21d0a34ac5030d9d15be437856f11e51a3e21790a889eb21bc0a48393072213d2344c86f0726026a339c34b0df21b4a334c3370256143c08e466786ea1a04379461589f6025c1ac82948bff098c1708f1e81af17dc06b45f388fa08a22edc685010116a634886bc8933148424c45898a3e420c0b44327864e08a22c2d06f1315160e252857b876622222bac49b112513de250888e89e7228c158889a8977126c25088fa896b19344a3449d847e092c36644998dde1bcc2fe871288cb017c44b431f882a0c7a227c3930722052c285854287f314c43da87f687b30ce440d43098922153a05cc0b9003901fe283838f072613ac02d807f060a1fd434983d8860b0e4c1c8852d06121fcc18383050f990a5e27782970f4d0f161c78393072234c4696854286130e4c1c883c306120c2c2a142b58a060f120f8c5210789038e02f88b5082a0ac445b407f87263e3479d81bc80bf01fc02f888681ab1bdc337405f81aa228c0b788710802227c02f88930d5a052c0bf867101c60e4c287888910de13f425e87dd093a11fa06ac86f01aa0fe4071816f056a21c40a484bb03e10fe602f8892856b127444441f18d5e0e4c1c8850d0cea1f7a02fc05f10ae05c406a405f911a017c25481f1111d088e1c78391011e13ec1fc41f1856a017c24a844f09e611943eb81f10d1e088a0f8c1f1115d119615a838f07221efc1fc808f10dd113e27980d500be12541c78393072220cc12e85b90c9a15ea15ac0e31112104c446422389ee035402f8495071e0e4c225864d04ba227a0f8c38f072615d202fc05f01ab01fc443405f911a144c06a817103e21264227886f093205c427d805f0a32215a02fc4fb029205c40b783930722017c436886b10d2216c35788331d5614442dc846510b9017e27d816f071e0e4c1c8808f07f21f0c3df876107d6017c2c188b90a2224120f8c17102de035444680e310de052427d85a903e2088c47688b1080220cc47785b90d5e14442c441f1871e0e4c1c8886b03e2216c41986af0a2216e415a422389f60e3c1c98391011e0fe43de87c30f7e1ed43b083eb070e017c0b788710a220e3c2c783cd0446199c44f86d510fd03560b8888d0a26038c34484b509f6215c20988eb0e0e0ac429f816f0a02104c45888ed11de2fb42888367068a035225ac4b5114d160e280853e889f038c22785831c2a)) (q (ReplayFast.packedGroup 6 0x27623efc3b300dd1f7609d8fbf04ed1f6619f833d15ad1f5e20a898c8fa3147483247cf85562d2c7cd47c9869a064c1798ccd1b660d345b844c186b60d54586405b8982016a3e3c4a114c9176e28e85da8f871a1419342d583c60b523dec5970c5d1ee621a83ee8f6b408440084728f67265c4c9898d12c51ec64af8987131a26123d6c14f1de90f6e1ed891a877b1acc0f183bc8087083410580431f7d083e0ce8ccd041d1eae3e28eb6880f142c20347a9883e105c53545418f4615043d4462d8bfa332433f903507de165c31647a985d6288a3d1c541146d1e6e1208a528f2f0b7c48846579276195c49c478389de13ac4ca40d381b6034c6f64781a1063efc043476f948e0b7c51a441d883a105c5f1474f84aa2a2a3a0c23d04aa287238ec3b3206d1c5e21a864a8d170ecc3e24645866642822c0c5d51e3914ae0c983988977093c4df444b893e353a100cf470af613dc1008bf50a06134c2648c530baa0d2c358836d071a112c0f183991b2e0cbc2c086448897247426484f7040215ec3b7834b089640b425d85b513d608e45d78b9b0a962eaa25dcac504722a9a225c2010ede149c2bd84f717ea140c264865906961cbc48e89b5089612ec16281aa8977105c3a7852b0a122fec5eb85ff1791112e25d8bf684033d1c264857b09ee0d2c358814d0896078c22a842509ee1324100857b0a4e0d2c48e868d0e821b5416284b30cb21c7476a444b923a080422542c585ee397a100c4f706da0534264857b06961ac42a7820103c60b1422a42018402132427b891d0af60d2c81687168403149c2bd84c907ba140c32c84b3123a13dc3c0854f06da05341a586b10d1619043248743065e080472f878317aa2fe42ff8bc705ee1c5a3c1c2411756023c6f8478195d2090456244c989ee15ec3828a7b123a13dc2bd86f90e0613244da8a030f02107c5fe8fd51b7d1e06838877f8a122a02225c9b508961dfa264c4f70716132400d857b0df21c1448e8a7b136a2a04516854b14cd1d064da8a810e821fcc3a788491bf62f4a3bfc4f10efe2a02264c91d09ee15ec38184c88eff28644c68a7c8e9f1fcc3fa88490eb20e1c3a78bc88ee73a3c77182ac8ee3064c78a820b0d8631623b7c2b109ed0a961528f968ed737a40698e0a8cb30a6453d44f7949e15ec32c817d1d5613da3a8c2eb14591d3e6fd8bba89ef13dc48e474d89d613b45f7474189c6299a099c133002b3f8c00a4659923a1964527473381963662397c4f109da2b82392c5d70b9e1562391ce5b1ce11c7639182530e391c8e5fe867717a91c7659d867716a11c5e38b8b2b04a62eb238bc24104722d3a38ac339044a425a2f1c5650bc5151e6b98f390a8d1c3e19e815889e70d6c27944f586ae13d22f1c5e320611bb637e90648dd70de464f46cf89de14bc79b90488d131d645e042ed8b220bb4355465f86860e4a046c08d0122023c55c408d970a023457041a38a161cbc0d1457b8af629fa2f8c2f7032600920e8c6010c620744319457b923a12d42bd85f114cd196612a8a7c8c73280c1258a7c8be317c44e8823d1432095453e82a31502144412789eb0352088c51f45838c72160a2f8c249140608f450c89b51efa343453e45838be241442c1461b8d6a3dda2f9c1931dd9178e40b858280ef301c2a7405f80be01da02bc05f00ad015602f8054802b017c00a45b780be1c522c1c05f0fcd15ee2bd8a4f096a299c2c182a3136a2a040b789d11f7618dc501458394ce247453e8f7d136915ee52784b50b06247450c89b514ce15ec6b987571de60ac46148a808b072474264c4c9143115ee0b789d083a316e40038571069211540f185cd03a206c42ac86b5058d0b161628f528aeb0d345ad8193022a3f1a06fc0df1ba915be1ba85198df6325a25ac4b502ea2474527825514fa08f450c8d0d09ef092450144f586aa2e8a279c357175d12d653d8175123a29fc27984b5136a3fd453e8afd1892280a279c4f3096900be5c3802e89e7247450c82b10993090453e44b5950229fc48e89b50a1213bc25a854714cd12d63f987f510921d6477b8dff1a2e1e9c4018a3f020a12d451644bba0f22f4a24ec33f154512662788aea88cb099c3d7430585e20c12227c2b11501112e20f8a7c87f33f746ed43f78f3e39c21e7c19319250f1607f81428727394479b805a872303fc1c7c2d102850c7e7c9851686171d6477b830685071e743f9883b07020a0c34f90d686131bfc337430780be0d1427e8d1702b22ccc07780290e1d03f61b386af02963bcc42480fd0f250c161a382670f5e01fa12bc2150f09088e19c8dff0ebe206a10cc1e306e21f4c5c390351a2106fe643882881c713ec1b3839b0ede2f7205bc05f0ca6013c78d8c85108a03bc085872b02661214723875080ff1d9442687fd1a8619c40908dda80bf017c2ba805f0b06119202fc3c5079e0dec071846500be01fc24c8671037e141c05b88e911ca1a1446c8219193e234c1708256843311940df850701c602dc472807f079e0f1402f8713061217ca05bc465037e141c449886f08ca13c402f83cf00fe038c1e2837b093219c418280b70d0a086429887ff0e5a39c446d88d1063e327c46e421990de1194278805f079e01fc07183c506f612643388305016e08641118307193e3d24060885e860f119410c840f060a0c7c1d988ea8433) (ReplayFast.packedGroup 6 0x436c2938017058a06c200bc52702ea436c1a4800900260dac1c68fcf05f607247b8894f002e19bc303874b0862045c03486cd0706264437840698dba436c00480130a4e01a41a4836b03c6005c1d588090bb23c442aa84d1215d004e009804d8012149c6868174806b14741158ce08027436c00480350026436c0048527009a05d2011c00700460762026c42f06d6078c1a4814d102a032c624874b05760e2c303870910b23e5c28183e90dae04242c485d7095606541c2859d03b9004e86d8009002600d6630801a8027149c0ba80171322004c00484c5057610c41c185e502ca14c46d387f512da25e4849892a8027436c00481e3002e3d647ef80f90df2264405589711242004c20a891880271e0c29887f51dee0f84203830106be1af44be4009a1b600d400485b50a4e0b140d540098766436c00480351c2a005c0098431069230cc3d5902d124a4304284852d0fea3bdc24f83650142179402647aba1b6002401a8e15002e10c449290c10de341e448946899dee1a2201ac0351e8d127e4b4906112b900d629390db069200241b681b3071606bc1d98625027a00d424f4697876643021c1c99712e624dc2ff897e8027436c009852707060b142da81aa8707149c00990db0012005c1a4811b07b60e0c2ea8c530d2e06cc816880f1fde102c6bd4697a01a06ba32bc3450725004e3d888130026004400443e18cae24f2009d0db00121c0c00b89710bbe1ec437885270716242c3d583db0236004c25c8e1907c207046d8401393221e0c49285df07b6046c4b88e191c461a5c1d2801312d11ec600485271ff2436c381801707161eac0c98011076601bc01b8e8f1b191eae4c885df07b6046c4b88e1e8de3436c1588009802e0024487823b124105960b290790de210544bb46899dce1a222b1c4ed0fad002600b8009121501f62f3892c80130ecc00b856321b60024218807d069240b486086f112ea102c76586130c2e3b1c7398ec08de325ec83c899c8ac7436c004851b00fa0dbc20586f08757046c1ed83838bbe25c4713407d876601f2162c349058901f6293800921b60d2472f852700fa05d20edc4b91d6d01f600b90c121b600241c1851f02d212243d540199eda207410440098a4e05d400487df0012005c86d81b3086204f417a855b0a4e01f41d9899109720eac3e28ea10f861ec43d98397123100260d9813d21b60bd4159855b06da053400b834908f2149c2b1801900fa43043e284b9001238c20b2c99d082a263a06fc0cb02e9005e00b80df01963d1a068c5f70791005e293801702e9013631984d70c61005e0d780d1002e436c1a4836d071a216c02681db0c65013600b80d110b63d0c00b81b501be05940ad81ef08f240dc026412f8c6618c42b883b30b4503ee3dc859c81a3005c86d834906da0e3406881cf1025034606f801703de11e40d7816502b606d43d4804da05e38cc6e28fc501a200fc020804d000a3a940978e5501f5216e20580de90af15e4157412f9c3a38cc077812e906334441a48c0b07190f261b783c881bf037c00b885701b503861b4861a81b7421c07080db1b5d037e00b80d381a6037c4184813876601ca139ca311372290c2ff8a74802f149c0ba83b3002e1d2c09c84c521b60e2c00d836b03c6149c034885b1a1a1c241e082730aaa362415d87c51cb2204c743485b802e078c2938f5902e9216635885031bed20f64d189e713de3df44f8473f8d661cfa406c9a313e238d44f447819cd204e42c483e90f011ee62b88fae8d0b1474670459993de27746fc89f2802f005c0d7455b8c4a06ca1c2c1951a45005e42c8017070a0ecc858438590b2005c86d83851e4e05942cc81b3076600d60378195006a082c2e9855a8b3321640b290db0a4e005c1c28f27069206cc3ef8563832a00d4103820b0646320438485d710b9127e2b180690002127c2ad40178a4e005c0ba4327937a2a3478d8a34802f21640b290db1e4e149c00b83270ac60e140d9855b90d220f416d432782ea01f61d9816500d20e141a4800103660c9c2ad885b00f9156e000868510ce1c22193c165070a0d246e08195032e3f1442e861b041a0b4c392807d864e1c2200cc13d0a3e0e141a48019032a37042cc885d00fa186c3928d6f19c21c2200bc3b30002216479390db0a4e01a425c80170366158c1a4849f0ab518ae315885d0419156e3dc886a893f05947cf82768207064c00fce8f1e29005e29388591e4e436c23c87c503660acc406849f001205d47e287c30e121dc408d810318c900260da81ef003e065400b8dc1000a056c2ce855b00123ea224fc5270972127c718403b885e01bc01d803708dd21ae28d849310d31a0c1f748678a061a0c39286d705a6079c7cb4865960a41845814863a0c22c1a430c9a7090a287a42fcacb0f4e2b0a42ec32303ce0b6c34185588ee7064c3b9485b85b63dfc191826f0e4a082242cc527101e06ca142c2851d01215e01a87de907b09bc1f748358276040a418c0d31c1920b62bc880a903300ec61c481794ea2a24518908d1371205626281b0902712243a5480f8c4a05d2406c16502e91dd63ba8eb90c2e3b0a3bac6130c3a3aea0a7c14f0ee9202e6c5820a900b064c62c8f14893f149c24f82411019127e50b849f14251fee4e1898d13a91fc6106857d040d1f9e5458a8d146a127453747e58a12))) (q (q (ReplayFast.packedGroup 6 0x2a444328b05068e119208bc2f50a621fd43f983690dfa0e2408b85a1064609b41378153021340d408441538a621fd43ac83aa822f3bdc5db8acd209241845b18689173d000e0d7855b000613b408b829f02a317bc0d94117800606cc29887f50eb21fcc2ad801506d217bc81682f50b6a0c4c1a4816b022e142c2d087e6822f22b44584003835e156c0b58003112e10bc24a8527002a1c2428e800109da054c37284930242045c25289cb0e7228e208bc5270e12147424a889702a61b94217849305a2156c29387090dca147424a8897085e124c09d82f50712054408b81d31d11045e1c4840b01d6045c8008e650f6a09dc6f78dc082a3100c2a1815100ca072c84882a7055211a46fb4151881612e4075815121e5000e00181ae82a7054c38441a18436380a043c665022a0682001c55b02d6000a02cc8030d7a008619f8a928007156c1c58527002a1c242ad85310fea3bdc02c84310002008414284871fce102c20186e506de14741d480e900ca000c22981b305b620d4191808687531fd477b81b301d60b6c136900102ce08d41d489f6850b10bc28e84ed1a6a054c1c486e50926048420590ff085a06cc3ee809f00ca03aa02cc55b0a4e00543848059090e1b94282405980b2156c17b8347004210bc29887f50a4e0054384851d09da054c14286e50926048487f81b3027627042a1c1932002333441688048a0b3f9c6ed81b2890f0dbc28e84870de512e61a380eb0366399413b442d8a621fd43ac88ab046a27021d4c9a51e362822142cef70eb2412411a882315d9070e4d285bb1411059e5039049151102662e085c51411008600a855b0042169429384b90a621fd477b8ead07163a040e189ef0c3a163c34e86bb168d0086010855b0a4e12e400a85050e1234d41c58e8102a61b942018eb50e7e10d404c81670bbe1a4c759416782ce3a220a9c685036500862ad85270972005438480010aa6054c2ef811b0aa63abc7598e1b07160a14010415389720bdc1d48d351bce039401881b31cc615a202cc0150a621fd477b84308077140c79f85cb0d9900562ad80150e060d2c84481ae802b0ecc44d86b109da156c00a8495112e140c217887f02a60a7c0a68009218200ec29c80a500b10a7e0b581538a8a225c24a85090a5e1fcc34787fa802b054c1d980150f8a14c43fa87590012226c49288a30755054e1d980150f8a1ac40a98503085e0a7c28485310fea1d6400484ed014a2294457800306ca2af4050821b0a72374a14fc3b3002a1f1429887f50eb20024276898d0755054e1d980150f8a14c43fa87590a4e002444d84b9053e02944578abd1bd100561d9887f0c2613b400a855b02d610b40a98a1c885b13b40b5834b131a270c276898d0a1214b43f98ef30d5e033c23c814b1aee25346a18211009e02ac31e83e5085a03dc2a1463d8bca262a216c503087a13b429687f50f760f941f385431f2e18f436b842d0b721d1c41083fc8c270ecc00a86a3143a13b4284852d0ff21edc5098613142d1a8e00a855b02d613b44c681538a1214b43f983af13a9005644d8a211516226c1d988b51166156c0b5834b08f20052019cad510462dd200ac8b50a621fdc39387f90e521fd43ac850309da298c4ec89bd1142163c1b1906d006602c405788b70b721b5c592864d146a1a8c355870f074e02540a98107002922de2c7821b0c4522d6207841517d50e5e531839714f122ce44d8a8b0a621fe43db83b31136298c53c86138b1e0e5c1e6429f9d6e184c757829f1d62185c7398eac853f0a7c75746138c3a184c7568eb11fb63962458cb0110462a6a457c93310462562456c4ed0a1214bc3fa87591156263457c81bf152122ae57f8823153122a620a8a8a914f41ec62848a592ce2b2483a8b5e914708cc1208b94913f0d944e1489b8ab6149c28e86f9056a0ecc25c82b1112e21fc75b4897894a128452d4893882a105c490488f8e3a24623ecc23f1429107620e8ab48cd30d7c33440d18dfa03423dec5d30f79074638381d0837b125c0de429186fa0a422b4c3690ad10b461688f5c8d6f0ccc3ec44c186b213022c0c3510b0108060048200839f1c0c35b4079839e01e2446c0cf1b090c361ae830c85270cdc149411d86b20472444c34d1d29221e1d9841b94b2106c53548838456285243fc415081e297a43dc75f1bf521de20a8873881e1eca438c2dd1699021e043801c878713c419b83c290df109c3cf45858a1621343b287f50ffa416c6a182110a5a19c42f2812101561612436c34f10d741ec369486987662922433c9bd1046282a42ec5c1214d216e1d787f2902b13c427689b0902712941d98a58901f03bc02f47df869a324c3ef86888ab7156c7ce4555929225842aa896a8fdf08f46ee47df83260bf23ebc23f0da11f0e1188a088f670ecc52f47b1847e2a223d5c6cf2092171c2618d8e8f0717f41d9871e8dbb19dc2af46d18462281a330c23513f5156e86d80c10ab5176611d89e28aab142436743cf879e1fd2255c9f5093f269c31b8a1e8863269c50f85bb14390f86829890e875727d441189a6870b08c45054383847e2a2a115c23f14d506ae1a786610da1059611f89b88213400410640df8a123792034c677146d01366fd89f8802f0b9450740139246249448687ef1231002602680090a4e004c26281748027002429380df0026) (ReplayFast.packedGroup 6 0x121e4d581c38352268a085c7fd0ce2048443a804d134a376c4fb870f074e042c083805e82cf059c23481c288ef142c276852f105221ca232c40f0766298a1e3c3b313f904f67ce813d1e8d07ce20784170766245a09ec001027a0d2c38183c6827b142c09e81f3151a1fd477b904914160d2441389bc827b142c2328469081e0ecc09e8a6088d313b429786cf0fea43ac4dd446584de11e450489a510ea0dac2858345060e1b6c77989f91a8608447e080b705e227da22cc2f71e59114e3008f42887f0dc47de44398ae21782216c7030d99106e23b8d2483a713b420d81d30a12105458c441da0fa440220dc82913a9102e37a87d0829f1ac41b881e306a2160404f809d003a053c41a43c79e5a180481d812e873318047a181b0825f1804097438986963cb41b581e318a60e642ea83891c7e075c31a43a99912365c2dc900118190e76061846c871317546cb41f389da07cc29643278e0616d2183c34509da12f217dc51d0dd90b4630081a9025d0a7e178801a850b0af47b9426f86d6078c74b41cf882a105c4b340d18a3a0dbc377867f13ca034483e81cf03c315cc31a41db9afa196c5138630804314740108730827f1d5c7c7401586ca1abc0f0400180022854000813f002904ee27884e915ca0f1c5734015802a0024000855b0a3624644ff813b14d637cc53789b102a7107c8348afd0eb229b43fa82b50f8e14c209dc001002a002448c855b056229bc4ff89b10a121c74838401580022854000813b002a13a42ad815303e22b920a9c4f115cd00562ad816b0002273400088130ab604ec0008a6f0a360054293815314da1be415a83b30836076a0a9c50b0a5a1fd477b8759218e02c405790ff00020054535888b019e063418389b0827700540008a6b1bf20ecc4288a5908361f0421c4015800228542ad82b1000229bc00a855b000204ec09fc4f1136104ee536834b0e06204c1b280a120f2179451d902d025d00562ad800109de05ac4e685850eb23bdc4d89061145213bc68b8803020a19344a383b3147604fc52c4013868e0bc413387af152d000600080130d16004c000855b002a0ac41d9841c802b004c09d8001082e005449183430b8e1a5c007413d89da0d0c82485c71dee003c2c281088277000420b813d0027000420a8013143a004c2ad81530ab60054000801302d6270c50f84ed0b0a109c4d34013802621dc0004013800200542ad840f00260ecc5304013802605ac09d82b103e504ee15889d9056213b4285852d0fea109c4de4013802605ac084840f02760ecc4d7413b89da109c2c240138a12103c276852d0fea109c0b584ed0a1214b43fa8ef70fe621246fd906100262a54549813b0b69004e1d2867121fe04841d98ad11bb62b3a000c015002609bc000809104b6287a13bc5e507fa0f944c5425b89da1eaa000c26f0026000400a825b12d109be0098001001227d2009c0150002004c137823304de002450489a51efa281a137c13d04db248c12dc637120d04f6004890c81bf1efc72140138026156c0a980130002002400a86d90a12037c09e86cf143d04f6557854716c1037e2aa89688027000400480150ab60ac406f80130d2e04f40f9c3b30a8904f6276836509c6157c3f987f50ce2212409e82330099004e06f855b0562000400a801281bf000427680df0d2e068c084c3b30211037e2ad82b10002002427681f3034608cc4e040138a621fd43ac80090026037c1198b6881bf14c43fa84ed074a19c409e823301bd04f609e8ddb0466096c55f854b16d9096e77b87591ae6418455840df89da037c2a3821da0f22dca06fc0df1565004e004801283e7000400480150025074e3f2852e8043008406840018766000209dc13b035d054e1588a20800706bc800903908b100062ad800103e6156c27680030002142c29787f30562074a000c0010365045e2e98c1880b3275c82489c080430d242e98ddf05f6165c31a40018a621fd477b87590002156c001860d019e0054276837d08f216d4010811710be052c2858823143e064468b848510061ab41f681530f2900860b585b50bde14c43fa8ef709da08744eb805900420d94050800f0bca0e7210ec5ef0b6a14c43fa8ef7064e216c29841f382d604220e9c545112e125434741178a621fd477b816b10c9016602c8b1a800300040d940598f4e2c1a000c55b00061bf4276816b0002125444b8545085e142429787f300b2042625289ca80b333444154021868a0082000c1af022e14c43fa8ef70ab605ac1b480030dfa005427682f503a604ec4eb904900b219344e0834910c600041d28671021200b416887dd0e2e3274032819521460772084c2db064609b4137810882770bd43ac816b0dfa0d1c09d88b115361a2458d413b86d20bd427683a506ca028433885e50e7a04ec28d801100ca039c425801c83a7156c00a800303a614c43fa8ef70dfa0c9c2ad8389002a000c08b84ed21fe04840e98363080e14c43f9814b05ea21243e087f506d21abc82d85a10bca0874130826d04de0c3c0f987bd206a4004315862e83e73bdc3ac81f31376412419f8ab083e7208c1a2833d16d9074e17a81b50c1a033c1be8527068e099c00881cb01d2001415382a9207e16fc6f481f31d41045e2ad816b0006005408b81ae82a7096c21f863b01e61e1c3be411785ea14c43fa8ef7022e)) (q (ReplayFast.packedGroup 6 0x1d2a08ec193100a359c15640f7970e17ea01ec6750749000601e80131496000409c409384922462000c0f7007a29ac0098a4b01f20004805809281ef0004049803d0026292c44585db08161e0c51d8a6d139a03dc17283390a160a7408e90cb088a0a0c09181270f3e3bcc3ac816300aa26c2049c03d0026292c049813881f3092c4ff4093807a29bc01e8013149626c419b809301f228ea049c0011b5a024a09cc009123209244ff410986720d6c28485a70a2e0a0c3cf88491dee16a40fc40f990f6206a07bc35506b22c2a049cf9d002700f4049800913fe246407b8a6f0a3a004c53589b10276054a049c013012600f407c89ff01ee04ec4d8800102d627342858a6f0a3a004c535836b0a5e25943fb8a6d0e4e101415a86f91bd628ec53286ef05ba17fc250867114521aa417b859113cd03e601e80f70002402c53740f7807a004c535850901ee002448c89ff083e03e207bc03d136200f4000816b139a0d9c06785090026222c10984f101260664297840713fe1fcc3fa83411de61d640ab81591a8600a44074093807a221a009c013007a024c4e6816b111d024e01e8013111e00f44d8803d00020bec53780cf06ce222c1b5821309e2030c28d8601208e0ecc2c28f4d07ca29643ac89ff2102129466c906d21c2024c07b805e81bf222c15980b7060a28a205bcf1b10763bcc6a180b70421004e009800900020bec01e80df0a12042206fc03d14dd004e06f800105f60dac01e816b14de14244e689b106ce004c27884070a6e157c29780ab0bca19dc3fa822d14761d640f585b5085a28a47c78a6481bf000417d803d14de142406f8009007a04264ff891901f341c44d840df800205ac38182fb007a29bc009c03d139a0d9c2858a6d15ca0004297855f0fea19dc77b8a3b20c228a43fa87f305e23f040098b1281a70ddc05f8e4f027218940f190010f020d447aa81b0808309144d1403d807a07cc07c8001029e034c01e804102120244276818d151626f42e2907101be208a0c6c0d3000203e401e84c50082042404880cb09da142427190710fea26e44d587bb0b8a09dc6d341099242249428481bf120d034e07c8001098a00f400484ed13f2282c1b086dc8083000407c803d00820424048825b0196002429380a502fa034c381848b08d1042627689250a1214bc3fa875900cb208c4834041898a00244868a0b09c61fcc424804c807b00f420784150f66000407c80bf0c4a0ddc7278139007a103c20a804102d613b43c18e9707660f1c23281df149226bc51c83351046025c357835b02921d5c14a88490f260adc0fc4041817e343452f9001021206c201ec0f900020ddc05f8e4f027204840b5862509da00f4020806509221d4a032c4ed00ca06340e9852f0a12092c54541d38fea1d642498188831b26944fc8a0b02920cdc1aa8da70d5e142432185e50a5e08b43fa87ff03be1cb43c282b71c81019652b89ad13f6294c28481be8083402c7a6818d0bca295c6d38a36807f269473889f8807b03e40008377017e393c28f86251a1a180482381b10766209471e907f07ca12242c4806501d6022401e803f0082001423781d3112e13b429887f503ea39da0e9c3c7089628020c6c1e31e9a40040d885e51e2a2b7451a83df148d053e30480cb1ea1042e31b824b17fd037e06f875c821301ac07540f9821606344e480f90012242412489c081f3053c0e9810b13aa06344e480012016270419a810901f21d4c1d989c70ce2272c1aa82e50659074e25c814f821600040c6814f13aa10540e989c913b21424276852f0fe62124061824b138211b46fd89c6829f0d7c0e989d90a122724276852f0fe621246fd89c7029e06a44e08243137d074e4ec89d709da0d7c4e48509063e14ba0c6c52702ea042c00081d30a3a06344eb86091bc10636085800103a60bec4ea84bd138210540c688450f82042429844bd8002402c0e9c10b13b214240e980091212270420b90711341074e08589d90002141425e81d30216270408589d50a1206fc4d041d393b2074c3f988491bf60e744e345058216276428484ed00020d7c25e8703071227042978c87134112f6000810b06be276428489d709da14bc36787f513820d2441389a086bf103c1d989ca8217042c7a34167849a248a085c10b097a059c43b80010a0a13b4285852f0ffe1cb43fa875903120d7c0df89fb04a2276c7388545835227e21afc35f13491416282810a8793294c5218e711371059e000887706f2147428584ed0a0a14bc0b387f50ff21fdc37c84051bc20ad46f587590e521c9c37785e50c0a0b740c486710792151417b81ab0b72188c2c889a3037e276a2a2c543037e26cc76889a88a8726944fc89f70bfe28020b3c4ed0a5e1fd477b81668a0b402c00044bd8972042a1ecca0907b227e225cc00105f63e72249c82306bf092c4d64189940e208c4dc410b82163e7209eca89214e294a085c13d1e8e142c0858a8b10521fd43ac88670002078c1a4850b02162a2c41487f51dee1d6420a836b09da149c4de85bb151a0e74523835f0e72101c09080ab1f9e062421a84770c82192466a83c088ef146c24984031ff200b442c41899f9e078c1a4836b03121c94044870f146a365c00d410b88ee1fcc00087f50eb20dac15e81e310923bcc1088d43019e1ff427682130216208c4dc8677048e) (q (ReplayFast.packedGroup 6 0x102c53544478fbe28a2032c6b300ca24841248a07088e290c1ba848313aa11940a687d3137228c47cc8cb88907092450384f9053628c4133888d1e0e1d02232c23d1439111e1aa82e5024f080c4dc406586722ccc422872b047e0194093890f1972269a032c33916662114395844700ca2432223c339166621143958cb904922692093c12704aa3124484415d84aa2432093c3391666211c396823f0d66092c2228255121a0b744878127122622241758910824f211c396881a800b042c5288a4b14a626b47be8915097a292c2dd88430e5220ec77985c108ce02247be89150c6e27ec8058a1106c600140938411149208ec4f1806b01d602ac0b1850f0766293a093c3630476278c0938a4f0a1e05740b141278d0a1794311858f10d100165258f7d122a16ec41d863713f6402c5088ef3146e2d745278005082221a2002c5bb10763bcc51b8f7d122a0d8c421872910821e2c2e08467011218dc4fd8345110a08ec4f18005024e057605588b7161e03aa093c467011602540b1815d0986048c09385c90b6e1db42b54005946e00140c98a250f46098c24142df849a2452085c10b05be295c545823f144209440d489f285bf042c16f844708ca2952248c16d13ad119611f8a1f03521192223c49109c6111c52544e384aa08fc128890f0352242a248c49114a2292c4d685bb0c6e20ec4fd84a5097b05b44e444a5909232a482e8a108923124425244b982da2732252c23f142a06a4249c25113cd124619c835b0b822ccc125883b108a211c11f82510e561cb41c082dd092612440e189a6892313e42338157012a1242249c49302da02fc0158a04892705b450d44919de6033c2458fc1035226fa245c9c310f211be6a1880f04210b7e0858a6b14a62a0c16f8921047a287412781a913dd0b7e16f846982da275216fca89137218dc5038a5306720d6c288846914fa11bc5188267069a0b7c50e86751df617d4426821b10e21eba237c46f143a122c1d7879c89170d6c82b905b0e2a1d945d0446f995206a43ce89ef05d21112234ca89137218dc5038a5305be287405e870b0232138453a442d846e27ba16fcca903521e744f782ef0889042e08582df14d229ac525816d0817095448c42df82160b7c5438a57151609540b6892485bf102c16f8469088e17041ad82550496241c489890d047e09442338075121e242c0448f2b0f2d0b7e5298921151226e4521835b047a09240478203143a281c233895b05be078c2dc85f31461102e085840b02da2a12205c40b021610b40b689b6885b10b40b68a40885b11bc2dd88470e5a10b42e08467011218dc720823f02da281459e8f2b143510b6216846f82da2942216c64502da28ba205c10b02da2a0a085c40b08de042c2168a570e9e2492216c42d151211a652a844b84aa248a216c42d1486244c7be89aa885b10b42258447922a3df44d6442d94a624844dc808f01c5042e23780cf08d2042c216870b088d11a6237848b08d2122653f8491151911a627c84891486291c4d58a370b8211a442e448989122a044de8a8b16ba1d8c2dd448b88de10b42458a7f092334bc522448b89f2122451f8a43110226ac51b85c110ba119c41d80bd012a3bcc6a18211024a017a244cd2f149e112c53e446f93aa27244ec89a113ae17041ad863708ce01d44e0823f04a202247eb89c31e5626fa085c10b1486291c4d58a37148a17042dd84698c6e119c05e89f904a202245078f2b13c1042e0858a89151a29544dd80e3047e022404b8a1f1412078c78a846584a227c2085c46514ae26f4545810b0b82282c233823f04a202245108f2b13e51196067851108ca17042258885135a16ec1a2846710762ed404a8ef31a860844091805e88cb144427c86ad0296294c54189b9067218dc0718c990d7a281c044813d0b720fb4666895b1c8205e4059879d0aee29d2223c447135629145208a23211a046451e4447888e29544dd8a85146613ec16f811902f2043c53b444788ca111c08c844b149a289484689ac88cb2a0c528844b89f20ce464c885c888f294c4dc8a31102e0b7c059442d94ae26f45458a8d09821dbc223440b94da292c5378a3b139a1444111440589de429a1e3c6f501ae21b20d5c681180e41f40d543958d660d3c5ce86f91c0a0bc42a785b3180e41ec0d5857d18b1067e133819d069a067a1c8cb250cc616bc15480711ebd0d8628186631c75078605485f70a9e1754629825b0d2a19040f0866c86bf0d2c06b86ed072a132c7c5403b869600ea16cc525010202fc16c822886030d44180432d878a08a218fc2f30ee50c161bd814d0d66322405f87d3028608a2180c267193a074a017cf7918a90036017800d03da304411442fb896637c215bcc9d180d0ab61a4819d05e20b0a14ec349033a0bc472e429586020faa141c6f90b6909de32685030ce502e60ce80b884b71bd40f940bb8d660de464481e3069a2fc405d802d200231bc86a41f398a6035c83d41d384ce0bcc0dc419f9dee1d6461d419d8326067205cc6b3069a2e740f2837504ce053405c82af0cba199437440b9822a044c06280b904510676359834d173a07941ba8267029a32740cf819d180e03146048807045106e683d8926831b175c36185cf17221b2c2ac4153869a078c6da845c829f16e43e441418372056209dcddb02823f7455d41398722) (ReplayFast.packedGroup 6 0xd40b683510a021b4c3268f3f00960b7409f811904ae08fc4e48a57094a293c41786750d4e145424a853e84af28445108a0d15de286209fc257047e27244d68a2514ae129409f8a4c84af28444d38a21141a285c27d844c809705b402581ef047e27244d68a2514ae12940a5836709f60cf4357851112821d5c426885102ae1da413c825702c507be1cf8a1080cb01944ee8251142103f61a885011e7e16e400386b103c60dc4015c48f0e49007e0b683510a021b4c0f780350056007c0ef8a111386269c5108a0f066e39c407e879c802f005c508401f9422130400f41ef86a2140479f86d30af2078c01a81ef103a047c5d841ef85f215041a885011e7e012e73f80cf03de09f407280e9040a012a01ac3510a0200d2025ce8b1c0e36f47248411009633b213ece7f1bc60fc474540e181c200120ffc1ff14221d0448741ff847e090448a40e18a021bdc1ee83510da603641a9831d0b0e409c00f80530055019611f85d8805700ac11f8a37139226b42ff82c1149a0464527405386a2140437b80359e7e173c435402b847e289200fc64d1422269c50783371ce20b943cf839b0f12022410381850512283478a825113b9001600f8a69150a1084002801f150a29a454189b71efa247c0158a8721563df401a402b803e26dc00f8053000a2a145418a690b7621143958d170b823df448f8467011220ec1a281490d5a05ac1c589d305b60dbc50d836300ca04145348a851506170400386ad005628bc40486530896290407081df03fe1e4c13e82791c89038635983490fe203841698cf488970acc0d9436f803e2a145348a831efa402c48f42db86de001c779834915063cbc106820b1436077c1b1879300ca079c19186b3199a065c0ca8a2f04c6290460382db02421f740b0850f14f5111e11a866f1435014e00f8a69150a014c210ca05028318dc4db4053803e014c48f800502d6274c5428a69150626dc0a08a87006b3eec01a4141803e2a144db8a8314d216ec422872b1a2e04142e08467011200143378a1b026a00ac032c23b13d9007e002801f00ca050453589ff0b8605c448c8421136105060028065003e050400f80650aa605c42e080a50122119c3e5890687b321d4067821302da11bc4e04167941618dc4de409182ce024404789a482cf241c04b890c80cb007c0b8806502ce05bc4e64167923229ac0b386ff14de341450a8fbb1361059e48c8a6b1362059c5378fbb1a0a28520b3c91914d619bc1208a1480cb05c4032801f124226e46b987570ec23bcc423816702de27520b3c92102ce2a2c7dd8c291439059e49086ff0cde287463e8a7d1c6a046453a410b82de2422032c01f02e2042c032801f02e2059a184ca21048224920b3c1670612269c682890686133df401a416782ce05fe4d38241120d059e1a48f7d0b7624944878841108a0dbc0bf86ff0e4e1cac3388d17071a0b740b3891107b6194c08f8fa70d49059e17b823b1215019600f817100ca042e1be816f0fd63df4484406583c60dac00f80651f760af441d908f021613644d4410b803e0dac0f18065057a20ec8478fbb02e2115448389a905ee094c41e406582e2007c08586ff00c9042e3378065924a3df44de40358a2217041a285bb08ce2ed441d8845012a21e4779872b1a8608444078d16803f2a2400f8a0902e2059a00fc03500ca2a345448171003e29b44918d05143e0dac0f182bd0eae0e2c4dd801b070e28ca01ac171124629b401a8a890132154c20c8ec6806b05c44918a89006a29b4544817112460194546816f13ae26ec27d808f03c611541b582bd0eae1c3c51982f704a627c2032ca8902e2248c18480358482287a00fc16f13ad001608580051512295400f824b1411007e5448a55003e08fc50f402b869a064c78a8ccd10160c8c42b401f94aa402c22540058216001400f8a83047e1c6450d401f800a042c3598065003e29ac01584b901f226c427e829b145200d43ec413d81de015201ac34d104e22243cf82dd088900ae25c80f9136213f451d833910360a6c223879e803f042c0028065003e00ac01a813c873f0bac506413d82da270431b89a0806b402c01a8a1d13aa26e41ab813d14620d5632982eb052504f61ab8267033e1e7c1aa4035847e0b8a015c065005600d407986d1143903ce125823f13e900d60a0824b04a206a44ed402b86b2052c27c83390d5a00ac01a88991372287414d8a3104ce0d543ce879f1de61d6477b815702b204f472883ed14ea0a1c53e850f0f9a05840b180f3025201521aac34d06720e0411b82dd13de249c0c98324806b0d6427c833916662114423823f04a21cac39689a713ba055c1c0829b020a0b743238a0c80570d6427c86b3005626e414d8a310fa622240ec82dd073d00ae1ac83390d66170459980071076211c12887d31de61cb41c082dd005602ac0b1850f006a1d4200fc10b000a019400f84691372290c1aa83c905ca1e7c33490cb14fa0a1c53a4141940e18dc4dc401f89f20ce45998845108e1cac396823f003e0504171c16d138505060b689c71f12092c1718fd7138226fc1a681931ee232f44d0401f908e1cb411f88450e560ce41258251088a0b740a08a0f13ea277432289a710c228340ab80890326041400f4141908e1cb41ec8339108e1cb422288450e56078c1728541135605044f0406580ca))))) (q (q (q (ReplayFast.packedGroup 6 0x28742008a8b106616e4382850102de05c44ea89210a2230a404787650ece1d643dd8f33070e28c436a8a7507f6297c82084ad092a29f433a842b08fd00ae0b8801f004e1004184801f004e05c40b780650056094c11d890e80cb0d2c382902d004e06ca015c90b13ba34144df402790661c141a585010d6205c41b581e3004600aa00fc027140e007c50e823302e2248200fc401004e2a2c535883304ba15e42ee85af0aae0dac0c487571de605bc4ea801f0421009e032802713fe08d450a402780ca1004382883304ba15e42ee85ab02e202940138a21046a282a013c0911bea179c013890e80cb05c40328919049a27fa032c70502e202940488065004e2432032c6b10a020d2c382883304ba15e42ee85ad02e216e428a836b0aae09341238007071a242c2f684e7020242ca00fc0ab1b31000e0028003003e294c0708a0701aa0192070c01f14a62a2c1ad8a0714d626e4118881f143a090c17289ef0352290a032c2311439007e00f80650cc2284206cc16d13410196079801f803e27ec16f801f02da272452589fb135a208c3ab884901aa295c1b385110dbe091c03481a913c5009e20c8dec803f035407c8027003d00fe27d8bdc804f092c12889a51416276c01381a9007d009e19b879d0f3e3bcc3ac84fb10460cac0ac802907b1007e125815c8007009c001801f14a627bc11b8a1c80a7350c10887fd01de02c433b813280a305b44ec401f8006009c0324003804e00140018a6b14a628744dc84fb003e2a2c11e892100a211a419b835700a60e0409883af05ba28c43ab8db90ee1014e28a851106ae1e7477988490422350c37090331a5202ac09085e50ce229f471e81a480a3294c50e823d124211a41a885011e7e173c529801f15160ebc3ce813110da28c200fc9b909f6294c1a885010dee1b4c326902714860b941ee89d501b20c744dc801f0eca2d7453e811900a609ca00fc3370eb21e245ee80891e2a081c51881850511000e01380030fb2292a001c027000a038400f805114ae000c4d684fb01ce27240b681fe81cf28441a88d0520ba2454426885100d61d643b4821101560ecc0758a4f011234bc0aa870f146e041418f8a2480a307fc0b6805101ce08fc4e140e7819e03a416e823f01cd03a60ad835b047e269c27d81791c820e6c3ce80951de6122a073c1ef002e039c13381e70371039e16e81ef002e099c0234051847e2882013c051000a008c0138a6b14a624841a8858715160d6c0f186b1024e0bac1728a31087e290a013c051004e102c52540618ffa19dc51d4051800a0d442c3816d00a201845298a8b137227544f782ef1c821e744248ca90ffa19dc521406180c20146002816d06a2161c028800502da0d442c38027149629bc4d889cd035228ec04fc6770e45018601384931495014654589d50352290c84f83c8804f0014070801f0006009c0f18173029a0ddc1e0874b01fe0ecc1c74027803e14f429a800501c2000c280816d004e0184028859e80c30d442eb85730dad01461a8805103520184361872501860ecc07590010d1a09c2030c1e3039a0822028c0e900d61ee42cf402783c600141a886b100a2039c0308027005a095c04f86210c3e186476b8ecf1d261b0c34f8eda804f0d445d880270fe1027e1d1813e80c30f4c06781e3076e00141a881b5013e2ec421e802d027e06a4310861f0c323b5c7678dcd0d86018476d87370d221f8c76e9019094d039e1f180e700d611b40d84051800a03ec1e9805103c60d4435881cb0c2e065a0e5c1e306a21ac469c8dc304ae3a1c74186c30afe070473e8b251761065e2c889a313e6278c4df83370a222d34350829105ca34d421f89e080a30f4c0f183b7000a0d4404f8bb1087a027c0da80cf032e34e47568dc300c21cdc3f184a708f204fc3ba81a90d861a34028413f8d6204fa0cbc1970eea1b0c30b8ec90d363ac20cbc6b10c3a001c09fc0c308063a6207dc1e306a21ac41f180e900d6019c8488f1d04ae1b0c743401994ae08f44924003803207fc00c813f0822000a028cebf0d223af2001c53d0a6a140402880e900060d442ce88010bae14ea001c00303ce1b9c3058774800701941a886b1000616e4102800703ba0b1c0d9400386a21ac43ba860b0b62000c3d683b480a303ec028832303ce182c3ba86c30e4a0ed438b8683036501460ec83510d62083410386c30e4a01440758e791d0d014629c84350769006600c8050813f0d440cb40518a0214d40b980230d620ed415d874b0806123200cc53d02da140400c8515018611b41a881cb0112027c04e80e905a601442d2859d032f175c15c405188220a940d8808906a21ac40288205032e064c36b87750a820be4336840319e23e82028c4fb129e07742dc8051076a0be4620801d0f5a0abc1f2810507fa373c0aa42a59366163c2518eac8397030c1a881e3040e072c075425785fe10fc17e401986a2078c00c850106a2095c15286d685a729244d78a631396038c51c42578d86300c392413f949208fc509401f800a038400f40fd9a361d2a025c2ef13e500d650882ef13b9007e00f81ff02e60d442808f3f0b72001c36985790d62078c1bb848f0e65007e1a885010da605b400f80fd006a012c16982dd04ae04fa169c06506a2140479f85cf0da62b1c40c86c503ba1fb4820425788be4102025c01f01fa) (ReplayFast.packedGroup 6 0x125432a8c3c81670cd40b68701010618dc82489a11932025e121848681070d6c4dd89d71046025c40f80e30eae0b747e08a4480ff0a8c4de84fb1046025c3ae87610f7e211c03f86010186209404140b1862a2b1a041c2a30a2a180482390410c6218cc1f285b907aa0ed41ff8119072d01fe38090491519007e16e85411f82271200ac015003d019611e8918803f3c943f783e0802b01940018005002a05b400f807f09f2020c4fd88751416270405e829b09c2339450089a500ae280c05982870d2640a202bc0bd09c2052c288833906ae1ab433a8efb0bea2134058821b042a1e1402b80f51945020e11889c914ae41241d7883a803f05b4032801f00ff27d431b89a6803f1bec35c801f13f626b42e380971aca194452681190bfa146466486310c660dd46168438803f1bec1ab8231138226942b784b105ca432c3348a010232007a00ac00502da0014001801500cb292c4ff82311429005600a80830a021c040328047869e1b4c79f865b20f9005600a804704ea01fc0f782eb01a901fe03f8a1113ea18544d3407f80fe03564fd89ad14ae208c069c3af0ead01fe118838510ea00944d24015802a01fc041ca55141208c450f407f81ae140437d886d00cb28944fb82311419005637d856f002a011e4e490c91381005600a84b104ea0b042ff801f0232150c50b82311499007e5278a030462286200ac9ad134a08c44d340058006005400f8d0d0006001400a801f00422a1453484f904de247c0418a2f03c60dac4e98fc3050a2a1a010c7030711007e0028a69008e2a14010816b123e020c00f8a2e8043286c5348047150a001400180150042274c5178065148222541588a871fda19dc42688510bea1d6477b87690162350c09189b71c6a0152032c34905e21cec4db8a870d1201fa010ca1b13a60cfc13a84f900ca290413182e1058229ec0108a87061a3dca010c6fd00410196329833f09f2225415982b1150e0cc405b89b6808f286c0028003002a0d243818c33136e314c539864d008e0db40b5838d123e0b740418a2f0516098c520902d1a95011e4e981750e06314c2ea804703b628ba023c70318a619346198a7317ea13a426689b70baa3e3c08787570eb63bcc3ea82b1150e18c431a8d430ae6048478983ef14f6190423b4015800a29a40018a05002a019451780470106247c1a38703169205ac2da8f2d14e6274c52082f704b204bc53d406594d201945028a850b8e26dc068c097179901965028003000a0054534834b0e063cb416e80651fea05ac543891f136e208c3ab8ae3205a4252032c9d3002a00140018a0514d2052c381833b06d626dc04b88230eae1d743ad872b1de621243bc878b00ca29041af8bd904c62a1c3578511042219dc18780ab186a1b8a032c70306963cb4358833b205a27b41bf8187084a077c0fd85b90e86417c326850320260a3200aca05143600544e9800502d608cc48f4015940a29a40238a1b06c6001453480030e0600545178b4914e616d4520825914f6034454386770a2226dc41180498eae3bcc424821104361b8a00aca1b06c6052c0248a4105c2098c7258a870cee00543c782be80931c0c1a5902d045e27b2015c335191500165348003000a247c0418a2f00562a1400fc4f90f4e2114395801e805700ac528800314d2001448f8083145e0bac0248f5b150e0d6c577813114f61e743c684c51482098c33b8d928093000c534800502f500ae528800314d20014680891e800b00140158d0d02ed00ae502802b008f0504542402b94a2281400281771eb602fc543835b005631b440f89b6805718944db8a7b1046384c77d400594a2286c1ab8177000a28140238a8509f200ac0248a870e1a29444db8355145e0d341b980c108fa39a453d8efb0cea21343448427059e3b32015ca51148231b401590b5054101265288339136e0d54517819f069a099c05c819d0f3e29cc1c080cd05ba34fa023c005140a05dc5288a1b06ae0d442ea89b709f60cdc0238a8700922904636881b073605e43ce8089020a2124186820d1a52098c18e8a7b145e03041078780809305dc0028a05008e2a1c50d8049145e3a345398373018211f47348a7b024219d42868d290fc2410a024ca5115de11f453d40478dea0782015ca510672290440d879f0fbe26da012c4fb06ae0bac5778131073605e43ce809501163bcc4248052800b29441188a1a8007000c0028b92803f0e1c4db4005803e05ac0018005003e29a44e989b709f60d2c54186b101a628140158a87004a0dac0618f4d08da181c5208e39145e006c83d838b0da635f42698c3e804b2a1c1b38a830a22052c1a58a1b20ba0ebc11d884d10a21d5c4f68769042208540238a41009228bc17b819300ca0e34012831d020a347c78a4049867a0122023c34b06d240b417a80d5145e099c08e804703ce41ea06aca871506286c2f386af067a3e3c1d3870f0f0a29cc044826104f209fc0ec8c9d0c163e5c74d40d3868208d4411824714361d5c4f6836b01a62a1c0d486db1481034e37c844680cb1dc46b38772805707c437c900b0a0604d42da815114e6290412c8a7a803f000c5418a51003e095448f401f80062a0c002801f02ee05345288251047e27b450d81a906ee078c3a580d3004f0f141e0401f80062944541824b1409000e0028003003e009c0158a6b1372)) (q (ReplayFast.packedGroup 6 0x19341a684ff095210bc6fb8471119e044c02140358eb235cc4d6401f80a2006625e8a111d5629544d6801914ae14441b2814909f21ab4442801f0a2a00ac52684ff00a61d6401f8485095e0fb4214803480a721343b28efb0ffa350c527867102420c6201fc34509f21d6477b8427192612140ab86bd1eda0fd4082864d0aba11ca01ac34501d900ae1a280cd1ca2043441d8ef310920844057802a803f0d1427c86bf08ce20ec422809501163bcc424872b0056055a00cc4bd00321bec2fe8519199218c431983750ba617340c78a370376293412c8a4e80331bec2fe862d1e860ed200bc0050006005400f90bb00320d6c7558035007e287c48789a7011e0d541018467141a053c00b403f807e08f419c835b1212241c1aa8911069a064c649884d0f3e3bec40d8e4109ee244c16e862504ce10ec03440358a2200d450f84f90536088c5068a0f069a064c13382f3054e0aa4082864d190a269a01ac03509f20ce411e80bd0f4e138435f86bd1222246c2dc864d0ae9006600c80750032014a03ac9dd049e243a029c23d217900667558019143e243c27c8339134e023c65c84670eb21d842dc879f108e206c3d38a0f0f92283200cc17306420062028c15b02e500fe7558035847a248a00fc0050006007c00a40258c9a192a00fceab003e009401a849101b200fc177816d137d00fe1ad8e4100ea0e6c3cf85b901120fcc649809305fe37f40fe4035807e13e41ad829b00a6014401a8a0d0736022404940518a22088c19c84f9017a034c35e832b0c9a041402882dd05de0a4426789e080a3034c242808909f20a6c1ad8051012621f201fca1f113a26ec4f882ef00a100967558025092203641718eab06ae0d5403b80b1011200fc1cd876105de012c1728847137e278405c880c81630d5c1aa8077022e024c177804b05ca26fc37d89e10a9e02a42fb8c0681270d341aa814906721ab4865807505260e6c1c085b90c9e02543cf820d0eb21f7c0ef832b0566024a012ceab004a0d6402980b10112119c1cd85b900961bec57d40b189f20a6c0598035141a111405887df0f3d02ce27c829b067201dc05887df0f3e206c11b89e08163045c1a681d90566099c058804b0df61e941ba82b6816313e414d83390d5a0d640a590cb00ea0a4c1cd84450b72193c04a879f041a1d640ef832b01271e1407882650e42044203bc23713bd014e4d38237134500968668a1e803f007c755802509220ce427c835b01b20d5403b8089007e119c1cd87610b720b7442386bd0c9a2b6402940779d560094248835b01b20d540298ccd00d216e416e807480d3064c78a880507963a3a029c16d13890096755802509f2014c0348089007e1d5c3ac876110921e7c423859280d3144411184f9053601a45078a0d05e6099c1a68193064a2012034c4f905360ce405e80d30d7a1afc270832b0c9a16e40828ccd10fa28ac02b86c91459014e288822305360ce44d389a9135602f41798267192a1af2012ca1f113a26ec0128a33069a064c02882dd05ca291413382a7020a034c195405189f60d6c1cd8095011639040bc879d1de62124015cd2900a5007e01580510056007c0348077011205b44e189a106ae119c1cd85b905ca18c431a89c70bee165c60387a480ef00ac00f806900ee0d5c171407781b20d5404980b10c6218d4666820b0bee1ee403b8f6d03ae09f2058c4f90b72174c2e690a700ea211416e872b065604140818077938a01dc2a0409380d6166c806816d0b7227146d1807481070b9403a402b803e0ce427c8359010626f414d802a810714641ba81b2803f01a47558a8d09223aac4dd801f011200fc3ab8ef30a3218b41ba8a7f16ba2912034ceab0df6288454689bd06ae0d5419c802b946a0d340c98c930f3e39c41c08a4705ba099c1928926803f3aac28c8cc90c5a0c741ba867114fe3c5452280dd146500560028003002a00ac52589ff003e024a015c02b13f6007c48a82a314ae020c52a8637209220ec424824513c61fac3fe81a900d1020e01589fb003e245412289e302e61c0428086010e9641047a18fe68057007c151802b141624341ad89a50406093c172854513b500ae00f802b01220d6c1248243120e242c1cd82e50352244a015c01f05460924492401f803e27fc1518a6f02da2734525802b14da14441118a3b048602c2015ca4b054629bc19a816d139a140438089b10056299c289853f095a020c3ce881b175228ec17780b18352279a041c84920b61ff42f286770c6218cc51d85d10352168a015caef008e28a200fc01f13f600ac03fca550c6e26b2015c7010a0205b44e482a314ae26b441187570eb63bcc42487d5042202ac0238a250056293c28981190a7e293424a84ad021e19540e28a48805714441b38675058211843718a37149a17941b88631045a172c058401f82da0a8c00f8a0b138226940158a090a220d6c11189f90352276c17790cb088a28043ce879f050e212477d8a028057007c38085010546282c0158a0302320b44023854280572bbc02389f6803f05b403f801f010618dc12189a1134600ac0d489aa810705b4041401f80fe0d6c0b6801f1342207c12182e5137e06a44e3401f8a0202cc288804701660d6c19a816d01aa208c40f875705d6007a06ac9a902622bbc17587a1136a2d3439385130232179429f89b30c66) (q (ReplayFast.packedGroup 6 0x2e400c80c101790066000829915be00641d240cd80020344066838481a3000411890be819b13c41d28231004902f6291834f0d621b5459285cb0c4e10341f481ed02bd02e605c8ae5000202f41c140b986fa149c386835701722b9400080cd136226ec4de89b51df6142411b849b109a21444d18ef70f82101429485b9081e18d42cd89ae819b000411b80bd15022a344f983cf07a102f60848a7f002e126c1d240b995ca1f0c084816714dd02ce11f842c816326e412589a4815b04dc7f5409f8cea15b204ac5270daa12cc14c8eb681272b9408489ba8117019c00e40838cc6064c1a88f1506460abc08a81131f7d001e1a88663164a0aa42dc800700e101de2ea85f303ce064c179907b18b1017626984db00ba112203ac373018201cc09b90010416083407580391f7d011e412804680e70304734406985e2099c882859e80cb1b4c79f857907ad018e06b86f5078e06ac33540618d86313202bc5030dae3e5c029c1e7198101460f1837906a211b407282211e3a186c392404983ca40e2021c18103061e4a01fc367113d00b64d0812b135500ae1a283431349005619f83451351001600286d114a5001611f86608007000c0028015005a07440158eab142a05bc4e682b102e224645378c290ed22144537836314da3fb477d8a3b01be26c2015c1711d561c1c28a803f00560df40b789c30fd624244eb83651ae61d5c3b08849108e3bec71a857b0232273a015c3491d561c1c288804300920144288802b1ae61d5c7798849185237fc507402b921e244c0158d2f023215ea028c9a7120e39844d5404989f21c1c81685b500920d1427c805107760464039857b0cea0cc42fa86530156036c488405180a228348468a1680a314440158d730c7e2dda015c8550056246a024c9a7120e26a47d28c288087248c4dd8a1f16ee1d943ac8387065228cc08282390be227c201fc2b11d56288449289bd151a13ec6b987570ec23bcc3bd8847056226f47558a8d068a24941a4870702de27641b180ad18fa15ec08c8a790ca21b042dc86310bca00fc52385ff043e28d40ef85f3006900fe8168035847227ca016c015000a000c0168171054600d44ff891914de26c401f8a6d164e1d5c122816f1092279c4e681a900c100fe01681711232029401f4035802a0014001802d02e202941518707006a2694505890d09f6010c5048d730eae1d84424884702de1e9c4e089f71fda16d44fc4043921a00fe383834b0a0200fc7964035802a0014001802d02e20df401a804304da01243f5816f16ae275a024c171005a010c13687070092208c3ab8ef3042202ac28a8601081a18cc31883e7087101261b589bb0686412441d82450db6121a021c8330ba21c1c1a58f2d0a02180482080630c6500fe30090410c663f846d44035802a0014001802d02e202441518707124a26f41a083eb0eb61c9c01f8a8d006a171c6b283470c02194479686310c6629e417b811f09ad00fe383834b0a020974796864d05ba18048208633092a30f201aca8d141626f451a85c701a100b601689ff142a05c41198918805b05c40168035007e05bc4e0403f806a00fc119810a807f05bc4e14035806a00fc4fa89f91cc2243201fc03f006a0d9c2888091106616e402183ab134e283c48787570eba13ec33b8ef310921efc1088b5d0dc602ac28a8a190bca10341d983e51426104c1fe404384660d9c28889071226208c33b8048806b1444383803513ea26944868b770eca1d641c385b513ed00d601a803f84da08cc24f40358e0e0d2c8168035121e09144ee4035846608bc485402d82e20ac45058a2104662492012c6751405007e33a8a18803319d44da40178cea29fa00ac0050006005400b80191496007c01180251a1a2722012ceab14aa0a8c52b801f122a13e40128a371fda00d4426402583c60dc414280251449007e7558a5509f20a8c52b816d139226b400f8a371fda39bc42687df1449007e0f18371050a28941a6802d0431006600f801900460a8c5378eab14da00fc68689cc807f14441118a3b0352078c1b882bd0f3a11141488025869a086200fc0191a1a0a8c00f89d9121200944e381a9097500961ad890905ca080c4d0401f803218040f182a31d56007c27c803f004a010c1b881b080870af4116879d107602ac2a685f4804b144430081e303521ef40218541088a1e743cf8849057a3bdc1f790330636089c67286711c7a0092021c1a90a22078c2f98f150b7202242338042807f3aac151801f09f2249414d8a35007e093c4f9403f8672078c0d485f3148e16e41df881a803f248c546801f148a06a412789f0803f14441ac867705ca40cc42788530f221cb418182be8033180468681e305463aac0618e971c7a0c6c188837103621ef41f7801913ae268400f89c68033078c00c803f0a22010c413884d0f3e40cc720867105ba15043258069075a17ca021c223135500fe4de8a47003f209c1fb4019951a26ec04f8a44802f00140018015002e292c50a80651362292c1ab8eab14da006453784b906ae0d5427e8339111602f4069802b00ae33940ab8a650502299a00cc6fb0bfa146431883750b72020c51d4017800a000c00a80170032007c4e4814d122a3aac52a84f914220c8452b83650fd6023c6b984670eae1d842dc8849108e344477d87a71c6a200c27b8a25149a) (ReplayFast.packedGroup 6 0xa6401e87f3037a1b1c4d9403d85e2099c1b48ef30fb616840b08a79024210ac34c8dda8063006415880e7003206cc1418ae500623d5c1e84031803e039c00c81b3001a0a0c079803d06c60bc41a3850702c22ee409080ab1bb6099c0188c07002606ba01ec36305e2099c1a3847905322fcc870906d024202ac6ed8f45020a00f40d7864d0552066c0188c0680fb27544ec89a1093601f2079c50713aa275c4e68aa3068a2682031c1bd0a0e11e414c852d09de29da01ac063149a00d452b8a4b01e313b403b406389d6096403b8a3700c6295a074ca3b1a5e29ba073c001001a007c00c80e701d20ac458b80f113a20d8c5338a7f136a2a041838ef3109205843fe8fed024219c46ed8a3e81e3149c3818b4903e616d43978659150241e451f40e98032000407380e901de03b653380ed140503be00089b481db18dc53f40e98a4e1c0c5a4874d0cb216d451f9079089d039e00f800d003200044e8850b01ce299c53e8a7f008b10542e080451369039e5338a7d0ac62a046f582f105ee06b2072ca03046a29f2059c0b3043903865cb80e11581038e839882281c3195c5c740df926a24bc32f892881bb3bdc5468a791c6a26f206cc00d1e8d02a64e089d7139e02a44ec407d89e201f206ac3450a1641b4870852d1e7201ca059c4a1171902be2778498812b107c0d1404f89e20d8c28590e120da14b402780af0fea3bdc3f4830a80f708c45014073809e04f40ab401f803e2832025c08b01d5007e00689a709e2007c510803f0095007e00c82b1001a007c510803f134e13c4025c0770002286200fc00d0032270c2858a1d0002285450c88290fe61fd47798ef716ba10c41418a0e80333e74006c019001a007c0b58a10803f00345068073003e00340258001142a28644878a2109da073c283849b0a521fcc3fa88490eb23bec14a89a68097243c50e841f0002285450c80b309da141c29487f51dee0254218401f803e0ac400f800d003201ec5cc401f803e05ac039401f801a01cc5068001142a243c5108417134e151c50f870314421424293907113ea3a3402584b3003e16d43468ed481530d0c06a4073801a0064508400d80e605ac0068019144901ce0068911001a00640548a25056201ca06bc4f100ed02a60068a3513520d94278800100ee28b2041c49b0cea183a039c241146100d637a86d4801b00d400c800d06f605ac4d684f100f601cc5298121015227ec0008a4f0a0e126c1e887f30fea1f6c3dd8ef7149610542dd8a5501ae12042a884c7149a2c942dc823b07fa278c044808281af19c433c8c09146e180c0e985d8815305ac03d802b846a294a006c00d006a035c015890703660e54156829d0796248a015c00d0402035c0048035068e0dec0a6802b072a099c17883b1055a0a74082864d007a045441f8560807b141c14c8bf30a5a1fd43a4803d0f5e3c4c53b403d9e2626ca015c07b001200ac3d4803d012b1be404a403d84822a22015c07b0402141c35c84ef0f5214bc3fa87f70eb23bdc393803d1ae6121468b8803032229ac51d8089020a19342dc849b0cf217e441e82e71f91003601a807b001a0374490400d81ae00d400686f900f600ac504824d151100ae293802b00021ea425a8507093603644b28aa313fd004e0cd9010801b00d406b83470152153c30180df05e2004c00640df806a035c1a3837b071900361bd814d0019037611a890c81b7062453540d9937241d450340d7806a006403d879b1229027e52a8a4d1ba227ea03bc49b013d00e601c8e8e806b006401a807702d626b206ac509072501de01a89bd0a12241c00089b1136a13b420b8d2900ee20da01ec241137100d601a80190079034633e8a36807b00f400084f102d6034c527403d82d6295a01ac019000213c401a80d501ae034448e89151692246c24b803c81a3142400080d10402299c501841720e1035e06a8509000215ec06b891912460c1c4248d2881af126c3068365000213c405083a50bd217ac33d80170a1213c429687f50eb241d46b980d681ab0d9400084f101aa29ac4908a7d082e19d42af40d59be626344498918806b00042788527124a29bc52b8a81082e141c838852f14161fd43ac8d73151a035438182c50069035e28484f10a5a1fd477b80a10d5e05241a2800f0d7a18442f140d5924a090454540d189e2034a00cc019141a035400c80d081ab03541bd84430ace114403940d5803226a400c84f1000228b451a80d3893600f2068c23f14610336206847b1ff9006600c89a7029a00040598a19142a1b1c3f987f50fee1ffc42487590e4e1cb423183ab0a6639c4510834d020a283c1bd8267033e067464e8a1f05860abc0e9825b05ba19344ee9059143902ce24d8a188097285c24b8a188033110c00c804b02c901de24d89b48033012c00c837b029a033403b87d7060202ca05cc823140501de00080b900ee141c5338a3f14fa105421b8e70819b1f5c3d880b9019a141c3638077033e1fd2066c001017b08fc53e40b9800208fc7ea407786ae0f0c11f82e51485012e03d801986fa149c05c80190e221b54000829907062b7c1d2823f0cea29f200cc0b9069e00642ea8e8d00022b7c14c804b017a26f2025ce8d00020a6456f85d5069e0d5c05e8a810a0e0f0c172804b00ee291a05ec001074a41e433a8075147d006606689bd019a)))) (q (q (ReplayFast.packedGroup 6 0x19c7e580e916ba1ff401940678002299c05c89b480c727344d08823138101861b8834705e20e3202ac267068e04ea027c527001605d201bc7591dee036c20a8036806300c45054047800200e607689b4806f27fc53687e9136100c653786cf151900660688a56802311e43468fcb006d002e00c849b0032141c0058011006209d400380bf02d6013c6568047015a1b5402a8061018e2b9429687f50eb205640ab8089020a03ac3a583770c023a5c06482cb007101861bb814d03c6255c1a680f71ca501564de80931359013e13a8007006200640058011195a011c0d4850708f2053429384b305322b7c6b6852d0fa61fd43ac802f0e9611e409b804f0c02032403383b4809f372c0e082cb1d21011e23c8275000e1a347e5804709363b52023c527073212da01bc52709660a6476a403184ea001c008852702fa011c0404011809e09d400381a904ea001c027801102d6149c005801908f200c43868037059605341bb8267069e17b405f816909aa132c16688a7083900de13a8007009e00440b585270016006423c80310e1a0d3c0a68fd3087e07a405f846d04ce43cc0758d25006e01b2008c04f04ea001c0d4804f04ce09d4003852702fa0e2c1a3800b053e106c008404f809e002c00c847904ea001c293805502fa00c4386868d164a3a1483e405580aa013c005801908f209d4003837702d63fd41c5868d1d0a032c1a3807d011a08b431385fb03362cb40438c2500dd015613a80070196013c005801908f209d400383770a4e018417e817d00621c343468b250a063a3474285d100aa3662030c04f003211e413a8007068e0e2c00d80a302861d2a027c1b1009e006423c8527001609d4003817d00621c3403180610e9614ac1a780bf06ee05341e28c111f3617b4053907b055e0754075406384ea001c00c847900c21d2c1a783c51f36020a030c01908f209d407e800680ab0d3c19181eb00c24402027c01900161c0c03187f504ea001c1c5801b15be3fd40b583470a0e11e407e874b1dee0a641e28f9b05561934035804f00a9023619180131ccd01f61a386291c220c8c0f591050ab101ae06f8803124500be4d189e71046276a005c275000e032c13a80070e9609d4003802f0cde002a00ec0f91495002e017800b0daa09d4003801908f20074293804702fa06a41e28c111a3601ac24d8d6d08ba029c2a98df11da620440fb807c80d7006423c8275000e00740d4868d1d0a0ddc1e28c111a36053429384b700d602341a68f07193a156426f84d10cca0e8c7ba8474811b029c075400b84ea001c00e81a9005e006423c82990a4e12cc68d8f9b1c4235b413a8007078a1174608801d008e05f40538df10052002a03ec09913fd002e29384b30532383c06781b502b6084c05a87450e6a002c6e5806b076900760468275000e149c4a28275000e1d2c00e802f003211e413a800706ee2b9403e8313062a0d3404f822d0aa604b466780b3076a126c1e88da50fea0f543ac8eb71da6187c06d407d80fa09d400381b104ce04dc057900102a502be00e802f0362099c04f8275000e154c16580ae8167199432e8aa8815f05341bb82670bda02bc19781e9018a2d2c04390ee815f11046878d91036e07d44ed409f95ca0234017801908f209d4003852709660a640318d6d0fea11743ac8ef701b6027c128880c80fb023486d401d811a00bc00c847904ea001c358834f0daa1d2c00e83c508ba01f200ec74b069e1ac41bb814d04ce10fc09b85ed03d200741658e2880fb0bf403e408d805e02062da81b0805f020429380af003211e413a8007005e1c4c3888945069e0ddc0a6822901ba17b4197907b011a0bcc0e482c9028502361a783910f9d00be13a8007019609d4003808105ee05ac0528347003211e4046822901ba00bc3a940a591261ea448c408d8a4e0bdc0b5801b068e1d2c0d483c5011a029429384b3053202ca040c275000e032c13a8007010208a4096875281bb099c19640818a4e1c441c585270e121c4413a8007003602041348360810309d4003816b010102ce3b58de90123024448c40af8d661ac4384408d80260ddc0a687090d1a1ac4331832f1996399a041c377029a17b483d82aa81031d2c00c8275000e006c23c82990a4e12cc1a3807d04ce01a4715841b1ec20e8203ecd1b078a38aa02acef708b610cc55990791581013e3ac8bf320ee1ebc05980e0803300640b585270402000448e857b0992029404686d50cb20bea023c34708b1006613a800721b602fc00c800114ce00c42768a4f1502042453f804f081e297468686011406011c121801100d627aa027c4ed06b6157c56e86770bca28fc72981a91406090c4f54031817e149416c8bf1010208a419183150eaa3d9c15781a70555006600c8031000202bc5278a7f02122a02018c01904ea001c2938718803309d400390db017e0004533872f149e29f420a824b140611b47298305147e17946d38a80800f00640738507003e00340d9836904ce0bc401880070b6a1c0c0278ae506c601f421e83d10fe61fd477985a10eb205845dc88a1137a2a34094812500a901f603187f30fea168406e404f93ae020c4ec40078a4e001c38485b4807b126c027400785e2099c1a38479007a198c5928947055215f41fc80070bba155c343400785e2099c1b48006807b11e403e83630a0e) (ReplayFast.packedGroup 6 0x264042802d0a0e001450a8a1d037e27d2016c815001600b41bd8065149601f45088a53135a1054283852f093a1fcc3fa8a550f1a1d647c78a4d018239a402b81210a8228dc1ae8f0080cb2054000808500ca02f450c40658a0e01a4032807b045601d603a84150c8a21bc544406987a21fd43ff87590e5a3e3c3228069141e015c50b408582ca269a032c06500f7012c50a40658a5e0d5c11f80851511012e50e849d143d00b60328033005a292c508856314a500ce0008a1914fa158c037402d80ca0d6c1998059102a00b41a8804b06b614242978add006602142f38a8880cb024c510402d8a0e0124060802d00ca220c03ac049018210542078a430142297a032c35b0d5e0ccc0a480010a5e1fcc3fa87ff10921d64396815902ae115c04482e904f216643cc806503be02741038373032a137202cc9b1134e26f42b189b88073002c000803900b228944d48a29145a34344fb8637104628cc3ab8f5b1092118c51a4059817e343402c82d91eb608a403d812107be27e44d58a3b0c6e291202ccd0d00b2292c03e89fb135a208c3ac87f509361b1a02cc0bf06ee20540008e6902420f7c02c8075010e019c4118aef14dd021e00087590fea021c1e88a80810f1d643cf813080eb280c5778a0a80b3025c4d2405394de071c5364039902a0004046805300ea1adc01c807b00b201fe2558a1480f7292c03f89fa80eb014c80b88150002026c03a807d01a6295a03ac815000201ec034c33300b1014e000807500d217f438f805300f2021c52789b514fe13d41aa40878d6e021c14b8a5480f3286414b8a1e80d301d435b80010182148c04f80790146293c4da8a7f00de13cc54084270a1201a2051c52301821adc40a8507010e292c4d68a5714aa109c18381490d5e0d9442687f504d61b7c29685e50199021e40a805880970524283852301821abc016804b20ae02140e381f90a5a179423d840d07ca42043e6879f010e0e02025c049018229b4522840f06e6012c530406980d21dda050c373009739a409b9001009501e640a800100f2293c4da8a7f09e62a040428dc680f30304291809f0d6e2054283852f0fe61fd44248759014226b452b8a55003205641b28537044a0dcc04481a11cd201e407540a1902a1adc02c409f902a000450a8a191422269c5108a1f0066141c1ad8149038e1abc82b83070a5a179406681f880eb0d442ea80750365027650c8a11144200b450740338ffe1cb43fa86b71422269c5108033143d026e50c8a1115de288204cc0e51431024e1c18a56804f078c2368026811b001c00689c480d30cdc0a4806900ca021e3ab883b1ede14ca034c27904f6321202ec05106f20d440f1805d1e7e1b4c1de80690bae3cc42114085867a1fd45df87fe808f142c27884151052011c203408389e2126c1e8906d008f1fd40558759008e03aa029c5fd0a4230c433380530c5e16542ac405986ae0162032c3650d5e062a02bc3510a0601940c6835100ad020600089d080fb00045274073814a000a037c00114cd017618b805c80db053416a406b95ca000a003c275000d012604e804880d31ad42474061882a372202fce6f016d016e28584ed01c50166283849b08d500d620b8034808722dc2c783f50799003e779814b0d5e0d9c021800e808f022438740358a9214ba019c22508ad00c67c787590fea128402d809a805b19f43af8644803720ec4228ef30e56058477986ad0296058c021807280230d9c03b400f9a86017c108400b801e09d4003800b0a4e004414f8176802704ac69788a90e710046018800f04ea001c027834d03c6002c1b5801b002600b44ab80bb000200cc3468fcb071600446cf8e8510620a3c1dc8d98805b003c0278275000e402c007804f04ea001c0098ae5069a002c293870900020514346803301e60f447e584890fea38dc413802c806700044e88a7f136a3eec540401380360dac0f186b10751003e0098275000e1bac00740258002021200bca6d1412208c4dd400f802e126c0238013001e2d2401840178002002c58b800f087a09d4019803515ca14b43f987f510923bdc02c8017008e10240124033801600ca007c01304ea001c3758001053209d400382130016004c306800f006b00040058b1700262054019852d0fea1d640338063064e00d41ac807710ce29ba012cae5151a295c45089bd06b2035200bcae505e2099c13a8007068e142c29687f30fea3f0454687af1379003e5f980a9162e052c29680610fea1abc1b38ef7014215b42c58017004a0d0c00786bd0c2216f42b2858280c32a34505865f14f100d600589c9149e00d41b38a5680ab27344d089d5037e270201bc00101d2299a018c00b1f39004e005852702ee004c572800b00d60f443fa80370a0e3bdc02c87f310921d6406d840900623bcc5ae806d0aa6000413a8007068e0bc40d4805500d20184372877480db28ec4fc90491489016602c89cc80d700044e88a6714fa280c10b8a7e8027002c7ce8275000e0dac1a78001001601ac13382f11bd62c5c027881500da14b414c80c3164a0d8416b80130bb901b60008b170fe61fd43ac80db00c63f0453789bd037e282a035c06b0016000413a80070daa0a643378033902a000458b80330a5901ae000800b0df22c5c40a80330a5a3f544148a6701d22732019c7f30fea3bcc424875900c6)) (q (ReplayFast.packedGroup 6 0x152c06b806e8023009c1b280070022000400f891c804f00540068017804e001c0088001137a29bc49280170069009e00384f109da2b9a012c9cd0a96271200cc0070031007e07889188037007c50a854b134d004e4de8007800a436c002801b000e35a400982b1004a002c51989f714622bf44d4402580162444009c0071ad2004c00dcf471892001a009c2b1002600042bd40138056006c14b824d1411001e00280d9000e004c01282b102fe26e2012c007002a004c29282b50df20ac4012800104020262012c27502360cf4278852708f20a6425983d11c421fd408783db0eb20fac5324015800a3d1a003c00702d600540048007004a009c006824100f1009e003800d002a0024015857a804b0054004857b000e0034158801b852e2a22003c0071386007c158850b00f5001e2938d5d004a006c0038015004e00141004027852e26a44e2887d0079009615880051241006e57282b11512287c4eb8095000a248a00ac0150562006c0128a1d134e27d457e816b121d009600a816b002a003400d8025004e26944868f7d13fd009e00a800d003608d4012c2b1140e26e47bd816b1241006e00a82b115122824126816b12450056158801b002a01fa00dc00b138a275c14b8080802b2b94005850b06c6009400a8027135227dc51887e90726006a013c0250a160a5c01340258a160094536402b852e248a00ec04f1221005e283877e800b0004002850b0026005c0378a7f003a011453e4017802e002c5148013052e29b200bc01d0016004c002850b002e28cc51880151545005e002850b003a0a5c00980170022402c0124017800a142c00e801300960a5c00283630a160074009806b07a21fcc779816302c204845ae87f90e521edc3fa875913762a2400b8a4500621c3c1d3849b082a012453b81050086298401f8082803b0044158801c80230014008801300022a04000800b145a29fc448805f136900964dd8a09037e2a22008c00b002601ac0028025002600140358011003100960088a3480330a5c5464013801600740098001003228b44da80310e3629c200cc019001600740098815000a0f443f98ef316ba288c4d580310e3628f200cc00b00260094002850b000200640378a7d145a26d401881bf14e2015c50140198032009400e8013102a0f443fb87270fea1d6437c834b205a01446f580db005e0b7424d85910d561aa432686710cd619ca00cc025003a004c40a83d10fea1d6437c834b205a0064015802f048e08ec4fa402b804a004c00e86f9069640b440a83d100321fdc393800b093600ac00f823b13bd00ae015823b1346015c01889e88057269c4ee803105da09dc50b40198fea1d640058a311372036c018805714e9004e00e8019004a0014000801300de2a0453e84ed06ce10540cc855f140619dc1238a3f035227aa009c025000a00ac272803709da004c016402b800a00ac1ce8019804a00cc00080188067001c0128005006613b40098039008e00ec5234033800a20540194047804a001428584ed00720f441b187f30fea1fe477988490eb21edc394816102c634a4015849b004a2a2c20a8007146a0014090836309da012402c8f8f074e1c3c53c81050086298c023803f9f06022a01dc4ed1a52372442784150f2228c412f8a42807313b451080611439009600e82b1003a1c0c00280010a4e00941b58021005601bc54089b51406019c02d8757057a07ac3668658805720540158033802229ba015c49b07a21fcc4248409137a016c5054025803a0004015806f150213b40128a3f0e06149c83c803b0cb100960158001000a01bc50c84ed003a1c0c1a58369205a0e344f582dd004a08bc501402b805600743818005000200dc276815b028a13947e5868d1c6e04ac016c077148d00ae00e8703069600140008369205a0e3440a82dd004a20541e887f30fea21243ac8409005e28841178a0a804b1c0c2858c330baa314c14c86350c9a14b42c687f70e4e1aaa00ecfb7000b00040058005005627344e889c50a0e00b400e89d5105212743fa89d70eb200944ec86f9134201547c789cf0a060172012c02b139a00044e88507003a275441487f50eb21fcc424800b138a12744eb802d0cfa271c1ce8062803b00ac00589c50002274400e802b13420014016800113a2008403187590fea0094363402d8056270c00089d10a0e273400589c5000a268401689d50ac620a424e89d90fea275c3ac8f8f0e36273a016c005056200ac4e684ed000227444ec803f00ed00ae0b58004804f000453e802d00dd007614b89d6803300cc54040058a4e05dc40a800b0002053401c800506ee02fc00c8a25135228c45148a2d066e1054125850713ee2a8c7298a330bca009c56e82291469006605f8001003a292c03e8a53135a141c24e8829037e29543f989fb08da01b442483c50452006200ec001005618e4015801d0162141c0298829037e1fd43ff87590e5a19144fc8251035200ba029c81501b61d643fa83d0803b0074535402b989200aa016c49d14fd00ae72985e5102a00040158a7d00de051c540402b8056394c2f288150a0e00b4029807515ba2a2c24e8a8c805b0ddc05f814d0002009c3a5402b9ca6179405f8377029a205400089b1136a26e4283849d082a26ec56e8027045226f2002c039011a00b400289fb00562842002c02d0002) (q (ReplayFast.packedGroup 4 0x240088547000228a2008c0010039002600784f1000e1424000800d146228cc00e841f097e09544fb8a250012066400889c4801f00044d44007800e28d4000c0050026003c000849b0af5004e0028013069600340078527002a005c381800102ea35542298838802f006400b849b0a120804000801e8033126c077401580260d2c007800d002a00843818001002e40b478490bf008209142a589e6802b005c28480150402006c00c401f923a3f5425f90be80370004039891d20e2280a00cc0ef002b126c0074013800a436a007c005001e004c2788015003600641008007124a3dec505401589e20054284852d0fea1d643878923011e29b200ac0071519004e00a84ef0026006e284852d1cda1fd200ac9bb001f005c284800f002a13c429687f310921bc483a854b009a080433e8a3a802b205400a400f802e142486d801b09e20cf429687f50eb21c3c1d380890052041c007854b0a1241d4278852d0fe627fc1a5800d06e200240f18f2f040e0af4011807102720092007c5090a5a1fcc0068213001e2424048800d0012004200dd0db06960034483801b00421c0c4d2902d0081006e48389b9001a094c0e14015a0f226aa008c13900d900360088027001a006a008c005121e0036008802706ca00540068001003e26d440a8076803f) (ReplayFast.packedGroup 1 0x1800b000a003c00385090012000400889f720e2105c51440098002003c0038009003a151c51440098002436c004800d004228ca004c007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35106 : (runProg 6 (evenMask 217) (s35106,get4 s35106 0) p35106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h83 h88 h99 h102 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u99 (R u83 (R u65 Z130 65) 83) 99)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u113 (R u99 (R u83 Z2617 83) 99) 113)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,(R (R Z4959 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1950,Z5879,Z1950,Z1950⟩,⟨(R u103 Z2823 103),Z7118,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4073 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,(R (R Z5046 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2212,Z6150,Z2212,Z2212⟩,⟨Z3038,(R Z7705 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z452 65),Z4715,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1468 29),Z5221,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6518,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3304⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4859 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5472,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z6674,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1186 83),(R (R Z4978 u12 12) u76 76),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R Z2052 u39 39),Z6006,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u24 Z2859 24),(R Z7277 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4117 u12 12) u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1349,(R Z5077 u78 78),Z1349,Z1349⟩,⟨(R u60 Z2254 60),Z6220,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3072 60),(R Z7741 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z512,(R (R Z4747 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1492 93),(R Z5318 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6552,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3326⟩,⟨⟨Z929,(R (R (R Z4904 u12 12) u76 76) u78 78),Z929,Z929⟩,⟨Z1737,Z5522,Z1737,Z1737⟩,⟨(R Z2677 u115 115),(R Z6712 u64 64),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1211 24),(R (R Z4997 u12 12) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2150,Z6046,Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z7517,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4331,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1383,(R Z5101 u78 78),Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z6358,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3183,(R (R Z7807 u64 64) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z4786,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨(R u29 Z1508 29),Z5372,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z6612 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩,⟨⟨(R u24 Z1006 24),(R (R Z4922 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1833,(R Z5620 u102 102),Z1833,Z1833⟩,⟨Z2748,(R Z6856 u104 104),Z2748,Z2748⟩,Z3677⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4007,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1254,(R (R Z5019 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2177,Z6090,Z2177,Z2177⟩,⟨Z2990,Z7546,Z2990,Z2990⟩⟩,⟨⟨(R u24 Z372 24),Z4515,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u60 Z1417 60),(R (R Z5159 u78 78) u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),Z6390,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),(R Z7842 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4817 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),Z5429,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),Z6642,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3458⟩,⟨⟨(R u29 Z1044 29),(R (R Z4940 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,(R Z5759 u102 102),Z1864,Z1864⟩,⟨(R Z2785 u102 102),Z6985,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1143 u88 88),(R (R Z4964 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5962,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2833 103),Z7135,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z247,(R (R Z4083 u12 12) u76 76),Z247,Z247⟩,⟨Z1329,(R (R Z5052 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u99 Z2224 99),Z6162,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R Z3047 u115 115) u124 124),(R Z7710 u104 104),(R (R Z3047 u115 115) u124 124),(R (R Z3047 u115 115) u124 124)⟩⟩,⟨⟨Z469,(R (R Z4734 u12 12) u76 76),Z469,Z469⟩,⟨(R u29 Z1475 29),Z5248,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),Z6526,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3311 u124 124)⟩,⟨⟨Z904,(R Z4869 u102 102),Z904,Z904⟩,⟨(R u80 Z1648 80),(R Z5477 u102 102),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2577 49),Z6681,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u83 Z1192 83),(R (R (R Z4982 u12 12) u76 76) u102 102),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2083,Z6014,Z2083,Z2083⟩,⟨Z2871,Z7310,Z2871,Z2871⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4155 u78 78) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1355,(R Z5083 u78 78),Z1355,Z1355⟩,⟨Z2269,(R Z6230 u64 64),Z2269,Z2269⟩,⟨(R (R u60 Z3077 60) u64 64),Z7749,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z530,(R Z4753 u78 78),Z530,Z530⟩,⟨(R u93 Z1496 93),Z5325,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),Z6562,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3335⟩,⟨⟨(R u83 Z967 83),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R Z1759 u97 97) u102 102),Z5550,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u49 Z2682 49),(R Z6730 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3632⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨(R u24 Z1215 24),(R (R Z5002 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z7521 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4383,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1393,(R Z5111 u78 78),Z1393,Z1393⟩,⟨(R u45 Z2312 45),(R Z6369 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3198,(R Z7812 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4799,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5386 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R Z6620 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3413⟩,⟨⟨(R u83 Z1017 83),(R (R Z4926 u12 12) u76 76),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1837,Z5642,Z1837,Z1837⟩,⟨Z2757,Z6864,Z2757,Z2757⟩,Z3691⟩⟩,⟨⟨⟨Z183,Z4035,Z183,Z183⟩,⟨(R u93 Z1286 93),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2181,(R Z6098 u64 64),Z2181,Z2181⟩,⟨(R Z2994 u124 124),(R Z7551 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z390 80),Z4547,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1424,(R Z5179 u78 78),Z1424,Z1424⟩,⟨Z2329,(R Z6398 u64 64),Z2329,Z2329⟩,⟨Z3244,(R Z7852 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z776,Z4824,Z776,Z776⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R Z6650 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩,⟨⟨(R u93 Z1082 93),(R (R Z4945 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5784,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2802,(R Z7009 u104 104),Z2802,Z2802⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1147 u88 88),(R (R Z4968 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2042,Z5986,Z2042,Z2042⟩,⟨Z2843,Z7165,Z2843,Z2843⟩⟩,⟨⟨Z263,(R (R Z4097 u12 12) u76 76),Z263,Z263⟩,⟨Z1336,(R Z5059 u78 78),Z1336,Z1336⟩,⟨(R u99 Z2235 99),Z6192,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u60 Z3055 60),(R Z7717 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4738 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),Z5276,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),(R Z6538 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3315 u124 124)⟩,⟨⟨Z908,Z4883,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5499,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2646 60),(R Z6688 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1203 24),(R (R Z4987 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),Z6022,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7370 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z317,Z4215,Z317,Z317⟩,⟨Z1359,(R Z5089 u78 78),Z1359,Z1359⟩,⟨(R Z2289 u124 124),Z6254,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7799 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4763 u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1500,Z5342,Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6567 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3351⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R (R (R Z4912 u12 12) u76 76) u78 78) u102 102),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1763 u97 97) u102 102),Z5577,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2719 113),Z6761,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u24 Z1219 24),(R (R Z5007 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2165,Z6074,Z2165,Z2165⟩,⟨(R u60 Z2958 60),Z7529,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z354,Z4423,Z354,Z354⟩,⟨(R u83 Z1400 83),(R Z5128 u78 78),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u109 Z2316 109),Z6374,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,Z7825,Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4803,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5407,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R (R Z6627 u64 64) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3424⟩,⟨⟨(R u83 Z1024 83),(R (R Z4931 u12 12) u76 76),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u99 Z1847 99),Z5668,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2771,Z6887,Z2771,Z2771⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),(R (R Z4055 u12 12) u76 76),(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,⟨(R u93 Z1299 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,Z6116,Z2185,Z2185⟩,⟨Z2999,Z7555,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),(R Z4595 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1440,Z5195,Z1440,Z1440⟩,⟨(R u45 Z2333 45),(R Z6502 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3261⟩,⟨⟨(R u80 Z823 80),Z4836,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1590 93),(R Z5445 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z6656,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩,⟨⟨(R u24 Z1106 24),(R (R Z4950 u12 12) u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1937,(R Z5798 u102 102),Z1937,Z1937⟩,⟨(R Z2810 u39 39),(R Z7021 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1157 24),(R (R Z4973 u12 12) u76 76),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2046,(R Z5998 u104 104),Z2046,Z2046⟩,⟨(R u24 Z2850 24),Z7245,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z270,(R (R Z4105 u12 12) u76 76),Z270,Z270⟩,⟨Z1344,(R Z5069 u78 78),Z1344,Z1344⟩,⟨(R u60 Z2245 60),Z6210,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3062 60),(R Z7726 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4742 u12 12) u76 76) u102 102),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1488 93),Z5309,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),Z6544,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3319⟩,⟨⟨Z923,Z4890,Z923,Z923⟩,⟨Z1733,Z5510,Z1733,Z1733⟩,⟨Z2670,(R Z6698 u64 64),Z2670,Z2670⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1207 24),(R (R Z4992 u12 12) u76 76),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2128 109),Z6030,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z7512,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z328,Z4247,Z328,Z328⟩,⟨Z1370,(R Z5096 u78 78),Z1370,Z1370⟩,⟨(R (R Z2294 u76 76) u124 124),Z6274,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3158,(R Z7803 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z551,Z4771,Z551,Z551⟩,⟨(R u29 Z1504 29),Z5351,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2474 80),(R Z6606 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3357⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1829,Z5588,Z1829,Z1829⟩,⟨Z2734,Z6832,Z2734,Z2734⟩,Z3671⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3979 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1224 24),(R (R (R Z5012 u12 12) u76 76) u102 102),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2173,Z6082,Z2173,Z2173⟩,⟨Z2978,(R Z7542 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z360,Z4471,Z360,Z360⟩,⟨(R u83 Z1406 83),(R (R Z5148 u78 78) u102 102),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,Z7835,Z3211,Z3211⟩⟩,⟨⟨(R Z695 u16 16),Z4809,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z5417,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6634,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3452⟩,⟨⟨Z1031,(R (R Z4936 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u99 Z1854 99),Z5701,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2781 u102 102),Z6948,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4065 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1310,(R (R Z5041 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨(R u60 Z3009 60),(R Z7566 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4619 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5208,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),Z6510,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3294⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4842,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1594 93),(R Z5464 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z6664,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3531⟩,⟨⟨Z1114,(R (R Z4954 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1946,Z5839,Z1946,Z1946⟩,⟨(R u103 Z2816 103),Z7085,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1139,(R (R Z4960 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5954,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2827 103),(R Z7120 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4075 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,(R (R Z5047 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u99 Z2217 99),Z6152,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3041,(R Z7706 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z455,Z4719,Z455,Z455⟩,⟨(R u29 Z1469 29),Z5222,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),Z6520,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3305⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4861,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),(R Z5474 u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2558 113),Z6676,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u83 Z1187 83),(R (R Z4979 u12 12) u76 76),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R Z2053 u39 39),Z6008,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2861 u64 64),Z7280,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4119 u12 12) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1352,(R Z5078 u78 78),Z1352,Z1352⟩,⟨(R u60 Z2256 60),Z6222,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7746 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4749 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1493 93),Z5320,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6554,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3328⟩,⟨⟨(R Z931 u81 81),(R (R (R Z4905 u12 12) u76 76) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1752,Z5526,Z1752,Z1752⟩,⟨(R (R Z2678 u115 115) u124 124),Z6713,(R (R Z2678 u115 115) u124 124),(R (R Z2678 u115 115) u124 124)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1212 24),(R (R Z4998 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2151,Z6048,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z7518,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4335 u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u83 Z1388 83),(R Z5102 u78 78),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u45 Z2303 45),Z6360,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3195,(R Z7808 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z4789,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u29 Z1509 29),(R Z5373 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2491 49),(R Z6614 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3382⟩,⟨⟨(R u24 Z1007 24),(R (R Z4923 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1834,(R Z5621 u102 102),Z1834,Z1834⟩,⟨Z2749,(R Z6857 u104 104),Z2749,Z2749⟩,Z3679⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4009,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z6092,Z2178,Z2178⟩,⟨Z2991,Z7548,Z2991,Z2991⟩⟩,⟨⟨Z380,Z4527,Z380,Z380⟩,⟨Z1418,(R (R Z5160 u78 78) u102 102),Z1418,Z1418⟩,⟨(R u109 Z2325 109),Z6392,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,Z7844,Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),Z4819,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5430,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),Z6644,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩,⟨⟨(R u93 Z1070 93),(R (R Z4941 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u104 104),(R Z5760 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2786 u102 102),(R Z6991 u64 64),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3794,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1144 u88 88),(R (R Z4965 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5966,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R Z2835 u115 115),(R Z7145 u104 104),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z256,(R (R (R Z4085 u12 12) u76 76) u102 102),Z256,Z256⟩,⟨Z1330,(R (R Z5053 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u99 Z2229 99),Z6178,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R Z3049 u115 115) u124 124),(R (R Z7711 u64 64) u104 104),(R (R Z3049 u115 115) u124 124),(R (R Z3049 u115 115) u124 124)⟩⟩,⟨⟨Z476,(R (R Z4735 u12 12) u76 76),Z476,Z476⟩,⟨(R u29 Z1476 29),(R Z5249 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z6528,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3312 u124 124)⟩,⟨⟨Z905,(R Z4870 u102 102),Z905,Z905⟩,⟨(R u80 Z1651 80),(R Z5479 u102 102),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2586 49),Z6682,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z1193 83),(R (R Z4984 u12 12) u76 76),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u45 Z2084 45),Z6016,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R Z7312 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z300,(R Z4163 u78 78),Z300,Z300⟩,⟨Z1356,(R Z5086 u78 78),Z1356,Z1356⟩,⟨Z2270,(R Z6232 u64 64),Z2270,Z2270⟩,⟨(R (R u60 Z3078 60) u64 64),Z7761,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z531,(R Z4756 u78 78),Z531,Z531⟩,⟨(R u93 Z1497 93),Z5334,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2457 u16 16),Z6564,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3337⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z5553 u102 102),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 Z2708 113),(R Z6740 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1216 24),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2157,Z6064,Z2157,Z2157⟩,⟨Z2942,(R Z7523 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z346 103),(R Z4387 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u83 Z1394 83),(R Z5113 u78 78),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u109 Z2313 109),(R Z6370 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3199,(R (R Z7814 u64 64) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4800,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),Z5398,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2495 49),(R Z6622 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3417⟩,⟨⟨(R u83 Z1018 83),(R (R Z4927 u12 12) u76 76),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1838,Z5643,Z1838,Z1838⟩,⟨Z2762,(R Z6868 u64 64),Z2762,Z2762⟩,Z3696⟩⟩,⟨⟨⟨Z186,Z4043,Z186,Z186⟩,⟨(R u93 Z1287 93),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R Z6100 u64 64),Z2182,Z2182⟩,⟨(R Z2995 u124 124),Z7552,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4575,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 Z1426 60),(R Z5181 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),(R Z6400 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨(R u80 Z811 80),Z4825,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1581 93),Z5439,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z6651 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩,⟨⟨(R u93 Z1083 93),(R (R Z4946 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1925,Z5785,Z1925,Z1925⟩,⟨Z2805,(R Z7011 u104 104),Z2805,Z2805⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3810,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,(R (R Z4969 u12 12) u76 76),Z1148,Z1148⟩,⟨Z2043,Z5988,Z2043,Z2043⟩,⟨(R u24 Z2844 24),Z7204,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z264,(R (R Z4099 u12 12) u76 76),Z264,Z264⟩,⟨Z1341,(R Z5060 u78 78),Z1341,Z1341⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨(R u60 Z3056 60),Z7719,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z495,(R (R Z4739 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1485 93),(R Z5283 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R Z6539 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3316 u124 124)⟩,⟨⟨Z920,Z4885,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5501,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2651,Z6690,Z2651,Z2651⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1204 24),(R (R Z4989 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2116 109),Z6024,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7376 u64 64) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4219 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1360,(R Z5090 u78 78),Z1360,Z1360⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6262 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7800 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4764 u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),Z5345,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6568 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R (R Z4914 u12 12) u76 76) u78 78),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5579,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2720 113),(R Z6798 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3653⟩⟩,⟨⟨⟨Z147,Z3886,Z147,Z147⟩,⟨(R u24 Z1220 24),(R (R Z5008 u12 12) u76 76),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2166,Z6076,Z2166,Z2166⟩,⟨(R u60 Z2959 60),(R Z7539 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4427,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u83 Z1401 83),(R Z5136 u78 78),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u109 Z2317 109),Z6376,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,(R Z7826 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z692 u16 16),(R Z4804 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,Z5408,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3425⟩,⟨⟨(R u83 Z1025 83),(R (R Z4932 u12 12) u76 76),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u99 Z1848 99),(R Z5674 u102 102),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2773,(R Z6893 u104 104),Z2773,Z2773⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),(R (R Z4059 u12 12) u76 76),(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,⟨(R Z1304 u81 81),(R (R Z5037 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2186,Z6128,Z2186,Z2186⟩,⟨(R u60 Z3000 60),(R Z7556 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4599 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1441,Z5197,Z1441,Z1441⟩,⟨(R u45 Z2334 45),(R Z6504 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3263⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4837,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1591 93),Z5452,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z6658,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨(R u24 Z1107 24),(R (R Z4951 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,(R Z5800 u102 102),Z1940,Z1940⟩,⟨(R Z2811 u39 39),Z7029,(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1158 24),(R (R Z4974 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2047,(R Z6000 u104 104),Z2047,Z2047⟩,⟨Z2852,(R Z7265 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z273,(R (R Z4107 u12 12) u76 76),Z273,Z273⟩,⟨Z1345,(R Z5072 u78 78),Z1345,Z1345⟩,⟨(R u60 Z2248 60),Z6212,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3066 60),Z7727,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4744 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1489 93),Z5312,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6546,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3320⟩,⟨⟨Z924,Z4896,Z924,Z924⟩,⟨Z1734,Z5515,Z1734,Z1734⟩,⟨Z2673,(R Z6706 u64 64),Z2673,Z2673⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1208 24),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2133 u97 97),Z6034,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2901 49),(R Z7514 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z329,Z4261,Z329,Z329⟩,⟨Z1376,(R Z5097 u78 78),Z1376,Z1376⟩,⟨(R u45 Z2297 45),Z6278,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3179 u64 64),(R Z7804 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z554,Z4777,Z554,Z554⟩,⟨(R u29 Z1505 29),Z5357,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2477 80),(R Z6607 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3359⟩,⟨⟨(R u24 Z1002 24),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1830,Z5592,Z1830,Z1830⟩,⟨Z2742,Z6834,Z2742,Z2742⟩,Z3672⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3983,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1225 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2174,Z6084,Z2174,Z2174⟩,⟨Z2979,(R Z7543 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u24 Z363 24),(R Z4479 u102 102),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1409,(R Z5153 u78 78),Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),Z7837,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,Z4812,Z724,Z724⟩,⟨(R u29 Z1557 29),Z5418,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z6636,Z2522,Z2522⟩,Z3454⟩,⟨⟨Z1035,(R (R Z4937 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1858,Z5713,Z1858,Z1858⟩,⟨Z2782,(R Z6951 u104 104),Z2782,Z2782⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4067 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1311,(R (R Z5042 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2192,Z6144,Z2192,Z2192⟩,⟨Z3011,(R Z7689 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z440 65),Z4651,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5210,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2338 45),Z6512,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3298⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4845,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1595 93),Z5466,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),Z6666,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536⟩,⟨⟨Z1120,(R (R Z4955 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1947,Z5842,Z1947,Z1947⟩,⟨Z2817,(R Z7087 u104 104),Z2817,Z2817⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1140,(R (R Z4961 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5956,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2828,Z7121,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4077 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1323,(R (R Z5049 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u99 Z2220 99),Z6158,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3044,(R Z7707 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z459,Z4731,Z459,Z459⟩,⟨(R u29 Z1471 29),Z5233,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6522,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3306⟩,⟨⟨Z883,Z4864,Z883,Z883⟩,⟨(R u80 Z1642 80),(R Z5475 u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2574,Z6678,Z2574,Z2574⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,(R (R Z4980 u12 12) u76 76),Z1190,Z1190⟩,⟨(R Z2055 u39 39),Z6010,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2867,Z7285,Z2867,Z2867⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4123 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1353,(R (R Z5079 u78 78) u102 102),Z1353,Z1353⟩,⟨(R u60 Z2259 60),Z6224,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7747 u64 64) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4750 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1494 93),Z5322,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z6558,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3331⟩,⟨⟨(R Z932 u81 81),(R (R (R Z4906 u12 12) u76 76) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1753,Z5544,Z1753,Z1753⟩,⟨(R (R Z2679 u115 115) u124 124),(R Z6723 u104 104),(R (R Z2679 u115 115) u124 124),(R (R Z2679 u115 115) u124 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1213 24),(R (R Z5000 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2152,Z6058,Z2152,Z2152⟩,⟨(R u113 Z2928 113),Z7519,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,Z4347,Z340,Z340⟩,⟨Z1390,(R Z5109 u78 78),Z1390,Z1390⟩,⟨(R u45 Z2305 45),Z6362,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3196,(R Z7810 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R Z4790 u102 102),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u29 Z1510 29),Z5378,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),(R Z6616 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3385⟩,⟨⟨(R u24 Z1008 24),(R (R Z4924 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1835,(R Z5623 u102 102),Z1835,Z1835⟩,⟨Z2750,(R (R Z6862 u64 64) u104 104),Z2750,Z2750⟩,Z3689⟩⟩,⟨⟨⟨Z179,Z4011,Z179,Z179⟩,⟨Z1278,(R (R (R Z5022 u12 12) u76 76) u102 102),Z1278,Z1278⟩,⟨Z2179,Z6094,Z2179,Z2179⟩,⟨Z2992,Z7549,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z381 80),Z4531,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u60 Z1420 60),(R (R Z5163 u78 78) u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2326 109),Z6394,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3242,Z7846,Z3242,Z3242⟩⟩,⟨⟨(R u80 Z755 80),Z4821,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),Z5433,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z6646,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩,⟨⟨(R u93 Z1076 93),(R (R Z4942 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z5770,Z1871,Z1871⟩,⟨Z2787,(R Z6993 u104 104),Z2787,Z2787⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1145 u88 88),(R (R Z4966 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5974,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,(R (R Z7151 u64 64) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z261,(R (R (R Z4087 u12 12) u76 76) u102 102),Z261,Z261⟩,⟨Z1333,(R (R Z5056 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u99 Z2230 99),Z6180,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R Z3050 u115 115) u124 124),Z7712,(R (R Z3050 u115 115) u124 124),(R (R Z3050 u115 115) u124 124)⟩⟩,⟨⟨Z477,(R (R Z4736 u12 12) u76 76),Z477,Z477⟩,⟨(R u29 Z1477 29),Z5257,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),(R Z6530 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3313 u124 124)⟩,⟨⟨Z906,(R Z4872 u102 102),Z906,Z906⟩,⟨(R Z1654 u88 88),Z5492,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2628,Z6683,Z2628,Z2628⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1198 u88 88),(R (R Z4985 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2107,Z6018,Z2107,Z2107⟩,⟨(R Z2888 u88 88),Z7313,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z308,(R Z4175 u78 78),Z308,Z308⟩,⟨Z1357,(R Z5087 u78 78),Z1357,Z1357⟩,⟨Z2273,Z6238,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7797 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4758 u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1498 93),Z5336,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6565 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3339⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R (R Z4910 u12 12) u76 76) u78 78),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R (R Z1761 u97 97) u102 102),Z5573,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2713 113),Z6741,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1217 24),(R (R Z5005 u12 12) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2159,(R Z6070 u104 104),Z2159,Z2159⟩,⟨Z2946,Z7524,Z2946,Z2946⟩⟩,⟨⟨(R Z347 u67 67),Z4405,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u83 Z1395 83),(R Z5114 u78 78),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u109 Z2314 109),(R Z6371 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3202,(R (R Z7817 u64 64) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4801,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5403,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),(R Z6624 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3418⟩,⟨⟨(R u83 Z1019 83),(R (R (R Z4928 u12 12) u76 76) u102 102),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R Z1839 u35 35),Z5645,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2764,Z6870,Z2764,Z2764⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4047,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R u93 Z1292 93),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨(R Z2996 u124 124),Z7553,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z406,Z4583,Z406,Z406⟩,⟨(R u60 Z1428 60),(R Z5188 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2331 45),Z6494,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3259⟩,⟨⟨(R u80 Z812 80),Z4826,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1582 93),Z5441,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),(R Z6652 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨(R Z1091 u81 81),(R (R Z4947 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1934,Z5788,Z1934,Z1934⟩,⟨(R Z2808 u39 39),(R (R Z7015 u64 64) u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1151 24),(R (R (R Z4970 u12 12) u76 76) u102 102),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2044,Z5990,Z2044,Z2044⟩,⟨Z2846,(R Z7207 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z265,(R (R Z4101 u12 12) u76 76),Z265,Z265⟩,⟨Z1342,(R Z5061 u78 78),Z1342,Z1342⟩,⟨Z2242,(R Z6202 u104 104),Z2242,Z2242⟩,⟨(R u60 Z3060 60),(R Z7722 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z505,(R (R Z4740 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1486 93),(R Z5284 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6540 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3317⟩,⟨⟨Z921,Z4887,Z921,Z921⟩,⟨Z1712,Z5505,Z1712,Z1712⟩,⟨Z2666,Z6692,Z2666,Z2666⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1205 24),(R (R Z4990 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2121 109),(R Z6026 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7390,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z324 u39 39),Z4235,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1363,(R Z5092 u78 78),Z1363,Z1363⟩,⟨(R (R Z2292 u76 76) u124 124),Z6270,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7801 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4766 u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1502 29),Z5347,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2471 80),(R Z6602 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3353⟩,⟨⟨Z989,(R (R (R Z4915 u12 12) u76 76) u78 78),Z989,Z989⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5580,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2726 113),Z6801,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3654⟩⟩,⟨⟨⟨Z148,(R (R Z3973 u12 12) u76 76),Z148,Z148⟩,⟨(R u24 Z1221 24),(R (R Z5010 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2171,Z6078,Z2171,Z2171⟩,⟨(R u60 Z2962 60),(R Z7540 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z357,(R Z4435 u102 102),Z357,Z357⟩,⟨(R u83 Z1403 83),(R Z5137 u78 78),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u109 Z2318 109),Z6378,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,(R Z7832 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z693 u16 16),Z4806,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),Z5410,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6630,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3427⟩,⟨⟨Z1029,(R (R Z4933 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u99 Z1852 99),Z5694,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2775,(R Z6900 u64 64),Z2775,Z2775⟩,Z3710⟩⟩,⟨⟨⟨Z194,(R (R Z4061 u12 12) u76 76),Z194,Z194⟩,⟨Z1307,(R (R Z5038 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2187,Z6130,Z2187,Z2187⟩,⟨(R u60 Z3005 60),Z7559,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4607 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1444,Z5206,Z1444,Z1444⟩,⟨(R u45 Z2335 45),Z6506,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3292⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4839,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1592 93),Z5453,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),Z6660,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩,⟨⟨(R u24 Z1108 24),(R (R Z4952 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,(R Z5803 u102 102),Z1943,Z1943⟩,⟨(R Z2812 u39 39),(R Z7033 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3818,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1164,(R (R Z4975 u12 12) u76 76),Z1164,Z1164⟩,⟨Z2048,Z6002,Z2048,Z2048⟩,⟨(R u24 Z2853 24),(R (R Z7271 u64 64) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z276,(R (R Z4113 u12 12) u76 76),Z276,Z276⟩,⟨Z1347,(R Z5073 u78 78),Z1347,Z1347⟩,⟨(R u60 Z2250 60),Z6214,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3067 60),(R Z7731 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4745 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1490 93),Z5314,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6548,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3321⟩,⟨⟨Z926,Z4900,Z926,Z926⟩,⟨Z1735,Z5517,Z1735,Z1735⟩,⟨(R (R Z2675 u115 115) u124 124),(R Z6708 u64 64),(R (R Z2675 u115 115) u124 124),(R (R Z2675 u115 115) u124 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1209 24),(R (R Z4995 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨(R u49 Z2907 49),Z7515,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4263,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1381 u19 19),(R Z5098 u78 78),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u45 Z2298 45),Z6286,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),(R Z7805 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z557,Z4782,Z557,Z557⟩,⟨(R u29 Z1506 29),Z5358,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2480 80),(R Z6608 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3372⟩,⟨⟨Z1003,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1003,Z1003⟩,⟨Z1831,Z5610,Z1831,Z1831⟩,⟨Z2743,(R Z6838 u64 64),Z2743,Z2743⟩,Z3674⟩⟩,⟨⟨⟨Z164,Z3991,Z164,Z164⟩,⟨(R u24 Z1226 24),(R (R Z5015 u12 12) u76 76),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2175,Z6086,Z2175,Z2175⟩,⟨Z2982,(R Z7544 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u24 Z365 24),Z4499,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1413,(R Z5155 u78 78),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3233 u64 64),Z7838,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4813,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5422 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z6638,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3455⟩,⟨⟨(R Z1041 u88 88),(R (R Z4938 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1859,(R Z5754 u102 102),Z1859,Z1859⟩,⟨(R Z2783 u102 102),Z6952,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4069 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z5043 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2199,Z6146,Z2199,Z2199⟩,⟨Z3018,Z7690,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4659,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5212,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2339 45),Z6514,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3299⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4847,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z6670 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3545⟩,⟨⟨Z1127,(R (R Z4956 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1948,Z5859,Z1948,Z1948⟩,⟨(R u103 Z2821 103),Z7088,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1142 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5958,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2829 103),(R Z7127 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z244,(R (R Z4079 u12 12) u76 76),Z244,Z244⟩,⟨Z1327,(R (R Z5050 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u99 Z2223 99),Z6160,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z3046 u115 115) u124 124),(R Z7709 u104 104),(R (R Z3046 u115 115) u124 124),(R (R Z3046 u115 115) u124 124)⟩⟩,⟨⟨Z465,(R (R (R Z4733 u12 12) u76 76) u78 78),Z465,Z465⟩,⟨(R u29 Z1472 29),Z5246,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3310⟩,⟨⟨Z894,Z4867,Z894,Z894⟩,⟨(R u80 Z1644 80),(R Z5476 u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2576 49),Z6680,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z1191 83),(R (R Z4981 u12 12) u76 76),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2056,Z6012,Z2056,Z2056⟩,⟨Z2868,(R Z7291 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4151 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1354,(R Z5082 u78 78),Z1354,Z1354⟩,⟨(R Z2264 u12 12),Z6226,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7748,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z529,(R Z4752 u78 78),Z529,Z529⟩,⟨(R u93 Z1495 93),Z5323,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6560,Z2435,Z2435⟩,Z3333⟩,⟨⟨(R Z933 u81 81),(R (R (R Z4907 u12 12) u76 76) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1758,Z5547,Z1758,Z1758⟩,⟨Z2681,Z6724,Z2681,Z2681⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1214 24),(R (R Z5001 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2154,Z6060,Z2154,Z2154⟩,⟨(R u113 Z2933 113),Z7520,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4363,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u83 Z1391 83),(R Z5110 u78 78),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u45 Z2306 45),Z6364,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3197,(R (R Z7811 u64 64) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z618,Z4795,Z618,Z618⟩,⟨(R u93 Z1527 93),Z5380,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),(R Z6618 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3390⟩,⟨⟨Z1009,(R (R Z4925 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1836,Z5639,Z1836,Z1836⟩,⟨Z2754,Z6863,Z2754,Z2754⟩,Z3690⟩⟩,⟨⟨⟨Z180,(R Z4015 u102 102),Z180,Z180⟩,⟨(R u93 Z1281 93),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2180,Z6096,Z2180,Z2180⟩,⟨(R Z2993 u124 124),Z7550,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z384 80),Z4539,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u60 Z1422 60),(R (R Z5164 u78 78) u102 102),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2328 109),Z6396,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3243,(R Z7848 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u80 Z758 80),Z4822,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),(R Z5434 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),Z6648,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3463⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4943 u12 12) u76 76) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5772,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,Z6994,Z2796,Z2796⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1146,(R (R Z4967 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2041,Z5976,Z2041,Z2041⟩,⟨Z2841,(R Z7157 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z262,(R (R Z4095 u12 12) u76 76),Z262,Z262⟩,⟨Z1335,(R Z5057 u78 78),Z1335,Z1335⟩,⟨(R u99 Z2232 99),Z6190,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u60 Z3054 60),Z7713,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z478,(R (R Z4737 u12 12) u76 76),Z478,Z478⟩,⟨(R u29 Z1483 29),Z5275,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R Z6532 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3314⟩,⟨⟨Z907,(R Z4875 u102 102),Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5493,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2645 60),Z6684,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1202 24),(R (R Z4986 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2110 109),Z6020,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7356,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z314,(R Z4183 u78 78),Z314,Z314⟩,⟨Z1358,(R Z5088 u78 78),Z1358,Z1358⟩,⟨Z2279,Z6240,Z2279,Z2279⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7798 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4761 u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1499 93),Z5341,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6566 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3341⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R (R Z4911 u12 12) u76 76) u78 78),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1762 u97 97),Z5576,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2714 113),(R Z6747 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1218 24),(R (R Z5006 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2162,(R Z6072 u104 104),Z2162,Z2162⟩,⟨(R u60 Z2947 60),Z7525,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z353,Z4407,Z353,Z353⟩,⟨Z1396,(R Z5117 u78 78),Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R Z6372 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,Z7819,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4802,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5404,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2498 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3422⟩,⟨⟨(R u83 Z1023 83),(R (R Z4930 u12 12) u76 76),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u99 Z1846 99),Z5648,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2769,Z6876,Z2769,Z2769⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z4051 u12 12) u76 76) u78 78),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u93 Z1293 93),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,Z6114,Z2184,Z2184⟩,⟨(R Z2998 u124 124),Z7554,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4587,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1431 60),(R Z5192 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2332 45),Z6496,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3260⟩,⟨⟨(R u80 Z813 80),Z4831,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1583 93),Z5442,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨Z1095,(R (R Z4948 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1936,(R Z5796 u102 102),Z1936,Z1936⟩,⟨Z2809,Z7017,Z2809,Z2809⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1152 24),(R (R Z4972 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2045,Z5992,Z2045,Z2045⟩,⟨(R u24 Z2847 24),Z7209,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z267,(R (R Z4103 u12 12) u76 76),Z267,Z267⟩,⟨Z1343,(R (R Z5064 u78 78) u102 102),Z1343,Z1343⟩,⟨Z2243,Z6206,Z2243,Z2243⟩,⟨(R u60 Z3061 60),Z7725,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4741 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1487 93),Z5302,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),Z6542,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3318⟩,⟨⟨Z922,Z4888,Z922,Z922⟩,⟨Z1723,Z5508,Z1723,Z1723⟩,⟨Z2667,Z6694,Z2667,Z2667⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1206 24),(R (R Z4991 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2122 109),(R Z6028 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,(R Z7397 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z325 u39 39),Z4239,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1364,(R (R Z5093 u78 78) u102 102),Z1364,Z1364⟩,⟨(R (R Z2293 u76 76) u124 124),Z6272,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7802 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z550,(R Z4767 u78 78),Z550,Z550⟩,⟨(R u29 Z1503 29),Z5350,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2473,(R Z6604 u104 104),Z2473,Z2473⟩,Z3355⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2731,(R Z6831 u104 104),Z2731,Z2731⟩,Z3656⟩⟩,⟨⟨⟨Z160,(R (R Z3975 u12 12) u76 76),Z160,Z160⟩,⟨(R u24 Z1222 24),(R (R Z5011 u12 12) u76 76),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2172,Z6080,Z2172,Z2172⟩,⟨Z2965,(R Z7541 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z359 24),Z4455,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u83 Z1404 83),(R Z5146 u78 78),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z7833,Z3209,Z3209⟩⟩,⟨⟨(R Z694 u16 16),Z4807,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z5411,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6632,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨Z1030,(R (R Z4935 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u99 Z1853 99),Z5697,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2778,Z6903,Z2778,Z2778⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4063 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R (R Z5040 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2188,(R Z6138 u104 104),Z2188,Z2188⟩,⟨(R u60 Z3006 60),Z7564,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4615 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1450,Z5207,Z1450,Z1450⟩,⟨(R u45 Z2336 45),Z6508,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3293⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4840 u102 102),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1593 93),Z5462,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z6662,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩,⟨⟨(R u24 Z1111 24),(R (R Z4953 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1945,(R Z5806 u102 102),Z1945,Z1945⟩,⟨Z2815,Z7084,Z2815,Z2815⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,⟨(R Z1174 u19 19),(R (R Z4977 u12 12) u76 76),(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z2050,Z6004,Z2050,Z2050⟩,⟨(R u24 Z2856 24),Z7275,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z285,(R (R Z4115 u12 12) u76 76),Z285,Z285⟩,⟨Z1348,(R Z5075 u78 78),Z1348,Z1348⟩,⟨Z2253,Z6218,Z2253,Z2253⟩,⟨(R u60 Z3068 60),(R Z7732 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4746 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1491 93),Z5317,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6550,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3323⟩,⟨⟨Z927,Z4903,Z927,Z927⟩,⟨Z1736,Z5520,Z1736,Z1736⟩,⟨(R (R Z2676 u115 115) u124 124),(R Z6710 u64 64),(R (R Z2676 u115 115) u124 124),(R (R Z2676 u115 115) u124 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1210 24),(R (R Z4996 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2146,Z6038,Z2146,Z2146⟩,⟨Z2916,Z7516,Z2916,Z2916⟩⟩,⟨⟨Z334,Z4319,Z334,Z334⟩,⟨(R Z1382 u19 19),(R Z5100 u78 78),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u45 Z2299 45),(R Z6292 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),(R Z7806 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z4784,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R u29 Z1507 29),Z5371,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u104 104),(R Z6610 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3373⟩,⟨⟨Z1004,(R (R Z4921 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1832,Z5613,Z1832,Z1832⟩,⟨Z2744,Z6841,Z2744,Z2744⟩,Z3675⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3999,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1227 24),(R (R Z5017 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2176,Z6088,Z2176,Z2176⟩,⟨Z2989,(R (R Z7545 u64 64) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u24 Z369 24),Z4507,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1414,(R (R Z5158 u78 78) u102 102),Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6388,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),(R Z7841 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4816,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),Z5427,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),Z6640,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨Z1042,(R (R Z4939 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1860,(R Z5757 u102 102),Z1860,Z1860⟩,⟨(R Z2784 u102 102),Z6953,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4071 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,(R (R Z5045 u12 12) u76 76),Z1317,Z1317⟩,⟨(R Z2210 u35 35),Z6148,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3037,(R Z7696 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z446 65),Z4679,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5218,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2356 109),Z6516,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3300⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4848,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1611 24),Z5471,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2556 113),(R Z6672 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨Z1128,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1128,Z1128⟩,⟨Z1949,Z5871,Z1949,Z1949⟩,⟨Z2822,Z7089,Z2822,Z2822⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35106 ok35106)
