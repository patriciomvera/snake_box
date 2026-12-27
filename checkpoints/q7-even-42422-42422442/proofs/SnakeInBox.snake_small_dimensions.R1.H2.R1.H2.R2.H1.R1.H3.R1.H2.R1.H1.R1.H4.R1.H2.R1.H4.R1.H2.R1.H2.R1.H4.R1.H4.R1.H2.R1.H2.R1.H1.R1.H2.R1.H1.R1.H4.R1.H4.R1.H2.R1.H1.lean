import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s31695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 1062963868517138464) (lf 57349)) (node (lf 8191210140077751713934) (lf 9298122867041077215256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 1008918473160097856) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1153011673687425032) (lf 7449976939) (lf 7449976939))) (node (node (lf 1122313) (lf 13087522846) (lf 1153040262869221412) (lf 1122313)) (node (lf 59926403964941) (lf 7896125283639350624284) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 1130504671069667342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986896983) (lf 140746883858444) (lf 7986896983) (lf 7986896983))) (node (node (lf 82814444134824463330082835) (lf 963877534855512118) (lf 7674737355146901635140) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 123151745138728) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 140754334023716) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260685) (lf 9002893891570336563214) (lf 3260685) (lf 3260685))) (node (node (lf 31337759301641) (lf 711652308303462424) (lf 9076897090125446414440) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 16912449580) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 140754334580840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 140747554947094) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 89620398735384) (lf 1108015258624950304) (lf 1335435)) (node (lf 319523) (lf 85766202261532) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 138552156323916) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598604) (lf 9076626821371245559816) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 900803497552822404) (lf 1335336) (lf 7674728331454972461094) (lf 900803497552822404)) (node (lf 12282405043) (lf 1134993975837786142) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 1130522263658627092) (lf 6510223433) (lf 6510223433)) (node (lf 7986815065) (lf 1153022669072302092) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516339658901) (lf 918844280247222307) (lf 9076843027138708570180) (lf 99516339658901)) (node (lf 31339772813353) (lf 117653516058664) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 1130522266074546232) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 1153049057485979662) (lf 3408159) (lf 3408159))) (node (node (lf 101715094462613) (lf 83565971079192) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 524334) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7305541231908302716936) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 9076770944255903072278) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 89620666974236) (lf 7674674287159932289060) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1134992876326191132) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035269) (lf 1130504670667014152) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105583) (lf 8707800026287440527368) (lf 2105583) (lf 2105583))) (node (node (lf 13758472331) (lf 117658683621420) (lf 9076861025044543668262) (lf 13758472331)) (node (lf 93091568025198314593222676) (lf 98966650126366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 138001863180320) (lf 1761367) (lf 1761367)) (node (lf 1711436585126035516) (lf 675618011578810382) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84022336846697872777953286) (lf 1135019264605519939) (lf 8781695123058330501190) (lf 84022336846697872777953286)) (node (lf 4362543145) (lf 1135030259721961512) (lf 4362543145) (lf 4362543145)) (node (lf 16980386013) (lf 1130533261996294212) (lf 16980386013) (lf 16980386013)) (node (lf 3326247) (lf 6789140490831622602772) (lf 3326247) (lf 3326247))) (node (node (lf 253979) (lf 1008889885857529880) (lf 253979) (lf 253979)) (node (lf 1441187619047702560) (lf 8264961099116549947444) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906676933) (lf 7305577260705321746440) (lf 15906676933) (lf 15906676933)) (node (lf 3539297) (lf 936839987327189024) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1543626759) (lf 963859940924637212) (lf 8707755005684329529380) (lf 1543626759)) (node (lf 57727112241189) (lf 9297969746852769595420) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 1130484879725854732) (lf 13758980235) (lf 13758980235)) (node (lf 16577896691) (lf 9076897037348888281096) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722761) (lf 138546787147822) (lf 8781587028970692018232) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 117658348077086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 17181925408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 7969732108252646506510) (lf 3195139) (lf 3195139))) (node (node (lf 118209782210711) (lf 702645107438092312) (lf 8781713142954398154832) (lf 118209782210711)) (node (lf 417835) (lf 12214255660) (lf 417835) (lf 417835)) (node (lf 1585320401054597152) (lf 1130533262801600592) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359031) (lf 1153029266679037972) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663780156267462668) (lf 10201071640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 1008906378532094006) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 882780298318970888) (lf 16040927463) (lf 16040927463)) (node (lf 3424633) (lf 936856480001851424) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 734172511369134104) (lf 140751447654432) (lf 286739)) (node (lf 35736342749209) (lf 711654506118758428) (lf 35736342749209) (lf 35736342749209)) (node (lf 40136939708425) (lf 16912449600) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 7969741112153366380552) (lf 1941613) (lf 1941613))) (node (node (lf 9740205143286557491204) (lf 1008913529518686238) (lf 1153049058962374692) (lf 9740205143286557491204)) (node (lf 11068532865973856059404) (lf 138548935098396) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898083468) (lf 1130531059349127182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974903) (lf 8560027917512914272268) (lf 974903) (lf 974903))) (node (node (lf 14161207443) (lf 109962102112320) (lf 1153030369411907652) (lf 14161207443)) (node (lf 135802102669463) (lf 900818886352863272) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687640) (lf 1130517866820010022) (lf 123159866687640) (lf 123159866687640)) (node (lf 3277077) (lf 9002902898769591320590) (lf 3277077) (lf 3277077))) (node (node (lf 31338296188949) (lf 7895918115857467949080) (lf 1153052362329145452) (lf 31338296188949)) (node (lf 4362575901) (lf 98960341893166) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 1130538762238869612) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 8560027923010472411158) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 918817891968114712) (lf 140753863868448) (lf 7158066364012550996100)) (node (lf 1368227) (lf 963856087935942684) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 138552827412566) (lf 57730333745161) (lf 57730333745161)) (node (lf 909415) (lf 7969876220142187741192) (lf 909415) (lf 909415))) (node (node (lf 9597722763) (lf 10939121708) (lf 8560226090190170095654) (lf 9597722763)) (node (lf 1482805) (lf 10603560990) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1130537656821645332) (lf 14027432137) (lf 14027432137)) (node (lf 7852597305) (lf 1153030365653811212) (lf 7852597305) (lf 7852597305))) (node (node (lf 702645114753925252) (lf 963880282359513160) (lf 1153056757691367492) (lf 702645114753925252)) (node (lf 35737953558553) (lf 13422362664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 1130537659237564472) (lf 1728715) (lf 1728715)) (node (lf 3522847) (lf 9076897040647423164430) (lf 3522847) (lf 3522847))) (node (node (lf 119309428007063) (lf 918817891967926296) (lf 119309428007063) (lf 119309428007063)) (node (lf 532543) (lf 13422362670) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 1152998479547695112) (lf 7047258149) (lf 7047258149)) (node (lf 3490135) (lf 9076897045045469675542) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 107212853067804) (lf 8781478931584518651940) (lf 10000375941)) (node (lf 56628003282983) (lf 918820090991198236) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595131529) (lf 1130512367248523272) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248919761) (lf 8560262102494514708488) (lf 17248919761) (lf 17248919761))) (node (node (lf 13758603405) (lf 107214463729710) (lf 9076897053841562697766) (lf 13758603405)) (node (lf 134702322573461) (lf 7896026205547059920926) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 138002668584992) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872513900345000124) (lf 891790796242812942) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615582834835) (lf 15033172003) (lf 9076861042636729712710) (lf 100615582834835)) (node (lf 101717040857240) (lf 376876) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353181) (lf 140754334285892) (lf 16980353181) (lf 16980353181)) (node (lf 3391789) (lf 8560027921910960783380) (lf 3391789) (lf 3391789))) (node (node (lf 1302683) (lf 7379508360984463310872) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 1008905279020466228) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 8707529810309797806088) (lf 15369543845) (lf 15369543845)) (node (lf 3309923) (lf 1071947978161569824) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764917767) (lf 1008913529384468508) (lf 1153030367264423972) (lf 4764917767)) (node (lf 31338833158153) (lf 7896026204447548293148) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 1130511268005314572) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 1152999579327774732) (lf 2007157) (lf 2007157))) (node (node (lf 1712271) (lf 12080144436) (lf 9002983986652628320312) (lf 1712271)) (node (lf 34638441930791) (lf 3087368232) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 891802890870751259) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 9002749776382260445198) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551489900690) (lf 6715317487938654404632) (lf 1153052360450097232) (lf 7896026205551489900690)) (node (lf 1548459) (lf 112155286831148) (lf 1548459) (lf 1548459)) (node (lf 123709890961617) (lf 140754334384208) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391803) (lf 9076734914359372414996) (lf 3391803) (lf 3391803))) (node (node (lf 990895282651873420) (lf 7527172385566955733016) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026930679425286276) (lf 7896107283534492270646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 1044909887320227848) (lf 16577847527) (lf 16577847527)) (node (lf 3219847) (lf 1098986069003108384) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 107212584583192) (lf 1108004263508508704) (lf 1204357)) (node (lf 53328528777241) (lf 86871887822876) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745223) (lf 8265060189303468556360) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792429613) (lf 9002758780282980319240) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9740205152083657170948) (lf 98966985670696) (lf 9076870031144286797860) (lf 9740205152083657170948)) (node (lf 11142112669538808283150) (lf 86864505929758) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449747471) (lf 140754333843470) (lf 7449747471) (lf 7449747471)) (node (lf 135805928259766) (lf 7674593209172499939340) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 29139004497941) (lf 524323) (lf 9002947964452679057476) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 100059853537320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 1130533259983028262) (lf 761939) (lf 761939)) (node (lf 3424537) (lf 8707800029585975410702) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846101) (lf 810731499300388888) (lf 1153056760509939822) (lf 48932092846101)) (node (lf 8389107765) (lf 1008905279020367918) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 140754334629998) (lf 1892547) (lf 1892547)) (node (lf 3260743) (lf 8781478923887937257494) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 7674593222366639472676) (lf 2483101701)) (node (lf 29140078370853) (lf 810733698323677212) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 1130481580922486792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040935654) (lf 7674737322161552801800) (lf 16040935654) (lf 16040935654))) (node (node (lf 7453250302387237781643) (lf 13086752812) (lf 1153035864956862502) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 810734797835321374) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712333) (lf 1130522263792844822) (lf 1712333) (lf 1712333)) (node (lf 1693418338057388088) (lf 9076734909961325903884) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 810733705035423876) (lf 13690830883) (lf 9002947965552190685254) (lf 810733705035423876)) (node (lf 3825655833) (lf 13690830888) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 891820488761327684) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 8707538824106122330132) (lf 3178789) (lf 3178789))) (node (node (lf 119309428007049) (lf 1134990677302935576) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 14362001454) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 8707502788712033533960) (lf 7852564549) (lf 7852564549)) (node (lf 3490139) (lf 936838887815544864) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 89620667170844) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 127005875298439) (lf 1134992876326207516) (lf 127005875298439) (lf 127005875298439)) (node (lf 7969930299079227113608) (lf 1044920334828765192) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105577) (lf 8781695088973470040072) (lf 2105577) (lf 2105577))) (node (node (lf 25840603750411) (lf 109962102112302) (lf 9076680890955053170744) (lf 25840603750411)) (node (lf 134702591025317) (lf 10603724830) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617969311018801217558) (lf 138004547862560) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 210014640652350) (lf 1071934784021987342) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118208171548823) (lf 16912449603) (lf 1153056757825585222) (lf 118208171548823)) (node (lf 12416614552) (lf 98960341893164) (lf 12416614552) (lf 12416614552)) (node (lf 123160269340830) (lf 1130531063107223622) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408175) (lf 7969822183543728963604) (lf 3408175) (lf 3408175))) (node (node (lf 18143888187405) (lf 8264952076524132401176) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 7674521149379438624776) (lf 7047274567) (lf 7047274567)) (node (lf 3309929) (lf 891813885987192864) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208302727) (lf 89620801388574) (lf 8781587017975575740452) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 10469507100) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 100344237589254090412032012) (lf 1130522263121756172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664461493) (lf 7674521151578461880332) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1712265) (lf 1008905283517022260) (lf 9003056044246666379320) (lf 1712265)) (node (lf 30239992635415) (lf 112155286667304) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 936838892849070116) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 7305658328797149446158) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 85772107743256) (lf 9076843038133824847960) (lf 1253401)) (node (lf 1564843) (lf 138546787123244) (lf 1564843) (lf 1564843)) (node (lf 9445746397716005191888) (lf 1130537661385048152) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3350935) (lf 1153051256911921172) (lf 3350935) (lf 3350935))) (node (node (lf 10551816850933027127318) (lf 112160387203096) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 98531217821732469624815622) (lf 9298077847537477845046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927)) (node (lf 3441021) (lf 972886377069330464) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 810737553325326360) (lf 1099005860212703264) (lf 1204359)) (node (lf 10625756967207516225564) (lf 85764860084252) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57729796874309) (lf 138551887888456) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429720636300764741676) (lf 7969822176946659196936) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268778629) (lf 109962102112296) (lf 8560118003799113007142) (lf 10268778629)) (node (lf 1466419) (lf 900806791724859422) (lf 1466419) (lf 1466419)) (node (lf 1504262753647902734) (lf 828743699054944276) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1112522164304265398) (lf 7674674273965792755724) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86321931657363) (lf 117660831105088) (lf 8707836088069808390212) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 1008906378532012072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 140754334040102) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 8781623034677966864398) (lf 3473693) (lf 3473693))) (node (node (lf 48932092846089) (lf 918817891967893528) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058205) (lf 12214255662) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 5460866824533992112136) (lf 1925283) (lf 1925283)) (node (lf 3539277) (lf 9002902903167637831702) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630618117) (lf 1134996726496591896) (lf 8781397866791225835556) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 918820090991181852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906183) (lf 738675560167014408) (lf 128107668906183) (lf 128107668906183)) (node (lf 17248936169) (lf 9002902895471056437256) (lf 17248936169) (lf 17248936169))) (node (node (lf 42334217805837) (lf 112163272884268) (lf 8781695105466144456742) (lf 42334217805837)) (node (lf 64324987297813) (lf 963857187447619614) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843409) (lf 137999715434528) (lf 1843409) (lf 1843409)) (node (lf 2056427) (lf 9076861010750892507148) (lf 2056427) (lf 2056427))) (node (node (lf 30238650343447) (lf 963882481382768716) (lf 8781623065464292442182) (lf 30238650343447)) (node (lf 31339638497305) (lf 14362001448) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369933) (lf 1130517868833275972) (lf 8389369933) (lf 8389369933)) (node (lf 3162407) (lf 1044916484389994516) (lf 3162407) (lf 3162407))) (node (node (lf 7969822186296669536392) (lf 900803493190025240) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819284126) (lf 1135024762163740718) (lf 12819284126) (lf 12819284126)) (node (lf 16443580645) (lf 6051198663690790535176) (lf 16443580645) (lf 16443580645)) (node (lf 3408225) (lf 1071946878649925664) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006706695) (lf 918841536836894748) (lf 9076680879959936892964) (lf 1006706695)) (node (lf 1035927981061849222) (lf 7527082315773431414812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443753096) (lf 1130537656016338952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990771) (lf 8781713103371979554824) (lf 1990771) (lf 1990771))) (node (node (lf 9961448981879698046982) (lf 117653516083246) (lf 9076689898154307928120) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 109961766567966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 135250333057056) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249050849) (lf 6789140487533087719438) (lf 17249050849) (lf 17249050849))) (node (node (lf 100615985488019) (lf 1135024762163740739) (lf 9076770976141740277840) (lf 100615985488019)) (node (lf 499739) (lf 963869282075574316) (lf 499739) (lf 499739)) (node (lf 1585320401323098192) (lf 1130538759688732742) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277107) (lf 7305793440084505690132) (lf 3277107) (lf 3277107))) (node (node (lf 51129237020685) (lf 7527091320773662916632) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953832472922519257092) (lf 9298122882434240004148) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927719) (lf 9076473698983914684424) (lf 7449927719) (lf 7449927719)) (node (lf 3309933) (lf 1062950674377408544) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355835527) (lf 918823944785068062) (lf 8560262117887677497380) (lf 13355835527)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1130537656284774412) (lf 130306155323589) (lf 130306155323589)) (node (lf 134706416615604) (lf 1044912086343483404) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3422724115) (lf 12214362166) (lf 9076870042139403075640) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 4295344168) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 1130533259848810532) (lf 6510288921) (lf 6510288921)) (node (lf 3326217) (lf 8781397854696597929998) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 711652306692849688) (lf 1153055659521900632) (lf 48929945346069)) (node (lf 1466523) (lf 13690830892) (lf 1466523) (lf 1466523)) (node (lf 1153045214564909264) (lf 1130533264412213352) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473729) (lf 972859988789952534) (lf 3473729) (lf 3473729))) (node (node (lf 855771350710796430) (lf 117657945423896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 963880284776317062) (lf 9298122883533751631926) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047028777) (lf 8560027915313891016712) (lf 7047028777) (lf 7047028777)) (node (lf 3359103) (lf 1107994367903711264) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 1071971067906097184) (lf 155653)) (node (lf 18144022470681) (lf 9298167903037351002136) (lf 18144022470681) (lf 18144022470681)) (node (lf 44535120453701) (lf 1135019264605519936) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 6789149491433807593480) (lf 15906726091) (lf 15906726091))) (node (node (lf 40133852209159) (lf 963857187447791646) (lf 8707908128071660404772) (lf 40133852209159)) (node (lf 59926403915789) (lf 9298077833243826683932) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 1130511268139532302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986896951) (lf 7231862344203410636812) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 7969885260326791331908) (lf 10134659219)) (node (lf 105015777091751) (lf 138546786975784) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441666201) (lf 1130504672680280102) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162383) (lf 7674737325460087685134) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 7379409281792660979736) (lf 1153055660595642472) (lf 48929945346057)) (node (lf 1548349) (lf 1008923970718318636) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1130534364192292972) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 7231862349700968775702) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 107212584779800) (lf 1108016358136594464) (lf 1597579)) (node (lf 352291) (lf 900805692213231644) (lf 352291) (lf 352291)) (node (lf 57730333810761) (lf 8265105227498765598796) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 1153022668803866632) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 1597480) (lf 8781541983078813581350) (lf 1138699)) (node (lf 12148170899) (lf 810734797835304990) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1130531059751780372) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986815033) (lf 7969876222341210996748) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516071190661) (lf 918844288233209928) (lf 1153049061109858372) (lf 99516071190661)) (node (lf 31339772813337) (lf 123151745286184) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 1130531062167699512) (lf 1827027) (lf 1827027)) (node (lf 3440927) (lf 9076861011850404134926) (lf 3440927) (lf 3440927))) (node (node (lf 119307280507029) (lf 810731499300421656) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592311) (lf 117653516058670) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437)) (node (lf 3293521) (lf 9003056025554968707094) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000343173) (lf 107212853018652) (lf 7969822192339821985828) (lf 10000343173)) (node (lf 1026919682161262724) (lf 810733698323693596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455598217) (lf 882790748243132424) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958097) (lf 9002947931467330224136) (lf 1958097) (lf 1958097))) (node (node (lf 112710479093899) (lf 123156241842220) (lf 1153051258119880742) (lf 112710479093899)) (node (lf 101716973740197) (lf 7896017198347805163550) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 108862053597216) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224719085) (lf 6051207674188580175886) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84023517438318590189256710) (lf 14362632278) (lf 9003056051943247773766) (lf 84023517438318590189256710)) (node (lf 4362543129) (lf 98959536537644) (lf 4362543129) (lf 4362543129)) (node (lf 15101304989) (lf 1130534361507938372) (lf 15101304989) (lf 15101304989)) (node (lf 3375401) (lf 7305649324896429572116) (lf 3375401) (lf 3375401))) (node (node (lf 221203) (lf 1134990677302951960) (lf 221203) (lf 221203)) (node (lf 1441187619047669792) (lf 9297978767246163886132) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676901) (lf 7674512142180183867400) (lf 15906676901) (lf 15906676901)) (node (lf 3162467) (lf 972868784883023904) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 8781541981979301953572) (lf 2617368583)) (node (lf 31338833174537) (lf 819740898383806492) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053954476615417994) (lf 137998104789004) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443662547) (lf 639588115048153100) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171597) (lf 819754099167117364) (lf 9076734934150581715000) (lf 1171597)) (node (lf 9002857885867424645268) (lf 123155906297886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 747687708499165220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 8560027918612425900046) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145159) (lf 702645107706527768) (lf 9003074071839315427408) (lf 118209782145159)) (node (lf 11584834534455200006170) (lf 963870381587218476) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123710025179345) (lf 1130534362313244752) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408183) (lf 7674737328758622568468) (lf 3408183) (lf 3408183))) (node (node (lf 846763051944411276) (lf 963853888912883736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026932878649893058) (lf 1135007169977516086) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 891787497707929608) (lf 16577798375) (lf 16577798375)) (node (lf 3449251) (lf 972885277557686304) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878287699444989976) (lf 1044953867785797664) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 711654507326717980) (lf 53328528793625) (lf 53328528793625)) (node (lf 48933703852103) (lf 1008923970718318656) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792478765) (lf 8560036922513145774088) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740205152082650513412) (lf 1134996726899245086) (lf 8781713118765142343716) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 8265105201110486532124) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436432399) (lf 1130533258372415502) (lf 5436432399) (lf 5436432399)) (node (lf 7986667575) (lf 9076536751577721241612) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 109964249595968) (lf 7969930296323065118788) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 12080021544) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374549144) (lf 1130522264866586662) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162391) (lf 1153030365788028942) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233365) (lf 8264852997332330070040) (lf 9076897092324469669996) (lf 48930482233365)) (node (lf 8389140541) (lf 918833285130780718) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 140754334613612) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 7305658333195195957270) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 918841536568459288) (lf 140753998102560) (lf 1089541)) (node (lf 1400995) (lf 1008892084880736284) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 138553498501216) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927727) (lf 8560172030501967134728) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 98966985670700) (lf 8707800042780114944038) (lf 11476770955)) (node (lf 31339638579237) (lf 963857187447603230) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 140754333892628) (lf 14027432137) (lf 14027432137)) (node (lf 7852466233) (lf 7969930265536739541004) (lf 7852466233) (lf 7852466233))) (node (node (lf 810733705035423890) (lf 963880277192015939) (lf 7969930297422576746566) (lf 810733705035423890)) (node (lf 4362543159) (lf 963880277192015912) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 1130538758749208632) (lf 2056403) (lf 2056403)) (node (lf 3178785) (lf 6789077440436839301140) (lf 3178785) (lf 3178785))) (node (node (lf 101715094446217) (lf 10200907800) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 963880277192015918) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 6051171642093026263048) (lf 7852630117) (lf 7852630117)) (node (lf 3277145) (lf 747687700647411744) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 810737553593761820) (lf 9002839860469435924516) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 10469359644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013001) (lf 936833943771676680) (lf 119311039013001) (lf 119311039013001)) (node (lf 2105581) (lf 8707836055084459556872) (lf 2105581) (lf 2105581))) (node (node (lf 112710479093893) (lf 100060054863918) (lf 7674728341350577111096) (lf 112710479093893)) (node (lf 103916265447589) (lf 8264961087021922041886) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426781003799) (lf 118757658394656) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513899808129212) (lf 936826793187606542) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118207768879251) (lf 15033172035) (lf 9076870049835984470086) (lf 118207768879251)) (node (lf 12416630964) (lf 117653515911212) (lf 12416630964) (lf 12416630964)) (node (lf 15101321431) (lf 936857584546742342) (lf 15101321431) (lf 15101321431)) (node (lf 3440941) (lf 6789149498030877360148) (lf 3440941) (lf 3440941))) (node (node (lf 1269907) (lf 7527082313574408159256) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 1135006070465888308) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 6124994647185017716744) (lf 1892455) (lf 1892455)) (node (lf 3342691) (lf 1107976775717404704) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4765048839) (lf 89620801224734) (lf 7969930278730879074340) (lf 4765048839)) (node (lf 57728185999397) (lf 8264961085922410414108) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162573) (lf 1130512367516958732) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389566579) (lf 5534689831825006821388) (lf 8389566579) (lf 8389566579))) (node (node (lf 1155209) (lf 13087703092) (lf 9076770962947600744504) (lf 1155209)) (node (lf 31339772698647) (lf 98959536521256) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 891802896575283236) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 9076536752677232869390) (lf 3482023) (lf 3482023))) (node (node (lf 7896026202252887867526) (lf 702645109048705048) (lf 1153055658985029712) (lf 7896026202252887867526)) (node (lf 1548443) (lf 524332) (lf 1548443) (lf 1548443)) (node (lf 141302345474265) (lf 1130531064315183192) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473723) (lf 1153035863748902932) (lf 3473723) (lf 3473723))) (node (node (lf 8117414155484147122316) (lf 109961363914776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878448541828) (lf 112162400469046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 1062924286098145288) (lf 16040911047) (lf 16040911047)) (node (lf 3375485) (lf 1107993268392067104) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 89620398571544) (lf 140751984590880) (lf 1335429)) (node (lf 53330676293661) (lf 7895918118056491204636) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 9298077857433082495048) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930162339885) (lf 1153012773199069192) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10268778631) (lf 100066497314856) (lf 1153052357497307172) (lf 10268778631)) (node (lf 11142328850567594852390) (lf 810734797835272222) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449698319) (lf 137998641659924) (lf 7449698319) (lf 7449698319)) (node (lf 135805928128694) (lf 9076545758776975998988) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 83417800140907063963435012) (lf 548928) (lf 9076734940747651481668) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 900819985864507432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 1130534359494672422) (lf 761931) (lf 761931)) (node (lf 3490073) (lf 9002947934765865107470) (lf 3490073) (lf 3490073))) (node (node (lf 31338296188937) (lf 819738698689347608) (lf 1153056760912593012) (lf 31338296188937)) (node (lf 4094009373) (lf 1135006070465789998) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 1130538762775740532) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 9002839852772854530070) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 963853888912908312) (lf 7969741127546529169444) (lf 4630585349)) (node (lf 55528357437477) (lf 819740897712635932) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013063) (lf 1130484879457419272) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960233) (lf 7969885227341442498568) (lf 16040960233) (lf 16040960233))) (node (node (lf 1155085) (lf 109962102112300) (lf 8560262118987189125158) (lf 1155085)) (node (lf 31339638464533) (lf 86865713938462) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 1130531059885998102) (lf 15101206729) (lf 15101206729)) (node (lf 1693417238545760312) (lf 1153035863212032012) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1237015) (lf 13691543628) (lf 9076734941847163109446) (lf 1237015)) (node (lf 35737953542185) (lf 963882476215304232) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 1130512371275055172) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 828743699054985236) (lf 3195173) (lf 3195173))) (node (node (lf 828746454143238280) (lf 810731499300438040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516143) (lf 15033172014) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 8781289765007005958152) (lf 7852564517) (lf 7852564517)) (node (lf 3539291) (lf 972867685371379744) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 107212853215260) (lf 7674728330355460833316) (lf 13221798021)) (node (lf 100066766635142) (lf 6715425576528734748700) (lf 100066766635142) (lf 100066766635142)) (node (lf 8560226109437932765320) (lf 1130531058946473992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908945) (lf 9003056017858387312648) (lf 1908945) (lf 1908945))) (node (node (lf 2080497675) (lf 109964249595950) (lf 1153029269094957112) (lf 2080497675)) (node (lf 134702591025301) (lf 963857187447767070) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 138004682096672) (lf 119311441748167) (lf 119311441748167)) (node (lf 25636552766) (lf 1107963581577822222) (lf 25636552766) (lf 25636552766))) (node (node (lf 100615582834823) (lf 16913031292) (lf 8560262142076933308496) (lf 100615582834823)) (node (lf 516157) (lf 900818886352863276) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 1130533262130511942) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 8560117993903508357140) (lf 3457327) (lf 3457327))) (node (node (lf 33537319477261) (lf 9297969744653746339864) (lf 33537319477261) (lf 33537319477261)) (node (lf 1663171) (lf 9298077846437966217268) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 8559964864919107715080) (lf 7047274535) (lf 7047274535)) (node (lf 3342697) (lf 936849882931986464) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355786375) (lf 86865915412510) (lf 9002947946860493013028) (lf 13355786375)) (node (lf 10920940896786378440740) (lf 963856087936139292) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 114912724082885) (lf 1130531059214909452) (lf 114912724082885) (lf 114912724082885)) (node (lf 138554908754148) (lf 882782497342226444) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 114358739894408) (lf 100066497396790) (lf 9076843020541638803512) (lf 114358739894408)) (node (lf 65424633258007) (lf 360488) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401673) (lf 1130522264732368932) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 7674593210272011567118) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768341) (lf 7895909108658213191704) (lf 9003074076237361938520) (lf 18143619768341)) (node (lf 1564827) (lf 918844280247222316) (lf 1564827) (lf 1564827)) (node (lf 1013431976714764496) (lf 1130538760896692312) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375425) (lf 828744798566613014) (lf 3375425) (lf 3375425))) (node (node (lf 10551816850933027127310) (lf 7896125281440327368728) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 118210990497927) (lf 117659958689846) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 6789140484234552836104) (lf 15503777959) (lf 15503777959)) (node (lf 3473789) (lf 1044943972181000224) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335431) (lf 810731500307120152) (lf 1108013059601661984) (lf 1335431)) (node (lf 10625756967207516209176) (lf 85764994301980) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 44535120437257) (lf 9298122893429356281928) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484331) (lf 8560117987306438590472) (lf 16980484331) (lf 16980484331))) (node (node (lf 13490004101) (lf 109955995164712) (lf 8707691956389057855526) (lf 13490004101)) (node (lf 3691421747) (lf 918821190502776862) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1130504671472320532) (lf 1712209) (lf 1712209)) (node (lf 7986913385) (lf 8560117989505461846028) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516071190675) (lf 123156241842240) (lf 9002983993249698086980) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 109955995140136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1130511270958104632) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 9002983963562884136974) (lf 3490077) (lf 3490077))) (node (node (lf 84628054252200188107210760) (lf 10200875032) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 963870381587218478) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 5534653800828964536328) (lf 1990851) (lf 1990851)) (node (lf 3457359) (lf 8707800033984021921814) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483200005) (lf 1135014318682636312) (lf 9002758795676143108132) (lf 2483200005)) (node (lf 98967120789636) (lf 10469343260) (lf 98967120789636) (lf 98967120789636)) (node (lf 119310502125705) (lf 1130493675550572552) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927441) (lf 1153030365385375752) (lf 16040927441) (lf 16040927441))) (node (node (lf 9887797112474035109892) (lf 1335340) (lf 9003056034351061729318) (lf 9887797112474035109892)) (node (lf 93089501971846011145191444) (lf 1008893184392413214) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12470512451469747699730) (lf 137999849668640) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2072701) (lf 1153051256375050252) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 963882476215304259) (lf 9002983994349209714758) (lf 47830836387863)) (node (lf 3825639465) (lf 15033172008) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 972885277557686299) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 1062930883167911956) (lf 3211559) (lf 3211559))) (node (node (lf 972878684850667656) (lf 918817891967942680) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11806208975238779568160) (lf 819754092523339828) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 6124985639985762959368) (lf 15638241477) (lf 15638241477)) (node (lf 3440993) (lf 1107975676205760544) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 7674737337554715590692) (lf 1543577607)) (node (lf 1035927981061849222) (lf 98966515908636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1130538755527983112) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 9076861008551869251592) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480971) (lf 117660831105070) (lf 7969930289725995352120) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 112160789856286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 138005219033120) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249042656) (lf 7231862345302922264590) (lf 17249042656) (lf 17249042656))) (node (node (lf 118208171532435) (lf 1135024766928781398) (lf 1153040265822011472) (lf 118208171532435)) (node (lf 516147) (lf 1008905279020367916) (lf 516147) (lf 516147)) (node (lf 12986944727638820388896) (lf 140754334302278) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375413) (lf 7674728321559367811092) (lf 3375413) (lf 3375413))) (node (node (lf 85835946946058649289785356) (lf 100065759117336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681079912863791333380) (lf 918834384642506806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 738665108095631368) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 1107986671322202144) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 10603487262) (lf 8781623046772594769956) (lf 11208417415)) (node (lf 3154485291) (lf 109961632350236) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 140754333827084) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554908639412) (lf 1062926485121400844) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5570207763) (lf 13087719478) (lf 9076897063737167347768) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 109955994992680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 1130534359360454692) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 1153012773601722382) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 711652306961285144) (lf 8781713156148537688168) (lf 18143619768329)) (node (lf 2056371) (lf 963882476215304236) (lf 2056371) (lf 2056371)) (node (lf 1153045214430691536) (lf 1130534363923857512) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3506497) (lf 1044917583901622294) (lf 3506497) (lf 3506497))) (node (node (lf 999886538786652302) (lf 123155503644696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035937878814244998) (lf 13422362688) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 8707601867903835865096) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3383707) (lf 140750776483872) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 1098992666072973344) (lf 548871)) (node (lf 35736342749213) (lf 711654505716105244) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166964805) (lf 14362001472) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 7305658325498614562824) (lf 15906726059) (lf 15906726059))) (node (node (lf 40134926082057) (lf 963877533244899358) (lf 8781695104366632828964) (lf 40134926082057)) (node (lf 11068316684945203691532) (lf 117658213859356) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132620) (lf 1130512367651176462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974951) (lf 7305649320498383061004) (lf 974951) (lf 974951))) (node (node (lf 12013707411) (lf 1135007172595253302) (lf 8560181070686570725444) (lf 12013707411)) (node (lf 101717107859607) (lf 819754091852234792) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622395033) (lf 1130511269750145062) (lf 123709622395033) (lf 123709622395033)) (node (lf 3490067) (lf 7969885230639977381902) (lf 3490067) (lf 3490067))) (node (node (lf 48932092846103) (lf 7526983234382605828120) (lf 1153056760107286632) (lf 48932092846103)) (node (lf 4362575925) (lf 1135024762163740716) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349)) (node (lf 3227973) (lf 7305649325995941199894) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 900827138058944536) (lf 140753461166112) (lf 1335443)) (node (lf 417827) (lf 918820090991149084) (lf 417827) (lf 417827)) (node (lf 48933703852041) (lf 9298122895628379537484) (lf 48933703852041) (lf 48933703852041)) (node (lf 909419) (lf 7305793433487435923464) (lf 909419) (lf 909419))) (node (node (lf 1006739467) (lf 117653515862051) (lf 9076689888258703278118) (lf 1006739467)) (node (lf 12282388627) (lf 86865713922078) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791060552) (lf 1130533258775068692) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986683961) (lf 1153029266142167052) (lf 7986683961) (lf 7986683961))) (node (node (lf 99516339626117) (lf 13422362691) (lf 9076861041537218084932) (lf 99516339626117)) (node (lf 3825655861) (lf 138546787123240) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 1130533261190987832) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 1153051256509267982) (lf 3473695) (lf 3473695))) (node (node (lf 101715094462601) (lf 819738698689380376) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 123151745286190) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349)) (node (lf 3293523) (lf 9076861016248450646038) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11074084997) (lf 89620667007004) (lf 8560118002699601379364) (lf 11074084997)) (node (lf 1368103) (lf 819740897712652316) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1130511267736879112) (lf 128107668906181) (lf 128107668906181)) (node (lf 17248919785) (lf 9076734907762302648328) (lf 17248919785) (lf 17248919785))) (node (node (lf 10537246853) (lf 138549404860460) (lf 9076870032243798425638) (lf 10537246853)) (node (lf 101716973740181) (lf 8264952079822667284510) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 138001997414432) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345131228) (lf 738668406630514702) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84023517546404981246148614) (lf 14362001475) (lf 9076843028238220197958) (lf 84023517546404981246148614)) (node (lf 3825541145) (lf 4295344172) (lf 3825541145) (lf 3825541145)) (node (lf 16980353229) (lf 1130537660042870852) (lf 16980353229) (lf 16980353229)) (node (lf 3457321) (lf 7674584206371291693076) (lf 3457321) (lf 3457321))) (node (node (lf 221195) (lf 6715425574329711493144) (lf 221195) (lf 221195)) (node (lf 1441187618913452064) (lf 918833285130879028) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16443547845) (lf 7969660047360073564168) (lf 16443547845) (lf 16443547845)) (node (lf 3195235) (lf 1044926379994693664) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764852231) (lf 963877533110681628) (lf 9002902910864219226148) (lf 4764852231)) (node (lf 57728185999399) (lf 7527091322972686172188) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 6051171644292049518604) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171593) (lf 98966985769012) (lf 1153035866164822072) (lf 1171593)) (node (lf 1499191) (lf 138549069316126) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1130494776941264932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 8707601871202370748430) (lf 3260675) (lf 3260675))) (node (node (lf 6715326495144419672198) (lf 702645107840745496) (lf 9076861048134287851600) (lf 6715326495144419672198)) (node (lf 1564861) (lf 1008906378532012076) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 1130537660848177232) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424567) (lf 8560181044298291658772) (lf 3424567) (lf 3424567))) (node (node (lf 990878240020267148) (lf 1008889885857677336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 918844288368394372) (lf 7527172402059630149686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 936823494652723208) (lf 15638257863) (lf 15638257863)) (node (lf 3539321) (lf 1044942872669356064) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 734173610880778264) (lf 1071975465952673824) (lf 1106053)) (node (lf 53330676293663) (lf 7379409283991684235292) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874311) (lf 1135024762163740736) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930564993069) (lf 8707610875103090622472) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 79791760605869319544422404) (lf 1135014319085289502) (lf 9076861023945032040484) (lf 79791760605869319544422404)) (node (lf 34637770711055) (lf 9298122869240100470812) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747527) (lf 1130534357884059662) (lf 7449747527) (lf 7449747527)) (node (lf 7986667575) (lf 1153011673955860492) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 112161125400640) (lf 8560226106682844512324) (lf 1220629)) (node (lf 105015642742935) (lf 963869282075574312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 1044926383417786406) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211543) (lf 7969930266636251168782) (lf 3211543) (lf 3211543))) (node (node (lf 31337759285257) (lf 9297870665461944008728) (lf 1153056760375722092) (lf 31337759285257)) (node (lf 4094074925) (lf 12080021550) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1130537662861443182) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 8560036930209727168534) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 10939990040) (lf 6789149506826970382372) (lf 872488965)) (node (lf 1466531) (lf 1134992876326158364) (lf 1466531) (lf 1466531)) (node (lf 119310502125765) (lf 9298167937122211463254) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927727) (lf 9002893888271801679880) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 100066497314860) (lf 8781587019075087368230) (lf 13624254603)) (node (lf 31339638579221) (lf 1008893184392396830) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206733) (lf 85222217744406) (lf 15101206733) (lf 15101206733)) (node (lf 7047159865) (lf 8560226075896518934540) (lf 7047159865) (lf 7047159865))) (node (node (lf 810731505810817156) (lf 963880284506996808) (lf 8560226107782356140102) (lf 810731505810817156)) (node (lf 31339772715033) (lf 1008916274136809512) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 140754334187576) (lf 2056395) (lf 2056395)) (node (lf 3211553) (lf 7674521155976508391444) (lf 3211553) (lf 3211553))) (node (node (lf 119307280490633) (lf 963853888912719896) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 13690830894) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 6124958618387998687240) (lf 7315693637) (lf 7315693637)) (node (lf 3359067) (lf 828752495148040224) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 819744752848519196) (lf 9076626836764408348708) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 963856087935991836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906121) (lf 1130517864806744072) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941713) (lf 1153040260990173192) (lf 1941713) (lf 1941713))) (node (node (lf 918820095354028164) (lf 10939269166) (lf 8560172056890246201400) (lf 918820095354028164)) (node (lf 103916265447573) (lf 9297978755151535980574) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 138003205521440) (lf 65426780905495) (lf 65426780905495)) (node (lf 9335178535360133824700) (lf 1044913185855111182) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87421443301511) (lf 15033983072) (lf 1153052359779008582) (lf 87421443301511)) (node (lf 101717040857240) (lf 123151745138732) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101321375) (lf 1130517868967493702) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 7969741118750436147220) (lf 3457325) (lf 3457325))) (node (node (lf 1269899) (lf 98966247473176) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 7527172400960118521908) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 6789077433839769534472) (lf 7449944167) (lf 7449944167)) (node (lf 3178857) (lf 140748628738080) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597689991) (lf 810737553727979550) (lf 8560226089090658467876) (lf 9597689991)) (node (lf 57727112224777) (lf 9297978754052024352796) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 1130517865075179532) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566517) (lf 666609712812425228) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026907785) (lf 963869287243235380) (lf 8707908139066776682552) (lf 14026907785)) (node (lf 65424767508519) (lf 4295327784) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 1130512369127571492) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 1153011674090078222) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551489900678) (lf 7379400274593406222360) (lf 1153056758496673872) (lf 7896026205551489900678)) (node (lf 2056381) (lf 117653516058668) (lf 2056381) (lf 2056381)) (node (lf 141302345474257) (lf 1130533263338471512) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506491) (lf 8560262109091584475156) (lf 3506491) (lf 3506491))) (node (node (lf 1302559) (lf 7896107267041817853976) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 7896125297933001785398) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1107960283042938888) (lf 16040911015) (lf 16040911015)) (node (lf 3391869) (lf 140750642249760) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 83567380365336) (lf 1062977062656868384) (lf 1597573)) (node (lf 53330676293657) (lf 8264852999531353325596) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259986953) (lf 117661166649416) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 7231952413996934955016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004103) (lf 10939269160) (lf 7674674288259443916838) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 819741997224230942) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449665551) (lf 1130493676355878932) (lf 7449665551) (lf 7449665551)) (node (lf 1112522164304265398) (lf 1153012773467504652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10182728842672787832836) (lf 1597504) (lf 1153035866970128452) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 918834384642424872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 1130537658029604902) (lf 761883) (lf 761883)) (node (lf 3375389) (lf 1153035863346249742) (lf 3375389) (lf 3375389))) (node (node (lf 48930482233353) (lf 83567179005976) (lf 48930482233353) (lf 48930482233353)) (node (lf 8389107757) (lf 100059853537326) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 140754334679156) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 7674728322658879438870) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 963877532842246168) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 29140078338053) (lf 85766202294300) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035271) (lf 1130485978969063432) (lf 128107132035271) (lf 128107132035271)) (node (lf 17248936173) (lf 8560181037701221892104) (lf 17248936173) (lf 17248936173))) (node (node (lf 42333143932939) (lf 109964249595948) (lf 1153040263003439142) (lf 42333143932939)) (node (lf 64325255864357) (lf 918821190502826014) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 1130534358420930582) (lf 15101206729) (lf 15101206729)) (node (lf 2072827) (lf 8707836057283482812428) (lf 2072827) (lf 2072827))) (node (node (lf 17044108140563) (lf 13690830915) (lf 1153035867104346182) (lf 17044108140563)) (node (lf 35737953542169) (lf 1008918473160097832) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 936856480001851419) (lf 8389402717) (lf 8389402717)) (node (lf 3227941) (lf 936830091722489876) (lf 3227941) (lf 3227941))) (node (node (lf 972861642219094152) (lf 819738698689396760) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516127) (lf 16912449582) (lf 516127) (lf 516127)) (node (lf 6778560549) (lf 1152999579059339272) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 1044925280483049504) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 900809546141335580) (lf 7969876235535350530084) (lf 7231862348606289805445)) (node (lf 126456052375714) (lf 810733699129049116) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560262138234951729288) (lf 1130533257969762312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2105553) (lf 9076842994153359736840) (lf 2105553) (lf 2105553))) (node (node (lf 25840603750407) (lf 112161125400622) (lf 7674737348549831868472) (lf 25840603750407)) (node (lf 134702859460773) (lf 1008893184392560670) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610110881991) (lf 138005084799008) (lf 122610110881991) (lf 122610110881991)) (node (lf 25636487230) (lf 140747018076174) (lf 25636487230) (lf 25636487230))) (node (node (lf 118207768879239) (lf 1008923975214694486) (lf 8707836094666878156880) (lf 118207768879239)) (node (lf 499763) (lf 918833285130780716) (lf 499763) (lf 499763)) (node (lf 53332555735073) (lf 1130534361642156102) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506479) (lf 9002839851673342902292) (lf 3506479) (lf 3506479))) (node (node (lf 51129505521677) (lf 819738699360550936) (lf 51129505521677) (lf 51129505521677)) (node (lf 1728707) (lf 117659824472116) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 8707538817509052563464) (lf 7986864231) (lf 7986864231)) (node (lf 3178861) (lf 972878680487821344) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10134610055) (lf 107212987432990) (lf 9076734923155465437220) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 1008892084880932892) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 130305886871693) (lf 1130533258238197772) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135041812513980596) (lf 891789696731185164) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 900819991971561526) (lf 1153049060304551992) (lf 1204243)) (node (lf 34638307581975) (lf 117653515894824) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401625) (lf 1044925283906158628) (lf 5973401625) (lf 5973401625)) (node (lf 3260681) (lf 8560036925811680657422) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 8264843990133075312664) (lf 9076861052532334362712) (lf 13745439023113)) (node (lf 2056383) (lf 13422362668) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 140754334449752) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408193) (lf 891795194289324054) (lf 3408193) (lf 3408193))) (node (node (lf 10551816850382935736334) (lf 8265060162915189489688) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127007083520135) (lf 123157516910646) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 7674584199774221926408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506557) (lf 1062958370958917664) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 819744752580083736) (lf 140753058463776) (lf 1597575)) (node (lf 1335331) (lf 810733698323644444) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 117661435084876) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980484325) (lf 8707691939896383438856) (lf 16980484325) (lf 16980484325))) (node (node (lf 110511187370117) (lf 109964249595944) (lf 8781478932684030279718) (lf 110511187370117)) (node (lf 7717969971) (lf 10603528222) (lf 7717969971) (lf 7717969971)) (node (lf 5436448841) (lf 1130512368053829652) (lf 5436448841) (lf 5436448841)) (node (lf 7986913369) (lf 8707691942095406694412) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516339626131) (lf 123158389325888) (lf 1153040265016705092) (lf 99516339626131)) (node (lf 1515577) (lf 112155286831144) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1130512370469748792) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 8707908115977032499214) (lf 3522845) (lf 3522845))) (node (node (lf 84628054252200188107194376) (lf 963853888912687128) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 1008906378532012078) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 630578716770140168) (lf 1990819) (lf 1990819)) (node (lf 3539279) (lf 9002947939163911618582) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630683653) (lf 734173611149213724) (lf 1153012775078117412) (lf 4630683653)) (node (lf 125356406513826) (lf 963856087935975452) (lf 125356406513826) (lf 125356406513826)) (node (lf 128106595147913) (lf 747682759421771784) (lf 128106595147913) (lf 128106595147913)) (node (lf 1958121) (lf 7969930263337716285448) (lf 1958121) (lf 1958121))) (node (node (lf 9887797121270128132100) (lf 548908) (lf 1153049059096592422) (lf 9887797121270128132100)) (node (lf 93091568025198314593337380) (lf 1134993975837835294) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 138001057775648) (lf 14430134419) (lf 14430134419)) (node (lf 1711436585663037500) (lf 1153052355886694412) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47832447000599) (lf 963882483530252364) (lf 9076770970644182138950) (lf 47832447000599)) (node (lf 3825639449) (lf 16912449576) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 1130522266879852612) (lf 8389369885) (lf 8389369885)) (node (lf 3260711) (lf 1107966880112705556) (lf 3260711) (lf 3260711))) (node (node (lf 972878684850651272) (lf 10200924184) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047702584) (lf 100067638165556) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 6789068426640514777096) (lf 15638241445) (lf 15638241445)) (node (lf 3490145) (lf 140748494503968) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 7969885242734605287460) (lf 2617319431)) (node (lf 31338833174565) (lf 7896017197248293535772) (lf 31338833174565) (lf 31338833174565)) (node (lf 630859) (lf 140754333794312) (lf 630859) (lf 630859)) (node (lf 7986896979) (lf 1153051256106614792) (lf 7986896979) (lf 7986896979))) (node (node (lf 10671480967) (lf 123156241842222) (lf 8560226100085774745656) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 7896125284738862252062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 17180131355) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 7305649321597894688782) (lf 3162371) (lf 3162371))) (node (node (lf 100615985488007) (lf 1135030262339436640) (lf 8707908152260916215888) (lf 100615985488007)) (node (lf 516139) (lf 1135006070465789996) (lf 516139) (lf 516139)) (node (lf 1585320401323098144) (lf 1130522267685158992) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3391797) (lf 7969876226739257507860) (lf 3391797) (lf 3391797))) (node (node (lf 85837127663781805736280084) (lf 8264961083723387158552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940559313576148996) (lf 12214337590) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 747672307484590088) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 140749836845088) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 9002983975657512042532) (lf 13355901063)) (node (lf 128654337392778) (lf 8265042150715703230492) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886822541) (lf 137998239006734) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 1071933684510359564) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 963870386754863158) (lf 1153055657374416952) (lf 3422740499)) (node (lf 93696104703966975552176150) (lf 112155286683688) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691792317210438467608) (lf 1130537657895387172) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195149) (lf 8560117990604973473806) (lf 3195149) (lf 3195149))) (node (node (lf 31338296188951) (lf 711652307095502872) (lf 9076861061328427384936) (lf 31338296188951)) (node (lf 2056363) (lf 14362001452) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 1130537662458789992) (lf 827427) (lf 827427)) (node (lf 3522881) (lf 1062931982679539734) (lf 3522881) (lf 3522881))) (node (node (lf 999903581552459926) (lf 138548666662936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 13690830912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 8781388844198808289288) (lf 15638257865) (lf 15638257865)) (node (lf 3408255) (lf 972891874627551264) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155659) (lf 10939293740) (lf 1107999865461932064) (lf 155659)) (node (lf 53328528793629) (lf 711654505984540700) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259987013) (lf 15033172032) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 7674593206973476683784) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740061028098481635332) (lf 1008895937332641822) (lf 9003056033251550101540) (lf 9740061028098481635332)) (node (lf 11068532865973856059428) (lf 123155772080156) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854107422429315212) (lf 1130517865209397262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974935) (lf 7674584201973245181964) (lf 974935) (lf 974935))) (node (node (lf 14161191059) (lf 1135007169977540662) (lf 9002902928456405270596) (lf 14161191059)) (node (lf 135802102669479) (lf 98960341893160) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 1130512369261789222) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195157) (lf 8560181040999756775438) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 86871619387416) (lf 9076870070726705397868) (lf 18143619751945)) (node (lf 4362575917) (lf 819754091852234798) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 1108015261108060268) (lf 1990885) (lf 1990885)) (node (lf 3260741) (lf 7674584207470803320854) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 918823944382414872) (lf 1108019656671526944) (lf 1597587)) (node (lf 1351843) (lf 10469310492) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 123159664394326) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 7674728314962298044424) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885804043) (lf 123156241842216) (lf 1153030367398641702) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 918821190502809630) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 1098963531162615828) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852597337) (lf 7674737324360576057356) (lf 7852597337) (lf 7852597337))) (node (node (lf 6641530511650192507012) (lf 13423370312) (lf 1153055658179723332) (lf 6641530511650192507012)) (node (lf 35737953558569) (lf 918844280247222312) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 1130534360702631992) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 1153052356020912142) (lf 3490079) (lf 3490079))) (node (node (lf 119307280507017) (lf 83567179038744) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592287) (lf 138546787123246) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 9076428662987640897544) (lf 7047258181) (lf 7047258181)) (node (lf 3424599) (lf 9003083047152732979222) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 89620667023388) (lf 8707691955289546227748) (lf 13221568645)) (node (lf 30239724216359) (lf 85766202310684) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 891797947497889800) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941737) (lf 1153035862943596552) (lf 1941737) (lf 1941737))) (node (node (lf 13758472325) (lf 98966985670702) (lf 1153052357631524902) (lf 13758472325)) (node (lf 134702322573477) (lf 819741997895434270) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 114359611818016) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345131196) (lf 747675606019473422) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87421443301523) (lf 14362894422) (lf 1153049061244076102) (lf 87421443301523)) (node (lf 101717107974297) (lf 112155286683692) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832738461) (lf 1130538759554515012) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 7969732111551181389844) (lf 3375405) (lf 3375405))) (node (node (lf 1286299) (lf 810731500105793560) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 12080119860) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 8559955857719852957704) (lf 16443547813) (lf 16443547813)) (node (lf 3260771) (lf 1062940778772611104) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617434119) (lf 1008895937198424092) (lf 9076689887159191650340) (lf 2617434119)) (node (lf 57727112241161) (lf 100066027552796) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 1130504670935449612) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 7674485122781442850828) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026924169) (lf 12080930868) (lf 8560262128882793775160) (lf 14026924169)) (node (lf 31339772796967) (lf 9298122870339612098590) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 1130504672546062372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 8781388847497343172622) (lf 3293443) (lf 3293443))) (node (node (lf 7895918115861830975622) (lf 6641530511643681980440) (lf 1153051260938453072) (lf 7895918115861830975622)) (node (lf 1548467) (lf 1135007169977434156) (lf 1548467) (lf 1548467)) (node (lf 141302345490641) (lf 1130538760359821392) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 8560226080294565445652) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651873428) (lf 1134990677303099416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412634141899923931268) (lf 109963377180726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 972852292208558088) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 1062957271447273504) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 878288798956634136) (lf 1098997064119549984) (lf 1138821)) (node (lf 35736342732825) (lf 7526983236581629083676) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453641) (lf 112163608428616) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792429645) (lf 8781397851398063046664) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9740205152083657170950) (lf 3087335459) (lf 1153051257985663012) (lf 9740205152083657170950)) (node (lf 61026049777679) (lf 86864371712030) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 1130537656418992142) (lf 5436399631) (lf 5436399631)) (node (lf 135805928259798) (lf 7231871351402665394188) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 15944596496403) (lf 112163272884288) (lf 8707800059272789360708) (lf 15944596496403)) (node (lf 135801968320663) (lf 1008905279020367912) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866572952) (lf 1130531060959739942) (lf 123159866572952) (lf 123159866572952)) (node (lf 3277079) (lf 8560226076996030562318) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 83565971046424) (lf 1153055660998295662) (lf 48929945329673)) (node (lf 4094074909) (lf 963869282075574318) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 1130538762373087342) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 7674674279463350894614) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 7305658340891777351716) (lf 1409359877)) (node (lf 1351717) (lf 85764994334748) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 1130480481410842632) (lf 128106595147973) (lf 128106595147973)) (node (lf 909359) (lf 1153029265873731592) (lf 909359) (lf 909359))) (node (node (lf 11476787339) (lf 10939269164) (lf 9002947947960004640806) (lf 11476787339)) (node (lf 29140480991253) (lf 1134993975837818910) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206733) (lf 137998775877654) (lf 15101206733) (lf 15101206733)) (node (lf 1693418338862694456) (lf 8781587004781436207116) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 810733704834072708) (lf 1135017070347386952) (lf 8707800060372300988486) (lf 810733704834072708)) (node (lf 3825655849) (lf 1135017065582231592) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956932425629850) (lf 891820483057057819) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277089) (lf 8559964871516177481748) (lf 3277089) (lf 3277089))) (node (node (lf 119309428007061) (lf 1008889885857513496) (lf 119309428007061) (lf 119309428007061)) (node (lf 516151) (lf 1135019264605519918) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 8559928836122088685576) (lf 7315693605) (lf 7315693605)) (node (lf 3391835) (lf 891802890870751264) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 85766202220572) (lf 1153022670682914852) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1008892084880785436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262142083443769540) (lf 1130522262853320712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17248886993) (lf 8707908112678497615880) (lf 17248886993) (lf 17248886993))) (node (node (lf 1171471) (lf 4496818222) (lf 8707746009480191049784) (lf 1171471)) (node (lf 101716973625493) (lf 918821190502973470) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788998) (lf 138004279394336) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 25636552814) (lf 1062927584633028622) (lf 25636552814) (lf 25636552814))) (node (node (lf 100615985504407) (lf 16912769148) (lf 1153055658313941062) (lf 100615985504407)) (node (lf 12416630936) (lf 138546786975788) (lf 12416630936) (lf 12416630936)) (node (lf 14967038111) (lf 1130522267014070342) (lf 14967038111) (lf 14967038111)) (node (lf 3359023) (lf 7674674278363839266836) (lf 3359023) (lf 3359023))) (node (node (lf 1286173) (lf 7896017195049270280216) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 109963242962996) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 7305586267904576503816) (lf 7986815079) (lf 7986815079)) (node (lf 3211625) (lf 882806686598234144) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134560903) (lf 819744752982736926) (lf 8707800041680603316260) (lf 10134560903)) (node (lf 57728185999369) (lf 918820090991345692) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 972862741059141644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104664576181) (lf 9076464693983683182604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1712269) (lf 963877534721294388) (lf 8781695115361749106744) (lf 1712269)) (node (lf 65424767508503) (lf 109955994976296) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 936838887815544859) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 6789149494732342476814) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 7526974227183351070744) (lf 9003056061838852423768) (lf 7896026205551422750854)) (node (lf 1564851) (lf 123151745286188) (lf 1564851) (lf 1564851)) (node (lf 141302345441489) (lf 1130534362850115672) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522875) (lf 9076861015148939018260) (lf 3522875) (lf 3522875))) (node (node (lf 18144022421519) (lf 8265042148516679974936) (lf 18144022421519) (lf 18144022421519)) (node (lf 5839069255) (lf 8265060179407863906358) (lf 5839069255) (lf 5839069255)) (node (lf 16577781959) (lf 140746615422984) (lf 16577781959) (lf 16577781959)) (node (lf 3416479) (lf 936857579513495584) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 83565971005464) (lf 1071984262045827104) (lf 1138823)) (node (lf 10625756950164884652056) (lf 9297870667660967264284) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 48933703852101) (lf 123158724870216) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429788191944845590604) (lf 7674674271766769500168) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 110511187370119) (lf 13086752808) (lf 7969822193439333613606) (lf 110511187370119)) (node (lf 91277957943849737030778894) (lf 86865713889310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1504262754050588686) (lf 1130494775867523092) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 135805122822326) (lf 7231952416195958210572) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10182836929063844724740) (lf 117658683621440) (lf 8560262135479863541828) (lf 10182836929063844724740)) (node (lf 9076626847213796245654) (lf 963870381587218472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558296054108602394) (lf 1130538757541249062) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3391773) (lf 8560262105793049591822) (lf 3391773) (lf 3391773))) (node (node (lf 48932092911641) (lf 900803493189976088) (lf 48932092911641) (lf 48932092911641)) (node (lf 8389107741) (lf 918834384642424878) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 140754334695542) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 9076680872263355498518) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 1008895936929988632) (lf 8707610890496253411364) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 900805692213264412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 137997836353544) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958125) (lf 8707754990291166740488) (lf 1958125) (lf 1958125))) (node (node (lf 42334217674757) (lf 112161125400620) (lf 8707908129171172032550) (lf 42334217674757)) (node (lf 64325255864341) (lf 10603577374) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712329) (lf 140754333909014) (lf 1712329) (lf 1712329)) (node (lf 2056435) (lf 9076842996352382992396) (lf 2056435) (lf 2056435))) (node (node (lf 17044108140551) (lf 13691805772) (lf 8560262136579375169606) (lf 17044108140551)) (node (lf 4362543157) (lf 1135019264605519912) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 936856485035114564) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 972858889278324756) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850667668) (lf 83567179055128) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292319) (lf 1008923970718318638) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 666607513789169672) (lf 15906709733) (lf 15906709733)) (node (lf 3375457) (lf 1062939679260966944) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 900827138327379996) (lf 8560172045895129923620) (lf 1105927)) (node (lf 126455045701766) (lf 7379508363183486566428) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443769480) (lf 1130534357481406472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1153052362330144976) (lf 1153049057083326472) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 3154370575) (lf 548910) (lf 8781541992974418231352) (lf 3154370575)) (node (lf 134702322458773) (lf 1134993975837982750) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 135247849324571) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652350) (lf 6125057700878335901710) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782161559) (lf 1135024764781297750) (lf 9002983999846767853648) (lf 118209782161559)) (node (lf 499755) (lf 12080021548) (lf 499755) (lf 499755)) (node (lf 53332287299617) (lf 1130537660177088582) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522863) (lf 9076626827968315326484) (lf 3522863) (lf 3522863))) (node (node (lf 33537050976269) (lf 7379517368183718068248) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 8781325793804024987656) (lf 7449927751) (lf 7449927751)) (node (lf 3244397) (lf 1044936275599491104) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 1153035864822644772) (lf 11208351879)) (node (lf 10920940896786378424328) (lf 1134992876326354972) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 121510062301381) (lf 1130534357749841932) (lf 121510062301381) (lf 121510062301381)) (node (lf 138554908754100) (lf 936825693675978764) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1543675923) (lf 12215148598) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 65424633159703) (lf 123151745122344) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288969) (lf 1130531060825522212) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 8707610878401625505806) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301653) (lf 9297861658262689251352) (lf 9076897081329353392216) (lf 31337759301653)) (node (lf 1466539) (lf 1135017065582231596) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942032) (lf 1062977062656868379) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 936831191234117654) (lf 3440961) (lf 3440961))) (node (node (lf 105014031999119) (lf 9298077831044803428376) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575462789314) (lf 8265105215404137693238) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 7969732104954111623176) (lf 1908841) (lf 1908841)) (node (lf 3539325) (lf 1071965570347876384) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 83567178965016) (lf 1071986461069115424) (lf 1204363)) (node (lf 303139) (lf 819740897712603164) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 123158993305676) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484301) (lf 8781478916191355863048) (lf 16980484301) (lf 16980484301))) (node (node (lf 13490135177) (lf 112163272884264) (lf 1153022670817132582) (lf 13490135177)) (node (lf 92487031301390908245950482) (lf 1008893184392364062) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223437) (lf 1130517865612050452) (lf 6510223437) (lf 6510223437)) (node (lf 7986913337) (lf 9076626823570268815372) (lf 7986913337) (lf 7986913337))) (node (node (lf 86321931657349) (lf 138549404860480) (lf 9003056050843736145988) (lf 86321931657349)) (node (lf 35737953558581) (lf 524328) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 1130517868027969592) (lf 2056413) (lf 2056413)) (node (lf 3359007) (lf 9003056021156922195982) (lf 3359007) (lf 3359007))) (node (node (lf 84122774184073) (lf 1008889885857480728) (lf 84122774184073) (lf 84122774184073)) (node (lf 138551150149788) (lf 112155286831150) (lf 138551150149788) (lf 138551150149788)) (node (lf 8929278100447367282850) (lf 6789032397843495747592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211601) (lf 9002983967960930648086) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 878288799225069596) (lf 7305739405685070168100) (lf 4630814725)) (node (lf 125355399856260) (lf 1008892084880769052) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 1130494775062216712) (lf 119311039013061) (lf 119311039013061)) (node (lf 17248936145) (lf 8560226073697495678984) (lf 17248936145) (lf 17248936145))) (node (node (lf 10537246859) (lf 1597484) (lf 8781713119864653971494) (lf 10537246859)) (node (lf 93091568025198314593337364) (lf 810734798640676894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771729391762) (lf 107762541953056) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1711436585662906428) (lf 6051198666989325418510) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 47832447049751) (lf 1008918477656555596) (lf 1153040265150922822) (lf 47832447049751)) (node (lf 35737953443865) (lf 1008923970718318632) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305037) (lf 1130531062973005892) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 140747420729364) (lf 3309863) (lf 3309863))) (node (node (lf 237595) (lf 963853888912736280) (lf 237595) (lf 237595)) (node (lf 11806208975238779568160) (lf 7896026217641687826484) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 7231790284410349322248) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 828753594659684384) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 8560181053094384680996) (lf 4764803079)) (node (lf 22542605918217) (lf 8264952078723155656732) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 1130481581190922252) (lf 15772262603) (lf 15772262603)) (node (lf 7986896947) (lf 1153052355618258952) (lf 7986896947) (lf 7986896947))) (node (node (lf 86871016292486) (lf 138549404860462) (lf 8707800052675719594040) (lf 86871016292486)) (node (lf 9002839869819446395028) (lf 9298077834343338311710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 17181138976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 7674584203072756809742) (lf 3187075) (lf 3187075))) (node (node (lf 118208171532423) (lf 5829873772398985314328) (lf 9076843033735778336848) (lf 118208171532423)) (node (lf 516123) (lf 100059853537324) (lf 516123) (lf 516123)) (node (lf 1585320401323032608) (lf 1130531063778312272) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3424565) (lf 8560172037099036901396) (lf 3424565) (lf 3424565))) (node (node (lf 85837127663781805736280076) (lf 918817891968090136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 963870381587300406) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 828737101985218568) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 891820483057057824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 9076770951952484466724) (lf 13356032135)) (node (lf 24741897609229) (lf 112160655638556) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1130494775464869902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974963) (lf 1107962482066194444) (lf 974963) (lf 974963))) (node (node (lf 5570224147) (lf 963870381587324982) (lf 1153056756886061112) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 117653515911208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509769) (lf 1130538757407031332) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244301) (lf 7674728318260832927758) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233367) (lf 6641539518842936737816) (lf 9076870068527682142312) (lf 48930482233367)) (node (lf 2056347) (lf 15033172012) (lf 2056347) (lf 2056347)) (node (lf 843811) (lf 1130538761970434152) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 1107967979624333334) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459918) (lf 8265105198911463276568) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575395639430) (lf 963882476215304256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542600) (lf 9002749773083725561864) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441023) (lf 1044949469739221024) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p31695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b5e96b879288fb11f41f35305811a00bc7a2522787a2178c21c92268f8b1fa43e28580a607179421793018b7617fa97fc2d30cf14bf616992fb9e8a4be60c38fb0a4f306a41a7409184420174047c5dd24f100060478001012109661838258a5eb0f1c910c03307b906860d09220a5cf0f3c97346c38cc21b0c339506da5ea41b2933d2670f054bde01984e6a5eb194483b52f38452095a978c4951dbd4bbe83992ed8cc21a3a973c05125cd4bae11085df04994ba62f3922aa5cf11141f452e583263ec293dd27b07e14b8e006801d23514b8613385d30306023496fc6f90ee21f4c2fd52dda3da1e3a96dc00d00324b66169812ca5af1ed439f52d58a4a11fa969c5950c614b462ca867289cf0f1c2d883dc89cb139429184e6a59f01fc90352cd8cc217142cf52cb8b8a4972964c3cf23514b1e02d814500060232962c17b1f614b0e17b92aaa5831ab4353904105a641ca95fc3c907e2050c9538790a57b176c26683f0a577023495cc7b50ded4ade0d3806f01410c662f7807307f90c5e18b836f06314ad603081ef02854ace2dc85fea5630184052800aa48f087c92352ab84424aaa957c4d907f90596008800d02c94ab61108263049649ac04652ab8ba6019c12652a987a20fda953c7db0e1d0b8e03c83fa85bf0b8c1b382dea54b152c2b951eb80fe47aa951c4d707ed4a8694f8bcb072a2d4294fc38b070a0e1c5ae4f3782da3ccc0c78fd482db06340cc8f3682d305b400c8168a53b0ccc94a529ba5364a747da82691fad4a76136826f1f594a6e6f48ddf04d6376a94cc227009608ea94bc3a724754a561a28341138d19ee08181268cef19ec2c38676a527007c06191aea5231504259928f8db215da946c28925171fcc3a6c7dd0e994a263368c0884871724121436b8b8a19d20ffc36b06ca15340ff425b876e096a943c10302cd08de10f8037050608da942c10302591a5e35a86da8d271a4c2c7869682130724084852e8af70f3c29f83ea8af315ec28c85788edf20141b1877f0edd4a0e3ff87658fc61d92940c3cf0b8a0faa93fc6910d1e0c3c27041e9838e07a293ec54d0ae549ee931808ea4f30bb412652778036167a93ac3cf07ce003c2315177a2ee1aa435390eaa2ef43ec3569176a4e70f2403583f0a4e31a7c34e90e6a4df0144094526d844205ec17b8087049a49ae3e186f0a4d3022c399c73324cf1fa437952658f861f323d1c7b50f45498e3c687e70de14986213840d1891497e69482b3195149761e78447008e0fa2333c59f0d6e199c297525b8792088439c878d049a1a2c1f8525980161cc43f386dca4af0e941de52558fe21f8635786e98dd21f82929c38b0d790f6e1e383daa4a31f9c3c6524f85da2c4a926c21f046d3cae0c3817b03263caa924c6b72491492e1e385a708320f6a924c6630a5d491e15985a9007608e2922c103025146ae1db91aaa47748ec2ae524383820eb409c81f0a48307041d880d703e548fe1ca86150d8148f62af923b87821b2e3de87bf0ef507f60e481fc82631514365412b825600440984007800e000c23480baa473089c02285c705a2090291bc05107c948d6379800b0dc71b8c37052338abe48c636a922f8e361eda388c7e30e2148b62dd83e2a45708a41828258a45316a411b520f87a2483a913c4d707f9489611485e704ad1a562f7866106121a52911c2a106254566028812ca1b7456486d90dd0d42438a8acd15922a61a948af51598d5a1a8c8ac5221820605aa909c3d12425487e21792108e0f1fa4383521d8b92014c1f3521b8f6a1e2290cc7e90e65485e3308694a42b0aa41a6521389b210cc1fc4435886a48462f2920aa41f136421983fca3cb135c34a41cd805202c60e680b08f571f6c3d5471fa3ca1c7a906c3d107f1482e1e883faa40f0f449035209803e05ba8ffd1ff0e3d469e37587248f37469c3cd52078be60fea902c5f104b1480e114825aa403129c2b951ff8ff61eda8fec5ef07ff0f441ff51fb87a217cc1ff46ff8fbe1bfa8fcc78723ef1f6c38447d78fbe1f5a8fac5410a862a0a8f9c53f090147c62a0839b23df1ad436551ed8fd21e0a8f5c5f304b147a638b87b88dd71bac3cd47498fde1d228f3c7ed0f7147963fd87ea8f531efc3d447a78dd21e9a8f0c1c723c1478e0a881baa3c315248ee51df8f061fa43e751dd873a07a28edc66d07221afa8ecc71b0da5475e2c18690a3ab08c47d643c5878a1fd28e9c5e90d21474636991cf8e361faa8e6c7ed23870e3c8e151cb877a0d5417d51c9845608b41c051c7877e1bb436a51c58d3a1a6c80551c38a7a19b435f51c1a3660efa8dfc7750e2f1fbc38b51bda3660ef25bbc38b070e2dda084c10903f946ee3ba875d8fde1d728dcc3d307aa14ba8dbc29b057d46d60df853d03b946ce3f68774a3630e6409081e6a35f07a40f28399025946b629e86bea35707240a781fca35317141f447c38fce1ce23bec805077a1bbe377877c8eaf1bbc3ab46df8dbe1f0c2c051a78fba20028d2c6d523470a548d0c8010ea71f743a9474f8ff61d3a8cfc103005146760e481fe8fdb1fbc3f6519b8ee646663fd871e8ff3200c393c7bf0e4d1c6e3fd87f88ddb1fe43fd8772878b1bb438d43c38b2a16141ce854903ce1b34090867883cf071c0f34353878a0d4c1e15197837e14dc1c4821303b946560e083a703e1) (ReplayFast.packedGroup 6 0x41b40d0826f2082034c7a281af20b60f2420a82672062093483a92bd0f221f6c38784cd045217dc678883513da114c028825704a6160c17283eb028a03d4014812907d3151c94940d3a0b60fa406983f720e9034e8368df50342099c81880771dbe05d420a84cd01a50fde8368df50342099c818822904de267482043e99bea05d407b906d20b610541e481a104ce40c4114826f2082093483a92bd099a1e443ed870f04b305141728252849b08a412c41a19bea41b40d0840108421054214905320b641ac1e7824d00ae017402d90311f0e17cc957424d9bea41b40d0842120a60f3c214906b082a416c200824d00a20fa42c185c520e60fdc26b934a849b37d483681a10842414c214906b082a416c200824d09b20f3c9aa424d9bea3d14017906d034210a4835841520b610047c380f702ea093426084d720ea15fc0a2870f0fb61cf495592cf206109368368df5034210a4835841520b610848298401049a41d4361807f20624cbc96146c3a0da37d40d0841520b610042109053079e0fe2126c3cf0bde4a8a0d0cdf50dea40c402e86f52062485c8ee81a1049a41ac6fa84c120da1a84353907520e641dc26e8f870d863d149a390530b4e00cc97046f5a42e477412691eb20d51b0e330906d005e4d6c37a86f30df20b943f4877123a61e0c3e990710b9a0f7482986c320de168c2fd46c38b8a1b0a1eec3c70b4e0f7290bd1dd03421304126906b1bea41b482d83c90ba2017c1f8878f0f1a1fa43f387830de21a9c839935b1e8a41b43509075268e414c2d392208def46fc1dd41a1a3ba09348358df520da1a84353907520e641dc330925b2062174c02e86f71f0e0c2490b91d30bde41c482d84951dbe01d40d08f4526b61be43b887d30bf6168c325906e8def41b435090750d4e41cc92d903100ba060c37b935b011a3d14019934720a51bde836925b2062174c37c86f70ee21ed43ca873f25560b9490b85ef20b64b1e1e49358a4b717c41839216a3bb09348d4d35720d51ce603f91fa8aff0b9417b9325206109368368df5049a13042bf84d720ea13647c392ef20624b0c17b87390e7a1f9c3ed86f10e1e4b14963424d8afe37d492d9351049a4c147c3925b1bea41b467891a920ea1a6c83b907325f206a408182d30a1204b409586770ad601248ee51a9849a15fc9828f8700fa496c6fa830925f64d82126c57f260a3e1c03e925b035237d483686f30df21bdc97e87e90ee21ed481887830fa61cfc11085d3049a0b940d0816b1e8a0044017934320ea0f44836869b20e64d24829842d23514d2683693458b4e17ea9a1d06d0bde4cec90b842d20e6414c2d2930d878e0f72982cdf5260a4b149b05305a0da1bdc3da873f25fa40c4961934925554bf62bf92ef845201fc2f98256a4b7496c82052e58442093292dd25b0afd49ee11085d32619496e83686a320ea17bc977457f9bea416c02f92e520da17441e4857f09820fc43c687e70de2496c3c987b50e7e49ec26d936120ea1a6c83993152062088412682e525fa0d3293dcf871bea416c2bf84c1258a41b42e883c91bea017c93d525b82e206bc982499d860e17c412a457fa0b64b944ce8f87035215fc83a8df500be41b42e885f70d3641cc98a903124b61f9c37893611f62061c7a282d30206142c8ac8452a62b0c141a7499d8afe41d482d92e51bea017c1e492bd099a1e343f386f1258a02344ce802f035e3d122bfd05b25ca15fc1848692a5f7068497d457fa0b64b942bf90311f0e37d49628f8726c241b437b87b50e7e4d1495552e5a68640c48208df500be4b9437b93150f6a41d439f808ea5cb41046fa92e526c300046fa5315a0da174437c87710fa64c529a1d04120da4d0c83685d1079237d402f936109820fc43c687e70de2410426d93631f0d4d86820906d26864d84820536383020002902c07b04520c3c90253618be24bbe83686a925dd4d7e9ae906ca6af4d5c83646f580b64d6c37a933ea69f08a49a751eba0da08a48f5830726bb1a8483a535b805e063c0465359898e0fc29abc6ad20814d5603e83f8a6a706bc285535180ba4d441149030a6a3017402d90311f0e4d3e18291eaa69b01e41ff534b8d3641d29a4d34520e94d1e33085c525fd4d16172869284b317c412c53438d4641d298ad06d0bf61aa42d085a320e64c5483b53418be21a3a97ccf45005e4be4046533f81ee05e40a2533183564cc299ec40124154c1e03e9306a6770f4403e84dd07f94ce62f283fb87a201cc1fd533781ca3b7a381c7e70e054cd600f80dea66706b4998c04301414b9e2dd92e6a65f1ce43f386f1010d4c5e3fd876706c51bd638787db0de91b8607b8179007a045a069c02f01ee034c044457f860e1a4a0a1c4c7262d034e37887e70e161be43b887950de61fa437083c907e2050c2bf80d300154c5e1e49316a65b0e6c16c531784c6177c98b932b85d64baa993c3d1264d4ca61e885e5264f10f41fd5325845247aa991c19f01414c860bf8fb0a63f3d140b98fb0a63b00e407b81d102294c6e7a28e8719e23ec40e8896d03ca150c2875319879e0fa298bd2d707e14bc607292f0a62b1b0c83753138bfe161c347531183de2a62980c44926014c3e3f3870aa61b0bac126447d879e013423e42c5859a0b141c0408f8442023a985c6010c314c2607b8144a60f17941e88439255d)) (q (ReplayFast.packedGroup 6 0xf43e79265a3da4c3292dced9091e40fa923d045081a40fa91bcee3081a3b72916d0650d36419a914cee308323b6a910cee108463b8a90bd2d71d0d41b6001906d00de483490b521d88d2492a90bcec5091e3eba909c40d0806415a830c46508d211ac8289061241f17041f351f59f6a10347d7506d80de483495b80a1033e474c00180eb208241b28f5c6510af11fee18e82df1e863a143fd9064a0e718f4831506da41a000c8398f8720c641b2839c00320e640bc82f905d1e863a14132855703a24776596906b1445474e00187e3208318f482051af817e00a28d6c3b7235315348ce51958a860e640f45075a63217147745073891e3b843568ee2a0db4174356905ea0d7150c0f25041a082418e247848d1dcd414e001850b0fc5410676e90318922418a3f1c7e320ba103483c4f878bda4bca3fdc1d1056e295a3f7c7ef20ba100c82a47ef882e102c82847e9a3ee002a3f3c9e5131608144ba47e38846102c82f47df8be60ff23eec5e507f91f6e2f8927e8f97016c93647c980ba4ab23e3c20d252d1efe0e391ae8f7b062c98e414380d6050a1e1c6b90785095e1e782568f6b06bc96c47b3879e4b323d8c06b26551ebe34d92708f5b087c914416d832605b20eec1bf03b907ce0e081f28473087c11c41df837e077a0f0c1bf03c1076e0df81da87b30f1c1ec41f5838207d20f8c1c103e1093e110824e87e30f241f8424b8442092a3bfc41d23b91ca63bf87288e3b1dfc38e47698f7e1da2080c7bf02011dc63df87bc8e271efc38946f98ee21be225dc7b509751b9e3da86e68f271ed43c947458fba1d123afc7e30ebd1d663f787588dcb1fbc37247978fde1e5a3b5c7fb0ed51d863fd8760853f1f6c14f472f8fb61cba3d0c7df0f411bf63f486fc8dbb1f9c36e45818f9616023d2c7c90b011db63e385808a2f1ecc28b476b8f5a145a3b4c7b10a2d1d663d7851689771e9425d43638eda0d8a382c76b06c51b963b48362853f1d6414f41018e0a0402005c6e500151b7636e800a8dcf1b9c0054f458bd64aa276fc54324f93a1e03592ea86330f4418c42e387a20b8a12dc22904b5090e1138242846f16bc11b41318d6a04c2677c26b248d27b61e792368fa701f49094789879e48b23b3c07d241d072e29f91f48217072c085427d845609f212ac22904a9118e1e984628e1708348ca41e3838e078a0f2c1c703c907ae0e381ea8483089c120423d844e08f211fc227047d094e114825287cb0f3c1f243eb879e0faa364c6b50d911b1e35a86c68d8b1ad436243fd87a20ff2153c22d054d12fe1ea84be8477089c11d41fb839207ea100c1c9040107e60e481f88d9b1ad43664709872e46b21f3c3cf07cd0f8e1e783e28dc717bc99d46e180f64ba234ac07724490fe61e7921c87ef01940358ed684af11ec1f341478052164412b400380061f4a053c1470051000e00180a700de0f441fb906b087613641fc43f7814e41b435686a10d4e410483a907309ba1a52126c10325b1029e1268003014e01c43e991a90be64cf2126c003049a41ac05380710fa617cc21d920a849b000c053824d26bd0bd6218920a814f3e1c81883f70dc641ac9908f8720620fdc0538f4523a61b8c4f6906a814f019c3e980031d0e10c482983c708021b8c835831d20da174c1108cef01ee477401e87890f021e1c3da87e70fb61cfc36e870b0e12002c370811523d63b7c05382f5049e03440a042f5871e0bc417a83630ece1fec3ad86a7057947ae0728002a3a7000c04f8e86933b145c1b1899d0f61416e20e83dc9f6317bc9054e878fa61b8c835800300e6482c83685ef26b91b8e00187d300e610ec371800326624c7a371c003266e000c03387d31bea41d417b8221000606c43e9843b00e64cc405080eb1e8a00ac0238fb11d0e03dc82981ef078e050495886e30e190fde836904120b60fda8d4d1d32351477601e83dca3a73e1c00187d300e610ec82d81b1266603ac7a28fb102e64c6a83bc07320e317ac905506f887601cc903505ba0da000c3e98df520ea1a8c8204df588760f4426b831899e30c241a749eda0da1ab49608351208111f62e0847c933b1efc3b6424d80e209323e9d05b20ee000c978864120e11d063b887408f1b099493d47838206491401480c90a8e1184242430186020e0239ec1d101751c3e2f4868e8deb49942fd46c3808e111c95b457f84520c1412943f78d5a41aa0d0c5f125e5000e8368df5034209bc820800300be4d4482d42598be64bca069c2cd035e0d42001cdf520da0684133903125de41b46fa81a104ce40c4114826f2082000c1fb8f86800737d4962906d20b617441e48df5082a034c26083f10f221f6c387878d0fce1bc40d082672062096403b8edf0112000c2bf4259a0da416c2e883c91bea105406984c107e21e443ed870f0342099c81882290d86000c12c46c39bea41b482d85d10792105406984c107e21e343f386f1011115fe95a8fb081a741b46fa81a104ce40c4114826f2082034c1fbc30500f6094a069d06d1bea416c20a85d10792068413390311f0e0fdc03b8edf01a641ac0c184c707e21e347d887e703de1bc495f80030111034e8368f8701a63d146fa81a104de41041fb81af25b641cc1339031269608a44ce43f79f0e41b46fa81a104ce40c41379041049a41d41fb86a120d50fde6fa92c51bea) (ReplayFast.packedGroup 6 0x131c0bf89ff244226244f18351040a25cc075919483ab1fbc0b48ed90d4233c477541d38bbe10040b881a51d86131c1f887910f5613f20b4c6ad1dc6194477640f980ca10f40398ee30d4247f477540d980ca036421e906c81b3000c24780d881eb119c92540d981ea074c032800303b203e40b4843b20be33a47d78f85091603640758e8481b307bc03180d882d341740398bcc81eb074c032800301d6123c07a80f9a05e10ec81940f583b20f1c1eb81d500de0a2c21d905f1d0a474c052803903ae1c3c0b480f504ca03e40b5903f00860c243da922c85172f3482e41d983b210ec50641d9a0ba10c482a41d58802069c0d29079206640c482186a90ba6018c351907d20fe076483d8495051e417412584310f8627a482a41d380ca000c2758f8303a60f5c22780730922260c1ff86a10bde17ac84841d389d601940e9844f20ae01cc35091fd20b1074e03280030862417c35086a720ce41940ec8cea81ff00f405284690e79036605286fb03ae1e043c280ff01fa1c0c37f80d9000e0a3414581d303aa26720ebc3c700c608840eb4ebf8a821b120b4c063044207b406b816702d203d417286e70e7e093a732c717232d30461b481e88f1b019c3c64bcd89220ffc2f5907a941b111c82849e98f9a4d124ebc53f08fd1c3e110848f0e1e0f1c828470f814a018c8e9848f20a200e4387498389220ffc2f590848e1f1bec3c087c30dba4b9407a82e502d5075e052803914190196032800303ae01c43ef92a280cb075c038922503ae01c43ef80650006028401580470082010c247905f20a23a1437d8469014a1e1437f8c1101751bee01c921c83b3198438741d793062f344c18ee303ae3b0c0ec806500061bec4dccedd20c6190477646fb80e60c6477586a31db203ac99880a11cca3afc0238ec51db605cc0e8846912da1bec4f4498380ca3d240ec81d70006123c7c2902f1f5e07bc774898302fe142c82e4983930626e40fc8247076e275a774cee91e86265c595813b15313ba64cb8b2b027a2c4a0ecd05320e6000c7748e891dba076498085e120c53ba691b8ee324520c649658eeb0d363ba292dc3650635491e02385bb07cd414e8298f4920db41b400151f98a4a15da8e9c5d30bbe417a829cf4900ca414a83ac5e30bfd41ce7a491d280cb03ac0324f83891e000a7a1c3b703f129f6151810a8f43178c989457d8bc64bb208ac2a5021501960b881d7000601943d081ad1e9215f47328edb1d863afc7628edd022a1fbe8398ee28df7151c0f2411583a203dc01c921d0f0e47dc08a457d80063d242be848f1d0915f600181d700ca1e840d681710fde3d247c183c714fa0184052803908d2123c7a18c1101ee02ec37d86ff0dba1e142be83da9f07123c8284a0da52e48723f7c7ef24523a240ec47ef9e921fbc24790511d0a3ebc608803908d202940f780bb0e021cbc25082168fdf3e142018f828f4301940eb80030fde1e847328edb1d863b845068edd00d2131c83a80390ba248748fad2dd07e1283603987dd141a3b8a3d0c0030f423a24836c63d19d5418629285728f7b01c47c347a19e92000c03287ef0f7a010c247905120be3a148369061007248743c287a109491ef600181d700ca3d2453e87bd091e41723dec48f20a2417c7428faf1e8600e490e91f90f7929f62478f8494af1e843c247fb85d6099458947ef8fde01cc3ee925b20aa106483c4065808e01943fd8e6514fa06b40d892cb1d7e3b1476c8ee905be074415b8a5703ca151c1f24a7d8ff63b8453e90759dc62f367448edd20e6000a53ec0470d4e41d2506c3190d423baa3fdc065008e000c5068e890ff628347448003179a06ac53e85790c7233aa5e6ca0d0006011c74492c9091e417481f86ab20c92836032804700063d2450687fb835a06c4965848f0ff507360fd852303991fee16f8e851f5e40fc7a1906520c21fec15b81e50a8e2f32506cf4900ca075c00191f5035629f48359221091e3e147d78c1103de2832910c54d03f530467428faf03a23d0a53ec00300ca011c2478e8520da29f483081e50a8e304253ece851f5e41b47a181d114f947d60018f49091e417c82e86ad207d41b682e85571f5d40c6821907904ca40ca7a4c07324193a2603987dc839b07e40fd836f06e2149408581cc99d7123c818406580ca011c2dd931880cb075c0018ceb00e601c491b806523e933ae0018ceb1dc648840d892cb1db21aa47744ceb83ae000c90691f500ca3e1c675840d206133ae247905e8fc71184058414199d633b429740658fc606c492381ad02e241b41e4840d00ca3e2474490351e920bac07b81ef014a00d41108141254e002a836c7e320be491c96586a920c9410623483da83af075c001806f0fba41020eccedd08063b6a0ebd06d008e0044037800324e249fc949816702d60edc0eb9205060a0764951cedd1f0e418a0ecc48f20be419c351903e83af07b40218041008e00ac00180f91cca3b6c75f8469233a3b1428c852503a207942408a7881f3123c245905f19d23a148288f43205e02941e3921d0442018c3c087850dba1c0c37f80fb01f2001c06c81d903ae0a2c146899ca52f1b743c05293813241b2938c06f24e149fe037920ca4f7477c9a25271a41a484e909905f0832414292dc423082e415a836c06f241a41b400180a1034a496a936d3450b4e))) (q (q (ReplayFast.packedGroup 6 0x40c484680ff22ea0f761ee903f22490f7637991ed1b0e001c72d821b1d7200b43d583dd22f90b5e02782d7113940fe3d5917d0b92014c35686a721ee462c7c1c2d104813dbe6c391870f5645f42e680890bf64d142d09125087e3dba07fc6f10f86001c72d805b1b0e086c75c8089230e03a4791849501fe45248608f830866481a818c0071cb6016c6c3821b1d72461c3d5917d011216a481049e993d20232817c02d0fa24ae40455021805a17346c4d2df0115361e3d5917d1b123e94810908d0b52361a810c0071cb610043d5917d084244947c2c5c91edf014c98c4d898f5645f40038e5b084e459420a914908521f4c8ba4d8784363ae40038e5b005a022402d8d8713d2021a239c47308ee13526c3c0071cb61eac8be8421224a10a48ba84152292109c8b2840104363ae401680891b12361c37986f124321f0c11c8f831f0a3dbc26a84732416160c2c692749edf11dc1f189ed0b8a3dbc15c918a9f071eac8be9187000e396c03f80791f053e160038e5b0f5645f420a9149080248327c1d0c11e863c8a26ac4d509a614ba7a1c28f07ed3bae2dd844104ad3ba602892c884af013412b4ee18b7a3b7616782409db701fc90f4ce9856a33a2761c07d242133ae317824a81ff176401680fe99d316cc11c4a0d8b6a4102302c2a10629086e077821a886b45d40ca90208437086c8b242c38b7611142ff421ba30e038c10d425985d62c4a0ecc5d900ba03fe147808b24d6092a044d187000e396c07f802b04b245f467581d91d7201340259125211a097c13485b5218243dc34a86e11e463e9402c8a0d0112499437941d984b245f4015800d000e396c30290c104be4234029804f224a3dbc0ec9149058612348b242c38c0a43040ec82c32291076621a80071cb601740ec8088979b179421c85fe886b001c72d8175031e3e94983917483b31bcc8f6843522ca11a40ec46058d2a3c8c24a860522910966006825919d2452207fd187000e396c07f8eb9179a33ac8be8267082a4304977914899d7001c72d8ceb0ca64524207916499d7001c72d93030ca6449420d9164979b001c72d8ceb179a45f4380908d04be09a486090f70dc227a47d24e8580f648925e6c0071cb6099c13690c1211a33c403f8077179933c69798583047d33ae0038e5b19d245246758f2319e245f413392ef218133c60038e5b0e02423412f90c100fe1816248860499d7001c72d802d19d645f434a90c104be0174131908d011243dc2de86f3048247b4168918b2606139c8924ceb80f209660038e5b04ce09648604ce9891a4594161c49501d23c8a07fc0071cb60b0c846825f218209b48be86951e46461c07780fe979b452424a8f22941b001c72d89e982f64082161c0071cb6283487b82c32182099c4f44a0d800e396c13789e98e0245f2161cd891b0e26e411f92990b06161416192f3002e095413e8303070126e6165823a933b01c4050499987b6477c2fd4983807a0acc11c496d80ce0bac972489d8b8e09023fdc51909c51cbe2c1920a8e1f052c085470380de069405047018b7a08fa368c5230ae5181621a916489171dbc368421b89223c8a07fc49122c9001e07880e51e464594302848b1ede0394791870f22ea03c4075916520423ae40c581d10aae123c8a4821b000e3e9407f81ef0e021cbc10b421b81ca3c8c38180f122ca40840758eb90e1e45d42458f6f031607442ab848f2292001c07f87010e5e086c8ee87fb034a0d0487b47fb92da41ac4f740ff89163dbc0758eb9006a039479180a520420744078916501fe02ec89284650fdf011c1f2473d8c824632387c0e51e461cf421d844b0e1e452239ec70309163dbc07880eb22ca408475c873d21ee06c43d5917d0fde05cc7d292b70d860114892828b211a11a41308b268fdf3dbc8108eb903a2265c4b6826103c642341cc87b5808a08ea39ed02109163dbc0c480eb0e06039479187ab22fa099444e89971132024c04c81a7039a4c447d247038e06100439e91750846102c8be933922911cf639e917d0f5719448c6473d8802103420c9149224a01cc02392cb0142462c0d886a921ed122e021848b22ea06b439e914900e610ec050473d81ca1cf47914705a4320c9411c448b81ca3c8c021848b1f4a067c38291490e7b03c4387c48f22c91c1603784eb01e20284003d16501ca3c8c218843d22fa001c302448b89161c0e07891648917122c8be80e51e46123c8a486ff80e64ca2245c0e51e4613ac211848b091e4522245c49b01ca3c8c2458605a1821ef42489186891701cc2458431000d122e12281332662122c87b44fd863a06da245c3170ff51226090839903af151c0f34007a2ea1224791809f224a459407590211d720a2c0eb84690df626643c286ff000e083c58e448984c2099484690f724721a9c8c54483880210b49a2912487ef174c133824a87b31bcc37892190f8608e4926824b25ca0e34157827b07561b943b182fa851b0174133935a8517120c28e848883b300f41ec40f9a4f61bea06cc069258d019607c80d91dba019400187bd20c502ae30280aa83ab1d3438241d38aba1d643dc417f820645620b4c2a105b102ae055827c81f3019403880031f0e33ac06cc06500e247ea032c0d900ca000c07c8ee1087626e207cc0d91d8a3b5c03280030aae03e476e83f702d23b640e981d51d86) (ReplayFast.packedGroup 6 0x4eee282850125514ee600680de94af295c1ed53b7840e2b3a9dac5a304ce17ea9d9c07701bd4ec629e83970d814ebe92093ada3360efa9d5c821040621c29d4c4270b5209b481053a78e9a1de28e0c53d23811fa63f481168287104c0a153a58306131c82b53978b82011c2219396a747063415989c8a74310fc1f1539f887e11e41f1459580be16529cec05f07e14e6e2e09396a7330c1c348539788f20f9a9c9c05f04d24e4a9cac263272706640465391910e081448d538f8b1a18829c6c2ed16094e2e3998086a083410411b5071886641c2623c403188d4e261828164a6131304172805b02ea4c229c3c4d706294e161d383bea7070b4411e53818172077a8e0d1c10d814dfe29b9124a6fb47840249328a6f7056c0af8028a6f306fc29b8758a6ef0f3c1e9847e8ce319bc338859ea6eb41cc917855ca6e70edc2a7816103f94dc62c785830cf118768f08549073a079c02483eb25021874366536f88b211442f283fea6db0edc0a781f8a6d7153c0a881faa6d3153c0a881fca6cf0ecc9b2c62f23494d8e1db815d03f14d860f58ee905154d7e294852509c54d760f9935ba3fe15729acd10d1c7e1024896480f841a203a9abc41b0832395a891d1151c5e109c891531d95b22fec104931d13d54d56242848100a24a0a9a5c39d0d914c7656c931d26954b662a492d8a6531524994534ba6962fea96dc38725b54d462a4839d0d92192c366534b841a305a99acdfb2106099c81b532f8fe21d7c97c52f18a924cba91fc39925e11fd629987f5247d4c7656c933526394d2630f847ea63b4c745fd5249a49212fa98ed31d14f54d1e06780f2a63b2b641d39347070a0cdc98e5347a66e2f3a9a1c4b926254cf63778516a67712e42b953378a8646c299ac20517f54cbe0909328a65703248f05329873a079a14ac0d70c5e0a52990c3bd263f1bb4369531d877a1dcc38d8ad9074e150c25c9313241e305298dc0c903c94c4e2a585010ae530663368c18a34718bc8d186d6a59b4be49668284a62317c412a53058a6a476a981c4bd02154bb61da868d25d94c0603b8252a5fb09ec1238292a5f70ed436a52f9871a08c419d82c0a5e304840f147578b8608fa24bc2950eae125a3b7c68905361dbc36946af8d5e424436952ed827e1b5c3fc81f48eab1d5414a52eb80f6094a974c5c304791d563938754a5c3091c14842bd86c20af296ec5c70b861b3296dc27b05114b661ce91eea5af14e491f47998dde1e62966c75f0e954b1e02692c8a58b152c2bb52c3877a4b063b992bf8e36483a95ec3a907794ad634392b187521b4a957c33324ad4ab607280b0a5571c6c951c3b5241d4a5e257853f0ae54a4e2928484a50f1204941c5c1263149fe33e8133062d49ee1c591bd0d7d49d61de9271a3661b02935c77d20e5499634682fb25061b4a8fec39123f948de09781b4a45b163c339522b8bda09523f2c6ef0fc948a636c921d897215e2907c6870da5481e06b81f4a3fb0afc3af87f10d7d47ee09082dc85f3091c17c51dda0c212123fac7f523a71dc42ac51a7a34e125a8e8c54d2355467e945828689171a3414d848aa31b13bc2b0518b876a1b4c8c3c7f903e545f62f792a8a2eb11743cd51658c5e1b528a4c68723a1449608881dc8f371b543cd8496a1ef473c35f50c18d5e424637487fe8ed31da4401508d875e1c6c31786d6a0ff1a34369413d8d1204f417d507b8e3641ce1d7906d8d121b4a833c3af0d1247448ed479d8bce09523abc7570f391ea63d48802a0cb17bc1fd50638b8e08f282fc6e90d654176231852ea0b701449074f5d9fc607447ae5059809e08ea7c5c6151d7538162de823c9b9f150c0f44dcb80fa4832033cf8b00ce01ac0348dca80cf3e2c70280671b9d3e2e02d805d00be3e2a82bc05d0826177c046926307e141560cf9286a0a716f4744c045047d10f621e8e88a0a306344c190418e66000281fc075233d40c62ef824a8ea301d499a816e87ef16a401886f30de248643e187ad04720fdc1c6827b0ba601741fb92e505360eac3728751052940be03c90709f4b00bc9ad926720b53c8e0b883509dc3012c11f4eb98b92014c11f4665809e3b82153c665054d396e03d922a9b0f01341f247ab885a4c6239ec5c900a60faa303c775077d16562e88415006210d62d48d8887bb09f41c0421b8c0e09f207fc0330119001e39e8006811316542c28678800f1eac8be91870112361c1ee908d0b5217342fd80ff1f4a361c10d8eb9230e1eac8be85cd0112001c72d87d1257227a47918075086a001c72d808904363ae46c3902e9edf00b404549e9805a120e02c808a87bb0f748ba89e925721f446c391870f5645f42e68089268a17ec7b791250b424594029848d090645221eec3dd13d303fc7d28d8704363ae48c387ab22fa173404480071cb627a402b843580ba017c8608001229240c48b280f9224a10d426c842d0fbd40c62f980071cb61d9c21a49e99b0e001c72d821b1d7200b4044808a81ff361c0038e5b04363ae4016808900b627a4818908d000e396c02d8d8704363ae48c387ab22fa173404486f3257247b43e880ff22ca123481086fb229216848928053207e43dc35691750907120c98c503fa06242343d5917d0de647b410d8eb901fe459437d912500a6001c72d91870112361c02d90210b4a462c2d08f8281ff)) (q (ReplayFast.packedGroup 6 0x4b4aa43c3b5290e483a158c7490dca0ac41434719871e1c6233dc5c50cf1059653a89e5295204447b981651e650ab633d82ad179119ee19b832517c105960b2867aa7db0ed49f651c78752471aa60d3690d2552fe1c28360a97b0e241e054bba3b21dcaa5cc3350dee3d0aa5bc5d325c952c6a58877286c30ea41b054b58c3e1b123e4c4130bbe1f22a59c4c703e150d62f2859e855b0cac5e041d585660ab40ea828485570e3415542af855e0a128e6c31f28691c668e6877506c30cdc1df42ab8e2a1c6498b874d06c20aac1425265875e4992701d36d029e380c9e554b1a33252728a4d14923851c7e38f91daa78f0eb49e354af80962272a3ad4751fad52b62928480a957012c02482d897ef1a245fb54a995aa279409c8be0a94f52143b954a58b5208e2a51c387051152869228ddca93f0ed40f8549d876a07ca8ecc3a923b1526e6ee804505b152661328e12a92f125486a549587460eea945c5bd0b720b7a35ed28b0d79461e97d83b5230d377616c948b047d05760ae815900510bce1d793d305e607c26edcde91bba09846ed5477a8ee491aa49c66b0dbd524633091d70ce51ea63d484cea91f0e1c1e0548da9163b8416c548b85b2171c16e53f7a7ee0e02a44c5450c3e1b32a43c8030e4e4f3aa42c71b27a5505ea0b8288a9071c54a40c71b22cb0ecc8b2547f84f60a12a3ed1b30e11518ea318284a8f717bc34854658be21a4291ad2350119380ea3283149be3380c6f8826b1c1551e6a3781a106295176a2e8ddf1f7e099c7eb547785a64ca23f0c6890fc21ddaa39c54926520b4c3665407a80e51cc591547584c23efaa31c22f28c5267e4cf8b23068a2792a39c32f068a27728dac39723692fde3438bf6a8e3101c718546f85420c42a0ec3970a7a5072a36c1fd00ea4672a35c7eb0e3641faa34c67305b55116a228e12a8cf34b46c0826b1a0151962f8807725e5518e08682d8a8c3178c348545fa8be09a41318faaa8bf377412e8ddaa8bb517413282631bd151767e2826f1bb9516e1d9920ea8b3427c70982692079515e1358faa9d8301dc03d8ec0a8ab01bc0b554538eca0bf29efd3df0fed514609c82faa89f0ea4a25544d82660c6aa25c3c128931dcc38d9164a88f14e423586c0a6234c44992825300f61392a22ce0104c2395aa21c3a306520efaa20cc71151550fe9b989fe82bf057c0fd543d8546040c16c543b87161afaa1cc389070e28faa1bc32b286b0d4c836c7730e360ea4836542d87520caca165433a63e0efaa18c60905114e9e9d392da8523091406782908263187c098542f875250b61df942ba0f61dcaa14c3a9284f0efc3b9871b075241ec8b28b9ca82b0ea43449414a84b06a40fe542382aa0fcc2725421845a4fe2481c3271205507e23690caa83b1b041e29382a5271464949541b8a6246c2053c14d014d50563b0874f048e0c9ca0a54198a7a0e5c0ee83c50e11505e3a68718a82b0be4a09c361052150461958a6aa81f01ec979540d8ce60b72a05c11d024a00a2a04c67305bd501e1a1832b13b950161a0832b1631500e1e0919b03e5267e1a08343133d50061d283a715754ffe08d8028a7fb0b6c16e93fb809e08fa389c7130ef54fe615180288eab49041d88754a7ef117c230827c9d9b3ffc00182611f813b1e7638ec504c23b329fac04d08b14fce0258700a7e30e941d18b9ca7df0f3c1e8844ea7db4eb492153eb803e05aa9f4c07104a54f9e1b08292a7cb0d0c7ee53e38dde0efa9f0c3a703e54f7e37783c0a7bb1d3496d53db86860efa9e3c13f03e14ed619f8352a73f0e640f353618a8e4d82810c42720414e562e993b4a72701749ca537f88264e4a7d2c41d1f4903e620c80f887d3003c1f445b38b664e7a8fdc21126fd44961cc91fa9e870e3c892428d88520a322cac26d0b29283602e8f42806f00dc50653c1807a4c32080c1c3020112ee1e684ba853f089414f538187264e0283fc3af20fd4e0e1cb93c6a06301ac81852f78b8e4e0a8bbc41f25ed139e01e84e6a0ab01bc82a47ab80a21eaa874d1770d361a8c35090e8854f0b24153534b8b8a4f02923c5492695112622492468fbf01fc3ef424380a6090a9ecc3b523321c6c9e981f10cfa04cc27153818a764e029ebc53b077e46fc9c053d58a6e0e3c27c82110aba47a49bf53d3876a1b4a638c3a90d0e4c7c63853d18a6e1572638c34306a531be6388c6f0a5d1fa605280350fd14f3e09d81f0a79b157491786d2a797053c1db8310a793467498e53c78a7a077a9e2c54703d14f0e022875685ff47d498642fd85fe0d6c17e425b84b607f2153c105054d4f0602883eaa673112499c53a180de040c0cf816aa73f0ae411c539b8b824e7a95dc2a90ced49de15c8b0a8deb1bd41254ccb997e332c2028cc2a42b13a42bb850ca0a3007493b444188824e6a4c1c983031a4aec39b4d4b842608344af4d37840e25aa698cd310812106c6a54d319a62103c69b4f838b6a41424c1c5b5130534360b8921499eb169c1ed4ce388564e6a628c04b0ead30e606f80f2923b30e448e8c50987b17e498e4c399872343412f8cf49873099c1368ce2923b30f41308c3890d32474102820d10d1247642982071239222643a883f04262222677c5c71f051f2e2ee87ca8e671ccc67752698b8a4e82926d26924994efe12f808aa77b176420c826101f1) (ReplayFast.packedGroup 6 0xf6aad6c6551b0156ae2008f8481ff108407f55a380ba0f4435c86b7044e561c2cf85c72b56568c34c84d70d6e149c295869109c556aead586b7196635fc69f8d7d03021a64019808d09ae1bcc6b591ed22ed56ae35b95ab1afe34fc34c841f09ae35aaad5c6b7085210846a391e51a7956a620a84211a65569e7c2957aab4b1a1c5cd55a19a92102462e49018d0e2402a30c6b728c155fead08d3d08323572695d57f1a56568e3548d92aaff1a8cabf55a1883a108c69c4ccd999a108c664559f9ace56763518d1eab371a8c68d47e79a6e1f9caccd5990412080c53a559995aa083c50a55979a5a1a8c6cb558189b2372aabed5812af95656aca840d083234caacacd4d080e34e2abed57d1a41564e3568d4eab23171c339558f8ae61a5aac6c5eb0c61562e2c1868eab1317a431855878d721adc11383cf0b92167aac2c6a31b1d560e3548d84ab031ab43508d2aaaff1a6c694557d8d4635caabdcd511a7e102462955798b4e16946a24a5788ce16b452b84a48c3318041418618aaef0b3c94c46f58ba61bd27d5cddb04da099c7d5556f875214d4ab75575874e48f2a57c1fd263952561959494a8b300cc2d6930ca6470b44a57511d80de010c9915115a22a447471d513f85060a3c4544e01a8b2098c12e8e009207240c89a9109082e44fa88ed109083e44fa88ad1151c9a102488e5115880a104c717490392064474201915a92070fb42059114914f03241454895914e240c48d48919126225418f8890a77f00c49df52738bbe49ca88ad115080a44d2ab9cfad1f7e097c6ef5543aa864ac26fdd5731bf6387412e8e0caae755cc1348263206d55ce823825f213555c627c8560a96352c41a9556f871615749e687b90f821fb4377943b0d3e0efaab6c3bf0d961582ab5c31f077955a62f292a886c315843658360a9771a1c1c294bb06c1559e1c2833725855596277855c83eb0ed40fa556387664f329bfc03126fd0fa60e383e8aa6b0e24a9a554d841255322d9c03b0b6547ee1c791faaac300c400143d980760f621fbc26707ed122e1d7848a8edf0ebc3b7555f875e2e5237bc3890ded55761d483b315f148c6918855caab71364aa54875841621d2aacce2908323922a6fc4f929bd555e1ca86beaaab085440654eb841a53aaaa7c5532a9d54d61c99534a7ff41fc56353b7a76e4ffa276c4ed124d554e00b800d019913b62768946828f08a40a355518d1e0c5a37bc6f703bd0a8e08d82a2aa9f21a443a8213107d0f161e292d6aa9b0e9c9e7554b80fa0ff2aa4c5f30b3d551e136825f215155162998b30aa5338a4a948e48aa8753bc401554186de4672a9fc36f06ca0b6aa9ec5610d960d4aa9dc46d1ced54e62a486ccaa6f0ea49195535872e2dc2a99c421221554c61ea859b0b221a4426f552fa816079aa96c3d50b36164434884e8aa570e240ef5527aa4e445c2049136aa53101c7195527882a108488155258a662ff2a91c533175954862e18620854712f4151551f89ee215aa37c15728dd4ff61fc83e313da171416f52d18b7e4b44310522da45a4ff2a8ec5b90b7a0b6aa39c39b28e5546e29a8c08aa33014416f5517a336523aa8ac9e109e23012a89c9fd09e230a27d0c68b1f41544629b853314fd543e3448a68aa1b13bc570550b8a6624da9ebc39327ad54261cd86710d99096e2f8920504b5541e1f380130b3d1c3e063802885470a8c387538f8b064e3aa82c3a70781540e1bb83692935539629a85370a662a0aa3ad4751f59507e7e3901504c23eda9ffc871040e21429dbc20d042620f29adc5350a6e2a22859d41f21bd426602493fea0f344ac8a984151c79352e6a593b714dd352e1068213141d34de6a58d371a9626041088a0a9a9708546a54d37841634da81ac5c107c540ce1b7836505c12a56a72834106562a52520c389070e0e2c5204df989f237e2816d35b03e137e627789f89be7264c19589949be337e47048df304c209b46f84e099bf209bc1328df09be737cc133902c9bf337e4704825d04d237c2704d09904be386a6fcd045206a098c6fc4df7a0f237dc130826d1c1137de6fb8267206541e683c8e4904be42caa80c5c50ce553fe2778c04a9fb191422954fb8546046c08554f982a2140c27054f78a6a14cc56f54f5870e0e2c46254f389461fd2a78c5350a66300a9fcd1c927f20e02a77c7710abd53b62c785830ce551a6113822d28d14f7e1c593df28754f1606493c4a8d316742c59468a9d7082c41054e98fda4b5a8ffc55f23fe07caa73c4f913c1539654b832f158d538e27b8bfa85f30eac17c54e18a6a14cc61054df89de26b2a45c3a726b95036a45940ca9bb14d41c586c1135618544f853eb802e4faa8dfd381237e523a961c3a92585536e2cd85890cf14fb610493eca9b33ae497492990515535e8e786c09ea70a6ca544f4ba5e60c5a7a0c5c70ce9260e01989829dfb3d2c7a982611e813bbe7778ed904c23bf2a6ad1ab06a14f9e123832f27ce0be2a69c689163153460df81c114295126a2483bca98b151c08f94c4a99f1df483f5265a366495a848d0910d610aae09f926483ab06fc15581d503c153361308e3ea997044454354c9870a0afaa63c773291d531606581e4a9870e141e0545187161b02333c5ef0ccd1c8e92187230eca5142a54c27b071a1b92a28c68905360c8ca2852d38b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x335616b8d650b8631f468f8c9f0d52357a64fc6451ad1318660c8c6108ce11a466a8c9e9dbb16f47708c7499ab013c2de8ee10eae31d264fc46908ce0b5cafc8c9f05ae314469295831af1327e6338c790d5231ca630c1c52b522cc260cc1c52b52327c598846708d232946288c6088ab119c598424f8d4e093a0e2cc19038a13ac32983ed06fa2ca407884549833194c66a81c509d60fb4078845506fa1ad4ad38d7d18321aac34e8bcf1a4635fc16795fa99ab03c40e284eb07da1adc293852b0d4e1a84ad38c591b26099c3ed8d1485ff03b40f4424f8d5a34a20e2c1c519aa093c16ec6550d5234b20e2c1c50ca635fc6b58d3f19aa0df435b852706ea0b742c1868f0982136c65982ff18a6112caef42ff85fe190c6bd42ff806601a42d8837d0bae0bfa16ec1c50ca635fc1278cd527f6348c33486b90d6e0db41bd822705ba328c12082b7002a0114585859f18a617c41318d0e99ab194c35b86b52bca33542d385a31a8219246a44cd586fa149c1ba8edd0f9e47b4ad995a71a8a4bd462c844b2bea52bc66a559180be00bc0c6808c890f14b4293851f0a5619342434edd8ba2093c35b86b52b223b72abcd4af19c13b761be8d290bf609bcae8424f838a194c1be8f41049e35f46c985d12af24e6468a8edd0f9a17ec13395d181e2316276ed3991a2a01ac2e886b70f8649441f884c10d1e1a4c2f482e51b1a3a1c24a8267191e039462c424f838a57bcafb865306fa3b7412795f91945093e1278d3e9dbb4e6476e86551a314e6635b85f127313b7632a82451e8255e42e8837d2bf23b7493984c10d260b94afe8e8704ce57fcb0095d123da1f3caf9844b0362142ab00c0f1188957fe0788c329dbb3b743c755fd8e763b768f68edcabf734fc651824f89ce1e043e192512bf6172c2f885e91a1e35ec03592730982093c34955fb8d6e1a3c34884c1060e49cc68755f9859e4162af9d5f30bf5093e172862f049d57de32a8d74890f35b47708486ab6735c4ad3c5c72b6507160e286532b59071632986552b4d070e0e181c50db957d6022844b256d57ce62e82671a31569e33e85dd1e82565a76ecd951a9257446554c7d809e3b722eecd810d363652048c2630121121e2368c6e87f3334c24a8c7c86fb10041be95a7090e0fe42ee95e70c9e5682af3d5e7081e102469c55e7989a100c62245dd86fa100424383f90bba569c6248d3308363534ad5c64f1ab5121e75c95a72b5214b428f864d27e6121aad4c52d0a3e1204628847eab4f56a41be85dd2b4d56a61be85dd08023e14956d5a91892101c6225261a4c2313420a8d4c86fb0df403685dd01e256ac75c92ad0c7a579c20195f1990e12546b155e7990612546a152adab2a4ab2ad5c0f10bba3a242de85c92b2a35421bec0450bba1004050837d079e16242c8824101e210041b6837b2b565654af392b32b633544956cd3f0806357a1bec401008a02841be852d06da0decad895f5255a57c4af98242a55b14b41be8401008a56c4afa80a10bba0db41bd95ab266606c4956948d04754ab6296837d255a56c2afac0ed01ce02c2ad8c04508020dec2958227005257d4ad855f18bba3ae4ad555b18bba1004296851f278603c4075848507f256aead595b11a9e100c6ae55b1882e10146a655ab9a6634e42058d3c8bbb10041be852d0a3e0dec295822707a21774ad895ab008a01ccaf893c301e203ac072848501620fe4014957f2beb4adc999810aabe74b2caf355f1a86a57c2ad8c5dd286a56c4af8ceb91a7d56c62ee84270852561eae595872be21a8c34d95b11e82359432a8d94abe3149c1e882270a3e1ae4296837f0b92199c6b395ef8caa365aae5c6b71a7a57acae58d46abd71a8c34d8d1b1e823512ad5c5dd2b563112397c6a3188117762ee84210e5e10647448c4d0caa3172af3d33303620b72397c5dd0832107421083d70802171c2c08c4d2afe35940228073014206c43548d1e8b03171c2e185830b4e0f1c171872f00ae01f403f8073186a30fc6278c5518b230c42e9864318ae180414785812bae316a2c0c2210cb60bdc2c08741049d1776a1a84010bba314c039872f286a17747448c52a86b089c2de94348bbb107c20d83c70802357c6b595e71e82575c6be8d7f0b62196c3e98cb300b657ac9928d0f05ee177432180e91912343c1108d7b051e093c39d95ed8c4a1f12af5d5d706ea0decaf4d2cf0635579e20087d31a461adc1ba86b506f64e1c18891e51afe1a7caf2d5911af9479635b85ef23c94e1e99293870fbd578e31f8d5aabc333543548cbcabbf52bc66755dd88b2482aaedc03301e9552635c86b707a25522aecc6a51ad54d0626d86b726815756aea8d0b1e823454aeb869b1a2d575e35b95caabab0f4435c852d06fe149c28f82270d42345c33385c70d4e3452ae9c4d9241951ee35b947aaba3101c27355cf9e823162ae6cc4d0846313aae5c5ef09ae1a3aae4cd450d4e34f2ae3c6a71a9d571634d8006ab87108469c55c18d36363aac6c6b92b193d0635b86b51e8156fe35b86b51ab21a6c6ab8f4185a23d0290bc6b70d1e1a4426082e5242d569e20095a6ab7b1a1c6cb55bb8d0e485e90b9272a86b1ae435b83d1286956e608181a302d556de35c852d06fe149c28f8d471a660f4433355b5a7923302ad9c6b70d6a19caad8c6b50d3653b469455af88da) (ReplayFast.packedGroup 6 0x1ae4296837f0a4e147c1138d6d1ae2170c34d86671ae51d9e02282dd093656a41be852706ea0dec21d8df50ece1dfc95b94af264a11a46578be519760bdc66d477f808a0df4293837508764adca578cd118a2318a340c30705ba126cad485819a7235e2183c2dd093656a41be83070d02160469f8d7b08ce1dfc6b5849b0a4e147c66785730aae307a3bfc52706ea10ec81786fba792333a2c0c37d0a4e0dd42c08d430df610ec81795b48df7089c35b86b907a217ac2cf85c72b911606039804506ea0dec11386fb264a55242e387671f0e16046c6476780e610ec6fa80a1256e06c418a46fb85ba119c022849b2b520df437d8d130ece35bc0758c7719a600e42ab8a568ecf01cc21d8b27014209940d88d268df70b7423386fb0c82346237dc2dd093656a437d826516611bee11386b70d720f442f5859f0b8e01cc022837d0a4e0dd437d843b205e02849e481b119791bee37d86411ae91bee35386411b291a0618383d10d721adc1138c5318ae17ac2cf85c7090f316434d86a718b6575c627430785ba18041838c53188a168c2e68467090e30bc07c86fb0f021e143eb86170d024bbc61f4681988a0f1c11082650dbe310433595ce890f0b74071849118610c1e744858307f60b7424d86230c12149c28f86b50876195c2b986da85bb0b7434081c5060e121c6a8463f8b9617842f185e71aaa356468386010cb6088436f4487838a56aa183c2dd286a56b434042dd8d020b741838d430c7e3522183c2dd0d020c1c0e287670efe312468e84872b251d9e3b3877f8efe315c31f8c5c8eff0df42938375086e41dc07393c919a51d9e7a081c51892355cae3848786fa149c1ba95f5089652bc662430785ba1a0418381c52bc63552183c2dd0d0230641be84871e82190c1838d8c8b031a9c6b74307860e344c9ca87cf23da5162183d325060e5702243c2dd0d02160432184330bee0df41ba837b1a4e09bc2438767270e0c4465a8d1316260bbcad1458185ba1a043218d6f0d5a349a243c5ef2b090b7634085811aca03c42e68c1906fa1ad464b8c9f23da0b7424384eb086634541378b2f2b0e00cc5778cf4890f30642d181c506fa089c68d826f0bf61f343e887c32572121c6a285c72a9256dc0488d04890f168c1be803325ea33d43bf8d710b8e121a3bfc37d006609bc0cc877f272603fc02c8c6d18f2038c6474c6d844e171c16b8c6c9a37346c6908d290efe0b5c64d42dd8d02160416e4d159832168c1be852706ea346c97a8c6701c64f2465e4c9f8b9a168c1be82270f9e17ec9ca826f1a0655242e38d290d4e4b3c2198d20992f310435495a718b116066b280f11832168c1be85810f9e1f348f687c31e82327c64b8c4518b24bd42738c2f2aee30ca64bcf4123da30642d1837d1dba28346828d1525ea139c6329577192d3b7660c91ed0b9a168c1be926d04ce017497282e51db949b66828c7f25ea038c6324edda3da30641be8edd28f651646a345819e820f4460c837d0d7214b41bf85270a3e089c76e926d0d4e57bc33395d72732342c9ca85812b9549b662c8d93272a4e6468a4edd9e8217dc32a85dc9acb03c460c85a3038a0df46998c491aca3b748f687cf272a341c9cc95be9dbb0df497a8c6b26464a646ab82cf09ce32726b2c5cd0b460df468e826f268a1f3c3e891ed25724bd463580e3190a0164662819301fd327e293852b0be64c9403f934f060e482c1ff843309c5160662784330b0131b6aa48c9698bf361434d95d7000d306632686551b1524c66a085c32bd656da340c1c51a9a50d46af8455038a3534a1a8d5f07a21ae4296837f0a4e147c11385c70cce3d04acf44559aca1a6c3538d672bae35720e2c1c518be115463680e3190e12546b186411ad111560e295a908aa306462f86811abe327c69c8d610ba20f241be85a725ea486c2368d650d6a2de44988c210c1619ac3d24c9f8b8e08fc97b80451a3e09bc6264681838a317c64f85bd18be30640e2837d0d721adc1138d611dba358c2eb860124da167c2f185e71ace342434093f318d91a0611085ad07924bd43c092510dbe1a04939526d802a1c0276ecc5f038a18e46b44c5f9dba18f476e864124da3b7422a86b90bda36042478c5f01c6319413380e5185d317e63f8c5f04ce03ac618526d9dba19046c086b91dba17b460c848f0df647b43e7926c8bdb17b4318526d9832169c2e8837d19220394af951dfab5234e276ec1c52b52123476e8d391b053b762468c1908aa0df42d684671dba315c01983db0f0249448ef86511b21477e62b8d7b0ba209bc133939d1a4e344c34393991b1d3b76246848f01ca323269cc6b90d6a548266ac6311a85115622a8c19838a34e46a48641091a350a22ac4550b7a0df411386b90d6e2ca445195ae88ab335460c81c52b520df476e845498c303d48ef8c6088ab11546af4cd5983207141be8cd51ac2327c6af8edd8ba249b266ac1c52b520df466a95831652228cad98edd1af156ce35c86b7044e31442e18c732b5f17f42cf558388d22cc266acc190ba20df49364c618ba24d1260cc1c52b520fb41be8c6118323354636958308a62ca2ac1cc9f2b0533560e28c511ac20714ad483ed06fa1ad477085bd08a62cbc5938aef8c2a2bba60ccc61038a30640758c6c983331840e295a918323354ac1cd6108da2cc297ac0392b5d)) (q (ReplayFast.packedGroup 6 0x31b643b848f091a461a506d007091a3fe2451c56f0b5a12e431f8c1307a20f3c6368a0d1826159c1e883d307aa215c48585431dbe0ea429788770a964bec49688a310061a1c393901129663fe2636cc130ace0f446368fef09223fc432893ef1fe6215c3508edf231621da636c56707a60f5424685631ffa317c42b85431dbe125429788770a96462c262892c98bf0f441e78a0d8ca2113a31fc4b907a233846628cc90c82123466945ad838e217a2b3c3d1079e28342d685671996330c20185628b5b0f446628407080631d466745678b5a28341e983d50ace18fc2b2856b0a5d18fe1e88c6d18ea18fa2b3c3d307aa159c2b6852e8b5b28341e88ffb0b5a10142b19012941b28341e883cf19823fb47ef8cbf0816304c7f1456f98ee0f3c1e88fdf0ade317c63a8fe5082a37840788fe098ef15bc62f8c7518ee101c2048de901e23ffa63bc56f18be31d41e88fef1fe610840788de298eb1944329900898db105c2018ff098bf15bc62f86510b59317e1e883cf18be3f7c2068fe498bf100c20c8ff28b5b0f441e78fed08063fea181c30307a20f3c2d64aef884251c22d6c5ad1c4a102c71345ad882e10147184303883e0c0a1e2c3c5270115be62f894d0ade16b42b1c563198e332460990088b5b15bc49384b51ffa16b40e78027002a249c1e883cf096a114404f81290ade0074418857324fa3cd42a5817902ce3dda2d6c1cf004e005449383d1079e12d4228809f0252113c577856f18da20c42bc83d11e6a3fbc0c881791fa63ddc32286e120023f042d6806b0bbe13d48fa93c098db3ff42b6901298d7027c2284c5f8ade14f42af8c5f126e249c1e787b90e2e1fb49c193b101661824254828a98bf2bbc62f87b90e2e1fb49c1846d2761317e2b7853d0abd2bbe2b783cf1fc212dc4934a0d95de28341e785670ada330465f91b895df0f3c7f048a38b22166c347456f924e15bc57788a3079e25346608fed197e304e2b5856523712bbe24f88a30a7a2bbc3dc8c1295df126c62f456f924e228c2b7849b15de253429e8c130f72317e3f693b1079e1c5c62f9382982713ac2ae4aef89362bbc49b48a389360f441e78451013e304c3ba83971062228c48a8c6987520efa577c53f15dd318e2358fe69827126c1e787170fda304c9c193b118bf02cc304828b126d228e1a288a2983313bc4a34c13872e1c5c3f69447270520ae24f882a97cb13e4418456f88d2119ca0e45638ade337c2b785630ad233848dc4aef87a60f3c9bb84810c1202cca0e4a0d879e3fb2181c3d1079e10942099100808301049fa430186060c02498c111144d2486038933091130164213808a8eff016c3bf486980be00c4926478b8b5217ea3bfc031030209a40464767a3a25302380c04725911be6102820f12f11a062d692f48c7f18fc8058ffd081a3fc2333c6671eea13247fc4667898e13147bf465b81ee496231fc63f1ffe10447f7463f8846102c7f945ed910e035c46e45d990d222222e3c4790b7e0f8a2c0c03f2619139e69686ad1b01093e354824f1ae10f6e6b686ad1a490df61cb91c085bb123c2468c8c85a3149c28f958e80733ae401c40919b2212346ad403981224bbc01c423b892232220e2c2152add00e60e28091286a00e404082dd06fa08ec69f8d0f006616b4233822100ba0f6c3c0878b0df2022c1318d231e8235f42c08d7b09ce176416845818c823602273cc89092235ea168cd3f0b5a0f1c24d80792b1a35ec30086df0cb635fc2f795d72bb908ee0e2803905ba0df435c823b1a0a099c9ca87cd0f860b442358c691dc2038c2c18c83141a3352168c091286a00e404082dd093656a41be8b2708b213acae5423b85ba0714048803906fa576c8f687cf272a08ec13795d51a0508ee1be8039038a0b74aed91ed0f9e4e549a285cd1a32190468941c5812250d41e8803905ba0df435c86b7044e07143338d411af200cc2348c7500960b446c185eb0b3e171c6c285811a22099c02e823b01161bcc8f684e70d5232941678d248b03199c04882d11b060c1e03f8f8685a3199c04894351af2089c1688d112a92171c6c286a71ada01fc2f983ff09ae5712168c66705ba07146a0846918ea0244a1a8d79007200cc1be826703b2038c64541c585ba126cad481c51a7235020e2c091286a0b7424d95a90b0200e40198081012250d416e849b038a116492587810f86199c168809100720c1c68885d300ba4b94172868923ca001a183c091044e55242e38c5e85a3024401c82dd093656a41378d391a4a3d0462f41c5812250d401c82dd093656a41be8b271a7235e413392cf1a21024616e849b2b5207140488d391aa502460e28d33012235442d382dd093600e40408453078e56a41be86b90d6a119caed8c1312422c9c3c0826f04ce34746838f410bda355c6aa86010b9a524a048c1c51a660b741838d5308ce00e4019837d0b5a0f6c3c087c30b7a0f1c35c86b7044e381438080150b3e178c2f3863f1ab2341c6ab809105a23472183c1c5286a19146ad403980720714a1a9053189100e616e849b2b5207141be83071a6631243338d5301d631ac01c846706da149c1ba851f198a07a452b80e5233a352a1bfc49119090c1e16e849b2b520c1c340837f1a723152333c2dd0936477a1bfc1c5044e24c43b382dd093656a4ad3837f0d4e34e46c2437f87a2) (ReplayFast.packedGroup 6 0x1882405c4b71eed0de67bc8379129a22344058853096e34544158e4721ca064c4088341104520ae41582151a89204644b8343102122361e8880b1ff63b7481284b71119202e1e883cf096e194422943799ef21644013801d0b3631e425a84ff10161ad463b81670d1e3bcc2b28c1319060de41b98be5062a24046564ef3896a202c1e883cf08a63de4779864725b13bce2c8859b18f213fc3478027003a31dc0b383d1079e114c17f8cad1202489418b4cad9dba0f4448ccff9204620fe246900690170f441e784b508a631e427f85890b3619cc328880b0aee150c77982ff98f20bfc5f2480b8b22166c2a6868f1eee34c434389188adf009c00e81c9038e059c5f2856f0b5a20fc4058cac9ef30f441e784b708a619441e783d1096e11441a78f791f1613fc4a6880f1eed3e2e1a784b7079e0f442288f791eee16442cd89190d1e1a1c6984f79a6e6142417fcedd0b120f442cd854d18ee19cc2bb854305fe463c8a7848d22d53dde76e83d1204a3fec446c48d2011214e44688530422208a765cecb200612547f74f759f96408c1478ed29ee3325c8394f6ba88a097c13690bc997f32fc7de4e7d9cfa3ee4141901e9da339d47d782831fe91a6e339869a909345944244c879d92321c80184951d953b2676e8c87091a123c768463f9dba0f4431f8ffa9b07391c12f90b087f30fe46624d61924622d430a892e9aa7354c6c1848d1ac1389620684271c4934c676e83d122da46442469150990f3b741e88fef1d9212447fb4c47988e0b74af84c4b892a321a623cedd07a235541bf8d4c98870f441e78d311896311c6214f61abce3534624841b1a65256e1e7895a9e83473c96b485f8a9a0edc0fe47818f02217a779c2ff20513b8674882611d593b762cb85910c6139ee24f84a11245396e2758c6b106938a686e90cb080e43526f0c51909d1254ea6b92fa890311a42338e7a87a70f4c1e78480921f0e9ca47469b921e1a6c8c2869f21e91a6e34d86a921fd243e87e91930d46460a2d8c5b112a5181618e86049163214c4589381121d35e67f0953b20012406344890092b735e49ab912290eb4ab4abd44818a8e120241dd54d23364e12405c13b12b515be41d856f1015203e43a880f104521d610a88749b1b14dc42f4d7987a20f3c6bc9359080e361620a8e269af30f441e7910115de44b268dc4011a3535be36583be9acb127c2af488d842a084c405483f911a20fa6abc61f25b122362b7888c9a8b127c48748598a6e14cc42c483589f213bc41a4d43876e053c3024d4187a2153c0a893732a5934e607181e89a53077438b877518d134961d283ba991f12c42a28c8e9a37143c181435b866e19b41c591db23fa1fdc1ad93e28eab09ec06b87549a2b0f4c1e785470962120606484809a0b19f43024cdfa9021faa66ac54f2a61334e8d9938483d70e740f54cc78a8e4c6a64fc54f29f1323604f81bc99071ad40e38549237122fe1c594429063127c3fa42ff85fe320c45f885f004e005409483cf1ec2165c2c48831042225342b485410a7e3dac310893708ce3dc245fc5970b120054011885f03a220c445f8211129a150429f862112a624dc0668f8a9907320c42f84eb05fe15044a68545126e127c2b087b90e2e4e0445f4c8390be15bc4a94be5991a220217fc2ff2372071c0e4885f19be24543c0c205110116c633688ea85ff0dec1b6803917ca0bfc2d88781007234046418caa8f0300e468083d11ab60dd41e781ad034606bcad08d2d19c20ad4a578503198d16c617081af05b50bfe1e78d490b6200e41b6837b004e005464f88eb05c20b6c0948cd305fe13041e78d49007234041e88d5b0b220f542c0878124a249cc68c93991cb613a2669c5910b36251c665c68f2b79331e2c8859b0d1e56f447742ff87a2356c1e78d4906da100cad082ff1ad1327e01c8d01004e005415482b9025a32aa5f2cc791aea25345f28d7518f225341e883d5193e3062661c15709c132fe6f7825f1f993296a2f9572993f13840ab9530992f48bc2ac4c6b87a20f3c25b8c6a991f0f4c1e7934898f3249c25991eb18f1323664688230406214a646c209040a202a645c3412585249e181892698ef150435a83d307aa31da638c20918e132166428495091a3bca642d0ad091e3be263bc1c918ed31e6181892707a20f3c259844e98eb199c7bc47238a961382327c3ad0e450c0e63a8303190a193c3288c788607193c20b841d080a321418183d10ca203c48964c8598ea3212644c54d0a8615d2642c3d1079e240a63cc3d1079e31e48828423220131e6208840b221915c62a0854b0ae131de2a6852e923320d448c8209110931d607883028c9f0c0c1e883cf0c9e31d4881913701e210648954c7581e231d4885840722a531d62068403222d193e20085910b1217fa181c3cf07a231d41818c770c9e445263bd527082610a420f910498eb0c0c63b864f190a0f441e78c79080a10447154303860631d2642c3d1079e54a2641c2b911d531e6712841d1c6931de1e883cf222931d61e883cf18ea38a471984031c7931d61e883cf18ea103c20d910298eb0f441e7910b081244aa451c48d204518fe24690248b5b15bc2d6854310bd16b625c88a30af240241e88ffb0c7e15bc2b385ad0b22009c00e83d30b360f54297854b0a9a31b4282868f02ce40ac7c084cd128d))) (q (q (ReplayFast.packedGroup 6 0x2c141958b06904700e468086b505520ad433b8d949023005411486b90d6e10442028d811a92179c2dd859e8be300e4680840b082210146b48d811a923bac9cb8c7b046e362a084c0f11a5a00e4408882328ce3604acb80151ad21ae435b88351a3208a407587bd0be2167c63d81091b2217042e680f91a9120d641a86ad1ae920d66fa8d5b091a3644415c5e9242d208e4088822904b0dd41bd867d0626493a411c0eb0c8e0422408cd691a5a00e4680852d06ea147c1bd88111a32097441188251a92105c2018d751ab64c1c6fa8647196e0c546cb8d8b08fe0bbc2338b14904b35a4411852d0a3e112432380eb0909208e6c0840d0846356c6ba8df52b2d20466b4837506f61ef44088d81081a108c20c8d5b1aea35243619386902336446b4869509223242405c0391a02202c696946704d2097462e8d1900e24892405c0150072340435c86b710163174136825f1b02346411486e10bce167c2dd880f8ca6352429383751ad2106cabc480ba66201cc078806d1ab61e066b4848f192104266c58d6900723404296851f090a31ec235828316e5041e083810906ca079a387c33510751b2e90980028bb30054060870e8b23005406291ae8ac7158c7b98ddf02ea3cca2b1cf2b1b7a05cc6e644ed89da265419b899089db0cf41a18b0687ab24c458543d392f22654102896087a3266c59d84f116710f3ea8a8c0686070c0c1e78eab08ce3a8a1e7c46b08da442a181d1551d6a11a488c40238046081c1068a348047281c1098aa4802b008c00a84eb124d00562768303002a1a241e7815711f50f3e1e9801509da0f3c1ea83d10cfa0c0c6f091b087a70f4c48a8563129a36341d4855d0f6e1c6c2c4884889db24541d48563129a0f4c2c893cc879f0f3c1e984ed0a0f45943fc924089db008c46988c90ac6253448a83d3070a17621e7c3cf11010d861c283608607008c2b183cf09da0c0c43b44ed922a0ea42b1894d07a6141c958918b0ffe200c3d3877109da1b2c9e685610a22123c26746cb8ac613bc4a645078d0e13b62b18023125a0c0e2838302804724541d48563129a0f4c25b84ed1cb6008c9e687812916033c3654781879e1a1c44244fda32e007408684fc8b3713347f845918ac62534a858d151b19159e19b8d6e8ac716442cd8c79002a1404347880b079e0f4c76e83d10ace158c43b892d0d0e462c63684912295176625083608b6315742d6c7b70e364ad21e7c3cf0b5a25346c683d3002a350460c855d0f6e1c6c48a85b1256a21922d8c94d1b1a24541d483d3183216262ae87c10dde52f21e7c0150b5a35042c483cf002a16b44a68d4107a60f442d88c191fe116c600a85ad129a35041e792f10b6223bc60c8915070a0f4c76e900d091a0d822d8c01525e20f4c48a94bb11d50f3e2d680151a82141c00a85b1265206b41ce854925e20f441e794db248e1b3432494fc8b6300542d68d410b130f4c00a85910b12166c34786db0ce640ac81489010b620a841a391248b5b0f4c40585ad18ee159c49743d3802a16442cd85d9038e0f4c63c85010a864cdca6d868f0f0247442a68c77120246e42d88d928f0317641e985910b3631e400a85010d1e202c1e8931d128e345425c8687126e12741f7913289db203c00a43d3922a25341068881002a35042ec8d152a160f4c49e849f183215643db871b22ca236a1e9c3d3256a24521e9c0151a82176468a950b07a20f3c3ff88030dd21dc41e9809f1832156424d84530bee127c48a889f0d0e0d0435843d3802a35042ec8d152a160f4c27685588bb317644a68c79002a14044a385d9129a31e400a85010b22166c34784b90d0e31e448a8edd07a234c43c081c91826359c6c7848d1ab117662ec8915002a16441e8859b0426553c42b951f1a820ea4347886507de1284343920f2266200c258877110b215622ecc915002a0f441e783d5013e202c4a685d90426327c43283a9096e396c22988430d0e483c2fb83412121203e2818c6a901700542828c788d973b74643463f89f20d0c2cbc5370aba15be365801c889b39943dc43d389360f4c73d4379870a0cd41df42ff892a45a20a3c3b30c5e48c2013c38b0f8d008ea858d8d09560f4a00ac023002a2534013890b104a085427c83432ade0ea44978c8f124614cc2ae87c10dde0efc1c388b4804f005468d401d871231a200ac02318f212e400e86d9028e0bfc00a80271886304a17fc90b125e209442b820f0b59051e36c8c791dba12e40e38d1518260db46e78147004e038462341478b2e16243108edd07a235846a9402787a20f3c7b0401d8972008c2c88589003a009c2a185770a9a3ddc98e85ff12b5009e00e84b9004616442c485ff12b6242c4128857041e18fa00ec023002b007400a80a080470de44058c79089a13fc25a8edd004e007400a83cf004615bc32b881101d603943ab82ff028e3a040328563203a40947f693bd1f9915be25a8edd18f213fc36c856f18260394623463f98f218fc2b1480b901625341bc84b70db6323c411880f105613ac41a85610f721f0438b86ef079e192c07588b11af20ea4a4788b8906b0de441184b701ca3b22415c4b718bd203e40786da9047202c4a686db06f2214c407c0eb23c1202e4a6837907a212dc405880f10a634544158811089a456c41a937319a9204668a8edd0b2e162432b80eb23c2) (ReplayFast.packedGroup 6 0x97c0358c5d008e1c0c65b82f7267d0c266ba82011b02058c6ad840b0879024604882011b02058c6ad810900723404293852b06d6178c9cc9461061e346417283091d0e138439d921920ea0b0c2db8d492b42362c20182371ad203b463d436b812208046c081631ab6149c295836b09be13a41fd8d49080610f21fdc6c318ba103c21e436b8212058c6ad82011b0202441b58d9707f613246ba837506f61a2458b831b0bce0b0c6a495a1080606c46b484b90a19132665b8d9706ea0dec4088d1906360bdc58b43fb812208046c081631ab604243708d190d123a1c39d921907f635d420985f118b90fee08481a90a150dae1008d81098256f4187c6b70bc61a3a048c2011b020c3c0488d910bc2130435b8cca812308046c081630c46024421e430f840236040b18d5b02122cac1878d910bae0fc43ca874106d634640358cea86d7149c295836a87e349cc1f88d1900d21b8465b430f802a2cac1008d8102c6356c08480391a021ae435b85270a56178444c859f0b4216ec6a4830f0f1e49cc68c836b8dc24e64274430fa3da1602100c1631ab608046c88495192212340748d688403058c6ad82011aea1adc293852b061e34643ed820109ce35d2187c4e7007234041308411105508060b18d5b06d63174100840d099108061b58c5d02120c3c9cc8d190402058c6ad92170bd2364424a80e519210dae084830f0402058c6ad85d10a4e0dd420a836b273a130434983092af10dae01c836b1a010c3e10081631ab6149c2958d9705de317420a830f196e13a42668b2a861f0bbc62e8d9704020c3c68c81631ab61054add8415007234042e8868b273a0dae3c987d10f150c3e0b18d5b02120c1420a868916250bbe0b18d5b01ca03c43c0420182c6356c08480391a02149c1ba826104da346462e80e500e206c407880a11ad233848ce9389081a52ba0b1c0391a020bbc1008d8104c2058a100c2ef101632ac1008d97007234041b6837506f617949598d9505c20ae434e8d75260e1a24af48bbc85df005435c86b707f60bbc6c085e50b76167c009931885df0fec1878d750402365c2fb857d05de35a42138c5d25961772177c30f1aea0fec01c8d010b520bbc655836b0e6a1f5c1008d970c8636442e0847b0b7231ea2e0c5f724d217722dcc0391a0216a423284790c32362a177c0391a0216a41fd830f1aea14b428f87ab0b8227b46c5846505de31ec2428283046e1cd43eb930b0c863642177c3fb061e35d44f687ab0b0615f423d8d69084e0bba2bec52706ea15f4abc436b8072340401d86b70d6a08e42d982a906d636522bec30f1aea15f426c850a8afb04242938375035255e21fdc30f1aea0fec2be85b90fa632da2dcc52706ea04ccabc457d9ad20fec6a482011b2e1ae435a85b9164e119c6c586210c8e15f22dcc3fb007234046a485b5007e08046cb852d0a3e119423f86471b02173c4cc457d8b7e17721fdcd4907f63604210841918ba13260788d6887f735241fd8c5d083610f63298d6887f717941878d75007234041b6837b00e64ccc9598cab05c249dc6ca430f8402365c293837506f614ac275830f1a920fec65b84e309921f7c68c831b05ee2fa420e841f1b0210f462e43fb8402365c3508ec31b010c3e100830f0bca0fea273c6a11b2d0fee1fd8d96861f08046cb830f07f71a846c0430f8d721adc2dd90512415080629383750dc655e41008d812bae35d42f78fb10d721adc039905118ba16ec20f8d48840317bc10082ef87f63172100c6e3196e0424aeb8d7500723404018826d00b6060c214808d0de21f0c9cc947b1a320b94a5b4163a59e3462084c1091a5a058ca308d970d3e210c6ca41639a5a1ad46c086a92b2e52446ca410984020bbc6ad87df02123604273959709ae35d2084c20104520bbc6ad95490be6058c69680391a02042462e826900620dd41bd85b90b7636546a48ce90e6e486c8bb8d75244e556c18a42ef802a080411486b90d6e0bbc6c085e71092167a177cd2d007234040848c5d04d200c420a85a905de32dc3bf86f32432208c11c42ef84020c3cacb420185ca34b401c8d0102123174134803106ea0dec68c831306221b8c6ad8e870e761cfc90c92b919d24dfc6ca8d751046136c11c857d0b5236020b1cd2d007234040848c5d04d200c41ba837b05de0b942ef82011a320c440b1807d1ab63a1c39d921919d236542be8823294a3602100c2ef1a5a00e4680810918ba09a435c86b70a4e0dd403b807f00f609441008d5b20a221246c084152792214e57d85071531212669680391a02042462e826906da0dec2dc85bb2a3a3654ad082b51611177e1ba837b062601ec18a42ef9a5a00e4680810918ba09a4293852b0bbe01fc03d8d5b196e21246cb84e905de133458b48498d6e51922efc8491b2e177ca3d8d5a8bbf21246cb8d191a5a00e4680810918ba09a435c85df10a61cfc818896d196e01d4648828f2b123642429cd190bbe21246cb8d2d007234040848c5d04d200c435b92b926fe35d44298d9519d21cc43e1903112da32dc03a84db19221a6414785e91b21214e35a94909093346402b8d2d007234040848c5d04d200c4047873b243233a46ca885300fa356c424882490a734b401c8d010212317413480311a32015c047873f257232dc0c0808690934b8cad048438d6e1ad42dc8672906b)) (q (ReplayFast.packedGroup 6 0x34aa12bc06b000a00dc03192cf0bee095c32a926084af0dd41bd807103421b0c07882ee8403149c1ba93c907f106860d0831504a50246018805b0119018e0318037000a024435b85270a561f6cabe4091a59e018e01b800500720db41bd82f70402018c16e82b5056e02441618c3b189e316420e8c450b8a3ba42e3825705b230cc62a82b3185d0b0e01c852d06da149c28f837b0a5610a42108cf31ae234f42e28ee90b8e095c16c8ca11ada31bc159c2b305062baa15bcd210852310215acc3f0852342a048c03906f60db433482db05ee0dd40488c3b189e0ad420882c318921b8c1888c3505d62c12048c03906f60db433482db05ee10a420a8cf31a9e00c41688ce901221cc437187c30f1a32c2127c709239e4f4a031c037000a00e410082f700d60bb432586550c820f6c2d1824f19ce31046818d1f1a4e018c02e90211902038c633424f87b614b428f824f0d5a3ba46ae8d3d08fe0ada176c037000a00e417b836a80c7174c3c587cd0f8616a4031837f25ca349c6b182ed05d6123c6c78cb50dc63552100c06b0caa192c01b8201199a01ac00280370c96195410082f70a4e0dd4072919d10a508062938375040203949e442f780720fec17b8ce687f700e4135826519c90806abf80470a5a147c100436b86da0dec16c8b0906d604221f8d06509c10dae35a867685ef09ac1308d0285a3348415a8d7081230dec1ba83131a42342c0488d728587316c01c8c3b18820dd41bd8c3f0626024612e938c806f024401b42b983321f2215bc467164d08ee19493ec821300e40848ce719fa0adc64a4109a4be0ad415c8c9a811f01c49994037807233dc0028d2300d608ec6298269006200dc687805d02120bdc1618d7f011e1cec90c8ce91afa0b4420d830f1a7d0b0e35b837506f61b8c2f783110d2104260358005047600dc68780391a4633dc629826906ea0dec4128d7f02121b8c659825986220962084c06b0caa190416140378a4e0dd401b95df18a600dc17b81091a7e106c168c6551abd042611495491a4632cc0c0805b007233dc01882690b8a35f49c58ce8806f348c01b86e30fbe1364aec8d7e806f01ec114803919ee314c0188d2304d21ad46a8805f05ee00dc0b8808d0de648646748d7d05a234fc2da810885a300e435b836d0d6a0dec77485c505b219d201bcd2305ee314c168803685ef195417b42d180720db41bd836b05a23ba416d915885a300e467b8d2306da0dec16c82d086d700e467b8d2306da50f408182d1a746328a01bc01518a6354402f803919ee09a429383751a7e21d44c18ca3020600dc63980490052333c05493c8806f00e467b826905a200dc0748d5e806f00dc9338f6e85a3149c1ba86fa847701ac078864101ca35ec11d8d5e800b01ac32a8004828301749df400580d600e416880050b52168c243400587e201ac0a0864106d60b4421e83fb000a01741728039086a11543e787cd0fa2486492892b90992131467f44c980ba00e4a3d8693098249cc67684c5806208e4686808c88ab174c2fd443582820b441f8843d0d120fea002c2e5087a00e46728d13043e16a421a85cd0f16001402f87cf1a0e51ec68b86832bd910f601c826704da33921fdc3f105a20dac03581410c8200e421e8cfb1a26174c02e83fa887b0fc4168836b00d600e42e6845500ba4b9421e87c30f9a4e54243c64b19f1115616885cd07e20dac0a0806b0072339468480310f161f3c3e892192572222422a8c65046e192c68844558282038c63f44358072339401885cd086910f62e683fba5ca1f0c3e6878a87e30fc4168836b00d605043208039187e315c61d85d30b5209843c587cf24320dfc61880e3007230ec61782370c9631521f8c2d106d6050401c852706ea03949e48cbb19724674130885286ff0a3c03186f485a302446af806b0c8235ec1b582d10a4e0dd466793c9295e01d424695d31aa10dae0358091028200e41b6837b07e233dc6af8d0f06d60dfc66782f718a6575c20d825f006235fc69f87cb061e32cc0d484d926a60b841a8436b9abe14b428f8d6b082e109469f8c53008e0daa1f8c141012201ac168837f07e20c3c1fd8427083231121fdd5c318990fc69308487084e11521bfc1b10a5a147c075834f0c9612141bf87ef05dd0dfe1ba837b2bae3d2426c831a86d7192c100c0eb04010c3e35b86b52a010b76ae68427085235720a0c06b0c82024496781410587357c6bd848d1aa105060358091259e0b0c01c8141000635346b1830f04da31340728c4a828301ac04892cf05860b740a08039091a33ec2ca8c56828300e429685270a3e14ac62481411aaa09b4187c62f15f50b7607282dd06fe3552184d4e90ee90b0e16192cf05df5654ad842c38c964b3c16182f701d6011c17742f7a4c2357c629840f1aa10bbe296851f090a03cc1f380710b064bca161c52d0a4e0dd428f80e300ee121497982530b060c141f381fd001e037a100c48507c9058e2e8878a82134aec11c40918ca201ae03580910402360408480391a020bbc62e825f1a321b84407406b812208046c08163021200e468085270a3e14ac2dd907500d60b0c2f38d1904be317436181b10ca64852035c01502c6356c1008d81012204242dd90751b2e176c4058cab0072340435c86b70a4e14ac6ba84df098a0c241f889290f22167c95385e71a32) (q (ReplayFast.packedGroup 6 0x49e23f8313024e162c00980250b3a089c0949408824f253c189847f10b6162c00980250b3a19d4093839f09ca177434f8607194e32a4a0c91c9076e1f6a272c58b002600942ce8675024e1a7c3e943138bd211fc189885b0d06139423f882d0752216c189847f0bd21a0c18e86b70cfa216c1c483bf0ee6466423f858b0452004c012859d045a089c094867310fa0b84a4f8365289a1c1235bc3130bd24dcc34488f68d07083c3ed93730f5517a623f885b0bd2083c41645e9863a216c1d4931f00391396341894e88ff0c4c23f885b09ca17a41a386b7063a14044a7853d06fa1bdc30480b311760f143e589328d6f0e849b4872e8bd30c7434f8389129e1cfc1d083a726d221f223fc47f09ca216c4a783a90a7a1a7c9ef447f89ca0c4c42d8389045251a41b2946f26d21cbc23f85e9111511fe114831328d20d94a3793690e5e139442d82270a7a0e241e0847f27bd17a61e087730d6e5212272c3130a02152c2c9859d0fca47440a8869109ca138c28d85e924f91f9642d820510f91f6e107820510191a0e341860728311f4e3038f5488ff19a43ba847f05bd1f2e25786028f9315340fe431390b61f241d4859d0b261a3c114822d0f960c7419b8317062604cc1b283b728d221b44768205241e1fe4a4f47cd840a00723e5c94307124b0a3e4c7c906560d0444947c987521f24907907311f91f261d4885b07121df23d5c68910391e4e259927c8f1f14d4106838b066e334c8ed478d9026083c422478389fe15e23c0c6191012084c41b477fa90223723b3c53528751cfea3e83be8e771fb4982472f874e0e8c437471389f21c3e29a855c8e0b4e143b99199248623da303c82d0c0e239a0f5c54903d51bee1df86f58fca1ac22eec5dd11c623cc19a881c8dc318bc06b92ec8d730e343b746b78d12241234fc94f0d0719b44734671a76e4e444334623922e084c43046198c32085410888508c33219c107891a82db05b40c58195032e36f20b6c16d1c3206246e2416d82da061c7a846078222216a1aec7f30fee1d3437794a306ba0ef2301c53f23b917c67d58ddb1f8a097c7da45e98b26006c259920a8bcb17942f48f6308363d622f4c409081e3d6a2f2cdc11b7e100c6e1432186420ccc47945e18dca181a2efc38f041e52e22eec5dd06460c7c41045dd90320ca447244a7894e3b7a2edc59304521674aa845d7915619b446245cf9d8a0a0c76745c7802600942a387be8b83053c347831a831b17046e88f8f031a3cb22e0c5c11b8606047a745c182ee05d470b45bfa75a07c2295c017001a14aa2dcc54d05d916de1d291be8b3f04ec278902c8b2b18542624581887a495a2bed19b248114ae2a680a701ba07ea293c0d726b91436278855c89cf52043db44db893e1562266c4f127a113261d4820f0686483c376801c898b0e2c93883c0890f0e24694447f821a1c5c8da419d833a1c4c1df44558c5e48ca21ed4810ee510d68cc870a87f70ea410783850a7a52e21fcc20910750f6e25a8578815302a4024801486f746741b6c36503d10dae0ba8090861f16d404892670b010bde03c920c84870a2c121800285eb46d43f4938285df082438742ed8a7e12bc2bb42dd8292054c2ec42db8b8a1b32168c603015a118a00ac015207d0b0e00a9506856b0054a9742b3802a5422134c0152841096e00a93f884b3005484c4257802a502a0aec01502b9029e00a80a6840300549bd41cd802a19c2084c0150399023e00a878280530054014406b8ba60174134803100d64b9404783310119023e2d487050de501ae02e85a904d200c439d873f24324ae411c833d0119018e02e83f7028100e601c8f19091e44e201cc48d09223c1201bc07305e900160358005006e018c04780390caa04220bfc1a302fd0426084958102120dd41bd831123ca080418782571ace10646a3425784ae1064ace4257861e566a100c10906ea0dec18891e51a5504261bd92610bee0bbc965804706ea4adc1888d2b0d6e1a442c1925c807300e40848005006e023c17b852706ea0dec65d8cbd233a080454c8803076a1c9c0f8813304b108060028037011e0bdc01c81090a4e0dd465d8cbd233a20949e98a98807304240028037011e0bdc03184eb00721ad40728b2f04022cb429a8cbb186e32e465e805d0b522094ab186f48403001401b808f05ee033c08480630a4e0dd465d8cbd104a462c66d8a990ece07f426d850a8213001401b808f05ee018c100851f06da0dd429394af165a042458d420186ea149ca57931d00720db435a837b0402068c3b382d90cee34aa100c52706ea4f241b6851f132e2c6c1078d391445042610a8213132e288c0d181e6811f095c967808f0f7a0394100408f800a023c12b806b006e018c12d810905664d0469542b380720dec1b682d90a4e0dd40d994af195e272461b81751925096e01c837b06da0b6496785f70d6e149c1ba86b50caa19d418785830b7e096c94d940f295d096e01c852706ea0ad498e946d04b60acc67386a319fd0ace1598d1d1a6631247c18c9c856716543978c5a811f095c0358005006e018c96785f700721adc1b6852706ea1ad41bd808f05660b6c774865529da19cc2df92f300ee4f2494d82b4856f4dcc28542b58072331465c8c3719823324668803118c10ace002803704ae1ad433b852706ea578498e946d04b6) (ReplayFast.packedGroup 6 0x1a40178ee9204e16946c4406d805e014400c915913da04a416693c480a700bc998806d00a501a601780691fb600ec7dd826d04c237b44908fca8077172463e402f9042406c01d8fdb046e00bc034c26b011900be01d8fdb1042406c08b823700d23fe401d8fdb005e208480d8f3d259637b47c284152b221ccc7dd423780d23fe4017843f200e12348158641204501a6017842d00d202367c28fba80d300bc01d8fdb1042406c03482c71bd901a6034803b1fb6208480d82371f9602340354237805e10b49674069904201a480d403b9042406c01d80698ba20c1c7fc403b80763ae47dd403b805e092c7e582371bda208480d826d00d239fc16a8f8720460c1401d842d087e2832182c821203600bc11b8ded04da3cf41fb84270e1a401c90c847b0b6649a4813403b84963f2c01782371bda0b547c390231042406c13680691cfe11f400386010b523cf401d821f11361e2c3e792190f8a16cc11c8659204e0aa433d42d59042406c1368f3d005e01dc03f807b1da63fe47bf8415091e0dac80386f3087e486497182d4846f011c22381b1133901a61258fcb005e3cf40349027259637b411b842b06d627a47bf8ec10afd08de410901b1e7a0fdc213870d200e486411b406984963f2c017882120363cf42d98731261e0c1403483f7880210547fc934f264a1f7c9848f7e860b3cf42d987372572087c1258fcb060a37b41b580011efe05c498a424b87ee013473f82211d723eec410901b04c2092c1828ded00ba3dbc215c821203616a496f43f784423ae47dd88212036098412583051bda01740178cd7085639fc2d190270b8a4c64216843f1ff2401c246848f07ee3dba2d1c821203609842d18f3c8857088475c8fbb1042406c130824b060a37b479e842b204e168e2d9873725720502215c821203600bc2e283eb263211ec21690071ff20f9e0318856860b3cf401d802f008e111c96580e503621b0c05080eb1136409c7698f7f00ae39fc2d980a50cb5092e75c8fbb005e208480d808d00d337b40238068811b1004410901b04c20914017805d082a109c7fc9007011a003402690711cfe08dc39887c3049603a47ba4237805e08dc9cd8006811b338c003808d05060a360778e7e811b338c00388212036098479e803b048a1eb439887350f861f5c125864320463dd42d1842b08ca160c1f34069880206c405080f100e6401c2068ff880a703c47698073105500be410901b20220c147ed80531042406c0468ff9060a3f6c183901100d237b479e802f19ae16a413687011f96017414683d90de61bc409992190f8606d411c92e505520b941a647019042406c0348ded04da16a40468ff9060a3f6c1838f3d202210a4017934f1efe016c6c443078ba617347e5830720450c1641088112035023680888212036203c410901b1e7a40440348ded011a014e7dd805319de20ea046c31d00be17441f6818f085200bc66b85a904da023437986f12432494411c939d01b20aa433383d91f960c141a54069a022208480d8f3d107a3eec42485eb1ff21ab47ed88590f221e5495387410e0201a47bf81a5262a0d3c7e582e504c23a1a034c069098e4cfc172809f069d1c06808882120361a9c380902690b3208480d85d1008e03647bf8703088603948038857891e3b4a429d2cf1f9517ae0789007006e03942f58ed30922408a424c8212036108c421c0f1200d20f6410901b2022203c91c883b8d4e409a215c42b05c5058e20a8162905b4b3c7fc48259da64ce4416463b904a18ec24a9022905b194c415cff9104b123c803482381024fcc32980f290431944815463381d2401a222c0e51bda097c20780e30282123473f86f3204648643198237000d01d60728ded04be00c42dd800d00ea01e47bf8ff9274a40442229318903b18f481142d58b66409a031c06301c639fa031c0cf19ae03946f6805d084e4ea403142c7a596045e35490268013207479e8009204e4bdc83182d5058e3f6ca4d803d84de37b2004c03d0b9a169c1e3866b0d4e19b435487a520223f6c11080091f96045c9a78f7f02ea41bc6f6481d85ae416481382cf0d523f6a40ccfdb04d63eec02286a9204e0b5c44e82d5058e526a408c6ad202110de80886ad0d4e3f6c81392391f7609847e587bd204603947698811086e1244803481181ca3b4c3de9023092a3fe2407c6ad1fb52036006920c901714d4336925523b51be61ce953886db07ec0fc851906d905ae008800d02d50f4e1e9880b140a1be454b480b840608245104809866e1dfa385c389041a1dcc3ba91990e2e1c2c0bc81dc8ff355143c085372656289a3f4c61f0962229a266c21109990bbe1c282ee8b47168c985447588322bba190c32111210b4623a82d085630e3415841d5872607521fbc05d07ed1f961d593e6856b0e6415a413d866204f23edc3b323451f4e18e8e088f57463495587b68f0314d459e477f9ade157239fc847119a084c09388dc8e5f049c428891f0e0b337c8e146b7870e0e24422469f8d3e1f6c35b46758712084c33a83bc8d6f20f410488088d3f4eac42846198f021864410468386564b0a33ac77f0ee5181e18f829b299117a6323865125b10c8619088e5064e238a2eec22d044e4cb2272c4bf20b911fe24886d4873f08a41138db31df2097c77343139d9a3b1c2488229044e3f247dc8261202d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424c12f8e5e81230e5496b8615233d02360018e8d08d6423a045c229044e192c323807b9ed6511481e8267211101de07280318452089c018407590f24b5c43540718452089ca228e131b6a18f41478e5e80db147c29091c880771c6c8cc803b03e101ae2a1927d0caa3222034c4ad0c06192c2bc4063a1ee4a8a02fc33724f5016e11482271f6e3f1c7678261051e405431e901e80b314d42624053870e00f61958580807749fc9e940318be2194465f402f89fe4a92016c687241e13d48484015861a0c2c1c040099042406c00a8feb001210846f684191085002600a8feb1042406c0168ded0076401c00486f323da576c003864b205500264108015005a00bc01d845908a6401c7f58ded0066002480d88891da601e401e805d1f9617cc018403d802a00b47f58ded00660024045403b802a3fac0168ded0066002401d8ff900be022c410901b00763fe42e880151fd60024029403b9042406c183803b005e10cc80888212036002400a8feb0d4e409c01e8053a5721f449a2403d805a37b40048821203600547f580591f4a3cf44f480ff1cfe05c40cc818300923f6c1268f7e8063016c1ff84d91efd00b600480151fd6208480d80f1200e00b407c806a805b208480d85d30b9a00b47e540098012001c018803d1bd900c60298fcb1042406c66c8cdb04de09b47ed80311f7500f60048007005e00f48118821203610dc21d844b1419014e4108053203500f6410901b007a3f2c029c26704c237b49e18fba807b208480d8cd919b600f401887bd1f7609b46f64009805e208480d80091f96099c6f684370876112c0314009805e208480d80091f7609b46f684370f7a10ec2258918801300547f588212036169c0298f8720461804678804b1cfe1a0423687850f0e486c3eb91f70c2e00240368ff8807b208480d8fdb103200f2029c8212036336466d8017001a01c46f6826f1fb626e411f85830b0a095413e83008063170c3ab823d001e003416592f30b1a09f41808252805f00c400a8feb00d247b401780310c9240aa018d02b00a637b400a8feb1042406c019806923da33d480384691cfe03d400380750b4e01dc81185cd0bf61f4495c8889006101d64108075203501de00a8feb00a637b4019806923da208480d900701ea18d4003407584da31447dd406980a637b4410901b19b2336c034826f04ce09b47ed8fcb1f764b3c7fc806d20463e1c00b800d245626e410d830080db125424686331da501a63e786f3002a3fac410901b0b4e17ec2e885cd1ff2408c00a8feb00a637b4019902f09063b4a029c06900a63fe2034c8531042406c0348fbb008a01b41328fdb2472409c0298ff900e602840d8811680db01a47dd806d2786001a036c0151fd6208480d85d30b4e17ec3e791ed0d0201aa034c8212036174c00a8feb04c201a43e7934480d703ac73f40699042406c00a8feb007e47b403488212036098400a8feb0b4e18dc3269023200e4ef41bf8e7f01c23b4a034c00701ea210a029c0531085018e8038ff900a7123c0728ed2807703a4769403181c63b4a017c0070d020a32016c7bd20450056016901b002a37b40728824805b00b47fc80151bda014c221900710ae00bc7dd802d1ff200546f680530886401c0318fcb0f7a228a017c02f00da014c00a8ded088e045a016c0150bd637b200ac03b203601a47bf80151ff201f490f4015805e00ec80d80311f7619947ed805100d23dfc7428fcb04c6017411092e720220664113810d19ae0f24209806b1da602a400a8e7f014600b400092350572415c37986f109861bf43e18e8705d20b9c080873d08ca02ec05e839304f60d8a035c03b0c76406a034c02f0076406c973901100623eec3328fdb00d23fe40a18fcb244a01dc4114069805e00ec80d92e700623eec33290111fb610bc77486ab204d00c601d901b00d23fe42178edb1f9600c403a921080633b4c01d901b0062194c8034031805e00ec80d80691ff23b6c7e5825f00624b9c808842503b22072034c03b203601a412f806a80d300ec80d806900d73f2c34a863b1da501a6017803b20364b9c808841300a201a48038eeb088239fc00385af050621a2034c03b2036123c2228ed2807700bc029803b2696409c034843f022d01a603d9006807700ec7e592ef1ff201ac034900680f700ec7e592ef1ff201a62478ed300ee01a2035c053080200bc21f847b08f2404473f800700d63eec136904102e2060c0468f7e80d711dc23d8053087e0f7c01d8fcb010200bc028806918fa006403d81bb0f7e04a201dc05301220f7c035802f007631f47dd403b80764ae43e882670ba6014c200878a8123014c017934b204e1a9c808842d087e1cf47fc900707ce3eea01dc053080200ec0a08fba811b040c028847b08ee1efc922403b80d600ec017406b80a610040178fdb00d63eec354806d85ae409a034c02f00a201a41368cf11f7501a60348f87204501a69778ff90ba2014c200802f00a201a480886ad1fb633c47dd857f1efe060c06c9263012101a6029843f107d014e0178ee9204e1aa40468fdb00a637b40368fcb00d21054416406980d22ca2036c02f1dd2409c03681af022d01b60178ee9204e01b408bc6a7202101b603680531bda00bc0288cd919b627b498c8583022e10542138ff9200e11cc1fe411780a637b402e85d30062) (ReplayFast.packedGroup 6 0x21f400d802101be16642c9858b0026089c03b80370ce21a7c25c92290db214149dd86310bfe4c6498e86570d96187c11880cd01e606b40d885dd046e081447240378036008406f807b0152193401b41f784be394471f84911b5d076611382671b5612446fe40a9806202a20ccd33501b3036485b825f1c9d036613682611c1902a61148227283d01ee00d802101be00c432386530c7a3b3c8008491203d01de9a8858b0452167411391e1265203ac2f492ff1be101c691f83991b9e0662036c05b0c8e00de31b82cc806301dc03886090b1608a42ce8227006e190432886d9006224743e98df101b21ad4009822b0036008430c867100da0d2c1cd825b074201ec054862326d6033c0ec86b70cea0ef44268847282a1dca0ecc8cd115e23cc13d86890fb502a62c9859d0d2208a405488cd11e618bc07cc687048e4312054c6b7258501ee48d867510cd01b62c982290b3a08b41db821c806f16642c9863100ee08a4113807b0c1201c407c865325b201dc2c9858b0452004c00d8227004217fc0ec839b026247bc36380cd00da03cc06f81f7006e00c414681290c320b4c0da8439091a41a40548e3a83b3162c2ce867903b108769b485c083b31824038865325b201dc11480130036089c01086c50a32151406680f301be076409440f98b16167407c407780e218242c5859d00ee1b6407cc54123de1b141cd867880ef01c407591e10c1201dc10e80f90c82194435b80eb01ca03c416686190ce2027c9b5936d047e2554a0292c2847f084c4228855094208fa10ec07700e203ac8f080e501e2182411388a911ba211c109824b0c7a39f410e849100060a0c73b424b8452089c7668ec7093e128424788d511a23b44218828a81f316642c986310c5e00da03bc07101d6478407280f10c1208a411388cd115e246c03b824b121a03e424f8003047e18f4770424ba3c2151494991ef06ca4674438867101ae3b5203bc91b115e233407591e101ca03c41138641047e128431789091cfa027c30c40718c1201c4320865500ee2334457824b058e039407582d5047e0b8448d84a112120ba604f85c70c310b86145858b24ba180a163c8af119a09ec32a82c701e60b2e0679366858f00c446686550c82164c114801b0166038c06482c70c3219c49b5936d07fe23cc123862f190a428a163c91f10b614f44578395119a190411682270e5e23948b2862f0ffa0e7c38b87ed01ae07843848871021a19a40ff82e080ef01c432886550452089c03b82cb01d6038c3e98df100620b1c09380c90a8602f42b9919d03f60edc93c42c781c653d417480c9060222a492b87730e360b1a180d4f5060218542c088d4860353d42c088de833306640a1888685d3216c30c873f0ce2084c9b683a5112a19d216ac0710ca2195432082cd8452089c18942cb80e201dc06986da858f459445441d9a9aa0d2a069c6510caa08a400d8227024e373c8358543073215cc0ec933301a637c203bc0710caa182400d80210a320b1c94980770596049c2a6854b1b9e41ac06f80bd073203cc18e832120aa176a03bc0710ca219543208229044e01dc18942cb8db601c2163c51900e21944114822701d61f4c6f88031058e032403a854d0db50b1e42d81270e7e0e9433a424b915e247c30a890c8287050ca758209106d08762e78e628177004c00d85790a0213fc05040718b32164c0388631006d028e79082611df502368a38261214d00de30482272126028c07880e501d645a47938ebd050611ac45b848f051600dc8a64071845201c407880e501d6023405d8f151d6644fc85840bb81e203940758609044e1244734824b08d622dc246828b006e3c2a046c2270006124477640718c12164c2c582290036089c03d8653051a01c42488eed01c601dc046848d20d2482c5e6842f017615e41458557127d01c6113822900f6194c146821d00e20b3445b849108d60b1c07182ca859b089c114807b0ca60a3414182cb01c61244163cdb504be3bea10ec5930b1617fa038c4650b5e089c114807b0ca60a34094831d080201c4300821d115e231440388a9261653d492b862d0faa1f643ba86df0f461fb43358767094901c61148227197e01ec329828d0c120a0c248848d058e0b2c0718efb04be01c439f42cb9b52097c74a42c78192229c2178ea885730e649e2428d8452089c6c18002849b459c8c484911e49092e79282831dd908fe1148227000608fc1418e671d5e0a3c748423fa2c242ac1478f10846f210442582311089088606b88cc8437120473941d980260094282812c833353acaaa414390e253ac48d40378b2600da0a0cd790902318a094ce01213e413c12f8e22822f08a41138fbd203a09847e640a984be02a2080c229044e430c847825f1cb902a611480a881ff08a411390f5213e098482740f9915e214405c890c80eb02cc325858b0026167401080cd00ea036637c94730cf101d606c94f5017a03d407c888b10f201d430a835c81f30e9c10683bd127e0c244ae40f590d6083446140bda9ea0ea41de87730eea1c6c3f680f500ea082405e853925ae49ec40991b10bad02f605e9343104d03d6a7a888b04124b0c41c934312ad036646688af123e243413d83950c2a4a3496b40bd90f24a8c49c40bb8452089c85a908104be3932054d0c321623a54141846b116d028e1148227218e)) (q (ReplayFast.packedGroup 6 0xbc914888309d60a32147c3a9051b0f341e486870f52483a12dc17910ba3b7c43f424b82f214f429c893510ba129c43f42378ed24592115c54d0a8615da0bcc1790db2092a100c83310c606061a1801c82f3254411b8179030221720f8c20903820f341e5876b0ee60a3a0c0c9130382060410085390a8624d425a93c5005e0e644a282ef11d106061d3820904561c843ba81f1051a06140c083c70792096a147c3430519096e7f8825b1fc50a361c5938482f308ac0e083cd0796080c29e876b0eb21c5439091b52706080ca4f810d078e0f240bc81751eba3fc412dc4311bcd09662a18572846f08dc48942578a7e480211bc951046e12cc115824d0a6214f429c802f0ae6095c12c860924a61fac38d92a312890966259885d126a032494942578cda2174417933711d109360e083cd07961dac3ac87eb0ffa50ec34e93d2849708ac1ed423792a220bc11b822b12262514125885d040a14f41d3838b03820f341e585170e521bbc38e81f1270a46d4099831d021a027c0dc424b8a8612d4017423f8a962512116c22d03ed08ae27584ff0a0a08ac4198237879a0f24343822d099d08ae27f894509d608ac116c7a70ffe4a8a115c3cd079204ec26842298cd21aca113c4f92a7908861d4827b070e178210ed0f51cae098c85e421ba53a13b2100c3cb079a1d620fbc5110d0e133a0ecc62f0f3507361958331064a271a0aec0f5182202c20a0c1410435050e08c80f4824f14d48334117850609da084c0c9073a152430f94890fd24a4c24293610a524d7c21684e8820f0ea41c5956f0a6a0efc35286ab21ee4ac2080c1c7020e14ba07fc16b0e05004e009852a81f3004c16e40f58026164206cc0130bb1034e00982b4817b004c15940bb80260962054c01304ad029e009815c8147004c053408f80260802046c0130399022e009810880f7004c047407780261eca014c013005101d629f85730a4a032494387ca80e3078c0f283650a3207f2036c62f0ea901a62a294b480b70ecc8d240378a864c4a018c54d004b150425c928e804309ec1d293648027004c450401b89f248ea009c03100260394038801301ca022a009c021115222bc0188013096e006c075809f00da204c3c682150412230c43581ff1b9d006e00984b7006208a400d812701b201dc77b863d092242fa00dc013096e008445482290c8e18dc00d80250c5e383c13690b8804b08a411380031dae124481c401b8c6e191c00984b7004222a4113803700d20a3c00181d92109004e01088b30036164c90588a9115e00c4114802510d6035c03a803701e203ac009805b1e2203d424e82e1116d004e00d8013004222a4012886b01ae08a40188593241601d401b80a101e2091c45688af0c96191c31b82cd01ea02ec2bc92b70362176a03acef71de2193431b8c84806f00dc113812704ce097c3238ee2806f00c411482271b6236ac6d6864d0c8e18dc0344025804222cc45480310b32164c11480130036089c318862f004a028440980851cb2383c6fe864d0c8e01a2012c021115218bc2cc85930c6208a42ce936d26d622b4460869901f100862cc85930b1608a4009801b044e0084012864b0c9a191c31b803700ea039403d8621022e02a490580a126d60194051808d091e0bfa054c0eb05d101ee03a80eb01ca008401280370c8e193432585990b26162c00d859d23c2187c08b861926da4dac04f83ff058601ec48181ad036203fc2ee832080f708a4012864d00ea0394113802101d6478401b86470c96045c30c936b00ca164c00d83ff011a027c9b6863711a223d41238c8480eb022c01240378c9a192c2cc858b0b7215342bb85410c41009603a8025006216642c982290c6200dc85f4075806203c432980d8806f009401882292156124477b80e501b219448614025806216642c9801b044e00dc067812701e218c4012800322c2098424a915d264e44ba012c031006e033c09380f10b32164c318810109220984012917a806f00c401b807180f6036201bc0310b32164c11380f101ca3b9413086311e3a0096328824c804300c400d82270042037c012807501e201c401b8ee504c23c74328863d049900de038807501d603c4012803710fa00c41138221017a02a4800863d092239f205ec0eb01e2006c01080df006216642c98227041a08142f6885b05c2150c318824d01a602f42a5825d00c901c603a80eb004a00dc43e801b0042037c0188229044e40dc7e38ef70462035c466873f00e2231a03ac0250036008406f80310452036432980751f8e049e01880d90c7a194c03b810104be36c42488e588203089c7728491211503661148227033101d6012803710fa006c01080df0062089c03a80d91dca17b406b820d1199036601880250452036403dc651020101de11482272156000c12f8e4080eb006c01080df01e601dc0648543044e00c41148dfb063a01d408040778062004c01080cd024e0b1c0804025804a022a034c26103ed0096323864b022e03ac2c58599006e1884009802500ee151c66393c5073201ec0a18069035a1efa0a1c87d041a006c01080df044e050c2f688f103560ccc1188ed880f721f401b80770b16166431093c50732192c00d802101be089c46688e501ae08c4776407781d6162c2cc86210c8e193432585930b3a19c434f8069017606c4347869a806f) (ReplayFast.packedGroup 6 0xcf440543f78752006a1f3c507137d0f7e3448ac8879b1a24195932080bf19b402f43cb8542380a1e4c31f24d50f1e06b81c58c5e07121cfc2cb26d90dfe317849f22e90db624f845d2482035c31791a6844f0d0c113436b8c5e471a179c3a9070e512a11bc535046d0ace24f825b8c5e54da125c7730f6e1fac1df870f0d561d9a11bd2d723ce35920e9c3a72a2e0d620dbc3b50382466438d82f3262d05e61c5942c82bb466438d847f293901c60ae80710a6e0dfc1e683cb037e074c12581b7046e0574038853706fe0f341e593790f72157c39087fd02f221ca0dbc07102ba14dc1e683cb06fe06fc0e984eb06d61c749bc8775036e053c27e807102ba14dc0df836c846f0574038853706fe0f341e59379037e074c3ba87fd07120ea495886a5077d06de0ae80710a6e06fc11b88cb02ba01c429b837f079a0f2c9bc87b90abe12840df8237119e01c40ae8537037e0acc1d783cd07960dfc0e984eb06d61c749bc877507120efc8cb831d021a323412d81b686ff01c40ae8537037e084c1b6c237119d0dae038815d0a6e06fc1e683cb0a2d0d8e102850686bf12c4949435d8712081409f85be86b3081492043138d3a1afa186c111067a46da038c07102b90c2e05381f885bb46ec303407180e2217215aceb91be101d61c2949480e301d44a8807112260b7412583c7079213dc492932923c24cac15a81430c3a0fcc7ef40cb82aa032a04bc09701974784061c0c3019600a2182c79908e101d6038807505bb13bc4a2414d998e03242a394c502320532146c121054648fc07a8155012606d203ac28d00ea244c15ac20d061901d629a86bb00ea0f341e589130db6041c66e933c851b01c4125c4f9105d071613d805a80e30a3442e815d049625140e282b500e2205415a8cc700e220c4414407180e221fc29a83cb079a07043b587b70ab2331c16e407182a24da49b5807106de0d9418542fd8a9e0b340fd830506f50ad6489882f05fa047c08c887f059a4daa0e2c1c51225092e4a8824b02ba217415a932b06250c862588108862701d41e383cd07920f2c16e89350a6615643db87b90ed61e5c23786090df24d2c69d8d2f1a6a10cc28742dd893e24d215ad32910b9092e489815d10ba0a34189894504964ca44a8424b824223a412582dd26562542125c2b5049621fc18f937311f10c4e0ae885d051a08344a2830d90fe0c1e0a8936926d60dbc1b2830700e20c2e0f380c50a36042c1664307823e04641664305817e023a180d26525ad0bfe25e815b023a29f217ec53505690ba60a4815301e90b7603a82dd12950b86166836c85bb14cc49a415d80ea252a0a6c1e906ca0b340fc837b029a057405142cd81ba0b3216ad36d058e0b3606d8028858f03749b142b5879a0f2c0e0820d03a5092e1e683cb0aba092c3db83590ed50a3e18e8d04851b0a3c489424b879a0f2c3bf835f03a508fe1bb80b082bb14940ae4201848e0bf203ac075122507c62a5802482f34bec248949c80eb0bfc29f81f10a964cec0f8817900ea1404174885c83e305e417f853f00ea0ad41d4828d10c612b4102820f110620cc163927c82f30bfc29f8075056a0f341e5817907520a3443184ad037e08fc0f881ed0a9a0b542bb82010db21dcc4ac853d0ed507c60bc82b507520a340f8423f82f20ad41d4828d05fe12b429f927d03e3220c28388d882f3152c17f853f02f24cec2a582ff0a7e01d4280887f095a15dc36c882f12a207c442e4179a6e6152c03a81790a0221744178181285623e20bcd29705fd01d611f807504960d0c19b882905c2206a03ac2b5047e0ea4163828d00ea12b449a40758a8608fc0bc931300ea24ea125c82f059a0ad427d838b0d76150c11f8179078e0f241d4824b126a2514256854b0ae64f146638365073219dc474866d05ba082443f81fd2b0205fc88342dd821a06747f4900525ce109c80c42cd859a0b7436c895085bb12b42a182b50aee152c6ab82dd12b10b362a181c7056a08fc0bc83c7079225041d4828d0db21ad48f0932925b224ec168905b0a9614bc88484d305990bfe11f893485d3083c41742e1891220ba16ec4f3051d01d6a62807483e314f40f842c386ca373a146c4f3051908fe11f854d05860b344a8853905ba150c42e81bf11ae08de1e683cb046d0b76161824c859b1504166424d897249f211fc23f10fe0b0c0bc892509e6251427d882f097248a498989510a62093211fc2c310fe0b7442e8543097215cc147823e85bb07041e683cb0a7608143b58715270222f2166c6d90ae90b0e1d482cd058614044178343041221fc0188951117a0e2c16e42c389d60b0a16ed1bd25ad0b56275850105aa15348d5869300120a3c34488fe85ab0a3c44142cd859a0f1c16a86d91fd90b562a0846502f20f8c81a85c50db21b12166c95107520e2c1668343077e1dd43f692d711790b3641782c789d61404161c28f12890ad60bc892485670f341e5876920fd096e0a8892a849713d41474179856605e448983c907960ea412588e122ca18bc3ff8801100a1d9437586ef0932033c8d49221076e04cc48386890656472a125c4b504b613fc9b98edf04960ad43fe916520e6232a15ac3cd07961d640df885c84b7244c1d484b5079a0f2c4a2920f051e1ff4275824b04b606fc3ac417982f221fa159c03112260ea42a084b502f2))) (q (q (ReplayFast.packedGroup 6 0x40b221ac73b0f710c361d484ba845312b4557419184521be20c2c38903220c349c28715030a10d20c8d19707120c340c893848bbb0e1c50345db86a23f742768339252917661d592fc892f18bc24b45d799be4b5a2e9c32f0401174629985cf893e12ca2e4cc970d9d16fe24f8f708b3b4e0405c941689c30ecc7a944df89f226aa226c0cf06fd0eb627084de82ef05dc226437f87660dfa0e9c20503a50d761d6835c81ff069407f430d8a6e1c2a0b6c16d0b39052e1c7830c8197052c065416384da058a2cfc20b0e25134e10a84d28b2f0e9c2df4591841a55d22bac20b0b3d157e109859688ab033c02d43dd874a0e9c55a401d803a11541ee855f042a08344c244ad8a6a12b22afc3dd003a157c2ba85910a0e548a2c8c3a70a0e12ec5a3457587ba15be28389ba8abf0f7422a801d156a0bcc55344bb870e006a22ac01d07ba115425d8213042a4dcc4b789d90482272c09389f6897711541ee801d0aa61b6c25d856f29ca0ea400d855e8adf0e2c1c48a828abf0ea44dd89f70716520412544ad8716006a22ac3dd003a11541098215095a25ba22ac3dd095a00744f883a90c7e2924317951108a9156e29b83890efd129e3258fd8803b00742ad855f0ab6129c00e937305fe084424f8c0314de2f6c12081271789156e00e82ff094e53c424f8b9f028f13e40a344a7803a129c2ad855f85fe082c24f8ace8ab7129c1ee8acf0a0e2e7a253c4a707ba277c10884ad14dd129e1ee8b9f0766277c256862f14de14dc22ac4f9246102361cd808d0d910f7624f801c85ff127c4ef4227866a0e148e3401d803a0f74113401d803a26f2113cba1003b129c17f8227003a0bfc22a85330a0e2b3a22ac2ff08a9129e2e4801d05fe141c159898480b30e9402c443f97c64b5c5af41618762164207dc53313e1007600e84a705fe03ec0b08baf13760ea42b74161a9c2115202cc61500b103ee17f84a7003a03ec299824126e60ea415989bd02c253bc3bd416186f22e1c45f8b9281f7130415980fb0a6635943e086ef087e29442af838b0752550c1bc83bf076e058433e8605148510fe299855b1ac903ee2998965102e270c0df845d2a6e550c6b286250c521edc3dc876b0e2e1fb432e919728a203ec307843e8adf0e2c27c83432ad9157e52888bf14890076256801c87bb0bfc113425b874a523a00ec4a705fe15bc12d89bb149214dc1d4855f0bbe1edc3e08b8b0e361bbc00e425b84b60f748b2425b92de14dc12d456f894e0bfc29982b31aca1ee43e087170dde15bc0c08a2f070e0ea49ed456f93424e044b2455b868615ba159c5330565129e25394f10ab512ee1208574887f12ec21f44a78aa6129c2e482ff0ba22e7c53785370b9d1746299855b8b920bfc27c855b0f6e1c6c9b982fc8b9f13e4273855a8b9326dc4ef82ff0a6611561d984548b8f41cc376847e899f0c7c1c2858088ff0e1c92b42ff88fe083410a898708fe085417f855326e612b412081cd069a1b6c4fe867721fa19b44e644ad8aa6129e253810085ff11fc10a82130aa61f9c4b789650a9e4dcc17f896886030e2c18042ff86560e94344837f22ca033c3ff880503f61d943778133239509062a782ff0482031405f82cd05c3023c0fd42418a9e0bfc09282e1011e0b34120447f88fe4dcc256820b15662b3c27c853309670ecc3178c970da912b64ef89b708f62602092c399024a078a23fc553095a0844105847f14de2f6c56784f9094e3dc408094f088ff12b4299847f05fb12cc26741018a9e1ad496c854923c24df4168810105f9129e2a781c70db61a5c2a491e126524df417e811d0202129c1688516895b277c4ea853329ce3dc2120d19d06e212b41bd40a9815207aa027c241009e012c0f545c3aa6a077a2e0d0e922dd16ce28c92d48b53161c8eb44e1a40a13822d3d2cf20ca0c5a2d2d4750b4a0994a2b45a59f6a09747e2426f808e4a0210ec21d04de388c133909e8b47000c2d1826b04ba42a22d1d0dd04c242522cecf371b6e377c0c88de68b3314d429989f68b2710a420e8e268b23035c8ff428f8bde178c22b401d8712164400e92b1076e05841474591a92a2e5a05ec5450179162e1d4877e89d30b8c274457f8a6e29c22bad373069a07347ee4567808e01440da452b80a204ba294c58307d5145e04486f8839b14a40e68516864b2e541928b888a5307341a183371389145e4ea833d177514469448bc686630cc4588450f8a361fea27ec2a10635134e1d4837889a319f43ed426f84de0872267c6d50c5e41cc5ca44c3a6b211d46c29100897b0ea4259c3b32abd12b628e80b0894f007c25e905c890305542404499870a159c2af44958a662b6a246c5032845120e34487e485f30cbc17c4481829600a223fc4f9192d11f61f9845088f70ec406b837e87bb48bcab8412d803200340964105803e04141ee4479a97e2b0a157c533183905163a48385074a09ec15794a880170514953800a88ef1a245ef44738d122c5a238d4530ffd11be282825688db19b45ea444b87c20a2a217c3a5085d10ce219843e888f1a245b1426f84de5262222c6892b49110e3448bec8387042c014407180e2070a17ac07105e9002e038800a888301c436e443f80e21e9221cc0710f8910de038876c886701c43734141828235e20c1c1831f0110c66c389ed20d510be1d18b9a8857) (ReplayFast.packedGroup 6 0x52ec5c1406d935e270430c806d131519c6069820915760b5455646198c322742100c74f0ec2080214ac75307660a52332c62f0bb1197654f8b0f1632070435c417d8cba064c0be8dd68cbb387c0bd8f908c1f27044ba89dd04f606fc307465b83821dba185c3b70615196627a83ca8b2b1a4c5fb800887f32e743278b9083b70e8c1c383bb0eea06fc088829b03b50afe08882310b2a3cca158ca1507f22a2a13fc9dd138218844e841db8eba1c5c0ed82bb057e0a0c13f82b08b2b41647d641e984120e1419a81e889a3293c3108a6a809f0e742a492dd009d07a60f6857d03d10f2e34390c128b50a669618a8a807b00f45d94145969a2e741c383a90d122c0495886ed0c8500f600581450796133c14c8b65071200f214cc00b028a0f2c267805317820e6c05c827b071214ec0df83a505aa0c748b287fd0e2e1d2414c86e4899f197426784d128220b52268d2f1055a0e1c34492c308fe2f5c3b983070e364f4c56244cf94d64bc45e04299853216521e5c1450796133c5b2448b8c5e122a1e5c33705ab10f423f41d58eba13420a2c00b05aa05145bf81d5017209ec1c4853b074a17ac1cd82a1068e0f2c32187750e2e1d242ca45eb873e2b120eac2050b6d05165bf853b074a09ec05c81d5028a13463ba847e828b0e240df8717028a078216ac00b0cb2196c13d85eb05aa297c50a82a1068e053c9b683b7062a033c26842d58a924bc41ce937d03ce0b54562465b947e2ab42a4839d26fa079c16ac11905a917ae32d8a1526e617aa32dc27b070a0e942a4839d26fa079c8f0811901660b5454f82310cb60a1232cc00b0cb20f1c32eca3f25e22d6a32dc7490eea190a32cc385078e2bdc19985808bd7559c54544558bd649021aac45526d90aae15583550c6d0f2e54f83cb161d194e1c48c8a8c9b2a7c515937307124b0c59f46378752533a1e5c3b7079518ce05993468c2f4bbc7e84391871614e493a435d812600a208dc11b024600a217cc341077508965b780b914e9088e195835c83d34e141df83a5157502de1118225262d018e336839100c5002e00589e080b73d04907400b93e2185c00580b700b5034630a863725ad02de01880b71342270c96b87eb0e364ac483980d103d102de01891650ffa1fb432689fc80b702dc17c863307520e1c13d91650c5e201402d86ef01ae190c4bc42f985f225ea321c341077902de4de80b70c85193696b89aa8c87190c4d883c71319190e36c91e125b202cc30491650ffa1d2496d89aa8c7751ac96b4637a7ba1fca31ac3a500bd18ce4be820512c9188e334905e85f308144b142f185e207d2100c32f048e080417c81ef2825185e30b8a0313ea26bc4f289c10c2a14e41c58cdf0d81185e4fa89af1382279413d838722ca18bc3fe880500b61c5c3a486ef01ae495c4c5831d066e501c06989d112ea0e6c150853b01721656a3181e0890720043a987ff0eca120a189c687135907a634389be836f1a1c50040d587324e7c08e80f503d1002e00589df13520bcc4dd400b8c2e002c29c80b7136e26841c5861507521b043f587f70e361bbc9079495137e03469b989b4816f175c4d5400b8a72002c4db89a107521652005c9ab072a185413d8313103e26040e083b125ae1fac3f991990e3606dc98b874d293e5274907828901fa035406880b70015185e30b86230062279c316c9b105e6270a311c6170c4626a44dd806d1309188e31986230c5a141c4db89a112ca0e9c8df46238db2150425c92d90c46009499491e10af2187430d808d0a96047428580f50bfa02541fa84528c6726c44e1806d131918b64c0897b12be16dc4be46238db212e41ce9247004a373c99485790c3a4dc42a5812d0a160ffc07585e908a50c4e29c83128c430c7c14d82208c2f27d430b89ae8c332794a5d943e8c2f27944e083a50c2e27044f286190c4250dc4ee462181a616dc4ba46199382141c4c54617940614e42ca460f871e1dba2f6c53b2a5515d600491c5201e1a8480c444fa21a454c20f8e3e87ef0cac4c943eda1a63a8423490e485eb03dc17a4313874a1652092c125059907de53f811117a100b6189802d042a5492016c01d05fa17b418983f7055e13c42a9861d0a1254941a192b507521ffc401802d0f4e1dc42fb81f7231a0fb4206849b089e303a0c8c5f70c8a06421fbd4e106270bf4189821517f90c4e189857506260bf400e83f7070e2dea302c66926a110ae278842a8bdb54442f6821505fa00743028575150118162f685fb842a18fa2f6d51105fa17b42fd850d0f6e1c6ca2d8b9e8bf7084453745ed803a0bf45ff45eba33617861c38d24861b038c8f04161893e058217ec2fd042a14cc2ba830c8b630a7c21b430d85fa00742d88533042a0c345a545b1842a0aca2bac4f10b61145ea1886f885fb007428b85e10aea13c417e85eb01a71ad406942fd89e214cc08282fc8bd717445d38831168910ae343842a8aeb00742ba85e1041613c42e88ab28bc313e42e88ba28a2f15d400e821114e6291c278853328b60416401849f23a5034e8f080bf26520e742a481c7076e0b1c07a80d3020a186c28b45dfa2ca2ee22bac5330627007427c855d0f6e1c6c189945b17410c4e8b28ba284971a1cab14185876215d2083c38b075255bc083824b0eea1c6c3f68313256105de1c48537074e06142ae877f02ee)) (q (ReplayFast.packedGroup 6 0xf219cc0570246015c0a8809903690c8e2d693d085e30bc44e942fb8b5a5592148c29127950be6ab292bf0f6d0bc629a810685c314dc2c442bf8762481a15ec38d057a0afa160c4b129b10ab631286290871070e04c81ab038509f610483ba8487000c974824284cf099c76b427384f60e7a080c03b04e62f245878b5b25422e4413d82ad020207b42f589d104fa1602080c27302022d6a156c273172200ec9508bc9055a1602139cc0704e62cea055d1ab01564db2139c33300764a7c95e87730e3645945d9424984920a4c2e68272857f1af414342a7854e37fc843826720750a2614d828885770d9c92d42b1802200340b742a7854e09841368e10854f42ec12f8e5284cb0a9c132826b04ba42da132d08304ca40da153d0ed208e098484d429b8536164c227429b882e108c2128e2a853303940788064852f38fc83c84111c610a26aac8e3c850b003c9dc409581360254014427d86720cfc5e44235820649ba112d30127d203ca0d0c1a10621080692281fc8303024c25b850308f905f600491452242457c05dc4032639015e9b582a3059900f6051851b0a3207f40fd836f01ba0b3405d810a80772dfc603803d00ae05c401d9407070e0ea49958a87041e509a01dcc0700ae00ec1cd803d291219a40be932b26e608941d48a8b0d0e13d49078343218105f60be8057007a00ec1cd827d03021dcc5719199293a035c5d9417d80760e6c01e805704fa05f41c38201046909f69e29598846b015c1a18abb075200f41df87730e3612c42cb93d3026619f40848a4e8403080402b417d80ae05f4112c4c9184d05f61c38057068600ec01e805707364f14158405796fe301c02b803b073600f4a448669070e0ea44fd8279044a0544151936b01b60374166811b013206d4a0284eb02fa1f841de422580760e6c02b89fb04f20e1c5fa8683184d015e02b8234828b0ed413d862f01ae1b94178829680af08940a2820515760ea41c39165100a1bbc02b4145807a00ec1cd93c50289089601d839b044a0a144f2827904fa2f842ca868926d62e9406787da850b089401d839b070e27ec13c940528510896142822515a90a1614282f315750a162838bb2807b2dfc01e8c0684ff09ec3ed427d84f62e9213cc2a126da053c163834701b6046c12a4235846a2b5212ad49b036508d61e38ba4844b141c5d2403d807a08920b2c32b02c900f60b8803d183d08965d9800b040310f41c3834324ad07a68d085d883b70e3413d848a807700ec5bf41658d1201b20a5c27b0d0e1f6a0a2ca15078e293a038c27b01720e4c144859d04021d1a036d4a70f9900ee603803b028a00ec15682d480af190c54f403b80ae00ec0368bc900e24db45c8813d819e0712038ca5f158a0d8c5c8406d976600ec0b8806d26da46ac9b980710c3e12c4055c0e3252501c6603803d2ace308a036c3c715c5015e01d81cf0156015c5e484cf1721015e0558145007605c499580ab027a0ab403683af05360e348f093290286015c08681cf02e209ec32d82170e561a2484686d30eb61ff415d84e1043e08d4038406d8076013c05582ad265605c41a591d500d905160a28ba48157034c055413d97c200f45f740ab807602ac080cac5078e2e42055c17126564784994806d016604341c68bb304f608c419d82850e961d7c30282c080db2c8c01e8b34807700ec03680ab16de26bc51f820f16ca47345ad40ab80da00ec0558bc913a2297c1078bc120da0602055c10113ca01b401d8be101562e9434483af14ea04440df829b06460e3413d84e1262e1d8c38a875b027a0bec112814b181604cc60086690a9e07f41b29488820301b401d810102ca501c307820f0b8e293a0b2c9dd041e29aa080c06d00760d3408083350256532c64c8bf50c422eca080c975037e09fa055c06d0fce00eca03834d02ca00ec03687e729a2501c1a681e909a2076c15f8b1880db2dfc027803b00da0404055417d8b022e72080d1e101d60e749e2800b069a501c0be81010d2614245fb8e21032a43aa0bed1e101d60e749e2800b26524df41a686410ca204b4942825302fa37c43178b008157478405f932900760d34027839d038e1ad49a880eb054e0ee41c0827904fa02ac2c692d904aa19446f8865c80db00ec03691e126fa165418680bf0a9e0b82036c06d00762f245878b91158a4fc41c3857d05f101b601d806d13ca07a68e689dc80db0e3401d940700da2b2ca178ad480db00ec32783f903d22f8201dc03b16de2f244f28ba5164608c40368a7502220a643f3937318160edc5b7827b071a0ecc31786870fb61b5c06787fd233a1c5c3a48225050a0a1c60080b30c120d7a14cc03b00da29d45b78bc91646279419c8351057d01b601d8b6f17922c8c1188ba504f60e349a8932923c219a408680b3259900ee01d899f00da1f9c9b9829880db267c01d839d278a19c4005403b933e0d44253803b03da01b49b986190c9a510415f82f3172100ee2538351133e0ea4036943907761dcc29d803b155914eea1c83bb0ee614ec01dd3e50caa00ec7e9453b953e285415f8ac4807752c401d848f0c2d129e1ce8351133e4d4499491e1278a14ec07780eb00163f3c7e98ddf0066106c52b84a727c914ee02885c5250a19e49b8812d0cc23d2a112ca75044a14ec0f04299a87219d410782988ceb4b0c4ff461996b6) (q (ReplayFast.packedGroup 6 0x2624106816083c7006c01180a903ae078c56980c3051e30345b694ff10610a3e29992f114e6081c0b041e385fa278a0ebc0a90046307208ec0b301a102f6106836c815302f4054811c82ab4c941d640a98152030a090c4f7181d047605e80230186006c08e812108f6352a090c12117fa007414684eb0a064c7425187f516d5048600e92f1181104760618507017b047401180c3003602f410981d71422007456d83990242078c15180f5012605540d9831d06022aa205ec0230036030c08e81d7017a53dc08341d795ca02f605e82d305662b6a08ec01b15a102f6978801c815308342834095873652242a2861f096212240eb80c90a120474242936108c2117c04a80a9017a0fd42fe845681fb10dc07e829e828b09ec9704109838245943fe880110061d4c39381448047030c147801b02120ae41e3802285e315f412d410982120a3e061801b051d0b4e1098a10851f2b44147821305722842147cad105e62aa20eec3a524760fe42ee41b98a6e28420bbc53515c9059601689e28213141c06140cb8762149a061c0571719025e1508399024248fc174825480af006c02b8ba1041a2ada02bc0570a6a041c5d0406180c20bd40ee405780ae006c04b80c3041a081c5d392f1148d030e5598abd0426042204bc057003605dc55b8bb505e22e84151839b09d613dc5d481650646548c09081eb2912032c06184a9012e06e4337848d068e0a3c348416589ee2ea427592f1013e292c0b28b99068e055c0dc810d232e121c38a86a5290905de02b801b05a62adc0bb8ba717720e9c17c85310a6e46c4528417780ae05dc978832282ef2e8402b92f102ed0b4e02b801b06260d345d383a705a60e9c1518121247e094405f80c501ea2d3c2408093070e06cc18e877e869b2e8402b83a707f20e9c97883230aba1f04377948f145d0c8e29b8a4a86272acc55e83a925e228242ad834115210bc62778bb085a70fe452841778aba1edc38d83a7256a0fe45264109a5e2282202bc0571366006c558820b171205dc521802d074e12b45c9839d0c3e5224a438b8f096203240eb87e926c20f842e28679250a198408442c9992e4a8a128c5351769015e00d8ba100ae007417840579742154c0298057137a2adc1d384ad1769015e2a98053174226f402b8ab702ee292a02bc39b0752522430f85450962071c06481d726c2121408e82c905a60b5c230845f00ae02a404a80bd077217f41288df115d21fe425d42f1805a26fc4be89bb041a0e9c170c53305f1014e15c87e6804f14d4013401b80a6006c5d0405380a6006c5e3421d8caa19442d141478252381410e40538036051c029427997ba174c58f41478522051a0e6c68708ed051e8b288010ea618bc5ee8b6b0bb22c7a082c43f17b5014e00d805313c200b415c8a7080a7006c02989e080af14b49fb4053842214dc0a3403d89de041495a401b803600f45c6401b807a006c18980570646459440286ef0c5e0e940e6838704f6014c3218355160907365ac8b5509de1a1c29983ca80af0c4c0a68a310c5e09ec029835514a5006e01e801b05c2007401689cb12ce273c02b945b04f2201406986ef039a11fc4d142e185c24cac4b3821505e62d5a170c2e1042a2732170c3a505e212b4170424b89de092a00dc389042614dc1d2803d00362732191c30726d6113452c43138712112a170c2f316b909e65e982fd13a5015e8b287fd0fda4b5c4d1403d84f2015c170803d14950b86170802d1379015e17083130522084c02b4313842600740168313064626fa170c2b91496084c170829100af0ea41a681510672015c2758099024606cc18e855a869b1a4c222800885c30ae41708a4a862713e427789be85c3084c31f89bc84f30b841488279062600f41a6835706bd116e2778a848797127c2e4435f947228f4519853309de16fa1abc05314d22994a2d84ef0a6604121a6c03d067213ac281951106bd0c4e10983130d260024344868705662fb213cc2e1069a09e2148c3b705420d1c7014279807a12c4148839b0a8a187ca4482790cd20d5c23e84ef07960ebe1958a6686af00f41d2805705464dac1d780c7019e0e7c1ab8387090a28dc22d84a1092d0a4601e83a514820ebc23e945b1916200440287530dde122c13d805308fe287c18e8290891700f450c447d947a09ec029862f06aa29a21d7c05702a2026409181b3063a16021a6c2e104260c4c1a6839b04f21a4c004868705e6111a1a6c5370426041c1a684ef18510d3629b8213020e157cab19375063a19f43438d4317f10c4e02b936902a20ce4091836f06ca0954275831d0abd0b86189802d05c20d348b288030ee20ebc06989db00a626aa1d7c01d12e625bc277853309b50b861708213003a13bca6f85b713e50b8610983a505c10c4e1a6932b062625c410a82f314750c4e2fd82130a6e0ebc9b98df905e60c4a1d7c213074a0b8426f805313b50d3623e802d075e0d348b287fd0fda53721d7c5990426041c1d7447d8572290423e844b289e08544b98c8b12c10c4e189956288fb290423e944f042a4dcc4b1805312d111f6520844b874a084ca2543f984260b821d7c9f70b6e26c21cfc4ab01ba0b3406c844a87030e1ca3f435fa2ca200c3b88559093e128453c429185420a449b6434d92ee09041cc93c529c2544c2e789f6807b46c491f80c5017e) (ReplayFast.packedGroup 6 0x5c40c0812117a2090c18e81af0b2e3ecc6f38fe304620c3c20d8360848704841068c0f066e0d846ef841b1f9d08b60a6803d15b5081e16e81f3874655aa0edd2c1121d0766277880882ef05dc01e8387029a008c2a981d903b607cc36d8677205211b461441f3829a0abc069861d0f8e13ac0f984f7182907ce8f093290286024c25b85e908b1076e011814d02ee07cc01e81db03b107ce29994bb17a1076e1c384ef0f8d076624a950d0aba1f0437782fb08f105de106803d029a057457281770fd61c6c95a8ae082ef4b5c56d415d829a00f4069855323c202fc9948119073a152435a81c70aa2057436683c308c64924297415da652478408c85490d6a071c168852f097e198c9a8415180462d5a0a7c48f045905360a780d326560534a8d803d004630245e38ad117421c7c920414f829a2dac0a780d326560534a8d8cc7021a008c0a8815d163e144499791da82bb0f1c06141518046034c16084b1029a4cac0648cc717962c9411882430aae144433b907d067606bc825414f829e053606993c506d20e0c6638119298a4cac064815d02ee0e9c0a6828f03b2033ca01414d874e4f141b48cc70232531406484b102a2033c0a641d982a2126c91e4177807a034c995817702ba331c086802315ca0d6c560415d81a64cac01e820d02ee0574106803d00462b0431a8ab682bb083401e8ae482a31f8c1ae80f2829b545c0f940d381a605340a785071741053e01e8ad0829b0544069c14d03b2034c2838b4881a7034c0a78537074e530c3b9877b02ba53ba0a7c0d303a6030a069c3a701a6053c8cc9241149507660a6803d15520bcc55b41d5807a008c5604151807a081c178414f8ee6530a0a6c03d041a0bc2069c02314b501d68b2873b0ff900f603a8307029a00f4a7f95251742173c5fe403d80ea006c183814d007a034ca7083a52ace017c61440d380ea0c1c0a6803d00364ca48f0810d0166034c0a7825b0ba22de20a7c0ab2ace2fca01ecbb1175a548c01e40ab84f60e1418f81d508fe181c3ba86690e92145a03ac07526e602ac0a78b7d17620bcc602414f829e2e841398b6a829f52ec00d4075829e02ac0df801b00ea054417e8ba082a3006c0a8831f03b505469b483a106de05449b58537090e156c08684eb260607640da4075803606fc03a82f5174101d60df807517e62df43108bb080eb01d40edcb6105e62e6203ad07f0dda01d20ecc099059902ae05581d90426076c5fe8c0526d6033c1bf8ba083b7076410980ab17fa06fc0118bc716d62e841bf81db019e4db45ee41d98156544453f831303b22a12189d36b019e0dfc52541d9893e13bc2598a4a8157008c05585370aaa28ec29b8a5b0afe14dc28983a90646299c1898a8503b24daa191c51326da076606781d906450c4e28a81db064502ae055814f04262e840118b6b181245943fe87ed0a22555a17acb6b180a076c5ee414f94e20bd45258273147502ae055821300360e3c258861f062646ac163814f0a464a4c05980d9054a042c08681e10e2a1c6c8b28ba08627006c5d081bf05fb45943fe8b6b09c22f72055c2fd0962187c05542fd85ea28d4054ca63148e18bc0548a2085eb0ea417a42f9a0e6291217ac01b070a0bd45228a1f0666512217ac01b070a0f22065d165070e0ea418f877c8047008c04ac2a90129008e154801b0196008c29891b10a6e0bd40118531236215fa17ac20d1421008e154802301290a3640286ef027d008e01182a90035008e01182f505f213ac146950c85f30be417a809709124bc401182fd10622b6a17ecacd0b7e2b7a17cc02315510bd6065802305e328441098ad084f30ac4aa9920901990276091809d037904fe1c38642820b11c483f4057a4aa555a011c0cb041a082c4f080cb05e20ae417a820d0552025c1da805700461a1c36987fd0ffe1fb43b28105027e09e217ac0cb041a082c17892f113c10bc6065820d040f081c53840cb8552006c01182f1019605dc260950d05f21572065c2a9004613bc154802705e2032ca0d935a85e30aa400d82f105ea009c9788a1085e30bd41548057004e4bc417e857f05e228ea065c0cb00ad0bf6154805700460bd401392f10982116c06542f98f6e1c6ca2d805685eb14dc15480230496015a05bc71700c346640e081f3016e0182169c3a3159909a60498269293502362a492d90c36023204bc347012d0a3e29a8b8084b713bc5be415d874e0572114d3252406179c22b41e9aa3a17fa0f1ca1f065628820eec6c90c921b32013c2a9004d075e29b853312dd06e639e9518830b103c89b411da0fe269204ac01b004e025408e4161827e3e8208ec987041a278204ac2150416154c02982fd159d009e0618023023a058400d8987098237e401389fd0982154c0c285370a6625c404a89f0830b0e9417c416193c2047601180c3003604740b083a5037206149e791990ee64ed43c041b9823a05dc28687c10dde04740b0825b074a08a20b0cad12a36061208ec161074a04740b084f103ae06e40ee41d7805a058426085530a12187c278947306863f520b0cad1076204769e787271006516a05ec4f716e902a61d981e90da9016604c835c804702a401180c30036075c0f18161017a01641098a1325e248fc555811d15cd01661478ae700b22aaa147c3a50a664bc450983892a1a48ea0b0c53305fa))))) (q (q (q (ReplayFast.packedGroup 6 0x19b4585407b8036534a03bc385040d01d6282879280a7060496140518a0a0f6a01ec687076a1aba016c38b25860cac5de402780b62ff2011c25f028500765d083c716d5006e016801b0426085401e801d12ca10f4016801b0426007410a803d041a257c01389730046259c9b9817712d1007601e802d0036085410681dd00a600742a3802d0192009c01e801b042a26f44fc89ab0a9e0142029c02d007a006c10a820d12fa459440286ef03aa25e2028c13d06f5006e00d803d005a08440e7809500a2009c0df89b7046e0ecc9b9916513aa05343fe40519a6e00b200dc05100a6006c0138c0526e6049c5ee4053807a02540168053029e271a029c03d00a601d40284053805a26dc1058ab280a329c4053802d007a007401393c5015630341b28b710a9e2e9c13d82cb2339013e1e38964805b014c01680510036013c03b84d30eea1c5c8fd8a4a80ef013c0298171005a090a027c04f00a613e403b404f809e014a03bc053005a014400d8ba104a20e1407d4053807a26f4016c07700a2006c016807b011229c2016c07702e2014400d84e7005a459440286ef09a6539a016c05100ee00b4995801b0aba014ca8d4077807a278417989aa80a3014403b8ab68113520c8fd407780ee014401e809515822b4403dc62f044d01de028803d130d0146283805100ee07e40614077807a14d408389b680a3141c061807727aa01dc2838a4b00f600f404a801d176201445da407b81860bbc5d040778a0e00f44de40518962032430f87e9073a07aca44812d00a24dc4044807b00ee0c82121c0c3136e4f5452340ab8156279a116c97106b226f20fdc3a705a507e621a859e83e71a1ca8741e5a53241640f241d9a6e24aca088c9e102222f1a051c0a303f504460888a7082cb2da45e282311639054651a8a55046228820a6c9b7138e3d4c4d3414996be2c441188bba8243052408a404fa65600b2013c027009e04840a7814d290e2b020a7c01d041608540a782b9157d053e01e8d368243013c00d40fb866a162a027c0270856013a055c20b042a2b5a029c01d278a0e0c19a858b04a20bcc147404f809e0aa4013855300a6029c36d803d0bb5029e995801c80a7013c0138053099a14dc8f48f4280a752ec538404f804e0854154804f174e0cf42888658809f009c1088215003a4cac5384027809e00f402980271399013e0278053007a029c27789810d0e0ed43d5918b029e4f32053c0532975013e00e84b1014e014c260803d0156013c29b824a80a703ec00e803d0aa6006c029897f041a271a053c01d278a0da41b28cc70192130401e81210fc607e407993a10086029a090c0cf135607144de40fb81f6154c36d84c1007a048415485530cee37e4284866d22f10486ab389e681f700f400e932b009e084c4f0404faace25aa00ec04f007a03ec00e802d07ce00f407d804f005a15bc02783b505c203ee027820d009e00f401689df0a66059424f8120809f00f401680fb13be14cc4db8165009e092a07dc03d005a27c401e802d009e007407d82b3137d03ee299803d005a07740278385007a007401681d9015726fca5d89b6809f00f401681dd02a2261c01e802d003a154c02789bd13e202ac1e7951307a20ccc18089aa815700f401680fb0b9d013e01e802d01f6008c00e85530bd24784994937d009e0c3405980bf01d60434096830b04a60d246f880ab07a212cc4c74151807a00b4116801d046e13bc016815103e612ca055c02d093e26ec4ef89d9015626a211bc9e3042625ca116c965042626da0f9c1f304260bfa0f9c49f12dd077604a801b12fd07661d281d8816f02dc3ba41d78d0e11ca0eac385255d0416346810482cb00740b24191874e09f20bbc38503e505161d5814482bb13ac14d40fb81f6002a0a8c02d03ad05360b88026805b05c4016414388120c3a090c4ef0591034e82c87b5037902f615881b2807b02f45b5803d01a6048405e814d29fe538c0a88143046e302201ec03d024202f40a8814d2a4a15743dc87ed25ae302201ec0bd029a549406981210046013c01e81430aba1eec3748bc717f62c7c19d85f904623ef40c88fb4807b053405e9525024200f42ae87b70e3630149518ad0824302f401e802302421aec0a8861502ba05dc33b851103aa155c25b91630c9645aa0eac5110cee140c8b9864b22f105de98e94e329e5057605e94ff024220c40a84121817a30240a88533024202f40a680d3007a008c2a4804f073a4ca40a194e3021a4c742518bc70ab21ee43ae8b1f04624be4001866903b9054605e814d17f9048605e815d181102f60bb8121017a05443c78b80817b034c0bb83a7041a04840a68b790a6607541c2822d028602f4404422d870a0e9c106825b10110756090815082ef048401e8aa8824304840bb8533070e127c2c8418186562f0a0bbc121007a07540bb92d70fe21d7c30a8a9d066e19b411882bc82ef00f457280d3024214cc0bb814d004606040a1822d093e0e9c1068498845b14cc1c38bcf09ee1f1a0c0c0d302ee04840a6803d0046050c1168ac115b20cdc27b84a303021582116c0d3029a05dc01e8121028614cc0ea931d066e13dc26d81818f821bbc23f8ab682874ca48f081430c3a0602090c023007a05340908adb17a21e3c610412181a64ca48f081430126053430e822d041a008c0278177070e) (ReplayFast.packedGroup 6 0x1094030440589e60182201c41500c10fe6208806087eb103c03043ef881a01821f3c40b00c10f86204806087b7101c03043d5880a01821e8c40300c10f3e21380608797108c03043bf8bf20182187c501061d0c36257830c804b009401d43aba45200ea098c131007500c6018803a80e30eac03840438a8641ac02187be84d306b40d88268870b105c03042d98a7a0842128c0d704a105a6a1e82d902d255040b741bd8b7a4fea09ec13d18e9059e7cb80610836376203fc5f300fe152c1ff40a1870a4122037c06f28aa46b40b34019837a05b400540118022006405043618be6179c09a433d803e006406f40a7814e1164030433180c2142c053432f88d642ca184c06106c21f742f242b787de0182159ca0b142e283c51d83a906860c22127c67707aa02247aa424d8a9a509493e424184820d141a0832f13a909061988df282630e6c36c8130810b0214030418588ae061403041799d724fcc09a413786b63a5c2338e98826b114c19e806080db13ec030cbfb00c22dd41798ba880c30acc98e806d23a22f9c2a6802500c101b60368a7b041e0acc98e854d00164a5c2dc824f00c20adc5f3406da63a0acc018806c814b083c0bc406da63a01845f39373056615348e885430a164cea030c2b300c22ea40658b7480c301845e7931d13d60bc41e58b2880c34c740b8820f14f6150c5e782410a16093201ac38b07520efc3b9871b25f646649f085970eea1fb438b91b50a7a4ec43848719270616ac335803500da018409b8135014a1a14300843287970f2c60d838b07520d04a248baa87972ddc645436186c20f2c7ad84271ebd0f2e210841b1ecd0f267368d9902f639aa1e1d20d002e006427243b195a6080c539439d95fa2bc458e8a2503a62a6a1c7c6d90ae1057e2a780dd02bd0a1e1ca82330c220a1a14bc347020d070e04981c2830b0a5c1c78185073a38ca1d6c17b1b910e8e2c3958a85b70f8c81a82da86130e1c18483be869b0e941a64267a1da43742358e9a84c309846d78ef504be3b8a130c2671b5a09846d5426784da099a1cec38f081a39221ccc0032a8e5334703438f852e0614211840b1c690616213842503090a5e14b90790852104c8964385a1de098484e435586aa283c1078ace83d710ec7a441d58a361b420c5d2830f9506262d281eb031606240ea904283d707ac0cb8efc87072a5c2838af886630d0c19841958be206546fb41dd8256077219ec33d098611d4712437f9efa37ac0ba8f3a86db3dec0ba8f3886c336fc6e184191b8d0d7e34981d700110d760a0835b263a38a423584671d2d097623584671d1e3a0c12e8e9686b7433c86f84691d390d56104835486af0d3c16c4355840629ba1a6c3a715210d2660e868d17d506560c581951b76371c1308db8867b130c19e841b080638d219ece2b081e441219dc2cd24410cd607882fb24f90cce54d8a0f0ca62b72093c323024d0cae28e91f8864700b42884127a05245ac8c18127224d0c8629f82ed25261494943431f8a3a4182189cacf173e2ffc3708bda861f143c989430d8a7e52b494b4015802a4baa185c58324590bfe99b82b900150bf61d4943285f7024c04c81a7035a03ac072808a85eb02c402c42f18a020ce2177c66d16ad0b8616781e485bb081c12382bc85ab457c75b84692241070e0d281c28177402c8a991370176445a168c38b24e900ce20d803305a1093e36c824e85a7402c2638ff28037006ca00403b803600ea005c01b00150b4600d8a568597006c25242c980362522160c01b14d50af600d8be08567006c60b42af8036307a14dc01b15c50a3e00d89fa8513006c5fa427d8036301a139c01b1765096e00d8c2a8433006c10c42178036085a12bc01b1595094600d8ad4849f006c4f7424b80362dba121c01b16fd08de00d8b3e844f006c54f421580362c8a109c01b1681084600d8a86841b006c59d420b803628aa103c01b174907e635486a3049d07ae7b68f4d04c23d1a0eec35109da0f541e98f3283b701f4037845283ab439c1309096831f1cf42294183831e3cfa0c0cdef0306404a0bbc4ff0a96095a0aec3e51b0e011c6d1414fa216361c755414d8a864e7a080c01b173a11545b24069a2ca1bb40ea4053840a0ea40df853d298e466438d949f293a4f4c97d84cb09261daa016c01b00d200b4029803b17ae2a2c616833723861fdc377847f176d014e016805323a201a4080803123a2053419b8bb108fe1dcc83d8bf2829b47442178bbf17b20cac29e846d24f5040652e8a6901962932029c02d00d2014c080814d066e0b5455c414d866e1f343b9871b22ca2ec2080ca13078e2932029cac3078e2e3a016c01b0202559c0a6806923a20e1c018802d00a50536ab38069070e05340a792c306822a4a0a7c3a7040a076a0a6c3872586050e1a08a1c827b199c2cd8008824f106498e40b7840a0e9c29e83890f9a165c05b877280d301a4083c01b020101a65ab80690752559c51e8b850a7a1c641028aab23a2419c5b14069803600ec36c8025006212e402881070c3e01a42d992c72525041e0838b5316aa2a8c518849d040a4022083caa914762df410294ba81f73e7c0f78f1a81872b043368ae4815702ac2e090e921e21a948c040ab8cd21ebc87491710d5643ca053c28902ba029c227841b222d029e2139532812b4e9c2f04089967a)) (q (ReplayFast.packedGroup 6 0x7fa0fec01b24421f2407182c282b315341db91a903fa05641cf42559c3e43841fa90d6842b03940bf813482e70f240c381731b35082e1bf820b030e05cc6ea420b875a3cc20c1c389070e28ea0c0c2151bc9039e8aa912f2ab63e6a070c13d1c9d01ce1b2922280c3006c29f80e104aa01840059373040501860308073003614fc070800b04aa06042b6865101ce0f8c6c387ef0b0603cc1718184830315e407881811fda404c6f7823503050186039801b07ae039c2b680f1202601846f740e780e6006c2bc865101b101ce00d856b0ad2082c12b80e7201209c4204807324224072138d009081637ba12bc20b003615ac2b4853f04ad096e39e83e313da171481942579fda40243c487ef203a0f3c6f7420b80364dcc29f80e100160954101c0690406082453840e7a0120f447fd40e1803614040ab8347041606ea06cc0d90ada039c070425184a2095c7f283d11fe5095e20483ef1fbd09562a1801a814b0d1c150825506ca0682036c06d014909467f78fe107b63ffa127c3e12269092e1c692a0849304ac127416d89fe05b2121c24304923c3c1f38f0684930f2c1fc8f0284873c3478283ef1e2d08de7848f1f07b63c02113d11322660f8472242159ffe10447f042139c720f447214211877e37a2106c50123c5081e3ef831681c33f94070900a834b50342c781e8824b40247f6840907a2049480e4197871630746458b3081df0d8c51d40e98036150c2a680ef01d20dea0c9c5730a6213141688193032e392a0a2d55301e504f671f846b1b49041e13d82bf052a1c9205fceb913ae31448f940978ca237a2034caa915a2025c5608a9d00d22ada04bcad1017e041c56d82b9012e2842083c0bf15ca4b5c3f5871b22ca2ada05fc3a9053600942a58ae1241e2014377813f153902961df86b0812f2b941c5829b09722aa404b8adb0a7e02944c3931315c24b0c1a08a9c814b14f40df838b075221ec10783fb291e4f7c26294c70eea16ac305871b0e2e46d49c1810f05024c5c05286d30daa197c14f8629086d025e5728aa90172034455b403b8c2a0b4200dc13d0536090c01d825b072a0834083827d04e6006c1a0847f0ee61d3c04b80bf0511025e13e829b059200ec12d8145051e025c10882050069051613e829b04124eba09ec2430076096c1ca820d0592041c154827304f609f41a0847f074a0c043b987750ef20abc3a787170e921fb43a282b9050e084416c81bf0e124ec498b866b0c1604f41728291051e083c37b91b50506043c12485b0827b09cc121820d04fa0d0423f87730e9e19941444125aad23fea085c397072a28ea080c3b7058e035428c81fd233a0564071812481db3f4c6ef80ed1d723f3c0198fd90c8e3144112945c81db32943ce929a817f035c0a2408b8c2a009453b407b8a0200b2023c09f0216011c04580bf00f606940d884b901760c745088ad102022b82073c0e70812103c7fe40e79fc60f2c7f040e1870a3ffa06cd0131fda103c80e40478426022c03d81b1008e03b407380e101b24874224864502822ff2076c047013e03b404581a5036204f4023809f01da3d24109808b00f606c406c921d09722ffc31c840d1d9504f67a487a10279011e04f80ed1e92022c0d281b1044e081c09e8215008e0e8c98c422781da084c04f808b00f62c8406c84b9077e2ffc2068ffe842b08541fc840f1fbd08567f883db1fc5084e04f80ed1e9202fc1098693068e00b2109c3a7011602fc0d281b1063a04f400480d9005a0d1c0f9844327ae111a105c51b0a1e4194391410187120402045c0d9017e01ec0d8809f011603b41d584b91e920c8c3f786770387070c105911107aa455a105c3e707a2446a0e1d13b220e0e1489841ab813e0c8c3f7867702c244ec1e5913082c30fbc1ed9110829f0c8c33b911f22de0f548a1408b81e2027c07681b1034a01ec7a4808b068e036408580bf0af21fbc32883ab0d26053c0d5820503e605820d5c693039a05861df817c829f1a4c0a7820518122c8458e8aed0c762c420a7ca29143e10140b040ed8362069404f80ed00f5022e04f807b034a06c404580ed81e202ee2a581d507e20c3a045c3470d26027c08581b11e9202ec5698687080a022a05dc09f01b2042c05f807b036248747a484b90ca203b43f780bb035602cc0a79103081244aa0a7c3db07de053a0d5c0ed0fde0ccc325830281db101457040d980f606c40498099013e06940d592970a4603b406c818ba9f604541a540ed83160c3205fc07b0356150c0f3836720d606c407680bf03aa070a085c07b034a06c40d5854d03fa0dbc910809901ce0b340ea810a840f0b4c7bd41018d0e0bf203dc29700f5022e15b913c80f7024c04c809f00f606940d5831d0102040415e824b040e0b741df82750e861d3c0a280cf04a203ac0454101835606c40d2807b013e024c1a593e90076026418e8081075209cc07880eb01ca48fc0458a4104160b0412b82050201082e12383bd0ef21d1413a82710bee30f41178ecd07963f0a03dc1a50696024c03d91b1247e03d428d94fa80f706c41a5831d042a027c049807b044e00ec10982a902e202dc105407b80760ce436d807b046e1a4c90682b722a10b2e20082ca800310040004061883e0182208c42100c1103e20e8060881b1274030440b88360182204c41900c1020e0418060880f) (ReplayFast.packedGroup 6 0xa4c58892790b86078405182e71c3e061c4ca402f803612bc054854d05da194494b853f00aa00bc0af93730a020efc129834f0482437415a8e1b0816433202ac027003615340128c090a7a0bb432084af0152192c328853f00764a5c275846500aa073434980070c2201b403a834f0482438c87c8057059619ac3cf8911055901b61df915f1caa0fd48a2958105ee488201dc01b0a9a0bb4325803b168a2bb48b2862f09062d7c035d37300ab056402a403b803615341768027004a54d425780a90ca214fc01d929700d646ac0098505268612f49068253026a3ae4579850509d60d041df8df1077a09340d787770c4640ca035c01b095e02a40359373069e09044d58027041e03b4579406b804e006c2a680252a6a0bb432592970a16056425e82410d260ef43b9871b16fa0474343820f001100ee00d854d252e009c0e780252a6a00ec03d821b0b022d3c4d083fb168500ee0138c09168a1c145a840278036009c51d80e904563b7c0fe864b0076331c15c817f114d00ee00d802714761534012803b18122d145768b690a72459431787fd09061fb45af91db02022d4201dc3a9004e2de400d8027147603a4115864b0ca207f476f803b2b0201b4045927902be0c1c0ad8431048203d409b403b8036009c51d80e90a8615340128075005e002c1a1803b0036009c51d854301d200bc115865103fa3b7c2a6810101aa053493c93a100fa51b40ed934b031e54fa01dd29f04e214e4177927a804f006c2a68027007612bc176929700d607f4ac08651042901ae013801b0a9a00ec176929709d601ac3208651011e01540f9809080ab153402a929681230ea406580911435032e1df813f06821bd2048c38722ca09fc40280cf0dde467409f9257076e078a047ca47144229cc31781c5077e0adc34380cf22fe4504371922080d7006c2a6803b252e4dcc28084bd048229c4022c387077a1dcc38d916505f100ee013801b09720114328803b00d607f4ac0808b02be0c1c0ad843101ea010c09a408b8036150c2858431066a04d2036d37300ab4744285403b808a194400d84b9004e00ec9b983b7058e474490691a901ca142c0c2403b80aa0ea400d854d004a01b45228a511492286c1938539007501b602a801b0a9a00940368a2d144a078c180406d80aa0d0423f87750fda01b496b8a7e80db015400d834108fe1ddc37483870a9a00940138a6d0c6e1a240658a8d14c201b4178800a80ab01143258651003619042a68025004e07b4523884f14ee29bc510808b04f60ecc08592d701220efc02d87eb046640546bb917b14e64c5c10c86270c564dcc3968439053a298a022c01b097208ac538801b0a9a0154071919d06de07fc91084b90af208ac022800b0352068ca46807a808b006c2a6805501c646741db92210972009c6c38045045605c404780f70226059e9f5816b0199044e00d84b90af2009c26c9279026a18f412a8491292d03de00d84b90456153402a80e3233a0edc04783a10aee009429880f680ab011400d84b90a9a15dc298822b004a009c07980cf00aa4744005816702260cfc0e28a1a82cf291c537827b07661174206849682270ea407bc1c50077294401d8a48811f023c510832d14c5023e19f8329143d015600d8045097203cc06e80cf0a9a15dc28d85790456009c02a8501144e07cc34982f7011e017c1a0827f148d026e13183f52149023e0f681710036002410b872d0e0e140425c854d24f20d2ca1281af03160aa412d83090676089c015811301ee059a02fd0e31c420fd486c4055803612e411280450a9a08ac012800b069e090402a81470491015602a8eb904820d3c005801b008a12e4079854d0af208ac012802700be1f242b1836f06ca06f418582e302690156120834f003612e42a685770af2009c2858225008a03cc06d851b0456009402a805f0f920dbc1b2953f06165244274405f869e4ff41209581026a191c09b8a7e80ab002c09582490ac637c4047878900a9011600d84b90af215342bb822b004e039407587ef05f648840ff919d256e44741b783a1076e01141ab8a71069e09041f685310396017c52c4027803615340e484b52522009c07280eb0136027c91081ff233a373c1b7837106ea0edc9228015069e0904a4d87b5049602a4005824902ee1e0c0c98a7082ef1944325821d03123bf413286c304ba07da054c01b01ca4884075854d05da4a5c32586c30515009e00d854d096a009c176846f02ee19443258159069e090434980a9144e07cc87180071c4243cc019826d21a23ae482640a98036153494b84b5042a10b445340278036153494884b50152150c03a802f0016009c1c38343032a09c61d483bd0ee61c6c12bd2c30bbd08d659b8c8b1849065600d854d252212d42a1802f00ea002c013838707520d0c1de87750fda1dcc38d92d7241e3072013cc09004e0ecc5d04027804e2e8c2eb8bfe8153006c054850509fe002c5138a71070e0cfc0c9d2c3150902a600d854d252212d42bc86510c96061405392ef1d7202a40058257075206545168b310c2a064a0caceb900360ad40ca834f046a217a12bca6f1442022c0cc40a9803615348d580a9003615348d584bd096a15e4328818525de029c1c38257063a0d2c1de83390ee607cc8ec4257856a289a09bc35b065e04da10ac1fd00364f1466382b9042a))) (q (q (ReplayFast.packedGroup 6 0xbc829806500b600b402a405ba5160b7ca7685fe80ab191c0ec832300a2059409b840d064a035c7894051800201a2017c01b000203c404f809327d203ac0d6906b0fde00bc028805500be4f0c0c1805b040a0ebc0c9405b952a0d74199405580360004078809f01264fa407581ad20d61fbc017805101ca019402d805500be00b416f92d10cae019c0f981d7040a0874132825d0665019e0c1869302fa019c7ab819303a23a7a033ca9504d608140f1405f8d260c4c0e682d5081a444c1ed913280ab0004320863125a61614339805480b71a4c00085f529da190402ac2df024d014600d80eb035a41ac0d393e90126027c07880e506320ff42c194ed1d12019416f802d064607340a490fb1f520bac864402f84a20ff42c1835f1d121692011d567160a20d41558a92802f0004005801b002a00bc28280510972008c09a803f0aca15ac002880d241a0bdc954801701e6163c2c680cd038e0f0a028c3e513da02f201fc01b0972483417b8f452552005c00680f30cae03349c782ff26e24d42011c01b001600bc28280152ad2002c3ce865100a206cc0de81290036002c02881b3037a194401785050f12191c3ce84b9002a0004011803f05fe1a4c0eb839d000e119c894403f83b200ec75f80888047000c01f805b00aa0aa4011854100bb0764362405b8b5e16d4887403f8006558401f8e2680ab019c11c87310e6e1f0c95c80871ba2381c71887b11c2d008e33b80891f3a390c89890af00464442028c6510036002c01785050f121e7425c801500021d44079827905fe17a433b8693028e02240eb8227007700ec88383f51c5900ee2058212805f005400d800b000206ec00c810302de01f425c921d004f19440c240158016006c28084b9243a194400a8027037600640c280a709ba4d2c05540278546006c280831f01ca03ac04f8059017602c488e9502802b006c9a18501243a192c3288641262212e401b854b004a0004069801501ca03ac04f80bb0fde03640138137073a02842d184911ddd009e54a8027040a0cdc0a140278cee14440e186e3015500560dd8019014e040c2954001803600bc0009373002a002c178936b069603941064015804e006c2a680252a6a00040af937304a612e425e802f02e20d3c1208015041e0eec7df8fd30eea1c5c3f6803127ae17b4a238b8080632eb45f58247166100560178bfd003600049b9817104820d3c25c854d004a00bc01381cf002a0144018803b026e192c1f6403b9d7200ea028c111025614447aa403b83720b7ca9f8200802b006c000937302e209041a784b90a9a0094017867725a20054018813727fa4d2c0b64031803600049b9834f004e073c2a680e3244207fc8ce836f2956528200ac01b0a9a0094017800109724b449b98241069e03ac13781368003006c00083b72352033c017801516f207145d640158062009c017801b000247440058015041e073c0c183c500e900c60188bb500622e0400a83a5004e00bc00d800123a2002c10791be802b006c00083b72352033c017854d00de00540128c08802b30145d083b30029000600d802f0a9a009425e800118122ff4602801580b62daa009cbfd0c2a2daa000c0150d2612f4013801b0a9a0094a9a84b5005e073c0df803b02e2004c04f802d0a0a014411486510c96061405383ff1d72172c2c194ed07d6159c0268123013a04cc18e800900aa001c02f806b000207442358f68800339bc7458e931b4e16bc02e83d9000101ae1cc846b1d163a4c12f8da680bf065c11a4055814e3ae40eb8df70d3a0a9a004c693001217c40eb403b8d26002c120820f00120d249eb868716f9005600d84b9002900ce6e58134802b00bc01381cf003615340199221233a0edc02a8167003600cc9108dcb005e015400d8d87004e073caa980eb006615348ce83b7007607341ba81ff244207241b880150d2600940bc8135044e19442bc92792b72017c0b4867706462c7c04d8e6080ab006c2a68033233a0dc403580f3066a026428e80b1014500ee00d854d006646741db836f03fe488401381cf007603ac07f911d00d6526c016403b804e073c017801b006603ccaa9803b0a9a46741db836f03fe48846c380a7066249e4adc948d005900ee00d854d006646741db836f03fe48840128027039e19442bc92792b72142c0d2802c8067006c0178027039e039407180dd01b60bdc01d8055005a046c03686510f12191c184812503a236a47598ebb00663a92036c54d026a06149fe825b2849015601780cf00de006c2a6803b2356038c349806d039a1034758403b85ee038c07280cf005e009c005807b0076083c037840d1b4601540428b2080f700bc00582f701ca009c00d854d004a54d4036820f00f6015c0428de31bde37941f7809680f702e403ac20f00ea13245a5407586860daa036c0cf005e009c036806f96d22e7c0a58bfe80db02e45b5406ba44203cc008806e80af2bc41798afc80ab0adc753403b9cea39dc1fa8d9c805f006c2a682ed0c9601ac017801b097a12bc054854d004e00ec1c98055079a2e6202ac393038a0bcc8b280cf041e201407986ef018e030409f83bd01460fda017c02f004e006c2a68025181214f41768641095e02a401d8393252e06fc57c955d038a4594317827b019e1ff440086e52442467407987170ea60edc05980c70182) (ReplayFast.packedGroup 6 0xeac3258651017e4a4c07580c9030a00b439c85110cee0a9c58f40078036002c0038015001e12e400c8017004a03ac053804d019a007c0138157246d009e0128017003203ac053804d030a00bc05340258032005c000802501ca029c0c2802701ca0004142802e804f055c0da8567067a04ba012c0f3013e011c01285a702ae3d22012c01b03aa00942a58cc2804b027c3f783ab0032005c04f81ab029d005e00b8019803612e48f54017802e006c2a181e50002006425a803704b215e405381850c3a01fc01280e3018a0ba41f59281074619042ba8027011201a407d80291e521a8478f402983de3e742488fa6804f37dc13082a7018607bc3538f891ba6097c7c64025806e03cc835934d023e14a200cc01b086212e405340178036039407580f10132024c6e78017063e00a41b480b0801f006c25c801b0016141400a800700020064018800b000e0054013802500361404007815300321414019801b0a0214140ec87dd0076191c75f8322804b006c280800f005a06a40a980190a0a194401281350fbe552c58f8583047a37c2012c0190036140401283230079009600d8565004900f600d850507c617142c1873d0ca21404016805118124bcc1da82a714422c1c8a48b20804f002c00380150032006c280850509d6009c01f85650ca204d439e89ed07ca10c41f181b3001a00b42c185c5063a0094028832325e60a9c01e8b20807f002c0038015004e006400d8505000200fc09a81d90c8e3afc01d80c30112015402c83d107ea38ba02cce3b0816442202ac1351c0a000c723825f049e3e547f090a103de1a5477f403b807644c472183e1222100fe00d8505000200c61f28d87050a03ca013c01b004e150c28285010fbe00c40d781e722fa0aea018c01b0a0a14043ef917d062d009e00d85050a02017400cc01b0a02141407280eb008e024c3da81a7035a1fbc032906b005a0544028801903420dc4018803f004e0c64103403fa44a1e8418b4027864619dc1288027046e07bc7d140318db200941958523022a0bd2013c6770646058411b81ef1f31006600d85010a0a03ac0d6906b005a01443f781a701ca0ddc15280590162149419581eb004a194412886770646302411b81ef1f2607e47d14015800e002c00a80930032069c0d680a48033024c07880eb01ca006c0ea831f0032016408d812080330d1c15080b106e20da4a4d819f28f10056005800700360bfc00a801b0972006c2bc8027068e06ec0a980190246055c02e936f005f01541f540158016001c1a382a100360bfc282850127fa12e4018802f026a00fc00a86d907fa17bc035402f8a0a0d1c150802f00be178c035c0730615017e1a382a103d217fc1b2928b03460c42018c7df06c204d497986950289005603c8144801f068c174906a800f002c00a8007001e006c2a081b10a0214141a5802f07360b6c25c86d9007e04d2017c6510c8e47c2007c00f00160054003801b0a020c7401780130062017c30a8a3b16fa0004034822316c1017e009800103f601ac5468ae7040a017a035c183258500c6610800b0036001c2808015001e00bc0098001005a0aa418e8069016e29fa017c01b0a0201440178a71005e30145fe8b1f16d62f743458071174100be18e8183074e00bc10283bb0ee646641be8205074e00c49e3805f984a4f5c5c2403196ce4f5c5f8402f95120e9c1c88a7e801f0054007801a800f006c00a8007001f0bfc1a54007802a002c0078007003612d498985410a621e0c0ea854b013e0c740aa86510c96029c75c8031005e17c40cc8013097a0004020c06b0073000402f8a3a805f12f4000839d005e060c1de8773233200e45478ae906b228ea01cc3bd0eea1fb438b804525ae02e40ef8205154100be6048aed0c2a00ba018c01b096a027c3c18651030a0fcc0538eb907ae192c25e81d50a9605549898531063a000401c80b301c601042bd85a909c604cc036839d006201bc57c80d7152d01be0c183bd0922124c182406d873212441304039814e3ae41a58001077212f400d85410a42147c18e80f3019e0a1406f80af250215ec16285a9036a15d409980311bee06641538013007201ae022805f840a01a201ccb790d3a01aa009c013181100c602f8af9038a2bb2003c01b001e152c012800f002a002c01c8031003615e418e80470ca2192c98884bd014e3ae44f68d8707c606640da80f30b5204cc067800700be1a245884031803615e418e80470ca24c4425e80a71d7227b46c381b501e604cc067806d073237dc1e58407027a00c4705406d80be302458e80678c2a2bb202fc00103060ef43b9919903ea01a201cc4b90035003e00a801b001600e425c800e80bb483417b8144801f000400d80470af2003c1f2805c8073005400d800b096a027c02f858300ce00e4228406780be160c00d84b5013e16ec01c818480bf000400d84b5013e15e400783eb00bb1944053400f801e003415881b502360d2a02ac58300730ffc9a68144805f00046048a970216254a00bc11920d5005600d800b0002005400b80e501d603c404f8093005e150401286d923c20eac292920d0fde00e4016805f0c8e017201cc1ad01320e6c6ee823f04d100be049809f01e2039400d802f0af21904328920d04861a4c86d848f092200e41e59140805f027c07880eb01ca006c0d6906b0fde)) (q (ReplayFast.packedGroup 6 0x442bb8651077e00847eb4011800e05c4006800103b9003600381710002004400f40098006001415c8131001a004c00d800509fe13ac0038001003a060c010801500d206443b9877723321c44004813906b22e6200ac021000228ec03484551495004e58f8001000e05c41e98183069a0eec3b9871b02e20f4c009400d803613fc275800702e2000400683d30706060c1d483bd0ee61c6c009d1651522223c50d8035160500360038085077e00740038183075200840ce83c10df604343bc87770cfa1d1438886e904ee09d40cd86b3045e09140998669206613f2002c005000d000e0038003000b0d1400a40038006008c00d84ff000e05c432580188007000c011801b09fe152c00381710002003400980050a8615dc012865106a246549cf80b3059e103409a92ef03020e6458f8209151e2a440688aa0804b07c400d400580460014003817100360d4436c91f0800b00340018023002600840a080b3003613fc2a5800702e20d3c1a88061054215dc3288005026a00941a987750e2e1fb42f68a3b25ae2a22012c4d909ae001c60492ef06360dcc26a80ad019a0124025820b0be2019a010c0070002080a009c00d0006006c27f8007000203ac008820302810036011801b09fe152c003817100020d3c1a88061001a0204075802f002215dc5fe865107ba2de40c183bb16621de41df87451cf2045c80a400d8036001c0b88023069e13fc1a88061001a1944962400d8036001c0b88023069e13fc1a880610006000409a92ef001a4e7ca3982e1004200a40cc8013041201a2010c5f100ae0e0a006c4ff06aa2cc404282108007006c27f800700021e243f78f8507ca0f8c00685830862000c1aa92f30be22cc2001c01b09fe0f8c81a8023004a3e144f682a90862160c2d083e5005600346c387ef0f12001c0138021000600b4042808302ea08e439892190f9e00cc0b18ead00624572019c4eb01ce00c473884d91d4d00c610f8283147602d40878440805b3e1400190350fde05747208283147607446f24021803613fc0038021079e0fbc01684d9006211ac105403189b205cc6ce402d9b4211ac71b4021803613fc003802101c1009e00d84ff004e001c0b8800107a64bcc0428199073211ac6cc40279e6a3ce41e78db6804b3c8c0034023803613fc00380230f121fbc4f683e507c640d46c3800d0b06009c133802d1c2e06342018024805b0f3c6cf846b1c39009e97982b51661008e00d84ff004e008c7e98fcf08120f447eb86ff1fa1008e013801b09fe377c0118fd2804f006c27f854b000e000401680270022080a017c007000200ba016c007000200b4206802f80220d52016c40d000e000400d83550a8615dc3288029010a386c2048e1480532c741048a9a804f385c865817b07c23e3c012c4d921a9008e2058fce804300847ff836d07ea13647f94021830e05ec7b38f2f07ea13647b2401f8192331c1f4812d187100460038171003603ac008804280330d3c1a88061258900560008015002f0d0c003400b800201a40038c710015003e00d919501d612e436c93510bd21874a3b808d05ae0d846f8400b800e014409d8b6b020e2e82004c345010a066a003c00f003a006c003853f095e4c4c00c802d0002002409881831916005a004c01b001e001c29f84af2626000400e83a90032060c016800b0a0a13ac09880090aee0cac05f8017077e0d0401083bd068e1ddc3748b7d003e1ac2010d0f50262191c02d92e70b650026007801d0036001c29f84af26260064016813100020ea40c1800b0a0a13ac328864b002e0efc1a083bd0eee1ba45be86b30d620024334867d01d6007c1a382a101f20c5418b953f0fbe05e200fc3a9008a0f7c0e984448013000400d800f000e14fc2579313003a006401683a905163ae400f8047068e08940048045040a0f7a00fc01b000e12bc1458eb9003a00647eb8e9b208a43b414180388033007400d800b001e1414003853f095e4c4c00082ff26564f1466380c900320d9c1b2810d035a06bc0d180f326aa194417b8461026a4ecc15a83110112008c58b807716190076000801d00d1006625794c501920c82007c00f134e26dc00083c71301003e4de89ab078e00044be8979075225ec14691648017006c0058007095e15e4064864b0c05002e005801912d60eac604853d001e271c0008981000e006c94b854b00c6278a00cc0190306002c00f82052a0a1dcc8cc822c801f003c00cc0010016261a007c01b000e12bc29f85730016003c005801b076a001c25780190c124a4c059854b0306007c10283c10ee61dd438d87170da64e0c098800b036d007e0278a3a8033006451d800b009d006600381312a6a002c1da8019001f003c4d34019840a0f043ba87ed276218b2007c3c7136d002e00d800700160bfc00d84af0af20c7c94b853f262600041d5864b0ca202fc94985b301d6061439c800f0752005c15a85f10fa60d1c020401780d2005c57f8b0315d2014c50d401781ae0084077400f8002003c00aca9715da0f1c57c400f80360eac604810b0a7e12bc98985790ca24a5c325929301d6061439c80e30b660c7c05f8001056a0e642f887d304c20d1c0078015158e035c5ca4015802a2acc9ff8491090500560f78105048e2e82007cbdf15a62db40848ba28017006c00384af0af20c7c94b853f2626) (q (ReplayFast.packedGroup 3 0xe1c12b92d71839003610481c1114a2bd457f8b33070e02548e382fd0442184c306823b0b2e175433f80fc80130e9c0038209003600142a1800300162df45ea83790ee61dd48cc874909722ce40f28bb10462527414c8633070100160008069003a0004001800b000e001400b8bb108aa2df2002c3b10412083c50940038036152c00192970006006c2a584b90ae6006c004851b0006152c25c8259071e001c000801d03060ea41e08773000a4f6415940098006006c2a584b904b20082002c007041e006c28d80030a9600041d483c10ee64f640344003803612e400d80030a7e13fc2a5800702e200140048351001a) (ReplayFast.packedGroup 1 0x3a000403480070412006c0058003000a002415c9195002e150c9cf82a9016600340078b7d06a61dd43f687730e36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31695 : (runProg 6 (evenMask 217) (s31695,get4 s31695 0) p31695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6653 := (m.poolC false [51, 53] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h39 h42 h60 h63 h64 h72 h80 h88 h103 h106 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R Z7463 u80 80),(R u1 Z3 1)⟩,⟨Z776,Z5045,Z776,Z776⟩,⟨Z1818,(R Z5720 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z6805 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z141,(R (R Z4228 u42 42) u106 106),(R Z7551 u64 64),Z141⟩,⟨Z1105,Z5159,Z1105,Z1105⟩,⟨Z1972,Z6128,Z1972,Z1972⟩,⟨(R u60 Z3002 60),(R (R Z6945 u64 64) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z429,Z4492,Z7733,Z429⟩,⟨Z1388,(R (R Z5335 u84 84) u87 87),Z1388,Z1388⟩,⟨Z2275,(R Z6400 u64 64),Z2275,Z2275⟩,⟨Z3376,Z7134,Z3376,Z3376⟩⟩,⟨⟨Z573,(R Z4926 u96 96),Z7840,Z573⟩,⟨(R u93 Z1499 93),(R (R (R Z5492 u42 42) u86 86) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),(R Z6672 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3632,(R (R Z7306 u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4078 u96 96),(R Z7481 u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5077 u84 84) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R (R Z5800 u42 42) u106 106),Z1834,Z1834⟩,⟨(R Z2785 u86 86),Z6837,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4286 u42 42) u84 84) u106 106),Z7589,(R Z191 u84 84)⟩,⟨(R u93 Z1281 93),(R Z5206 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2035 39),Z6208,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 Z3060 60),(R Z6991 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z497,Z4553,Z7757,Z497⟩,⟨Z1415,(R (R Z5367 u84 84) u96 96),Z1415,Z1415⟩,⟨(R u109 Z2317 109),Z6508,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3462,(R Z7162 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z594,(R (R Z4952 u86 86) u87 87),Z594,Z594⟩,⟨Z1553,(R (R (R (R Z5535 u42 42) u87 87) u96 96) u106 106),Z1553,Z1553⟩,⟨Z2522,Z6722,Z2522,Z2522⟩,⟨Z3691,Z7381,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u84 84),Z7514,(R u65 Z62 65)⟩,⟨(R Z933 u84 84),(R Z5100 u86 86),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1856,Z5988,Z1856,Z1856⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6858,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4346 u86 86),Z7625,(R u72 Z277 72)⟩,⟨Z1333,(R (R Z5240 u42 42) u106 106),Z1333,Z1333⟩,⟨Z2189,(R Z6312 u80 80),Z2189,Z2189⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7053 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z533,Z4615,Z7783,Z533⟩,⟨(R u60 Z1431 60),(R Z5410 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2358 109),Z6552,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3506,Z7204,Z3506,Z3506⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4974 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5593,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z6755,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3764,(R Z7415 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4166,Z7534,(R u1 Z99 1)⟩,⟨Z993,Z5125,Z993,Z993⟩,⟨(R u109 Z1906 109),Z6036,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2921 113),Z6881,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4415 u87 87),Z7708,(R u72 Z380 72)⟩,⟨Z1358,(R (R Z5292 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2237,(R (R Z6348 u64 64) u80 80),Z2237,Z2237⟩,⟨Z3319,Z7088,Z3319,Z3319⟩⟩,⟨⟨Z557,(R Z4905 u84 84),Z7808,Z557⟩,⟨(R u29 Z1477 29),(R (R (R Z5447 u42 42) u86 86) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2460 u47 47) u64 64),Z6612,(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩,⟨Z3572,(R Z7256 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z696,(R (R (R Z5005 u42 42) u96 96) u106 106),Z696,Z696⟩,⟨Z1751,(R Z5658 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R Z6783 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3860,(R Z7445 u80 80),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4050,(R (R Z7467 u64 64) u80 80),(R u1 Z15 1)⟩,⟨Z783,(R Z5059 u87 87),Z783,Z783⟩,⟨Z1822,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1822,Z1822⟩,⟨Z2734,Z6811,Z2734,Z2734⟩⟩,⟨⟨(R Z163 u8 8),Z4236,(R Z7556 u64 64),(R Z163 u8 8)⟩,⟨(R Z1119 u24 24),(R (R Z5176 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1976,Z6148,Z1976,Z1976⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6953,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4514 u96 96),(R Z7740 u64 64),(R u65 Z447 65)⟩,⟨Z1396,(R Z5342 u84 84),Z1396,Z1396⟩,⟨(R (R Z2291 u106 106) u124 124),Z6420,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3417,Z7142,Z3417,Z3417⟩⟩,⟨⟨Z577,Z4931,(R Z7845 u64 64),Z577⟩,⟨(R u29 Z1503 29),(R (R Z5510 u87 87) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,Z7314,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4087,(R (R Z7487 u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5082 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,(R (R Z5841 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6841,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4314 u86 86) u87 87),Z7606,(R u65 Z221 65)⟩,⟨Z1307,(R (R (R Z5215 u42 42) u86 86) u106 106),Z1307,Z1307⟩,⟨(R u120 Z2068 120),Z6224,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z3067 60),(R Z7008 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4566,(R Z7768 u64 64),(R Z507 u106 106)⟩,⟨Z1419,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1419,Z1419⟩,⟨(R u109 Z2322 109),Z6524,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3467,Z7170,Z3467,Z3467⟩⟩,⟨⟨Z601,(R Z4957 u86 86),Z601,Z601⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5544 u42 42) u87 87) u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2526 49),(R Z6730 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3722,Z7395,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4136 u87 87),Z7518,(R u65 Z66 65)⟩,⟨Z943,(R Z5106 u87 87),Z943,Z943⟩,⟨Z1860,Z5996,Z1860,Z1860⟩,⟨(R u120 Z2880 120),Z6863,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4372 u87 87),Z7630,(R u72 Z288 72)⟩,⟨Z1343,Z5252,Z1343,Z1343⟩,⟨Z2199,(R Z6320 u80 80),Z2199,Z2199⟩,⟨Z3207,(R Z7073 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z541,(R (R Z4653 u42 42) u106 106),Z7789,Z541⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R (R (R Z5424 u42 42) u86 86) u87 87) u106 106),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u109 Z2365 109),(R Z6568 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3528,Z7209,Z3528,Z3528⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4981,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5603 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6759,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3773,(R Z7419 u80 80),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4172,(R Z7538 u64 64),(R u1 Z103 1)⟩,⟨Z1003,Z5132,Z1003,Z1003⟩,⟨Z1937,Z6064,Z1937,Z1937⟩,⟨Z2946,(R Z6900 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4443 u42 42) u106 106),Z7715,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1365,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1365,Z1365⟩,⟨Z2241,Z6365,Z2241,Z2241⟩,⟨Z3333,Z7092,Z3333,Z3333⟩⟩,⟨⟨Z561,Z4909,(R Z7814 u64 64),Z561⟩,⟨(R u93 Z1486 93),(R (R Z5455 u86 86) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2472,(R Z6628 u64 64),Z2472,Z2472⟩,⟨Z3591,Z7270,Z3591,Z3591⟩⟩,⟨⟨(R Z721 u80 80),Z5012,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1762 u106 106),Z5666,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2612 113),(R Z6787 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3868,(R Z7450 u80 80),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u84 84),(R Z7472 u80 80),(R u65 Z21 65)⟩,⟨Z790,(R (R Z5066 u42 42) u106 106),Z790,Z790⟩,⟨Z1826,Z5756,Z1826,Z1826⟩,⟨Z2752,Z6815,Z2752,Z2752⟩⟩,⟨⟨(R Z167 u8 8),(R Z4262 u84 84),Z7562,(R Z167 u8 8)⟩,⟨(R Z1169 u24 24),(R (R Z5194 u84 84) u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1987 39),(R Z6168 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6963,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z471,(R (R (R Z4525 u42 42) u96 96) u106 106),Z7745,Z471⟩,⟨Z1407,(R (R Z5352 u84 84) u96 96),Z1407,Z1407⟩,⟨(R u45 Z2298 45),Z6432,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3434,Z7147,Z3434,Z3434⟩⟩,⟨⟨Z581,(R Z4939 u84 84),(R Z7851 u64 64),Z581⟩,⟨(R u29 Z1507 29),(R Z5516 u87 87),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),(R Z6700 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3647,Z7349,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4096 u42 42) u106 106),Z7493,(R u1 Z38 1)⟩,⟨Z894,(R Z5089 u86 86),Z894,Z894⟩,⟨Z1848,Z5960,Z1848,Z1848⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),Z6848,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z244,(R (R Z4328 u86 86) u96 96),(R Z7611 u64 64),Z244⟩,⟨Z1316,(R Z5222 u87 87),Z1316,Z1316⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6268,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7014,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4593 u42 42) u106 106),Z7773,(R Z511 u106 106)⟩,⟨(R u60 Z1423 60),(R (R (R Z5383 u42 42) u84 84) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2329,Z6534,Z2329,Z2329⟩,⟨Z3488,Z7183,Z3488,Z3488⟩⟩,⟨⟨Z611,(R Z4964 u86 86),Z611,Z611⟩,⟨(R u29 Z1567 29),(R (R (R Z5566 u42 42) u87 87) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z6743,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3739,(R Z7403 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4146 u96 96),Z7522,(R u65 Z70 65)⟩,⟨Z982,(R Z5113 u87 87),Z982,Z982⟩,⟨Z1866,Z6006,Z1866,Z1866⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6870,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z314,(R Z4382 u87 87),Z7695,Z314⟩,⟨Z1348,(R (R (R Z5261 u42 42) u96 96) u106 106),Z1348,Z1348⟩,⟨(R Z2211 u47 47),(R Z6332 u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7078 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4667 u42 42) u106 106),(R Z7796 u64 64),Z545⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z5432 u86 86) u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6580,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3538,Z7241,Z3538,Z3538⟩⟩,⟨⟨Z682,Z4986,Z682,Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5618 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6771,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3799,(R Z7435 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4210 u96 96),Z7542,(R u65 Z117 65)⟩,⟨(R Z1010 u24 24),(R (R (R Z5141 u42 42) u96 96) u106 106),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1946,Z6076,Z1946,Z1946⟩,⟨Z2990,Z6924,Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4450,Z7720,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1374,(R (R Z5318 u84 84) u86 86),Z1374,Z1374⟩,⟨Z2249,Z6370,Z2249,Z2249⟩,⟨Z3351,Z7098,Z3351,Z3351⟩⟩,⟨⟨Z565,(R (R Z4914 u42 42) u106 106),Z7821,Z565⟩,⟨(R u93 Z1490 93),(R (R Z5462 u86 86) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2482,Z6644,Z2482,Z2482⟩,⟨Z3613,(R Z7286 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z747 u47 47),(R (R Z5022 u42 42) u106 106),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1789,Z5678,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3876,(R Z7454 u80 80),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R Z7476 u80 80),(R u65 Z25 65)⟩,⟨(R Z801 u8 8),(R (R Z5073 u84 84) u86 86),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1830,(R (R Z5772 u42 42) u106 106),Z1830,Z1830⟩,⟨(R Z2757 u56 56),Z6832,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4274 u84 84),Z7582,(R u72 Z178 72)⟩,⟨Z1254,(R Z5198 u84 84),Z1254,Z1254⟩,⟨(R (R u39 Z2003 39) u47 47),Z6189,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R Z3051 u127 127),Z6984,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z486,(R Z4532 u96 96),Z7749,Z486⟩,⟨Z1411,(R Z5358 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R Z6448 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,Z7154,Z3455,Z3455⟩⟩,⟨⟨Z585,(R Z4943 u84 84),Z585,Z585⟩,⟨(R u93 Z1532 93),(R (R (R Z5525 u42 42) u87 87) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),Z6714,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3679,Z7367,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,Z7497,(R u1 Z42 1)⟩,⟨Z907,(R Z5093 u86 86),Z907,Z907⟩,⟨Z1852,Z5974,Z1852,Z1852⟩,⟨(R u120 Z2871 120),Z6853,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z267,(R Z4336 u86 86),Z7619,Z267⟩,⟨Z1327,(R Z5229 u87 87),Z1327,Z1327⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z6296 u80 80),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7029,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z518,Z4598,Z7778,Z518⟩,⟨Z1427,(R (R (R Z5397 u42 42) u84 84) u106 106),Z1427,Z1427⟩,⟨(R u45 Z2337 45),Z6540,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3498,(R Z7196 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z615,(R Z4969 u87 87),Z615,Z615⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5575 u87 87),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u113 Z2550 113),Z6750,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3759,(R Z7407 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4156,Z7529,(R u1 Z89 1)⟩,⟨(R Z986 u84 84),Z5118,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1870,Z6020,Z1870,Z1870⟩,⟨Z2893,Z6874,Z2893,Z2893⟩⟩,⟨⟨(R Z321 u8 8),(R Z4399 u87 87),Z7703,(R Z321 u8 8)⟩,⟨Z1354,(R (R Z5270 u42 42) u106 106),Z1354,Z1354⟩,⟨Z2224,(R Z6342 u80 80),Z2224,Z2224⟩,⟨(R u120 Z3304 120),Z7084,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z550,Z4687,Z7801,Z550⟩,⟨(R u29 Z1471 29),(R Z5437 u86 86),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6596,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3559,Z7248,Z3559,Z3559⟩⟩,⟨⟨Z689,Z4993,Z689,Z689⟩,⟨(R Z1734 u42 42),Z5641,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2588 49),Z6777,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3816,(R Z7439 u80 80),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4218,Z7546,(R u65 Z127 65)⟩,⟨Z1042,Z5148,Z1042,Z1042⟩,⟨Z1962,Z6092,Z1962,Z1962⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6940 u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4487 u42 42) u106 106),Z7728,(R u1 Z414 1)⟩,⟨Z1382,(R (R (R Z5329 u84 84) u87 87) u96 96),Z1382,Z1382⟩,⟨(R u60 Z2261 60),Z6384,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3359,Z7103,Z3359,Z3359⟩⟩,⟨⟨Z569,(R Z4921 u84 84),(R Z7831 u64 64),Z569⟩,⟨(R u93 Z1494 93),(R (R (R Z5474 u42 42) u86 86) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2486 u80 80),Z6656,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3617,(R Z7300 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5036 u42 42) u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1813 u103 103),Z5696,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 Z2648 60),Z6800,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3880,(R Z7459 u80 80),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R Z7464 u80 80),(R u1 Z5 1)⟩,⟨Z778,Z5049,Z778,Z778⟩,⟨Z1819,(R Z5723 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2713 113),Z6807,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z150,Z4231,Z7552,Z150⟩,⟨Z1114,Z5163,Z1114,Z1114⟩,⟨Z1973,Z6132,Z1973,Z1973⟩,⟨(R u60 Z3003 60),Z6949,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4494,Z7734,(R u65 Z434 65)⟩,⟨Z1391,(R (R Z5338 u84 84) u87 87),Z1391,Z1391⟩,⟨Z2277,Z6408,Z2277,Z2277⟩,⟨Z3382,Z7137,Z3382,Z3382⟩⟩,⟨⟨Z574,Z4927,(R Z7841 u64 64),Z574⟩,⟨Z1500,(R Z5494 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,Z7310,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4080 u96 96),(R Z7484 u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5078 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1835,Z5802,Z1835,Z1835⟩,⟨Z2787,(R Z6838 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z194,(R (R (R Z4288 u42 42) u84 84) u106 106),Z7601,Z194⟩,⟨(R u93 Z1286 93),(R Z5209 u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6212,Z2041,Z2041⟩,⟨(R u60 Z3061 60),Z6994,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z499,Z4556,(R Z7758 u64 64),Z499⟩,⟨Z1416,(R (R Z5368 u84 84) u96 96),Z1416,Z1416⟩,⟨(R u109 Z2318 109),Z6512,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3463,Z7165,Z3463,Z3463⟩⟩,⟨⟨Z595,(R Z4953 u86 86),Z595,Z595⟩,⟨(R u29 Z1554 29),(R (R Z5536 u87 87) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z6723,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3694,Z7385,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4128 u84 84),Z7515,(R u65 Z63 65)⟩,⟨(R Z934 u86 86),(R Z5102 u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1857,Z5990,Z1857,Z1857⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6860,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z282,(R Z4350 u86 86),(R Z7626 u64 64),Z282⟩,⟨Z1335,Z5241,Z1335,Z1335⟩,⟨Z2191,(R Z6314 u80 80),Z2191,Z2191⟩,⟨Z3195,Z7054,Z3195,Z3195⟩⟩,⟨⟨Z534,(R (R Z4650 u42 42) u106 106),Z7784,Z534⟩,⟨(R u60 Z1432 60),(R (R Z5418 u86 86) u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2359 109),Z6556,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3508,Z7206,Z3508,Z3508⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4977 u87 87),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5596,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z6756,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3765,(R Z7416 u80 80),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,Z7535,(R u1 Z100 1)⟩,⟨Z997,(R Z5127 u96 96),Z997,Z997⟩,⟨(R Z1920 u103 103),(R Z6044 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2927 113),(R Z6886 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4422,Z7710,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1359,(R (R Z5293 u42 42) u106 106),Z1359,Z1359⟩,⟨Z2238,Z6350,Z2238,Z2238⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩,⟨⟨Z558,(R Z4906 u86 86),Z7809,Z558⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5448 u86 86),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2466,Z6616,Z2466,Z2466⟩,⟨Z3574,Z7257,Z3574,Z3574⟩⟩,⟨⟨(R Z718 u80 80),(R Z5006 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1759 u106 106),(R Z5661 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2603 113),(R Z6784 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3861,(R Z7446 u80 80),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4052,(R Z7468 u80 80),(R u1 Z18 1)⟩,⟨Z784,(R Z5062 u96 96),Z784,Z784⟩,⟨Z1823,(R Z5738 u96 96),Z1823,Z1823⟩,⟨Z2743,Z6812,Z2743,Z2743⟩⟩,⟨⟨(R Z164 u8 8),Z4246,Z7557,(R Z164 u8 8)⟩,⟨Z1160,Z5178,Z1160,Z1160⟩,⟨(R u39 Z1981 39),Z6152,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u60 Z3009 60),Z6957,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z455,(R Z4516 u96 96),Z7741,Z455⟩,⟨Z1400,(R (R (R Z5345 u42 42) u84 84) u106 106),Z1400,Z1400⟩,⟨(R (R Z2292 u106 106) u124 124),Z6424,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3422,(R Z7144 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z578,Z4932,Z7846,Z578⟩,⟨(R u29 Z1504 29),(R Z5512 u87 87),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),(R Z6688 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,Z7323,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z4088,(R (R Z7488 u64 64) u80 80),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5083 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,(R (R Z5845 u42 42) u106 106),Z1845,Z1845⟩,⟨(R u63 Z2805 63),Z6842,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4318 u86 86),Z7607,(R u65 Z226 65)⟩,⟨Z1309,(R Z5216 u86 86),Z1309,Z1309⟩,⟨(R u72 Z2069 72),(R Z6232 u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u60 Z3068 60),Z7009,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z508 u106 106),Z4567,Z7769,(R Z508 u106 106)⟩,⟨(R u60 Z1420 60),(R Z5376 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),Z6528,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3469,Z7177,Z3469,Z3469⟩⟩,⟨⟨Z605,(R (R (R Z4959 u42 42) u86 86) u106 106),Z605,Z605⟩,⟨(R u29 Z1564 29),(R Z5545 u87 87),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6734,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3729,(R Z7398 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4138,Z7519,(R u65 Z67 65)⟩,⟨Z959,(R (R (R Z5108 u42 42) u87 87) u106 106),Z959,Z959⟩,⟨Z1862,Z5998,Z1862,Z1862⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6864,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z291,(R Z4375 u87 87),Z7689,Z291⟩,⟨Z1344,Z5253,Z1344,Z1344⟩,⟨Z2205,(R Z6322 u80 80),Z2205,Z2205⟩,⟨Z3208,(R Z7074 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z542,(R (R Z4655 u42 42) u106 106),Z7792,Z542⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z5425 u86 86) u87 87),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2409 109),Z6570,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3530,Z7216,Z3530,Z3530⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4982,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6766,Z2575,Z2575⟩,⟨Z3774,(R Z7421 u80 80),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4194 u86 86),Z7539,(R u1 Z104 1)⟩,⟨Z1004,Z5133,Z1004,Z1004⟩,⟨Z1940,Z6068,Z1940,Z1940⟩,⟨(R u60 Z2947 60),Z6901,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4444 u42 42) u106 106),Z7716,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1368,(R (R Z5314 u84 84) u86 86),Z1368,Z1368⟩,⟨Z2242,Z6366,Z2242,Z2242⟩,⟨Z3335,Z7093,Z3335,Z3335⟩⟩,⟨⟨Z562,(R Z4910 u96 96),(R Z7816 u64 64),Z562⟩,⟨(R u93 Z1487 93),(R (R (R (R Z5457 u42 42) u86 86) u96 96) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2473,Z6632,Z2473,Z2473⟩,⟨Z3594,(R Z7271 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z722,(R (R Z5014 u42 42) u106 106),Z722,Z722⟩,⟨(R Z1763 u106 106),(R (R Z5673 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2613 113),(R Z6788 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3873,(R Z7451 u80 80),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4062 u86 86),(R (R Z7473 u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z793,Z5067,Z793,Z793⟩,⟨Z1827,Z5759,Z1827,Z1827⟩,⟨Z2753,(R Z6817 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z172 72),(R Z4266 u84 84),(R Z7563 u64 64),(R u72 Z172 72)⟩,⟨(R Z1170 u24 24),(R Z5195 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1993 39),(R Z6176 u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6969,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z480,(R (R (R Z4527 u42 42) u96 96) u106 106),Z7746,Z480⟩,⟨Z1408,(R Z5353 u84 84),Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6436,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3437,Z7149,Z3437,Z3437⟩⟩,⟨⟨Z582,(R Z4940 u84 84),(R Z7852 u64 64),Z582⟩,⟨(R u29 Z1508 29),(R Z5519 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),Z6704,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,Z7350,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,Z7494,(R u1 Z39 1)⟩,⟨Z896,(R Z5090 u86 86),Z896,Z896⟩,⟨Z1849,Z5964,Z1849,Z1849⟩,⟨(R u120 Z2867 120),Z6849,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z247,(R Z4330 u86 86),Z7612,Z247⟩,⟨Z1321,(R (R Z5224 u87 87) u96 96),Z1321,Z1321⟩,⟨(R u120 Z2073 120),Z6272,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7015 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4594 u42 42) u106 106),Z7774,Z512⟩,⟨Z1424,(R Z5384 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2331 45),Z6536,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R Z7191 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z612 u80 80),(R Z4966 u87 87),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5567 u42 42) u87 87) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2531 49),Z6744,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3741,(R Z7404 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4148 u96 96),Z7523,(R u65 Z71 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z5115,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1867,Z6008,Z1867,Z1867⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6871,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4384 u87 87),(R Z7696 u64 64),(R u39 Z315 39)⟩,⟨Z1349,(R Z5262 u96 96),Z1349,Z1349⟩,⟨Z2217,(R Z6336 u80 80),Z2217,Z2217⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7080 u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4668 u42 42) u106 106),Z7797,Z546⟩,⟨(R u29 Z1468 29),(R Z5433 u86 86),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,Z6584,Z2435,Z2435⟩,⟨Z3540,Z7242,Z3540,Z3540⟩⟩,⟨⟨Z685,Z4989,Z685,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5623,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6773,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3800,(R Z7436 u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4211 u96 96),Z7543,(R u65 Z118 65)⟩,⟨(R Z1011 u24 24),(R Z5142 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1951,Z6080,Z1951,Z1951⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6936 u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4470 u96 96),Z7721,(R (R u72 Z401 72) u80 80)⟩,⟨Z1376,(R (R (R (R Z5320 u42 42) u84 84) u86 86) u106 106),Z1376,Z1376⟩,⟨(R u60 Z2250 60),Z6376,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3352,Z7099,Z3352,Z3352⟩⟩,⟨⟨Z566,Z4915,Z7824,Z566⟩,⟨(R u93 Z1491 93),(R Z5464 u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2483 u80 80),Z6648,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3614,(R Z7296 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R Z748 u47 47),Z5023,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1800,(R (R Z5687 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z6795,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3877,(R Z7455 u80 80),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R Z7477 u80 80),(R u65 Z26 65)⟩,⟨(R Z803 u8 8),(R (R Z5074 u84 84) u87 87),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1831,Z5777,Z1831,Z1831⟩,⟨(R u120 Z2762 120),Z6833,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4275 u84 84),Z7583,(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),(R Z5199 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z6192,Z2030,Z2030⟩,⟨(R u60 Z3054 60),Z6986,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z488,(R Z4534 u96 96),Z7751,Z488⟩,⟨Z1412,(R (R Z5363 u84 84) u96 96),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,Z7155,Z3456,Z3456⟩⟩,⟨⟨Z590,(R (R (R Z4945 u42 42) u84 84) u106 106),Z590,Z590⟩,⟨(R u93 Z1533 93),(R Z5526 u87 87),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),Z6715,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3684,Z7372,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,Z7498,(R u1 Z43 1)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R (R Z5095 u42 42) u86 86) u106 106),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1853,Z5976,Z1853,Z1853⟩,⟨(R u120 Z2872 120),(R Z6855 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4342 u42 42) u86 86) u106 106),Z7620,(R Z269 u8 8)⟩,⟨Z1328,(R Z5230 u87 87),Z1328,Z1328⟩,⟨(R Z2107 u42 42),(R Z6300 u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3158,(R Z7030 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z519,Z4599,Z7779,Z519⟩,⟨(R u60 Z1428 60),(R (R (R Z5398 u42 42) u84 84) u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2338 45),Z6541,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3500,(R Z7197 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z616 u80 80),(R Z4970 u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1627 u24 24),(R Z5587 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2551 113),Z6751,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3760,(R Z7409 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4162 u42 42) u106 106),Z7531,(R u1 Z90 1)⟩,⟨(R Z988 u87 87),(R (R Z5120 u42 42) u106 106),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1871,Z6024,Z1871,Z1871⟩,⟨(R u49 Z2895 49),Z6876,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4400 u87 87),Z7705,(R u72 Z328 72)⟩,⟨Z1355,(R (R Z5278 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2225,(R Z6344 u80 80),Z2225,Z2225⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z7085,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z551,Z4688,(R Z7802 u64 64),Z551⟩,⟨(R u29 Z1473 29),(R Z5438 u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u47 47),(R Z6600 u64 64),(R Z2457 u47 47),(R Z2457 u47 47)⟩,⟨Z3563,Z7249,Z3563,Z3563⟩⟩,⟨⟨Z692,(R (R Z4995 u42 42) u106 106),Z692,Z692⟩,⟨Z1735,(R Z5654 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R Z6779 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3823,(R Z7442 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4225 u42 42) u106 106),Z7548,(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R Z5150 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1963,(R Z6100 u64 64),Z1963,Z1963⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6941 u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4488 u42 42) u106 106),Z7730,(R u1 Z415 1)⟩,⟨Z1383,(R (R Z5330 u84 84) u87 87),Z1383,Z1383⟩,⟨(R u60 Z2262 60),Z6388,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3372,(R Z7106 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z570,(R Z4922 u86 86),Z7833,Z570⟩,⟨(R u93 Z1495 93),(R Z5475 u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2487 u80 80),Z6660,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3618,(R Z7301 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5037 u42 42) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1814 u103 103),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2651 u56 56),Z6801,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3881,(R (R Z7460 u64 64) u80 80),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R Z7465 u80 80),(R u1 Z11 1)⟩,⟨Z780,(R Z5057 u84 84),Z780,Z780⟩,⟨Z1820,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1820,Z1820⟩,⟨(R u113 Z2714 113),Z6809,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z161,Z4232,Z7553,Z161⟩,⟨(R Z1116 u24 24),(R (R Z5172 u42 42) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1974,Z6136,Z1974,Z1974⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6950,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4506,Z7735,(R u65 Z440 65)⟩,⟨Z1394,(R Z5340 u84 84),Z1394,Z1394⟩,⟨Z2286,Z6412,Z2286,Z2286⟩,⟨Z3408,Z7138,Z3408,Z3408⟩⟩,⟨⟨Z575,Z4928,(R Z7842 u64 64),Z575⟩,⟨(R u29 Z1501 29),(R Z5497 u86 86),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3635,Z7311,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,(R (R Z7485 u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5079 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1836,Z5805,Z1836,Z1836⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6839,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4289 u84 84),Z7603,(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R Z5211 u86 86) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6216,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u60 Z3062 60),(R Z7000 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z502,(R (R Z4563 u42 42) u106 106),Z7761,Z502⟩,⟨(R u60 Z1417 60),(R (R Z5371 u84 84) u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2319 109),Z6516,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R Z7166 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z599,(R Z4954 u86 86),Z599,Z599⟩,⟨(R u29 Z1555 29),(R (R Z5537 u87 87) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z6725,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3704,Z7390,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4130 u86 86),Z7516,(R u65 Z64 65)⟩,⟨Z936,(R Z5103 u87 87),Z936,Z936⟩,⟨Z1858,Z5992,Z1858,Z1858⟩,⟨(R u120 Z2877 120),Z6861,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4362 u86 86),Z7628,(R u72 Z284 72)⟩,⟨Z1336,Z5242,Z1336,Z1336⟩,⟨Z2197,(R Z6316 u80 80),Z2197,Z2197⟩,⟨Z3205,(R Z7068 u80 80),Z3205,Z3205⟩⟩,⟨⟨Z536,(R (R Z4651 u42 42) u106 106),Z7785,Z536⟩,⟨(R u60 Z1433 60),(R (R (R Z5420 u86 86) u87 87) u96 96),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2363 109),Z6560,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3512,Z7207,Z3512,Z3512⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4979,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5599 u96 96),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z6757,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3767,(R Z7417 u80 80),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4168,Z7536,(R u1 Z101 1)⟩,⟨Z998,Z5129,Z998,Z998⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨(R u113 Z2928 113),Z6887,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4426 u96 96),(R Z7711 u64 64),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1360,(R (R Z5296 u42 42) u106 106),Z1360,Z1360⟩,⟨Z2239,Z6352,Z2239,Z2239⟩,⟨Z3323,Z7090,Z3323,Z3323⟩⟩,⟨⟨Z559,(R Z4907 u87 87),Z7810,Z559⟩,⟨(R u93 Z1484 93),(R Z5449 u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,Z6620,Z2467,Z2467⟩,⟨Z3575,Z7259,Z3575,Z3575⟩⟩,⟨⟨(R Z719 u80 80),(R Z5007 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1760 u106 106),Z5663,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2604 113),(R Z6785 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3864,(R Z7447 u80 80),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4054,(R Z7470 u80 80),(R u65 Z19 65)⟩,⟨Z787,Z5063,Z787,Z787⟩,⟨Z1824,(R Z5741 u96 96),Z1824,Z1824⟩,⟨Z2744,Z6813,Z2744,Z2744⟩⟩,⟨⟨Z165,Z4248,Z7559,Z165⟩,⟨Z1165,Z5181,Z1165,Z1165⟩,⟨(R u39 Z1983 39),Z6156,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u63 Z3018 63),(R Z6958 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z459,(R Z4518 u96 96),Z7742,Z459⟩,⟨Z1403,(R Z5346 u84 84),Z1403,Z1403⟩,⟨(R Z2293 u124 124),Z6426,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3424,Z7145,Z3424,Z3424⟩⟩,⟨⟨Z579,Z4935,(R Z7848 u64 64),Z579⟩,⟨(R u29 Z1505 29),(R (R (R Z5514 u42 42) u87 87) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6692,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,Z7326,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4094 u42 42) u106 106),Z7490,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5086 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1846,Z5855,Z1846,Z1846⟩,⟨(R u39 Z2806 39),Z6845,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4322 u86 86),Z7608,(R u65 Z227 65)⟩,⟨Z1310,(R Z5217 u86 86),Z1310,Z1310⟩,⟨(R u120 Z2070 120),(R Z6234 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3072 60),Z7010,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4568,Z7770,(R Z509 u106 106)⟩,⟨Z1421,(R Z5377 u84 84),Z1421,Z1421⟩,⟨(R u109 Z2325 109),(R Z6532 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3470,Z7180,Z3470,Z3470⟩⟩,⟨⟨Z606,(R Z4960 u86 86),Z606,Z606⟩,⟨(R u29 Z1565 29),(R (R (R Z5552 u42 42) u87 87) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6735,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3733,(R Z7400 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,Z7520,(R u65 Z68 65)⟩,⟨Z960,(R Z5109 u87 87),Z960,Z960⟩,⟨Z1864,Z6000,Z1864,Z1864⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6868 u64 64),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4378 u87 87) u96 96),Z7691,(R Z298 u86 86)⟩,⟨Z1345,Z5256,Z1345,Z1345⟩,⟨Z2209,(R Z6324 u80 80),Z2209,Z2209⟩,⟨Z3209,(R Z7076 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z543,(R (R Z4656 u42 42) u106 106),(R Z7793 u64 64),Z543⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5426 u86 86) u87 87),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2412 109),Z6572,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,Z7220,Z3531,Z3531⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4984 u42 42) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5608,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6768,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3793,(R (R Z7422 u64 64) u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4202,Z7540,(R u65 Z115 65)⟩,⟨Z1005,Z5136,Z1005,Z1005⟩,⟨Z1943,Z6072,Z1943,Z1943⟩,⟨(R u60 Z2959 60),(R Z6902 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u72 Z392 72),Z4446,Z7718,(R u72 Z392 72)⟩,⟨Z1369,(R (R (R Z5316 u84 84) u86 86) u96 96),Z1369,Z1369⟩,⟨Z2247,Z6368,Z2247,Z2247⟩,⟨Z3337,(R Z7094 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z563,Z4911,(R Z7817 u64 64),Z563⟩,⟨(R u93 Z1488 93),(R (R Z5458 u86 86) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2475,Z6636,Z2475,Z2475⟩,⟨Z3595,Z7272,Z3595,Z3595⟩⟩,⟨⟨Z724,Z5015,Z724,Z724⟩,⟨Z1765,Z5674,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R Z6791 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3874,(R (R Z7452 u64 64) u80 80),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4063 u86 86),(R Z7474 u80 80),(R u65 Z23 65)⟩,⟨Z796,Z5068,Z796,Z796⟩,⟨Z1828,(R (R Z5768 u42 42) u106 106),Z1828,Z1828⟩,⟨Z2754,Z6829,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4270 u84 84) u96 96),Z7580,(R u72 Z174 72)⟩,⟨(R Z1172 u24 24),(R Z5196 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1996 39),Z6180,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z3049 u124 124),(R Z6970 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4528 u42 42) u96 96) u106 106),(R Z7747 u64 64),(R Z481 u42 42)⟩,⟨Z1409,(R Z5354 u84 84),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6440,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3451,(R Z7151 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z583,(R (R Z4941 u84 84) u96 96),Z583,Z583⟩,⟨(R u29 Z1509 29),(R (R Z5521 u87 87) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),(R Z6708 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,Z7354,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,Z7495,(R u1 Z40 1)⟩,⟨Z900,(R (R Z5091 u86 86) u96 96),Z900,Z900⟩,⟨Z1850,Z5968,Z1850,Z1850⟩,⟨(R u120 Z2868 120),Z6850,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z256,(R Z4332 u86 86),(R Z7617 u64 64),Z256⟩,⟨Z1322,(R Z5226 u87 87),Z1322,Z1322⟩,⟨(R u72 Z2074 72),Z6280,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7017,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z513,(R (R Z4595 u42 42) u106 106),(R Z7775 u64 64),Z513⟩,⟨Z1425,(R Z5385 u84 84),Z1425,Z1425⟩,⟨(R u45 Z2332 45),Z6537,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3491,(R Z7194 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z613 u80 80),(R Z4967 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5570 u42 42) u87 87) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2532 49),(R Z6747 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3756,(R Z7405 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z87,Z4150,Z7524,Z87⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5116 u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1868,Z6012,Z1868,Z1868⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6872,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z317,(R Z4386 u87 87),Z7697,Z317⟩,⟨Z1351,(R Z5263 u96 96),Z1351,Z1351⟩,⟨Z2220,(R Z6340 u80 80),Z2220,Z2220⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7081 u64 64) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,Z4674,Z7798,Z547⟩,⟨(R u29 Z1469 29),(R Z5434 u86 86),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2450,Z6588,Z2450,Z2450⟩,⟨Z3542,Z7245,Z3542,Z3542⟩⟩,⟨⟨Z686,(R Z4991 u96 96),Z686,Z686⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5632 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6774,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3810,(R Z7437 u80 80),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4212 u96 96),Z7544,(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),(R Z5143 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1960,Z6084,Z1960,Z1960⟩,⟨(R Z2994 u124 124),(R Z6937 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z406,Z4474,(R Z7722 u64 64),Z406⟩,⟨Z1377,(R (R Z5321 u84 84) u86 86),Z1377,Z1377⟩,⟨(R u60 Z2252 60),Z6378,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3355,Z7101,Z3355,Z3355⟩⟩,⟨⟨Z567,Z4916,Z7825,Z567⟩,⟨(R u93 Z1492 93),(R (R (R Z5466 u42 42) u86 86) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2484 u80 80),(R Z6652 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3615,(R Z7298 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z750 u47 47),Z5024,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1801,(R (R Z5688 u42 42) u106 106),Z1801,Z1801⟩,⟨Z2626,Z6798,Z2626,Z2626⟩,⟨Z3878,(R Z7456 u80 80),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R (R Z7478 u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z830,(R Z5075 u84 84),Z830,Z830⟩,⟨Z1832,(R (R Z5796 u42 42) u106 106),Z1832,Z1832⟩,⟨(R u120 Z2771 120),Z6834,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z182,(R Z4276 u84 84),Z7584,Z182⟩,⟨(R u29 Z1267 29),(R (R (R Z5201 u42 42) u84 84) u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2031 39),Z6200,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u60 Z3055 60),Z6987,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z491,(R Z4536 u96 96),(R Z7753 u64 64),Z491⟩,⟨Z1413,(R (R Z5364 u84 84) u96 96),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6500,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,Z7158,Z3458,Z3458⟩⟩,⟨⟨Z591,(R Z4946 u84 84),Z591,Z591⟩,⟨(R u93 Z1536 93),(R Z5527 u87 87),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),(R Z6716 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3688,Z7374,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,(R Z7500 u64 64),(R u1 Z44 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z5096 u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1854,Z5978,Z1854,Z1854⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6856,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4343 u42 42) u86 86) u106 106),(R Z7622 u64 64),(R Z270 u8 8)⟩,⟨Z1329,(R Z5233 u87 87),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R Z6308 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7033 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4600,Z7780,Z522⟩,⟨(R u60 Z1429 60),(R (R (R Z5401 u42 42) u84 84) u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2339 45),Z6544,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3503,(R Z7200 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4972 u42 42) u87 87) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5591 u42 42) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),Z6753,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3762,(R (R Z7410 u64 64) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4163 u42 42) u106 106),Z7532,(R u1 Z91 1)⟩,⟨Z991,Z5121,Z991,Z991⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6028 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2907 49),(R Z6877 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4402 u87 87),Z7706,(R u72 Z331 72)⟩,⟨Z1356,Z5279,Z1356,Z1356⟩,⟨Z2235,(R (R Z6345 u64 64) u80 80),Z2235,Z2235⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩,⟨⟨Z555,Z4702,Z7803,Z555⟩,⟨(R u29 Z1474 29),(R Z5441 u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2458 u47 47) u64 64),Z6604,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨Z3564,Z7250,Z3564,Z3564⟩⟩,⟨⟨Z694,Z4997,Z694,Z694⟩,⟨(R Z1736 u42 42),(R (R (R Z5656 u42 42) u96 96) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2590 49),(R Z6780 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3830,(R (R Z7443 u64 64) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4226 u42 42) u106 106),Z7549,(R u65 Z129 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5152,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1969,(R Z6112 u80 80),Z1969,Z1969⟩,⟨Z2999,(R Z6942 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z420 1),Z4490,(R Z7731 u64 64),(R u1 Z420 1)⟩,⟨Z1384,(R (R Z5331 u84 84) u87 87),Z1384,Z1384⟩,⟨(R Z2264 u42 42),Z6392,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3373,Z7122,Z3373,Z3373⟩⟩,⟨⟨Z571,(R Z4923 u87 87),Z7835,Z571⟩,⟨(R u93 Z1497 93),(R (R (R Z5488 u42 42) u86 86) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),Z6664,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3619,(R Z7302 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5040 u42 42) u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1815,(R (R (R Z5718 u42 42) u96 96) u106 106),Z1815,Z1815⟩,⟨(R u120 Z2660 120),Z6802,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3882,(R Z7461 u80 80),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3915 u86 86),(R Z7466 u80 80),(R u1 Z12 1)⟩,⟨Z781,(R Z5058 u86 86),Z781,Z781⟩,⟨Z1821,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2720 113),Z6810,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z162 u8 8),Z4234,Z7554,(R Z162 u8 8)⟩,⟨(R Z1117 u24 24),(R (R Z5173 u42 42) u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1975,Z6140,Z1975,Z1975⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6951,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4507,Z7738,(R u65 Z441 65)⟩,⟨Z1395,(R (R Z5341 u84 84) u96 96),Z1395,Z1395⟩,⟨(R (R Z2289 u106 106) u124 124),Z6416,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3413,Z7139,Z3413,Z3413⟩⟩,⟨⟨Z576,(R (R Z4930 u42 42) u106 106),Z7844,Z576⟩,⟨(R u29 Z1502 29),(R Z5509 u87 87),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3637,Z7312,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4086,(R Z7486 u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5081 u42 42) u84 84) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R (R Z5838 u42 42) u106 106),Z1837,Z1837⟩,⟨(R u63 Z2802 63),Z6840,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4294 u84 84),(R Z7604 u64 64),(R u1 Z206 1)⟩,⟨Z1304,(R Z5213 u86 86),Z1304,Z1304⟩,⟨Z2067,Z6222,Z2067,Z2067⟩,⟨(R u60 Z3066 60),Z7001,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z506,(R (R Z4564 u42 42) u106 106),(R Z7767 u64 64),Z506⟩,⟨Z1418,(R Z5373 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2320 109),Z6520,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,(R Z7169 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z600,(R (R Z4955 u86 86) u96 96),Z600,Z600⟩,⟨(R u29 Z1556 29),(R (R Z5540 u87 87) u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),Z6729,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3719,Z7392,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4134 u87 87),Z7517,(R u65 Z65 65)⟩,⟨Z941,(R (R Z5104 u87 87) u96 96),Z941,Z941⟩,⟨Z1859,Z5994,Z1859,Z1859⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6862 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4370 u87 87),(R Z7629 u64 64),(R u72 Z286 72)⟩,⟨Z1342,(R Z5247 u96 96),Z1342,Z1342⟩,⟨Z2198,(R Z6318 u80 80),Z2198,Z2198⟩,⟨Z3206,(R Z7069 u80 80),Z3206,Z3206⟩⟩,⟨⟨Z539,(R (R Z4652 u42 42) u106 106),(R Z7786 u64 64),Z539⟩,⟨Z1442,(R (R Z5422 u86 86) u87 87),Z1442,Z1442⟩,⟨(R u109 Z2364 109),Z6564,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3527,Z7208,Z3527,Z3527⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4980 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6758,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3771,(R Z7418 u80 80),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4170,Z7537,(R u1 Z102 1)⟩,⟨Z999,(R (R Z5131 u42 42) u106 106),Z999,Z999⟩,⟨Z1936,Z6060,Z1936,Z1936⟩,⟨(R u113 Z2933 113),Z6893,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4442 u42 42) u106 106),Z7712,(R u72 Z386 72)⟩,⟨Z1362,Z5301,Z1362,Z1362⟩,⟨Z2240,Z6360,Z2240,Z2240⟩,⟨Z3325,Z7091,Z3325,Z3325⟩⟩,⟨⟨Z560,Z4908,(R Z7811 u64 64),Z560⟩,⟨(R u93 Z1485 93),(R Z5452 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2469,Z6624,Z2469,Z2469⟩,⟨Z3589,Z7266,Z3589,Z3589⟩⟩,⟨⟨(R Z720 u80 80),(R Z5010 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1761,(R (R Z5665 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R Z6786 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3866,(R Z7448 u80 80),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R Z7471 u80 80),(R u65 Z20 65)⟩,⟨Z789,Z5064,Z789,Z789⟩,⟨Z1825,(R (R Z5754 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2751,Z6814,Z2751,Z2751⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z4257 u84 84) u87 87),(R Z7560 u64 64),(R Z166 u8 8)⟩,⟨Z1167,(R (R Z5193 u84 84) u86 86),Z1167,Z1167⟩,⟨(R u39 Z1984 39),Z6160,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6961,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z460,(R Z4520 u96 96),Z7743,Z460⟩,⟨Z1406,(R Z5347 u84 84),Z1406,Z1406⟩,⟨(R (R Z2294 u106 106) u124 124),Z6428,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3427,Z7146,Z3427,Z3427⟩⟩,⟨⟨Z580,(R (R Z4938 u84 84) u87 87),(R Z7850 u64 64),Z580⟩,⟨(R u29 Z1506 29),(R Z5515 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z6696,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,Z7345,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4095 u42 42) u106 106),Z7492,(R u1 Z37 1)⟩,⟨Z883,(R (R Z5088 u86 86) u87 87),Z883,Z883⟩,⟨Z1847,Z5956,Z1847,Z1847⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6847 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4326 u86 86) u96 96),Z7609,(R u65 Z232 65)⟩,⟨Z1315,(R Z5220 u86 86),Z1315,Z1315⟩,⟨(R u72 Z2071 72),(R Z6236 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7012,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4584,Z7771,(R Z510 u106 106)⟩,⟨(R u60 Z1422 60),(R Z5380 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2328 109),Z6533,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3472,Z7182,Z3472,Z3472⟩⟩,⟨⟨Z607,(R Z4961 u86 86),Z607,Z607⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5557 u87 87),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2529 49),Z6742,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3735,(R Z7402 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4145 u96 96),(R Z7521 u64 64),(R u65 Z69 65)⟩,⟨Z962,(R Z5110 u87 87),Z962,Z962⟩,⟨Z1865,Z6004,Z1865,Z1865⟩,⟨(R u120 Z2883 120),Z6869,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z300,(R (R Z4379 u87 87) u96 96),Z7692,Z300⟩,⟨Z1347,(R Z5259 u96 96),Z1347,Z1347⟩,⟨(R Z2210 u47 47),(R Z6328 u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7077 u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z544,(R (R Z4666 u42 42) u106 106),(R Z7795 u64 64),Z544⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R Z5429 u86 86) u87 87),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2421 109),Z6576,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3536,Z7240,Z3536,Z3536⟩⟩,⟨⟨Z671,Z4985,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5610 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6770,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3794,(R Z7434 u80 80),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4206,Z7541,(R u65 Z116 65)⟩,⟨Z1009,(R Z5139 u96 96),Z1009,Z1009⟩,⟨Z1945,Z6074,Z1945,Z1945⟩,⟨Z2979,Z6915,Z2979,Z2979⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4448,Z7719,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1370,(R (R Z5317 u84 84) u86 86),Z1370,Z1370⟩,⟨(R u60 Z2248 60),Z6369,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3339,Z7096,Z3339,Z3339⟩⟩,⟨⟨Z564,Z4912,Z7820,Z564⟩,⟨(R u93 Z1489 93),(R (R Z5459 u86 86) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2478,Z6640,Z2478,Z2478⟩,⟨Z3596,Z7285,Z3596,Z3596⟩⟩,⟨⟨Z729,Z5016,Z729,Z729⟩,⟨(R u39 Z1770 39),Z5675,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2615 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3875,(R Z7453 u80 80),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4065 u87 87),(R Z7475 u80 80),(R u65 Z24 65)⟩,⟨(R Z799 u8 8),Z5071,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1829,(R (R Z5769 u42 42) u106 106),Z1829,Z1829⟩,⟨(R Z2755 u56 56),Z6831,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z176,(R (R Z4272 u84 84) u96 96),Z7581,Z176⟩,⟨Z1174,(R (R Z5197 u84 84) u96 96),Z1174,Z1174⟩,⟨(R (R u39 Z2001 39) u47 47),Z6184,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6982,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4530 u96 96),Z7748,(R Z483 u42 42)⟩,⟨Z1410,(R Z5357 u84 84),Z1410,Z1410⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6444,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3452,Z7152,Z3452,Z3452⟩⟩,⟨⟨Z584,(R Z4942 u84 84),Z584,Z584⟩,⟨(R u29 Z1510 29),(R Z5523 u87 87),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),(R Z6712 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,Z7360,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4102,Z7496,(R u1 Z41 1)⟩,⟨Z906,(R Z5092 u86 86),Z906,Z906⟩,⟨Z1851,(R Z5972 u80 80),Z1851,Z1851⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6851,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z266,(R Z4334 u86 86),Z7618,Z266⟩,⟨Z1323,(R (R (R Z5228 u42 42) u87 87) u106 106),Z1323,Z1323⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z6292 u64 64),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7025,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z517,(R (R Z4596 u42 42) u106 106),Z7776,Z517⟩,⟨(R u60 Z1426 60),(R Z5388 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),Z6538,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,(R Z7195 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4968 u87 87) u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5572 u87 87),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),(R Z6749 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3758,(R Z7406 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,Z4152,Z7525,Z88⟩,⟨(R (R Z985 u84 84) u87 87),Z5117,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1869,Z6016,Z1869,Z1869⟩,⟨(R u120 Z2887 120),(R Z6873 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4395 u42 42) u87 87) u106 106),Z7701,(R u39 Z320 39)⟩,⟨Z1353,(R Z5266 u96 96),Z1353,Z1353⟩,⟨Z2223,(R Z6341 u80 80),Z2223,Z2223⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7082,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z548,Z4686,Z7800,Z548⟩,⟨(R u29 Z1470 29),(R (R (R Z5436 u42 42) u86 86) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2453,Z6592,Z2453,Z2453⟩,⟨Z3543,Z7246,Z3543,Z3543⟩⟩,⟨⟨Z688,Z4992,Z688,Z688⟩,⟨Z1712,Z5638,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6775,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3813,(R Z7438 u80 80),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4216,(R Z7545 u64 64),(R u65 Z126 65)⟩,⟨(R Z1015 u24 24),(R Z5146 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1961,Z6088,Z1961,Z1961⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6938 u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4486 u42 42) u106 106),Z7725,(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5322 u84 84) u86 86),Z1380,Z1380⟩,⟨(R u60 Z2259 60),Z6380,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3357,Z7102,Z3357,Z3357⟩⟩,⟨⟨Z568,Z4919,Z7830,Z568⟩,⟨(R u93 Z1493 93),(R Z5471 u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2485 u80 80),Z6653,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3616,(R Z7299 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z767,Z5027,Z767,Z767⟩,⟨(R Z1812 u103 103),Z5693,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z6799,Z2628,Z2628⟩,⟨Z3879,(R Z7457 u80 80),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4077 u96 96),(R Z7479 u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5076 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R (R Z5797 u42 42) u106 106),Z1833,Z1833⟩,⟨(R u120 Z2774 120),Z6835,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4280 u84 84),(R Z7587 u64 64),(R u72 Z185 72)⟩,⟨Z1278,(R Z5203 u84 84),Z1278,Z1278⟩,⟨(R u39 Z2032 39),Z6204,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z3056 60),Z6990,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z496,(R Z4546 u96 96),Z7756,Z496⟩,⟨Z1414,(R (R (R (R Z5366 u42 42) u84 84) u96 96) u106 106),Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z6504,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3460,Z7160,Z3460,Z3460⟩⟩,⟨⟨Z593,(R Z4947 u84 84),Z593,Z593⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5533 u87 87) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2521 113),Z6720,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3690,Z7380,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,Z7513,(R u1 Z45 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z5097 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1855,Z5980,Z1855,Z1855⟩,⟨(R u120 Z2874 120),Z6857,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u72 Z275 72),(R (R (R Z4344 u42 42) u86 86) u106 106),Z7623,(R u72 Z275 72)⟩,⟨Z1330,(R Z5236 u96 96),Z1330,Z1330⟩,⟨(R Z2133 u106 106),(R Z6310 u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7039,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4602,(R Z7781 u64 64),Z531⟩,⟨Z1430,(R Z5403 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2357 109),Z6548,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3505,(R (R Z7201 u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4973 u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1629 u64 64),Z5592,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2553 113),Z6754,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3763,(R Z7412 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4164 u42 42) u106 106),Z7533,(R u1 Z92 1)⟩,⟨Z992,Z5122,Z992,Z992⟩,⟨(R u109 Z1905 109),Z6032,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2908 49),(R Z6880 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4414 u87 87),Z7707,(R (R Z352 u87 87) u103 103)⟩,⟨Z1357,Z5283,Z1357,Z1357⟩,⟨Z2236,(R (R Z6346 u64 64) u80 80),Z2236,Z2236⟩,⟨Z3318,Z7087,Z3318,Z3318⟩⟩,⟨⟨Z556,Z4904,Z7806,Z556⟩,⟨(R u29 Z1475 29),(R (R Z5443 u86 86) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6608,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3566,Z7251,Z3566,Z3566⟩⟩,⟨⟨Z695,(R Z5003 u96 96),Z695,Z695⟩,⟨Z1750,(R Z5657 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2591 49),(R Z6782 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3854,(R Z7444 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4227 u42 42) u106 106),Z7550,(R u65 Z130 65)⟩,⟨Z1101,(R (R Z5158 u42 42) u106 106),Z1101,Z1101⟩,⟨Z1971,Z6120,Z1971,Z1971⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6944 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4491,(R Z7732 u64 64),(R u1 Z421 1)⟩,⟨Z1385,(R (R Z5334 u84 84) u87 87),Z1385,Z1385⟩,⟨Z2273,Z6396,Z2273,Z2273⟩,⟨Z3375,Z7129,Z3375,Z3375⟩⟩,⟨⟨Z572,Z4924,Z7838,Z572⟩,⟨(R u93 Z1498 93),(R (R (R Z5489 u42 42) u86 86) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2498 49),Z6668,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3620,(R Z7305 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z774 u80 80),Z5042,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1817 u103 103),(R Z5719 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6803,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3883,(R Z7462 u80 80),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31695 ok31695)
