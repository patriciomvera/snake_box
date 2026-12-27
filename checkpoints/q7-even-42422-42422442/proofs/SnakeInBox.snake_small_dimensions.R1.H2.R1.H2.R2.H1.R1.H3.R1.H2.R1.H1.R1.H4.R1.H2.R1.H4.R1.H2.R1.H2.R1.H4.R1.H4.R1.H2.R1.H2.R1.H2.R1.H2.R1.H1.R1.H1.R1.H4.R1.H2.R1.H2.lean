import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s35135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 57349) (lf 57349)) (node (lf 221203) (lf 1008911880586788928) (lf 221203) (lf 221203)) (node (lf 31339772813353) (lf 8264952085320225423400) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765570287955020955674) (lf 127552476479496) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 13356032135) (lf 3473729) (lf 13356032135) (lf 13356032135)) (node (lf 100617059377319) (lf 98965710602256) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094009373) (lf 9298122879135705120814) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 6789140487533087719438) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11068532865973856010252) (lf 7896071238244798824472) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12027736550504451858498) (lf 1130537656016338952) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1941733) (lf 108864805060676) (lf 1941733) (lf 1941733))) (node (node (lf 47830433718291) (lf 900809546275553310) (lf 47830433718291) (lf 47830433718291)) (node (lf 64325255864341) (lf 117658213859356) (lf 64325255864341) (lf 64325255864341)) (node (lf 15973531790) (lf 1044925283906158628) (lf 15973531790) (lf 15973531790)) (node (lf 1112522164304265398) (lf 9076770951952484466724) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 990895282651873420) (lf 15033172035) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543145) (lf 6715398563727063498796) (lf 4362543145) (lf 4362543145)) (node (lf 15101304989) (lf 8560117987306438590472) (lf 15101304989) (lf 15101304989))) (node (node (lf 92919001325701) (lf 3260747) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999399) (lf 123154966773776) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592303) (lf 138550545711156) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 7231862348601457147924) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594819598) (lf 6715326497336932417564) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 40136939708425) (lf 1130504671472320532) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 15972810832) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171548823) (lf 819747502097350696) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025317) (lf 7379472335485979164702) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1130512370469748792) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 9076770962947600744504) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 7379382255796850196496) (lf 417827) (lf 417827)) (node (lf 864792845495992472) (lf 7896071249239915102252) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826975) (lf 101164465455116) (lf 1826975) (lf 1826975))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335497) (lf 86871619387416) (lf 101716168335497) (lf 101716168335497)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 9076536757075279380502) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422740499) (lf 10200834072) (lf 3422740499) (lf 3422740499)) (node (lf 12953444521) (lf 6641602571436743295004) (lf 12953444521) (lf 12953444521)) (node (lf 57730333745161) (lf 12348489755) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443662547) (lf 17181818990) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 1008913530458210348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424767508519) (lf 9297969747952281223198) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 1130531063107223622) (lf 119311441649815) (lf 119311441649815)) (lf 210014640652350))) (node (node (node (lf 4764803079) (lf 3391797) (lf 4764803079) (lf 4764803079)) (node (lf 125906229469349) (lf 9297870661063897497616) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564843) (lf 8264952088618760306734) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 8560027917512914272268) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3228009) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 7084333434206809341976) (lf 11745468587) (lf 11745468587)) (node (lf 614467) (lf 138552827412566) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 11140726822) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321931657363) (lf 10940022812) (lf 86321931657363) (lf 86321931657363)) (node (lf 7717953587) (lf 7896017197248293535772) (lf 7717953587) (lf 7717953587)) (node (lf 1044953874296258696) (lf 16846258284) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135041812513980596) (lf 9002839860469435924516) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462613) (lf 963869287243235380) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505339063) (lf 8265105202209998159902) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287234073) (lf 1130537662861443182) (lf 53332287234073) (lf 53332287234073)) (lf 3326211)))) (node (node (node (node (lf 286727) (lf 3277077) (lf 286727) (lf 286727)) (node (lf 1269907) (lf 13423108168) (lf 1269907) (lf 1269907)) (node (lf 35737953558553) (lf 8264961092519480180776) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 135249057988616) (lf 1810587) (lf 1810587))) (node (node (lf 40133852274697) (lf 3178821) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875364007) (lf 7379517363785671557136) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559213) (lf 7896026217641687826484) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 8560027918612425900046) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 12684992677) (lf 7896107267041817853976) (lf 12684992677) (lf 12684992677)) (node (lf 14430052551) (lf 1130494775330652172) (lf 14430052551) (lf 14430052551)) (node (lf 1941677) (lf 134153572876356) (lf 1941677) (lf 1941677))) (node (node (lf 47832447000599) (lf 10940039198) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 9298122869240100470812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 184724396580936) (lf 1130537657895387172) (lf 184724396580936) (lf 184724396580936)) (node (lf 7986913369) (lf 1153049058962374692) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399830) (lf 16913031292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719541) (lf 8264925065921484406828) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 7969876220142187741192) (lf 1826911) (lf 1826911))) (node (node (lf 110512261177481) (lf 3244369) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112224777) (lf 6198808653873847435288) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228309023) (lf 105565330604086) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 91269531746326) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 864780748316999696) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819226791) (lf 8264852999531353325596) (lf 12819226791) (lf 12819226791)) (node (lf 57730333745223) (lf 16845553686) (lf 57730333745223) (lf 57730333745223)) (node (lf 1958121) (lf 127557845188696) (lf 1958121) (lf 1958121))) (node (node (lf 100615985488019) (lf 963877533915988008) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702859460757) (lf 9297933719155262193694) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 1130533261190987832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436585663037500) (lf 8560181070686570725444) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 9297843639466133225488) (lf 1466531) (lf 1466531)) (node (lf 516157) (lf 8265042159511796252716) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 118756651761676) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 24740957888523) (lf 3473761) (lf 24740957888523) (lf 24740957888523)) (node (lf 15637749925) (lf 6641584554839210524696) (lf 15637749925) (lf 15637749925)) (node (lf 175926223028284) (lf 117660629778496) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 107763145932836) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 963853888912646168) (lf 14161191059) (lf 14161191059)) (node (lf 1433745) (lf 8264916049926136627228) (lf 1433745) (lf 1433745)) (node (lf 128106595147973) (lf 16845930564) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224480056519836713138) (lf 6789149506826970382372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945346069) (lf 864786796906020910) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633258007) (lf 8264961087021922041886) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 1130538759688732742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249050849))) (node (node (node (lf 2617434119) (lf 3424567) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113757855906) (lf 92368640737296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1466523) (lf 8264961095818015064110) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 91268994875406) (lf 1876131) (lf 1876131))) (node (node (lf 10537246853) (lf 3195245) (lf 10537246853) (lf 10537246853)) (node (lf 15772016811) (lf 9297942723055982067736) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 16845438984) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 134151559610406) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 963856087936163868) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 7379517370382741323804) (lf 12148170899) (lf 12148170899)) (node (lf 14832672909) (lf 16846323828) (lf 14832672909) (lf 14832672909)) (node (lf 974951) (lf 7969876235535350530084) (lf 974951) (lf 974951))) (node (node (lf 101715094446217) (lf 12215148598) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968418983) (lf 6715389554328785485864) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509721) (lf 76974940848136) (lf 123709622509721) (lf 123709622509721)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606868) (lf 963880284506996808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825655833) (lf 7896107275837910876200) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 7969732104954111623176) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 7379562399781945344016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685058205) (lf 8265006135112823734324) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 90169885884436) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911371) (lf 3473789) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739076749) (lf 123155503644696) (lf 130303739076749) (lf 130303739076749)) (node (lf 118210990497927) (lf 1130538755796418572) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960495) (lf 118760544075846) (lf 7449960495) (lf 7449960495))) (node (node (lf 84023517546408279848181778) (lf 963857187447791646) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702591025331) (lf 6715371534432717832222) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470512451469747699730) (lf 1130512369261789222) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986683961) (lf 8560118003799113007142) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 999886538786652302) (lf 1135030262339436640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719513) (lf 98967589650476) (lf 106115288719513) (lf 106115288719513)) (node (lf 778327) (lf 140746615816200) (lf 778327) (lf 778327))) (node (node (lf 7379454313395251101828) (lf 3424599) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920940896786378440712) (lf 6715317487938654404632) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 516127) (lf 109963377180726) (lf 516127) (lf 516127)) (node (lf 7449927751) (lf 135249997512726) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724190736521) (lf 711652308504789016) (lf 79724190736521) (lf 79724190736521)) (node (lf 96218744414351) (lf 6641584557038233780252) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729796874309) (lf 1130531059885998102) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105581) (lf 135254426697816) (lf 2105581) (lf 2105581))) (node (node (lf 118208171532423) (lf 783720904101576748) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1130512371275055172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224719085) (lf 140751984590928) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338053) (lf 6641530507245635469328) (lf 29140078338053) (lf 29140078338053)) (node (lf 417835) (lf 138550008840236) (lf 417835) (lf 417835)) (node (lf 1153045214564942040) (lf 134149814779916) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9887652990688889487364) (lf 3162467) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416524425) (lf 8264898033328603856920) (lf 12416524425) (lf 12416524425)) (node (lf 17248559295) (lf 9298122889031309770816) (lf 17248559295) (lf 17248559295)) (node (lf 7047274537) (lf 127554355527716) (lf 7047274537) (lf 7047274537))) (node (node (lf 1220629) (lf 734173611149213724) (lf 1220629) (lf 1220629)) (node (lf 1417361) (lf 95667980976156) (lf 1417361) (lf 1417361)) (node (lf 128106595147913) (lf 1269840) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389566517) (lf 8560036937906308562980) (lf 8389566517) (lf 8389566517))) (node (node (lf 31337759285257) (lf 1008901984982138926) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 8265006123018195828766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 138005084799056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304157438144))) (node (node (node (lf 10134560903) (lf 3440955) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 94567664025616) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 118756785979406) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 24741897609229) (lf 98966247473176) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953940559313576148996) (lf 1130494775062216712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788191944845590572) (lf 12348686392) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 702645114753925252) (lf 756694358199435294) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1482805) (lf 9297978754052024352796) (lf 1482805) (lf 1482805)) (node (lf 14765555852) (lf 2097179) (lf 14765555852) (lf 14765555852)) (node (lf 7986896983) (lf 8560181053094384680996) (lf 7986896983) (lf 7986896983))) (node (node (lf 828746454143238280) (lf 963870381587324982) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 9297933724652820332584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687640) (lf 7305586267904576503816) (lf 123159866687640) (lf 123159866687640)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 121506572181645) (lf 14362001475) (lf 121506572181645) (lf 121506572181645)) (node (lf 31339638497305) (lf 123156577386536) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 7305658325498614562824) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001325703) (lf 3260743) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174565) (lf 109960827043856) (lf 31338833174565) (lf 31338833174565)) (node (lf 16980091037) (lf 8265042163909842763828) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 134150351650836) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480967) (lf 3383707) (lf 10671480967) (lf 10671480967)) (node (lf 61026049777679) (lf 9298167903037351002136) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646665) (lf 16845537300) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 17181491270) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 1134993975838007326) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447589) (lf 8264898036627138740254) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 1130534359494672422) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7047159865) (lf 8560262118987189125158) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 6346364587667236257808) (lf 1335331) (lf 1335331)) (node (lf 101716973658265) (lf 100067101294636) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843423) (lf 81373255860236) (lf 1843423) (lf 1843423))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 128104447402149) (lf 8264843990133075312664) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819292335) (lf 123157516910646) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 7231862349700968775702) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724123619464) (lf 810731500307120152) (lf 79724123619464) (lf 79724123619464)) (node (lf 8781505959233624260750) (lf 92369446043676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259970569) (lf 16845668388) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986913395) (lf 17181769832) (lf 7986913395) (lf 7986913395))) (node (node (lf 7895918115861830975622) (lf 11544059948) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 7379508364282998194206) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 1130537660042870852) (lf 122610110881991) (lf 122610110881991)) (lf 9445872513900345131228))) (node (node (node (lf 1105927) (lf 3457327) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 6641539514444890226704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548459) (lf 7084360467899201519662) (lf 1548459) (lf 1548459)) (node (lf 140752589652184) (lf 6789140486433576091660) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 10537246859) (lf 3309923) (lf 10537246859) (lf 10537246859)) (node (lf 8560118005452542083208) (lf 7895981166252251250712) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 17248559289) (lf 138551887888456) (lf 17248559289) (lf 17248559289)) (node (lf 15638012073) (lf 17181212708) (lf 15638012073) (lf 15638012073))) (node (node (lf 29139004497941) (lf 810733698323603484) (lf 29139004497941) (lf 29139004497941)) (node (lf 864786797510852752) (lf 6715425576528734748700) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 128107668906121) (lf 16846094424) (lf 128107668906121) (lf 128107668906121)) (node (lf 138554908754148) (lf 7969822192339821985828) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10330428896601853558792) (lf 864790095440904244) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 9298059819944828796958) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 1130538760896692312) (lf 53332287348761) (lf 53332287348761)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 56628540203047) (lf 95667175669776) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 134149948997646) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3309935) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 100065759117336) (lf 59926403915789) (lf 59926403915789)) (node (lf 125907571875973) (lf 137997836746760) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941739) (lf 130854232637496) (lf 1941739) (lf 1941739))) (node (node (lf 810733705035423876) (lf 819744752982736926) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 64324987412517) (lf 8265006121918684200988) (lf 64324987412517) (lf 64324987412517)) (node (lf 14966907023) (lf 1130494776941264932) (lf 14966907023) (lf 14966907023)) (node (lf 135805189939383) (lf 8560262117887677497380) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972878684850667656) (lf 12886237248) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 6715425583125804515368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 107761266884616) (lf 778333) (lf 778333)) (lf 3244303))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 90117) (lf 90117)) (node (lf 221195) (lf 1008911876090257472) (lf 221195) (lf 221195)) (node (lf 31339772813337) (lf 9297969753449839362088) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 129751499767816) (lf 1827037) (lf 1827037))) (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 100616656707719) (lf 8264952072126085890064) (lf 100616656707719) (lf 100616656707719)) (node (lf 8389107757) (lf 9298167915131978907694) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 7231862345302922264590) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365067) (lf 3539321) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611234469) (lf 8265006119719660945432) (lf 11611234469) (lf 11611234469)) (node (lf 12027664485213765386246) (lf 1130538755527983112) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676909) (lf 13153992772) (lf 15906676909) (lf 15906676909))) (node (node (lf 17044108140551) (lf 900806791725080606) (lf 17044108140551) (lf 17044108140551)) (node (lf 64324987297813) (lf 123155772080156) (lf 64324987297813) (lf 64324987297813)) (node (lf 15973728398) (lf 1130533259848810532) (lf 15973728398) (lf 15973728398)) (node (lf 135805122822326) (lf 1153040262869221412) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1204363) (lf 3408159) (lf 1204363) (lf 1204363)) (node (lf 8117414155484147122316) (lf 15033983072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543129) (lf 7379481350381815316524) (lf 4362543129) (lf 4362543129)) (node (lf 2072797) (lf 1153022668803866632) (lf 2072797) (lf 2072797))) (node (node (lf 110511187370117) (lf 3293515) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241161) (lf 138548129792016) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592287) (lf 8265105214304626065460) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 7969732111551181389844) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3539327) (lf 9346855575561) (lf 9346855575561)) (node (lf 11745452199) (lf 7084261378811794538524) (lf 11745452199) (lf 11745452199)) (node (lf 48933703852103) (lf 1130512368053829652) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960233) (lf 16375513168) (lf 16040960233) (lf 16040960233))) (node (node (lf 100615582834823) (lf 864783498371137576) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025301) (lf 94568603549726) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 138001057972280) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 1153049060304551992) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 83572547584016) (lf 1351843) (lf 1351843)) (node (lf 833265998702641304) (lf 8265006130714777223212) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160359) (lf 7895918115857467949080) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187619047702584) (lf 7896107289032050409536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 7305658333195195957270) (lf 16040911047) (lf 16040911047))) (node (node (lf 82814444134824463330082835) (lf 10939990040) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433769) (lf 7084324429206577840156) (lf 1433769) (lf 1433769)) (node (lf 99135164195684672269221896) (lf 12349300792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443662515) (lf 135256305746036) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 1135001675037114412) (lf 1253401) (lf 1253401)) (node (lf 65424767508503) (lf 7084369466302363254814) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1130533262130511942) (lf 135804250415255) (lf 135804250415255)) (lf 210014640521278))) (node (node (node (lf 1543626759) (lf 3424565) (lf 1543626759) (lf 1543626759)) (node (lf 99517413499013) (lf 6715371526736136437776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564827) (lf 7084369475098456277038) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 81373390077966) (lf 1925349) (lf 1925349))) (node (node (lf 10537279629) (lf 3309929) (lf 10537279629) (lf 10537279629)) (node (lf 11611234443) (lf 95667712540696) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 138553498501216) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 118758396592166) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 10469531676) (lf 99516071190675) (lf 99516071190675)) (node (lf 7717969971) (lf 8264952078723155656732) (lf 7717969971) (lf 7717969971)) (node (lf 1044953874296242312) (lf 15973179502) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 138554908639412) (lf 9076626836764408348708) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 101715094462601) (lf 1008905283517022260) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 9298122870339612098590) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288921) (lf 1130538762775740532) (lf 6510288921) (lf 6510288921)) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3162391) (lf 548871) (lf 548871)) (node (lf 1269899) (lf 13422362691) (lf 1269899) (lf 1269899)) (node (lf 4362543159) (lf 105564391079976) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 17180983304) (lf 1827027) (lf 1827027))) (node (node (lf 40134926016521) (lf 3195205) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875298439) (lf 100065222246416) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559197) (lf 8264961099116549947444) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 9002749776382260445198) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 11611185293) (lf 8265042148516679974936) (lf 11611185293) (lf 11611185293)) (node (lf 15503794375) (lf 1130504670935449612) (lf 15503794375) (lf 15503794375)) (node (lf 16980484325) (lf 135253084520516) (lf 16980484325) (lf 16980484325))) (node (node (lf 30238650327059) (lf 10603749406) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 9298167905236374257692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 184723389874192) (lf 1130538757407031332) (lf 184723389874192) (lf 184723389874192)) (node (lf 7986913337) (lf 1153052357497307172) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 1008923970718318627) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717107974313) (lf 9297942734051098345516) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338135) (lf 891787498379329544) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261243017) (lf 3293521) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999369) (lf 6346382606463792283672) (lf 57728185999369) (lf 57728185999369)) (node (lf 516151) (lf 7896071254737473241142) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 101165136543766) (lf 7047274567) (lf 7047274567))) (node (node (lf 1224988445433233416) (lf 10939924496) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11745419407) (lf 9297870667660967264284) (lf 11745419407) (lf 11745419407)) (node (lf 48933166964745) (lf 1130494776001740822) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105583) (lf 129756868477016) (lf 2105583) (lf 2105583))) (node (node (lf 118208171532435) (lf 1008898686447255592) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322458773) (lf 7084333437505344225310) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 1130537659237564472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1711436585662906428) (lf 972885277557784644) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 5829873768000938803216) (lf 1351717) (lf 1351717)) (node (lf 499763) (lf 9298059827641410191404) (lf 499763) (lf 499763)) (node (lf 1585320401457315920) (lf 127552744914956) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 24740152582149) (lf 3490145) (lf 24740152582149) (lf 24740152582149)) (node (lf 101716168319113) (lf 7084306412609045069848) (lf 101716168319113) (lf 101716168319113)) (node (lf 175926223028280) (lf 123158187999296) (lf 175926223028280) (lf 175926223028280)) (node (lf 15503777959) (lf 108862657576996) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 963853888912908312) (lf 12013723795) (lf 12013723795)) (node (lf 12953428137) (lf 9297933718055750565916) (lf 12953428137) (lf 12953428137)) (node (lf 110514274869385) (lf 13288128539) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007157) (lf 7231871364596804927524) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 11678277678) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424633159703) (lf 9297978755151535980574) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 140754334302278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249050817))) (node (node (node (lf 4764917767) (lf 3277113) (lf 4764917767) (lf 4764917767)) (node (lf 8412490009117514285188) (lf 8264898028930557345808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2056371) (lf 7379562416274619760686) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 101164599672846) (lf 1925351) (lf 1925351))) (node (node (lf 11610988677) (lf 3244397) (lf 11610988677) (lf 11610988677)) (node (lf 15771984011) (lf 6715425574329711493144) (lf 15771984011) (lf 15771984011)) (node (lf 1613893) (lf 738675560167014408) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 135251071254566) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516071190661) (lf 1008895937198424092) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308936883) (lf 100066027552796) (lf 16308936883) (lf 16308936883)) (node (lf 15906414733) (lf 16509747227) (lf 15906414733) (lf 15906414733)) (node (lf 974935) (lf 8560172045895129923620) (lf 974935) (lf 974935))) (node (node (lf 119307280490633) (lf 12214362166) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642742935) (lf 7084324435803647606824) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441666201) (lf 78074452492296) (lf 119311441666201) (lf 119311441666201)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606860) (lf 1135017068199903304) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953542185) (lf 8265042157312772997160) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126021967398977690) (lf 8560027915313891016712) (lf 1126021967398977690) (lf 1126021967398977690))) (node (node (lf 79791760605869320014209030) (lf 3162439) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322021408760414342) (lf 105562780467216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16980091061) (lf 9298023803242437673012) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 101165002326036) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671480971) (lf 3506557) (lf 10671480971) (lf 10671480971)) (node (lf 8707709974640019669132) (lf 138548666662936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 10403037198) (lf 15503909063) (lf 15503909063)) (node (lf 7449927727) (lf 127556637229126) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 963877533244899358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 7084306415907579953182) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1130522264866586662) (lf 16309215443) (lf 16309215443)) (node (lf 7852597337) (lf 1153022670817132582) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 999903581552459926) (lf 5756068777307456864272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101717107875993) (lf 8264952087519248678956) (lf 101717107875993) (lf 101717107875993)) (node (lf 6376054815) (lf 8560262102494514708488) (lf 6376054815) (lf 6376054815))) (node (node (lf 7379454317793297612932) (lf 3490135) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342766245) (lf 7084252369413516525592) (lf 11342766245) (lf 11342766245)) (node (lf 12953575607) (lf 7896107283534492270646) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 17181098006) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956877) (lf 774708756306296856) (lf 9731956877) (lf 9731956877)) (node (lf 131403384971431) (lf 6715371533333206204444) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535120437257) (lf 1130537656955863062) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105577) (lf 17181638744) (lf 2105577) (lf 2105577))) (node (node (lf 118209782210711) (lf 810742501865848876) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002839869819446395028) (lf 9297942726354516951070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 138001863278660) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719069) (lf 140753863868496) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221666949) (lf 3506477) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 7084252365015470014480) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834534455200006170) (lf 8265105209906579554348) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709958095064) (lf 135249326424076) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 86321394720907) (lf 3195235) (lf 86321394720907) (lf 86321394720907)) (node (lf 15637881001) (lf 6420241640352802766872) (lf 15637881001) (lf 15637881001)) (node (lf 12953559225) (lf 9298167925027583557696) (lf 12953559225) (lf 12953559225)) (node (lf 7047028777) (lf 130852890460196) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944596496403) (lf 756694358065217564) (lf 15944596496403) (lf 15944596496403)) (node (lf 1581225) (lf 7895990175650529263644) (lf 1581225) (lf 1581225)) (node (lf 128107668906181) (lf 2056272) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727329300533) (lf 1153012775078117412) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 48929945329673) (lf 1008913530592428078) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104703966975552176150) (lf 9298023791147809767454) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 138005219033168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371))) (node (node (node (lf 11208302727) (lf 3473723) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 8264916043329066860560) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575925) (lf 9298023799943902789678) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 127552879132686) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204107) (lf 3211631) (lf 17043571204107) (lf 17043571204107)) (node (lf 59926403964965) (lf 8264952076524132401176) (lf 59926403964965) (lf 59926403964965)) (node (lf 1459221259480481796) (lf 1130504670667014152) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639370194860933164) (lf 118759604551736) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 810733705035423890) (lf 774708756708950046) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 31339638579237) (lf 7379562406379015110684) (lf 31339638579237) (lf 31339638579237)) (node (lf 15839297676) (lf 2097307) (lf 15839297676) (lf 15839297676)) (node (lf 7986798679) (lf 9002902910864219226148) (lf 7986798679) (lf 7986798679))) (node (node (lf 972861642219094152) (lf 1008906378532012067) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 7084333443002902364200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 90169080578056) (lf 119311374549144) (lf 119311374549144)) (lf 3195149)))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 1138823) (lf 1138823)) (node (lf 846763051944411276) (lf 14362894422) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825639465) (lf 138549740404776) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 7969741112153366380552) (lf 8389369885) (lf 8389369885))) (node (node (lf 110511187370119) (lf 3293511) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 7896107262643771342864) (lf 22542605918217) (lf 22542605918217)) (node (lf 9298023808193998979228) (lf 9298059832039456702516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613413) (lf 135249863294996) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222791) (lf 3408255) (lf 11745222791) (lf 11745222791)) (node (lf 11142112669538808283150) (lf 6198817663272125448220) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535120453701) (lf 1130493676355878932) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958119) (lf 14496235600) (lf 1958119) (lf 1958119))) (node (node (lf 118207768879251) (lf 774711505823563816) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 6641602572536254922782) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1130537658029604902) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 1153049059096592422) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 6420151563962208682000) (lf 303139) (lf 303139)) (node (lf 106115288604825) (lf 7896026213243641315372) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101321375) (lf 6051198665889813790732) (lf 15101321375) (lf 15101321375))) (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 12416524455) (lf 6346391613663047041048) (lf 12416524455) (lf 12416524455)) (node (lf 12819292319) (lf 138550679928886) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 7305649325995941199894) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 819744752580083736) (lf 1204243) (lf 1204243)) (node (lf 11745468585) (lf 7895963154052764991516) (lf 11745468585) (lf 11745468585)) (node (lf 57730333810761) (lf 11140382747) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852679219) (lf 135255768875116) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026205551489900690) (lf 11543273516) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772796967) (lf 98966650126366) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653084887) (lf 1130538759554515012) (lf 135804653084887) (lf 135804653084887)) (lf 9445872513900345000124))) (node (node (node (lf 1006706695) (lf 3506479) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 7084261372214724771856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548443) (lf 7379508373079091216430) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 7231862344203410636812) (lf 843877) (lf 843877))) (node (node (lf 11610988683) (lf 3342691) (lf 11610988683) (lf 11610988683)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151800) (lf 9298122893429356281928) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1049465172316979368) (lf 101166210285606) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004465157) (lf 810737553593761820) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 1044953874296258756) (lf 15570526312) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1135041812513980596) (lf 8560118002699601379364) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330573028832560988180) (lf 12080021539) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669491) (lf 117658348077086) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401673) (lf 1130537662458789992) (lf 5973401673) (lf 5973401673)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3375425) (lf 13355835527) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 8264925050528321617936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094074925) (lf 123156980039726) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 135249460641806) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750411) (lf 3482023) (lf 25840603750411) (lf 25840603750411)) (node (lf 11068316684945203691532) (lf 8264961083723387158552) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15369543813) (lf 1130522262853320712) (lf 15369543813) (lf 15369543813)) (node (lf 15906726061) (lf 134152767569976) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237015) (lf 864780749256523806) (lf 1237015) (lf 1237015)) (node (lf 64324987412501) (lf 9298023790048298139676) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040648847) (lf 1130504672546062372) (lf 16040648847) (lf 16040648847)) (node (lf 135805928259798) (lf 8707836070477622345764) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 972878684850651272) (lf 12885450816) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653868811560468630) (lf 7084360464600666636328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 108860778528776) (lf 761939) (lf 761939)) (lf 3375377))))) (node (node (node (node (node (lf 155653) (lf 3490067) (lf 155653) (lf 155653)) (node (lf 1286299) (lf 1008913531800387648) (lf 1286299) (lf 1286299)) (node (lf 3825655861) (lf 7379517376979811090472) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 130851011411976) (lf 1810643) (lf 1810643))) (node (node (lf 13745036271621) (lf 3522881) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875314855) (lf 9297969740255699828752) (lf 127005875314855) (lf 127005875314855)) (node (lf 8389107741) (lf 7084369478396991160372) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 7305649321597894688782) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 11611234445) (lf 9298023787849274884120) (lf 11611234445) (lf 11611234445)) (node (lf 12027736542807803314182) (lf 10403020812) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2072813) (lf 118760409858116) (lf 2072813) (lf 2072813))) (node (node (lf 30238650343447) (lf 900827138461597726) (lf 30238650343447) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 138548935098396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130856783495310) (lf 1130534359360454692) (lf 130856783495310) (lf 130856783495310)) (node (lf 1112522164304265398) (lf 9003056033251550101540) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1335435) (lf 3440927) (lf 1335435) (lf 1335435)) (node (lf 1302559) (lf 16912769148) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 95669054717996) (lf 3825541145) (lf 3825541145)) (node (lf 1810589) (lf 7305793433487435923464) (lf 1810589) (lf 1810589))) (node (node (lf 92919001391241) (lf 3178833) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 9298167898639304491024) (lf 31338833158153) (lf 31338833158153)) (node (lf 532543) (lf 9298167918430513791028) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 8560027921910960783380) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 92369916026920) (lf 44531361898509) (lf 44531361898509)) (node (lf 11745452175) (lf 86871887822876) (lf 11745452175) (lf 11745452175)) (node (lf 57729796874311) (lf 1130537656821645332) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958125) (lf 16509747280) (lf 1958125) (lf 1958125))) (node (node (lf 118207768879239) (lf 900812289283219496) (lf 118207768879239) (lf 118207768879239)) (node (lf 103915996881045) (lf 7895981169550786134046) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 1130522266074546232) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056427) (lf 891820483728162884) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 7895891089861657165840) (lf 1368227) (lf 1368227)) (node (lf 864792845495894168) (lf 9298023798844391161900) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 53332555800657) (lf 108861046964236) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 765696608578928779) (lf 3408225) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12416524453) (lf 8264852997332330070040) (lf 12416524453) (lf 12416524453)) (node (lf 1441187619047702584) (lf 8265042170506912530496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 91270471270436) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (node (lf 12953444497) (lf 94568469331996) (lf 12953444497) (lf 12953444497)) (node (lf 99135754527527676485877768) (lf 16845832248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577880275) (lf 17181868148) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 810743601377476654) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 100066161770526) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1130534361642156102) (lf 118211661586583) (lf 118211661586583)) (lf 210014103650366))) (node (node (node (lf 2617368583) (lf 3359031) (lf 2617368583) (lf 2617368583)) (node (lf 125906229502117) (lf 7084306408210998558736) (lf 125906229502117) (lf 125906229502117)) (node (lf 2056383) (lf 100067235512366) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 82472901722126) (lf 1990885) (lf 1990885))) (node (node (lf 11611021453) (lf 3342697) (lf 11611021453) (lf 11611021453)) (node (lf 15772000427) (lf 7895990173451506008088) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 9298167937122211463254) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 127554489745446) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 92487031301390908245950482) (lf 9297969746852769595420) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1486246156182241290) (lf 16846274670) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 2023543) (lf 1153022670682914852) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 1135006073083625524) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669479) (lf 9298167906335885885470) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 140754334679156) (lf 5973286937) (lf 5973286937)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 3211543) (lf 155659) (lf 155659)) (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 8265006128515753967656) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 6125057697579801018376) (lf 2056415) (lf 2056415))) (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 8264961079325340647440) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16980123837) (lf 7379562419573154644020) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 6789149494732342476814) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671497359) (lf 3416479) (lf 10671497359) (lf 10671497359)) (node (lf 15906218149) (lf 9298059816646293913624) (lf 15906218149) (lf 15906218149)) (node (lf 13490512007) (lf 1130512367516958732) (lf 13490512007) (lf 13490512007)) (node (lf 16980484269) (lf 17181474884) (lf 16980484269) (lf 16980484269))) (node (node (lf 47832447049751) (lf 13087522846) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 6346436652957855711262) (lf 101716973740197) (lf 101716973740197)) (node (lf 184724396580880) (lf 1130504672680280102) (lf 184724396580880) (lf 184724396580880)) (node (lf 7986815065) (lf 1153055656032239652) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 105014031999119) (lf 1135024764781297750) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717107974297) (lf 7084360466799689891884) (lf 101717107974297) (lf 101717107974297)) (node (lf 794719) (lf 7969885227341442498568) (lf 794719) (lf 794719))) (node (node (lf 6198790635083801870468) (lf 3342675) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724715757726105608) (lf 6420169582758764707864) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 4228243487) (lf 8265006136212335362102) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 108861718052886) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851340) (lf 9664225296) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16040452263) (lf 6346436651858344083484) (lf 16040452263) (lf 16040452263)) (node (lf 57729259986953) (lf 1130504671606538262) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248919785) (lf 130856380121176) (lf 17248919785) (lf 17248919785))) (node (node (lf 118209782145171) (lf 1008913530189774888) (lf 118209782145171) (lf 118209782145171)) (node (lf 6936804533563976614036) (lf 95668115193886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1130538758749208632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436585126035516) (lf 1044942872669454404) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 6198808649475800924176) (lf 29140078370853) (lf 29140078370853)) (node (lf 516147) (lf 117659287601196) (lf 516147) (lf 516147)) (node (lf 1585320401323098192) (lf 129751768203276) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160357) (lf 7379454317788934766616) (lf 128105521160357) (lf 128105521160357)) (node (lf 175926223011896) (lf 138551351017536) (lf 175926223011896) (lf 175926223011896)) (node (lf 9076870068535266164902) (lf 11006509092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 1008913529116033048) (lf 14161207443) (lf 14161207443)) (node (lf 1417385) (lf 6641611578635998052380) (lf 1417385) (lf 1417385)) (node (lf 128107668906183) (lf 13288824902) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389566579) (lf 7305658340891777351716) (lf 8389566579) (lf 8389566579))) (node (node (lf 48929945346057) (lf 11677491246) (lf 48929945346057) (lf 48929945346057)) (node (lf 93694038668630720082395158) (lf 7379562407478526738462) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 138003205521488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224555201))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 9297915697060171284496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2056347) (lf 105564793733166) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 108861181181966) (lf 1990887) (lf 1990887))) (node (node (lf 11611119757) (lf 3309933) (lf 11611119757) (lf 11611119757)) (node (lf 8633859947400709554314) (lf 7084360455804573614104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1459221259681833026) (lf 1130493675550572552) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 68726792429613) (lf 17181229094) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339626117) (lf 1008913529384468508) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 7896026204447548293148) (lf 12282388627) (lf 12282388627)) (node (lf 15906611341) (lf 16510050422) (lf 15906611341) (lf 15906611341)) (node (lf 974903) (lf 9076680879959936892964) (lf 974903) (lf 974903))) (node (node (lf 119309428007061) (lf 13087719478) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505322647) (lf 94569274638376) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622395033) (lf 82472499068936) (lf 123709622395033) (lf 123709622395033)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 1135017065582231619) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542169) (lf 9298059825442386935848) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 1153011673687425032) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869320014209028) (lf 3211591) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12684992669) (lf 109963242962996) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 118757188632596) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 14430036103) (lf 16845488142) (lf 14430036103) (lf 14430036103)) (node (lf 1648378493627318318) (lf 130855172161606) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 84023517546408279848181766) (lf 1008895937332641822) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702322573477) (lf 7379454321087469649950) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1044926383417786406) (lf 14430134419) (lf 14430134419)) (node (lf 7852597305) (lf 1044926379995037734) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 999903581552459918) (lf 5829855753602429288464) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288703145) (lf 9297969755648862617644) (lf 106115288703145) (lf 106115288703145)) (node (lf 778271) (lf 1153049057083326472) (lf 778271) (lf 778271))) (node (node (lf 7379454317793767399558) (lf 3539287) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168335525) (lf 85772107743256) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953575599) (lf 8265042165009354391606) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 6125057705276382412822) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956873) (lf 783709902542848024) (lf 9731956873) (lf 9731956873)) (node (lf 131404458746023) (lf 7084306414808068325404) (lf 131404458746023) (lf 131404458746023)) (node (lf 57730333745221) (lf 1130538756467507222) (lf 57730333745221) (lf 57730333745221)) (node (lf 140753462198504) (lf 134155988795496) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 118209782145159) (lf 819749701120606252) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857884217955877012) (lf 6715425577628246376478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 1130522266879852612) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224719037) (lf 1153055659521900632) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 85771570872336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564861) (lf 9298122878036193493036) (lf 1564861) (lf 1564861)) (node (lf 140752589668572) (lf 17181016076) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9731940491) (lf 3228003) (lf 9731940491) (lf 9731940491)) (node (lf 15637749897) (lf 6641602569237720039448) (lf 15637749897) (lf 15637749897)) (node (lf 141300197728441) (lf 117661166649416) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282128667113555558440) (lf 134151425392676) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004465171) (lf 774708756574732316) (lf 29139004465171) (lf 29139004465171)) (node (lf 1384593) (lf 8264925057125391384604) (lf 1384593) (lf 1384593)) (node (lf 119310502109321) (lf 14496235547) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104664576181) (lf 7231952429390097743908) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846101) (lf 1135002774548742190) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407757334) (lf 109961766567966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1130531064315183192) (lf 1777753) (lf 1777753)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 3506491) (lf 13355786375) (lf 13355786375)) (node (lf 56628003282983) (lf 9297933711458680799248) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362575917) (lf 109962840309806) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 129751902421006) (lf 1925315) (lf 1925315))) (node (node (lf 25839664226315) (lf 3244399) (lf 25839664226315) (lf 25839664226315)) (node (lf 59926403964941) (lf 9297969744653746339864) (lf 59926403964941) (lf 59926403964941)) (node (lf 15369576645) (lf 1130511267736879112) (lf 15369576645) (lf 15369576645)) (node (lf 1639378441399517228) (lf 127555697705016) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 810731505810817156) (lf 783715955963707422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638579221) (lf 105563585773596) (lf 31339638579221) (lf 31339638579221)) (node (lf 15839494284) (lf 2097403) (lf 15839494284) (lf 15839494284)) (node (lf 7986667575) (lf 9076689887159191650340) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667668) (lf 1008906383028650038) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 95668786282536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 91268592222216) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 990878240020267148) (lf 15033172003) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825639449) (lf 8265105207707556298792) (lf 3825639449) (lf 3825639449)) (node (lf 1843421) (lf 8560036922513145774088) (lf 1843421) (lf 1843421))) (node (node (lf 110512261111943) (lf 3342663) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 8265042144118633463824) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 17181081620) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745353871) (lf 3441023) (lf 11745353871) (lf 11745353871)) (node (lf 11142328850567594852390) (lf 6346391615862070296604) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933166964805) (lf 1130494775867523092) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 15570108496) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301511) (lf 783718705078321192) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702859493557) (lf 6715389548831227346974) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106587207) (lf 1130538757541249062) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338057388088) (lf 1044936275599687736) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 6641512492847125954576) (lf 319523) (lf 319523)) (node (lf 7084382990303170461848) (lf 8264961094718503436332) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827031) (lf 90169349013516) (lf 1827031) (lf 1827031))) (node (node (lf 2885787659) (lf 3490139) (lf 2885787659) (lf 2885787659)) (node (lf 11342766217) (lf 6715326495137909162008) (lf 11342766217) (lf 11342766217)) (node (lf 12819226783) (lf 8265105215404137693238) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 7969732112650693017622) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 819738699561877528) (lf 1543675923) (lf 1543675923)) (node (lf 12953444525) (lf 8264898035527627112476) (lf 12953444525) (lf 12953444525)) (node (lf 48933703852041) (lf 11141341222) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986896947) (lf 17181802604) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026202252887867526) (lf 963864889196724268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930791) (lf 7896017198347805163550) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 138001997496390) (lf 122610110881943) (lf 122610110881943)) (lf 9445872513899808129212))) (node (node (node (lf 1543577607) (lf 3277107) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 86871082516496) (lf 99517413531813) (lf 99517413531813)) (node (lf 2056381) (lf 98967723868206) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 7305649320498383061004) (lf 876645) (lf 876645))) (node (node (lf 86321394720901) (lf 3178857) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154485291) (lf 9297933715856727310360) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 9298167929425630068808) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 107763280150566) (lf 7449976939) (lf 7449976939))) (node (node (lf 83417800140907063963435012) (lf 819744752848519196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 7379508363183486566428) (lf 3691421747) (lf 3691421747)) (node (lf 972888033719779464) (lf 16846225512) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 138554908754100) (lf 8707691955289546227748) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10330573028832560971784) (lf 12080930868) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015777091751) (lf 123155906297886) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 1130538761970434152) (lf 5973401625) (lf 5973401625)) (lf 3260675))) (node (node (node (lf 11208417415) (lf 3408193) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 7084360451406527102992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094074909) (lf 138550143057966) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 17181032462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750407) (lf 3252619) (lf 25840603750407) (lf 25840603750407)) (node (lf 11068532865973856059428) (lf 7379562404179991855128) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1026930679425286276) (lf 1044920334828765192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484331) (lf 135252279214136) (lf 16980484331) (lf 16980484331))) (node (node (lf 17044108140563) (lf 864777994370547742) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638464533) (lf 109961632350236) (lf 31339638464533) (lf 31339638464533)) (node (lf 15973728454) (lf 891802896575283236) (lf 15973728454) (lf 15973728454)) (node (lf 135805928259766) (lf 8781623046772594769956) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 237595) (lf 13087801408) (lf 237595) (lf 237595)) (node (lf 1515577) (lf 7379508369780556333096) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 9127460872) (lf 761883) (lf 761883)) (lf 3408145))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 155655) (lf 155655)) (node (lf 1302683) (lf 1135012670153392192) (lf 1302683) (lf 1302683)) (node (lf 35737953558569) (lf 100066832859176) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 134149546344456) (lf 2056413) (lf 2056413))) (node (node (lf 22541666230281) (lf 3547567) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059360903) (lf 7084369458605781860368) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559221) (lf 100067638165556) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 7969732108252646506510) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906218155) (lf 109961363914776) (lf 15906218155) (lf 15906218155)) (node (lf 98531217821732469624815622) (lf 16845471756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484269) (lf 127556503011396) (lf 16980484269) (lf 16980484269))) (node (node (lf 47830836387863) (lf 10603487262) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 8265105201110486532124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 1098968476816801819) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913385) (lf 9076843009546522525732) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1597579) (lf 3473695) (lf 1597579) (lf 1597579)) (node (lf 10551816850382935736334) (lf 16912449603) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94298575369917379513745432) (lf 7895990184446622285868) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16980353181) (lf 882780299124572168) (lf 16980353181) (lf 16980353181))) (node (node (lf 110511187435657) (lf 3211601) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999397) (lf 5829873772398985314328) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228309039) (lf 7379562420672666271798) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 90170020102166) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 734170311808974864) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040452267) (lf 7895918118056491204636) (lf 16040452267) (lf 16040452267)) (node (lf 44535120453641) (lf 1130538756333289492) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248936169) (lf 2097232) (lf 17248936169) (lf 17248936169))) (node (node (lf 118209782161559) (lf 963862690173468712) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702859460773) (lf 8264916051025648255006) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 1130531062167699512) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 7969885260326791331908) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 8264825971336519286800) (lf 1400995) (lf 1400995)) (node (lf 864792845361676440) (lf 109962706092076) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401457348696) (lf 9395896332) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 11342749833) (lf 9297870665461944008728) (lf 11342749833) (lf 11342749833)) (node (lf 1441187619047702584) (lf 9298059838636526469184) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781959) (lf 101166076067876) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 13087473688) (lf 12013707411) (lf 12013707411)) (node (lf 1581231) (lf 7895981168451274506268) (lf 1581231) (lf 1581231)) (node (lf 119310502125765) (lf 13153894427) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577880243) (lf 17181884534) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301653) (lf 819750800632234030) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258023) (lf 7896026205547059920926) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1130537660177088582) (lf 135804116066455) (lf 135804116066455)) (lf 1720439936224313406))) (node (node (node (lf 4764852231) (lf 3408183) (lf 4764852231) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 7379454313390888255504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1466539) (lf 7896026214343152943150) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 90169483231246) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3178861) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452171) (lf 8264925054926368129048) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 10402988040) (lf 1630403) (lf 1630403)) (node (lf 1126030764565946538) (lf 130853024677926) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 86321931657349) (lf 963859940924637212) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 7084369465202851627036) (lf 12282405043) (lf 12282405043)) (node (lf 15906611397) (lf 16375832692) (lf 15906611397) (lf 15906611397)) (node (lf 974963) (lf 7305793448880598712356) (lf 974963) (lf 974963))) (node (node (lf 119309428007063) (lf 864791188510081078) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669463) (lf 6641602578033813061672) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 140754334695542) (lf 123709622509769) (lf 123709622509769)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478020865789331144716) (lf 963880277192015939) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825655849) (lf 109962437656616) (lf 3825655849) (lf 3825655849)) (node (lf 1826971) (lf 6789140484234552836104) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447522) (lf 9297978747454954586128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12685058221) (lf 105565196386356) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 9076626824669780443150) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745239183) (lf 3441021) (lf 11745239183) (lf 11745239183)) (node (lf 12684992653) (lf 117657945423896) (lf 12684992653) (lf 12684992653)) (node (lf 127008023060679) (lf 1130537656284774412) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 13288210502) (lf 1957999) (lf 1957999))) (node (node (lf 84022336846697872777953286) (lf 963859941058854942) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 6641584558137745408030) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256791027728) (lf 1130511269750145062) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986815033) (lf 828753596270444582) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 855771350710796430) (lf 1135024762163740739) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719529) (lf 7379508371979579588652) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338079) (lf 972852292208951304) (lf 6510338079) (lf 6510338079))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940896786378440740) (lf 6641530511643681980440) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 516143) (lf 9298023804341949300790) (lf 516143) (lf 516143)) (node (lf 7986864231) (lf 10066984982) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225023080250851336) (lf 734172511369134104) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12819226767) (lf 6420223628153316507676) (lf 12819226767) (lf 12819226767)) (node (lf 48933703852101) (lf 1130512368188047382) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941737) (lf 134154915053656) (lf 1941737) (lf 1941737))) (node (node (lf 100615985488007) (lf 1134999476013858856) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424759972) (lf 7895990176750040891422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 140754334187576) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088509751603462204) (lf 972886377069412422) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221601413) (lf 3440941) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 6346382602065745772560) (lf 55528357437477) (lf 55528357437477)) (node (lf 516123) (lf 123156845821996) (lf 516123) (lf 516123)) (node (lf 141302345474265) (lf 130851279847436) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9887580933094851559428) (lf 3539297) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 128104447385737) (lf 92369177608216) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953575609) (lf 8265105220901695832128) (lf 12953575609) (lf 12953575609)) (node (lf 1908841) (lf 118758262374436) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 1134996726496591896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581229) (lf 7084333436405832597532) (lf 1581229) (lf 1581229)) (node (lf 119310502125705) (lf 16845946950) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727329415221) (lf 7969741127546529169444) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48932092846103) (lf 963865988708352046) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407855654) (lf 105563719991326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 138004279394384) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248821441))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 6641602564839673528336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9224227824150015983770) (lf 7896071250339426730030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 9530114062) (lf 1892547) (lf 1892547))) (node (node (lf 6346382602072256233604) (lf 3342701) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 11953940559313576148996) (lf 747682759421771784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441399517284) (lf 108863999754296) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 6641530511650192507012) (lf 1134996726765027356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308953267) (lf 8264961085922410414108) (lf 16308953267) (lf 16308953267)) (node (lf 15839494340) (lf 16846340214) (lf 15839494340) (lf 15839494340)) (node (lf 7986667575) (lf 7969885242734605287460) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007049) (lf 963870386754863158) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968320663) (lf 8264916056523206393896) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 6124994647185017716744) (lf 123159866687688) (lf 123159866687688)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (node (lf 103914386137229) (lf 14362632278) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543157) (lf 117659019165736) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 6789149491433807593480) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432583) (lf 3227975) (lf 84122371432583) (lf 84122371432583)) (node (lf 1384489) (lf 9298023783451228373008) (lf 1384489) (lf 1384489)) (node (lf 16980091053) (lf 7896107282434980642868) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 129752305074196) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049810471) (lf 9298122867041077215256) (lf 61026049810471) (lf 61026049810471)) (node (lf 8486466154191170060422) (lf 1130512367651176462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 135253218738246) (lf 1958123) (lf 1958123))) (node (node (lf 87421443301523) (lf 1134996726899245086) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322573461) (lf 92369580261406) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 1130531060959739942) (lf 16309182611) (lf 16309182611)) (node (lf 7852466233) (lf 140748629082150) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 6198790635077291409424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288703129) (lf 7084369473998944649260) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321431) (lf 78074720927756) (lf 15101321431) (lf 15101321431))) (node (node (lf 7379454317793767399556) (lf 3359067) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 7895909108658213191704) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575583) (lf 117659958689846) (lf 12953575583) (lf 12953575583)) (node (lf 7986798631) (lf 6789140491931134230550) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731940489) (lf 810737553325326360) (lf 9731940489) (lf 9731940489)) (node (lf 131403384938639) (lf 7379454319987958022172) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933166948361) (lf 11007123492) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990771) (lf 135255500439656) (lf 1990771) (lf 1990771))) (node (node (lf 6715326495144419672198) (lf 864785697394393132) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 7084360459103108497438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1130531062973005892) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664527037) (lf 1153056759033544792) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7231862348606289805445) (lf 3408175) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 7895909104260166680592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548467) (lf 9298167914032467279916) (lf 1548467) (lf 1548467)) (node (lf 140752589668568) (lf 6125057699778824273932) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 95118293049483) (lf 3260771) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160329) (lf 94568200896536) (lf 128105521160329) (lf 128105521160329)) (node (lf 17248559293) (lf 123158724870216) (lf 17248559293) (lf 17248559293)) (node (lf 15638257833) (lf 135250937036836) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944596496389) (lf 783715955829489692) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581201) (lf 9297942725255005323292) (lf 1581201) (lf 1581201)) (node (lf 128106595131529) (lf 14496784472) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104664461493) (lf 7305739405685070168100) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48932092846089) (lf 819754099167117364) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730988573316399126) (lf 7896107270340352737310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288983) (lf 1130537661385048152) (lf 6510288983) (lf 6510288983)) (lf 3195139))) (node (node (node (lf 10134610055) (lf 3522875) (lf 10134610055) (lf 10134610055)) (node (lf 30239724199943) (lf 6715398548333900709904) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362575901) (lf 7896107279136445759534) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 130851414065166) (lf 1925283) (lf 1925283))) (node (node (lf 17043571204103) (lf 3285391) (lf 17043571204103) (lf 17043571204103)) (node (lf 59927477723173) (lf 7084369463003828371480) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490495621) (lf 1130512367248523272) (lf 13490495621) (lf 13490495621)) (node (lf 1639378441399468076) (lf 129754720993336) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 810733704834072708) (lf 810737553727979550) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 29140480991253) (lf 7896071240443822080028) (lf 29140480991253) (lf 29140480991253)) (node (lf 129757137633420) (lf 747687708499165220) (lf 129757137633420) (lf 129757137633420)) (node (lf 135805995245751) (lf 1153030367264423972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7969822186296669536392) (lf 1135007172595253302) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 8264925063722461151272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 101164197019656) (lf 123159866572952) (lf 123159866572952)) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 990895282651873428) (lf 15033720928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35737953443865) (lf 9298167911833444024360) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980386013) (lf 1153012773199069192) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432581) (lf 3457353) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 117657408552976) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592311) (lf 123157382692916) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 6789140490831622602772) (lf 15906676901) (lf 15906676901))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11142328850567594852366) (lf 6641539521041959993372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729259987013) (lf 828743699054944276) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958063) (lf 15838576720) (lf 1958063) (lf 1958063))) (node (node (lf 100615985504407) (lf 810740302842593320) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 7084324430306089467934) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1130511270958104632) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693417238545760312) (lf 140749837041720) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 7084234350616960499728) (lf 352291) (lf 352291)) (node (lf 864792845495992488) (lf 105564659515436) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14967038111) (lf 91268860657676) (lf 14967038111) (lf 14967038111))) (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 15637749927) (lf 7084261376612771282968) (lf 15637749927) (lf 15637749927)) (node (lf 864796144030826654) (lf 9298167919530025418806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257831) (lf 8560027923010472411158) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 900803493190197272) (lf 3422724115) (lf 3422724115)) (node (lf 1433773) (lf 6420241642551826022428) (lf 1433773) (lf 1433773)) (node (lf 57729796874249) (lf 16845684774) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577896691) (lf 135255903092846) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 1008900885470511148) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 8264952079822667284510) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1130522267014070342) (lf 135804250415303) (lf 135804250415303)) (lf 9335178535360133824700))) (node (node (node (lf 2617319431) (lf 3326259) (lf 2617319431) (lf 2617319431)) (node (lf 99517145063557) (lf 8264852992934283558928) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564851) (lf 7896017207143898185774) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 7969732107153134878732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731940485) (lf 3211625) (lf 9731940485) (lf 9731940485)) (node (lf 90068884478223274941366282) (lf 6641611576436974796824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 108862791794726) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182836929063844724740) (lf 864780749122306076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187603) (lf 98966515908636) (lf 3557187603) (lf 3557187603)) (node (lf 1044945627757707400) (lf 15838961772) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 134706416615604) (lf 8781478931584518651940) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 84122774184073) (lf 12080144436) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 138549069316126) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 1130537662727225452) (lf 6510288969) (lf 6510288969)) (lf 3293443))) (node (node (node (lf 13355901063) (lf 3440961) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 7379508356586416799760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107765) (lf 8265105211006091182126) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 6125057700878335901710) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961376916589078724614) (lf 3424633) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11068532865973856059404) (lf 105563317338136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1630279) (lf 1130531058946473992) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 17181376568) (lf 16980484325) (lf 16980484325))) (node (node (lf 30238247673875) (lf 900806791724818462) (lf 30238247673875) (lf 30238247673875)) (node (lf 64325255864357) (lf 9298059818845317169180) (lf 64325255864357) (lf 64325255864357)) (node (lf 14899789966) (lf 1130512369127571492) (lf 14899789966) (lf 14899789966)) (node (lf 135805928128694) (lf 9002983975657512042532) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 253979) (lf 1008911876090232867) (lf 253979) (lf 253979)) (node (lf 35737953558581) (lf 7896017203845363302440) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 118756383326216) (lf 778267) (lf 778267)) (lf 3457297))))))
set_option maxRecDepth 524288 in
private def p35135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x439c13d50f390f2227484c50f1865a0afa877c1ef05a202d2187c30f060a11ba876d02d112943ae008801d21d30e8c0ba50e7918221023eac7d5111116f62de85b78b6e184a872d07511b941fe187821721711a3626e868d09e11746273854b20fd173e2e7860b0ba1438e39f86a10cf943862fb85090be1437e35090809fbb13947ee400580ba064c0028090a1a70f2c86950dd8d6a169c28347ef91821fba86dc1e500e202ca1fcc6c700ea145a1fbc3f708be0fe234ac6950db541ae11d906aa1a708f486950d9837a06ec00a810d015d1fe647e87f8a1af170428b5093847a0a7c13d90930121435633d866d065601e414850d38d5a01a413e480f847a04f40e383bf04fa064c41f83b791ee203a16bc2d70ab202d21d9c3b708ae0eca868c63d0a121722815c0812055433e31c8654a19b06fc6498483185906fe23c847308ea30d20ddc1bf003a06ea865d0cb219a3b441528ef4a19b0aa41558ec6a19738046fb82a71be543267a28ed907063a72863c243009a099a862c4a30c5e418a3b1c42508422bb23aec7630cca1d72861c02301b23f92860c61f0f921952428c8fb10a142fe3a88ccca17b0b7418f50bb8d4a09ba85cc0bf01dd116e39f875a846b116c22a863b046942de089802a852b12ec25e8294a16b1394352826f02ca036401550b389720fc2858c14503713f467e8831e91cb21e447250af8faa237212bc23b00720be412b50ad828a05d2855c0bf023d42a631e86128f071e843e8477f8efe19b43c1414d840e053430946598c0615f2119c6410465195e32c86030cad429e310906c90ef114c4438876a14b0f44851c91d10d324044345035897a40d2110c2050441428631d8652a13f091c171802aa10f0184843509d878209f2449c7eb0fab1f544498504a137007c33e50998d72141626f8504a12f137c0368506a12b0d9c237509390721faa848c2c10d8a01cc148508f80de41a2846ca810ea22a8a417c82f120e1fb2845c83911b922ae46088aaa11341d4452508789be14140479085912624143f550838a7e149467b4d259b560df4692508189ca155483fc04909f941f633e87a30e8a184a83dc00f105a24143e9507988a621ec48c886c91ff128426247e58fca23fa83bc4790f5113be26e84ee8a03137c2805075920a224a839c3c1180941c611d82568e831e8c3a0506f89ba1a0c29884eea0db18e432947418e82184a835c37d0d0a00f412c506985c2030c08f4fdf89763f7a831d0630c8d419e0ff84a9030a08a2826c4a12099419632490638992418646588cd11051ef61038232859716b4810882482f3188c3de417382e600540bc40b78486011c35183a1059609b205ac0b7002202d282fc07101691f663f687d7801e1f643eb505d8c92416e3e29059922e230a408c9011021415612283e305860a4a757c05d00be018402d80591d5e39b47568edf0656091415f8f1320aa1b2478b878f1dde0aec1f1828ca0ab0afc789824520aa0a5477783ef0f1e3c5a82bc68504ad3abe094805d1d5e04a402f805b00b239bc770832b0d960afc81990551e3a0fbc778878f1e49415612282bb07c60a4a829c6bf05250afe12286bf057e0a42198c0c30662047a828c36f08dd413e1b383f2a09b11e4264504b80a605d2435c8f710d5201e483880691e32414478488f9182223a824c907105d411e39f8780a08b0dc42205043828e11ba41bc5bf0f011f8e3f18836818b082c062502386520c8c2374821a0462082820c61d0ae11fa641586490fd2233a81cd039104140fe111860708dd40f63648292836f052c0db503b828a06da81cc919118540de2bd8f0ea06b1904103811d0469002e102800aa06709143658294901323dc40448eb91fa23aa818c73f0eb140be3d087bca05b241c445502b8d960a4a814c8eb11fa2232813c81711892136486884ca04b242c462502392322422459c8cd116540863f288b0a037081480d400b8c4a122c110400980160024000869109de096444788c110693efe3128fbea03f218c4808818a037189c80d501d9116241c46f501b8932088280cc75108fe1eaa80bc6610ef9405680a87930f2a3bca80acef50f2e3ca2809cefb1e5e1e6479a5011899a244a807c6c10ef9403648b8908a017246c804c90b1fff11f47ff500787f6119c19c500581d20882801c247049211ba800c7a1092e1c343df4fff8c361d443d54fe3893e3f8a7fec87d102f243440b48019fd613123f3c7e7100105360a682329ff70e247fcc87d10c324344304ff789d2184a7fac0eb04c60c4a7f8c3671fe13fce23c847716fd3fc6170848f08dd3fbe0fe861b04213fb620b8751098a1ea47f5c90b10f93fa62488fe782d2087a7f2c221043a12440ba4fe386ba0f427f0c61b0f553f7e103819f04653f7635084fc9fb720b441cc90510713f667e084489faf21ec2624fd592463f4e26288858fd22212468c7d511a2197a7e8c7c51f9f247c42cc8fb10b1215648c88549f9b05140154fcb840e08d2485c90d12153f260ff84a3099208ac7e3c87b1f8b24644104fc3924220a64668828922f246448b4fc1922e246443d4fbf840a03b424a82209f7b12847ddc47703fa13240668883042613363f3881c8997205c48687fc843f081410f4449899a11242654fb983fa186423b82108c9b07fc31784a30451192e32685f90c95) (ReplayFast.packedGroup 6 0x137c11e909901763a4444a80370fad46168a191799da21e3c76b4f878f221e647c351779d9e1e64768516d828a41fa48cc91903ca17ca8b4c60b0afd246648c8ecca2b33b3c2918eca92330a5c16a82bd2026450c48c853b1da144b6069802aa24318ec7e5511d8c420872809d0131ede14947bc50f5913a210c13d50e98c72160a871c58121bb0cb486cc6c5052142d685a8f6f0a363da285ac52f0a463d9a849cf4f05422462404c809001d24667438f791e9e3e040328919012541fe0dc81bd20af12ec80ac6411f95246635680651082226c48c8f6f0a4a1412809c53b0a463dc2802c6cb0a2d3f9635e85169fc718e42bf4919a2861e3c7c0490d83924472483c2bb22b1241603b90d89203017c84948fd848642d247dc2051fc923de35890f491b701b489048d9a02a404a46bc07922f123560219176919b01bc8b648cb83da43a2460c13320fd22fe27290e2917b01b486e48b980da44b245bc23b20ad08460fe8210844f07fc113422b83fe08aa456c6252009096e11d825a84ab08ec12a425984760962109c1fd042508560fe8214841f07f410744ed89ba13b2279c4dd09e5221e1ff8fe2845307fc114427f847a09fa283c4df0a0d09ee11e827a8a6b14d48b4482b910e20aa40fc887103d200e443880290e323344384143919a050a43cc8cd1195204e466881286cb21e41b242df90f20b7a3f0c8790fc11fc643c87f090bf230442f47df91821f7a44dc8c11135227e47d889e908f23ec42347ff91f61ffa431c90110c521be486886e900b24344024873923221ca432c91910c91f7647b87dc915323f445447f3920e1fca3e9c9050fa5197e46d865e9147236432f48a191ae197a43ac8d50cbd180645f860090e722dc3004871917a1802437c8b90c01164645685908acb22842b2485f91461592229c87508a521764388452909321cc229480590de114a1b2c85f06c91f7642e836485bf212416f4143900a050a007c7dd001d1f6e3ed800e8fa71f4c00747df8fbe003a3f0c7e1001d443e033910ea1d707b487551838c42428216bc1ef05ad43e603690f887f3139c1fc4295848a0a5285dc24321754246122909084af1a2c12b509980da42620bcc7a102f141ae153906a866301e4198414f8412053a3a4c7a30e910bb612382ec85230914148428f848a0a3a10dc20504350876102821c84470814111426f848609ba136c24304d909a6121826884d7090c135428d848a0a32373c7a50dcd1eee3d087ba8f731e843dc451789ce145a2ccc4e90b31099e12182668463081c1184237840e08da117c207045d1efe3d087be9fc312147f043ef80fa0fba8a1c6c72285415603e9054a22701e48895033810240ca8c0c623200145fe033806d1cfd45f6233846107e5417e15e813520bd45ee0cb802aa2f30af409a80b0a2ef0b448bac137015945ce0f182d120bd451e1609146a2e301cc12282bd06560a428b7c6a10ba145b61688135015945ae09a90eea2d300fc2784ff18a9e139c2df83f8903b180c2bf45f58c7617d219ac4b91fe10cce40e8453119a21d2149c2c100e6091484886c506660cd4149510580e60b04882484390f2210a8b3c2d109b2111a88dc2a12235459605d80fe85270a4c1ecc3d908dd458e08f83592156030c3988312a2c31b043bd508ba1161b528afc0490aaa436a82ec6ab215d40f6316905c87df09141f7903ca1cb439436a515d8fae22521f2c24507ca1b24147515b8c8215f28acc24505260a441ec9022a18718948615105848a4412278c4dd0d0613c28abc2bb228d45267fe84c2a057137c8a447b5848a020436582bb20560a441ec9023073a1ed43ae427d847a09f288dc23d0d5a446a8aac49308dd454e15d83e3088943d611e910f063243d2449c6ab11254546091808ea29f1aac2825147848a451a8a6c03103a602428a5c115005545262d08506917716a4458c6011162240445d514787c640aa882c6c9220923963f888e50da9451609e81c9032544e60f49138a1af01fc86b514389ce01fc2e38516a2831b74469c7150cbe23cc48388d2901f01a4407400d801a0402474c90711d144fe3948580a27b08940dc47f5920a1fd247ac8fd11e944ee0f59139808a02ca87bc69721ed13f6272804f09f944de2e185f290db24644368452a26b123c1da43db847a0ee41ed842904fe44ce18a8358a2631cfc3bd509da13a443a897c503011944862d091208cb7196c28245038fe221e444e84df0a05448626f829f0d724484896c3bf21f144ae0f58045015d43ce03690f321f144a6122902aa24f077c0595053848a414a892c06d012643ce8798842a247139427e5121a1ce141a88fc505213b04043fc88969117222c483806d2139447601f813d09e2064c444880b920a202a88dc3bf04f9446618a8714812708f404943e18dba1bca1edc3db07c20c3a88bc59b0efd08ce11990aaa22b04f40c950d78d7a139c2a690d6a2270cac15f51118cde19c401550dd89be0f2c86e90f921cf439c44d510f8d621412886c90711a6197a885c2450525442635e8549220f1a5c36d509d912a426204ac23d00be024e35b909c8003024c0008094a20b0f94149510389ba00d427850f789ca43da880c817104543fe174846ea1fb00d434650fb8f661d6287bc05321ed43e611e86b904f9415635f9054a1ef154c27e50f59136)) (q (ReplayFast.packedGroup 6 0x1aac7a6854f15111fde1688f490fee3d2c3418063052e14643cc8f4f0a9e3d344bfd0e50a091fde2aa8a8881eb0b4414b85190fee03d44bf8f57117a43cc7b183b90efd25fe2a78f591f0e1e4c36391311ec103d63568063052e146488d83bf108220e444d88dd21321e644bf854f01e925fe4bf8f688fef018c16882970a32152c2aa87f71eae3d6445e88f721e63d8c7af83b90d821e4c8238f608fef018c88d8841113642643cc8f6e81270b4408082970a32024c73f8e891d021ab404e8e8522fe42bc3fb40a9a0ea426204ec54f2345024e1688297020214640498ebf1d6a3adc35680a91d76426483a88dd013a464475c409d8aaa0272054cebf05a23adc2a7809d8f323af2049c2d1020202ac14b8519013a02a454d829701263d347a580670d563a2c2824093852e42240498f571d823d52049c065052e396413e809307723a0c84c907511ba46443bf8f6c9d071dfc7ba4e59908220e444d88dd213203d68c88f6681530274054810101560a5c28c80f515373dc47a890f3077206ec3c0c6410afd03d616882970a321e047ab8f490d56426483a88dd0ad603d47ae47818aaa2a242aa82970a3242243cc8f6f213241d446e856b1ef603d633f86d4813b0b44080809d01560a5c28c854f0a9603d47a4806522da3d6c3568f591eaa3a7c8c485350d8e22243c988391ec209f439f83b90f0103d614b8ecd1da203d4544c7991e9d03d611e80650d5a1e647b484dd0d0625fc1dc81bd02760514751803f09de222444688390fa622a42c580f504f525fe356827d10723a1a054c2d10202027405582970a323b340548a9b1cb23a0c849897f1e9a42d47a5497f847a25fc54484dd1ecd424e72e8e571cb63b4e3558ec1a1323a2e83a8e8791ba4642544c0bb00ca42244bf8f6700762a22741c519052e02ac54d85550f322f5a72ccf571e9225fc72c4bd79ede3d3c4bf8e5e95373dc47a88e6112ff019405d8125213243cc44b83b90ff206ec11280fe81530b44080809d015602a4766854f12fd2a262fa888910721f4c13e813b077206f24bfc97f22da3a447638a0f83aa3b3a4bfd17714851fde36a91910d021e647418e8b21be3a1a080c10100e61fdc80290e28fef0af408045f5807641ba0c0c73f22c104060809199227d04067338ec5151204040c080b502423b2c54d8ecd2132225c454858a8303040454d85f505a20a5c7538ecb1d8a45e4763410195362a242fa8ecd00ea463c84980b50166048401680490086011448c8ea700c604043fb8bd7130606044bf80bb1c791fde0318ed11d8a05f40c38e3d1d9208f450780bb1d810406031893f1d8a38f476991af01760c643fb8100a1270b441fc90928fb71f6c08051598e3e160254dca890be62a6a844c6ad0d723dc2809c66121012a6e766915900ea3f948c54a89953642248098a890bea44fc02191a5026e469e03982bd016146960f791a6a31b122c10f4c77896e08ba54dce672112404c54485f5026e160448c8a9b231a03e48d5871f18ed468e3cc8e86a33b12ec117518da3562f5a8bcc3bf21e5422603a83f91fca42240f79093a2f23b1a848c369029d422603a8fe507f24632809cecd2122404c844857f0c7217ba809d0891512010c766909320254226544804321113dae312821c95133b342fa91a31ed607bc8489177151220742b84ec1a33a41ba544c07507f23f9480283f71d823b1c7688a891d8925fe07f897f0fb542468488ecb0a363b22848c0751fca3b242988ed08fb71fe43ed4f6b9cce3b34848919923463dac2fa8ecb235233523eac03b20de1aac3ea50db857a01cc86e50b58d56019c01d87d520dd424684881e91d9a45dc86d91a31ed617d42c08a9b1d8e029404b90dd234a3b12848c5f52346436c0fa85f50b0242d41969090a36722a444650dba34617d403a83f9200a436a544c3bf054230140528a889d833afc75b878f1d81436e85a81e921b542d67538ecf00c63b447488ec91c7a3b1429a813d006e137405d823d23393dae85a80751fca3dac7b485311ef146c631d8230a35f019411e8e911c7a3a9c09e8037235b02ec3eb4a9b953646ae76591a99d9e168475351a3a30e468a8d3cec51d8e46968d283bf1d4d46968d282a11da146968798ecaa347012440e91230d3a15d28d0ced10f323b1a8cfcf591ef20a847a751878092422603a90889f0f3e1c8c3519b8bae3e028ccc0751fc9424e34b9122a00f12e480349198c8208c232dc65b09dd17d68cd85f51232010c8cc8ecc8beb01c48498fe51232012400a8ecd216a07940dc81bd097617d47e5519d8fa62222849d093233701c448c801520fd424e7668919002a012402190932333027c54c91779cce049471e50dba2ee4622849c0711ed6436c8a1900520fe078c0f28f5921263de28cbd01d2321436e86d8f710a623d9a7b5c53b0a5e3daa8cad1910d0600fc46f902d09dd2c262eb85e31611464e7e28228a3231a0c36a518f8d86145a844c5170cc2448a2c7d0890b1d246648c8071231e02cc0f18ec6a31f0b44763518d9da23b3c3c68ed6a3173b4429d8ecea3133d648c3cf630f1a3d6a873d0e721f146161f78ec4a1b7149428d8f6a923301c448c90db22ee3f942c087271db1246616a8918a1eb43d484c4919923201c48bb81e5015e461403882bd026e399c83f8ecb1d8a38f4033813b028a) (q (ReplayFast.packedGroup 6 0x46de31091b6a3731c1c81751b78f9e433a8dac63b1fbd46be25887c31f8608aa8d5c7410ebd46a60ac8210a34b246c8d1c90b2031403680687aaa33f1e6c3f2891ca33318848c651978eea1f0a8c5c4ab0eda1f0a8c4c35d10d945fe35f828e916722cc49051798d4609a28bac05104cd45960bd876507e91a6634c82689d8718841104e19896610c426d4df18ffe209a6f7cec31be201b40358dee9be33b0c70c80691be13b0e02e805f00c23b0a8aec05f0a561ae404890850a0d45560ef90b0a2a3011c1354fcd80ee3f3289ec75f0eb20d9c8aa47d58d0a00cc3f687eb209220e445b82590faa11ec16e88489d5f0244757800090931ab402f87d504fa0d74253831f10b2212288dc8e30da944160909086866f01e419b50ed809a09aa875c4d108dd0b3602882cca1cb18fc7e54e618d4a015473050e380a21a8c1d5826ca1b3151c89150b590fa131a857c2ed08dd424e01a8090a113184c0a48598a08f00bc02d9150a05717042a390049f0f0b141d0826c9f0b00bc35481291f0323940474f7f8d4a015489145b98b7216cc3094f7d86321f5247ec8fd01dd3dde0e2809092ff1aa44bf4f7580a63f727b9c54922453a0615c8e80859b0b3434c8f71873e09b27b7c37f0d1e09627b6c69109dd1ac6358802f0252421a7b4c36707e93d9e0a287bc9ec702a43f54c05877e30127afc081120d3d7635e854d8a9a1b6a7acc07d1d013d5e7aa89070cc209b4135838d0606408c23783dd05193d56184839904cd3d3636582909e970c0c2374ebf80b6443c842808c9d7b01cc0594ebb89de407436a4eb980d20efc13e4eb78d4609b251bca3711bd3ad61b384b907e93a9e30185cc9d4b19841354ea38336053a750c07103c602ca74fc69904d53a2e34b85d09d13182c3294e8791221f8c12c4e818d7e1a64730d10b052209b419a826a9cbf1a941354e5da1b6160272dc30b04d5395e03881e3015938ee26f915d0d6935f602382669a6f18f42c14bd7a092101412c4a8980e60af40564a37a09209622a8c0750aa202c247bc6410f79232e02485570161229e0b487f789221f86312821e8fab1ab4151827a8fa71fb43f5904910720964838827b04fa11ec1bb82dd094e201443383d08f6f017c151914c8dc719642b84337866e43622fad1970be91ad6035902a8007000c733465b8e7e1edc3ad44eb8dc606ea149c03b05251356428884887b7191c43788c48527162c45388a5205a41d432d418186ce0eb2080c6c9052103d6174867c813b182c2c1400380060404766809d030203d43998ed881eb019c28c91051dae1ad42828895205a0b040398ed101ea3b3c2aa81ef1d9217d454d8e3c8303027427f800302023b1c0c085591d9e1e5c3c883da83033b1c768878f0f2a3b5c3ea8ed4827743b4887409d8006040409d81810fa613ac367809d1afa35fc2ad87e103de0b048828f750f0e3dcc7bb858105260e7426a84468fc33d5c3c787951eea3dcc3eac6c922611b9637281bb81820bb209dc13b03763b2a3e9c7d31ee215647b747d38a9e15447bc409d813a040207ac0f51da106ee08085511da104ee00186cf01eb46843c691051dad02762a78ece8007000c73340938bae2a7a001c1010006154489f40038126040404e800301ea04ec7628ecf1da204042aa85191d9a426444e8843112a1ae403387d3024204948bb8ec91d4e1f540218a9b2236007476388cb03751f4e08085550a323b3484c8895205a3b242fa87d3026e38f23e9c1010a323b3484c8895205a019c44e88430aaa3b242fa86b90fa63b1c3f08045015a43ac0ddcd371a7238f476a87871dae3b6426c81ba8fc33b343ead02d1d2200fc83747d3854243cc2088a3682773b140338519213222744218ecf03de2a2476840f5820203d42a78eca81eb02747674003813a024c08085191d9a01c407a8a9b22ee1f4c03387e100063d443ea8e568007040427580671d9a137c0388a9b22ee146411e86b92132225444b889d205a1fe44218e6102761a0c07f800309dd1f863f08f4f0aaa3d2a3f0c06709fe137c0388a9b0a3208f435c9099112a225c44e87f9108639843f085551cb604ec8b247e197ae1f848cf47d38fa63d342a78f4e8fa7060407a8071047a01943e9854f1cba3dc23e9c065047a3de43e98e5e830306042a787f683033dbc2a58f6881eb14640f281e31ef23d3c8cf8f590f2a1ab4032878f1efe3e040c08f7d11ee0c647b7827b0a9620e47438f68813b38ec07a81010baa13ac2ad8ed10f261e3476b809d1da938ee27f8ed10f1a1e4c1edce810b0103d676481010a963dc43c6879301ea3dd20ddc44507b6111a09dd02d00ca08f411281b9037642c409d83b904fe03ec3eb8e891cb600fc71d4e898bea00dc7504e5d8fa639723f0c07103c6235472f80bb01fe08940dc90b102761f847514e6180e22a6c73080bb01fe08940dc90b102763a943f0c0370fc13a1640b8fb89d0711641104e819dae060476a4e5980d2446a3e9c4dd017617d401d87d311112a6e02191748fa71fd43e980ff027644f2544cec722363a9a049c2d501251fde2aa8f6681eb3dcc0c08580813b1b1c898409382020a5c28c82d1012602747a88f5b22f23dc42a78f791f0e1e5c36391311f09027604982d1052e040428c80f51cfe3a041df90f3013a3a1207ac09305a2040407a8f490fee) (ReplayFast.packedGroup 6 0x20c2988c48f071a3d2a3a2c7450cf94c3e039828ca61b030c176530b871a11ba984c0c70ae94c1e1c68312a60b108c77f4fdb84b23f6c13e53038c6608aa980c4a304554bfe07c8185044d4bf644284c89cb7013472d52fb831a18cc11452f98c36494297bc41f08914a962338312a3931c5c38d867c8e3b124410f47198e321c7433e4f858a7e3e12149c51b05253d5e15a8f5691fb015447e508b8a4a422a346c68f0d19427635692a49ebf1b2c7af4f5980ce42724bfc52512fd0ae615c8f588beb14c42fa50c38026430a84dc68f213514160308504a38f12448e451a988fa46a2757c02f1d5d3df624791c68f6f15043db4f6d80be3df2584c0391ed908062ef8b08828708040a1459189c616421b2c24106c91f7612087dc85bf08fc16f485f89c2217a2b2c4e10ac94bae31a92eaa32f12ac8cb52c9890a4b2297ac61d0ae94a0e3519282a1fb14dc87e515580e2455286cc05321b13d561628f54a05701fc81548c180962302979c4b722413fb623c8fec915b0814456411d8c82047272fc0551cbd1eee31387baa00b020480250bb80aa42ea978c4b724cd480690082faa5df186423e85e30c8e409c93f52ed922a221482652eb89621f0a8e2c4850c36205c4858211238a3f82974c2812165465e3189196a5cf18c4252876b24624b6a972c4750985496e312925aa5c718d47e2891704520f0c3e1411d897a047411b52e18c5a191a070c0e1241d4b7e4618646a5bb18ac30c8646a5b7108c224519d83664672328c61d0ca10b2e1658228a5b3245c3e287c10bfe0f1c436415f817600dc0af52d78c66061c11452d5821a04e2969c63b25a31f3c32a52cf8c824b360868fcaa0b3191c82c87c28b5b17ec2fc84a50ed616b43e152cb833e12ec1f852c98c36084a960d2c10b054b1e02991d6a58b189411052c38e1a05e2960d0ab00f615f295fc49f05ba130c22992bd87760c6a2b3c047058e48321eac5670c250f4e1ea844d07a54aee14a87bc808301047b650f58b7e1dfa84dc38304b1422e036897e9d0f422c13d4d9580da3652346c68d07063a1a822c0212135365635c90f49b03070c8224311809a0c426bbc051241933f602a920c99df01e495d400d801a064a675ccef19d633f2677ccef1b2a0a6c6c04cef85460aa46bb4ceb99de0a7467552bb8416081c195811ea573077c05643118d3e0c44135520d861a48327c3c6a31f0d255e4ab80cd13614ade417906a8a0b148428252b5809603ba959c2050c12082c958c0ef255f013c2b752ad8556072c00052ab8536023a954c3e305194a9e31a822aa54b19fc15186d4a5471cc46b952a18c3612143d6529f9f8e131a7a6c0811e994a7629f868505523e1294dc85111014a663078582901318d48e88fc320cd1ac629386b082bf20240af48db8a56236a94bc1cd0b42457294ac4e70af94a4e3b291af8c6a46ba923c051248d447e033911ea5230184283528f875605da888c209041644421e0c3c117f14a3629c84eea51718bc92b51158b360ee402e81c522294a262df83f4a50f128c26352858d56421a730c6cb01023982941c3a104d14a0637c87010cf949fe30c91a8a4fb406c0259234a4f713dc2b15279835606c401552778c5a07f430c886ea48f0eac923527589ca15ba939c7550eae19f2938c62d23c24164323526f897618fc0d987bca4db19b4330875ea4d712ec0cf822ea4d318fc0d08230a4cf18fc0d087bca4cb12ec0d7822ea4c718649285261a4b615ba92fc61924a2409c323525d8c32494481386489007200c467525b8d423dd4891925981d2088a92bc22b207340e43235255922e3f14258921704561c3c0788584a4a718f42c2525189020334109524f821214542c0524d85060fda925c5b90afd1eee24c87baa3eb189c8fa52358c4e48d2924c169076547e623a91f8a427218c90952478d4609ba91cc627247149160b0814ea41f124490752438e0a15ba920c7410b3148fe0d281f8a47b2214300523b8c423fa291cc169246948de071901aa46b126410f51ef8c3e47ba919c4c524633f043e1522f81c60872916c855063548ae90991f3a3e60bea914c6c9051d489e30b9018a44b1d4466c52238b2a053a910c5150afd1f3624687cd1c31487e243843709b5487603c828ca4370b74139831ca433450c80283f2a42f12c490ac6350f890e1e4318386a42711ec126841b0715484606382faa41f05a410d520d8d3e09aa8e2c1512389482e30f87cd219d482624384da860311ec1ae8401049a0e148f98300a40f1a7c134485b9052216a902c2730635480e31090cea40311441c351ff8baa07ea8fec6a30d3e1efa8fdc0e3001547e616e82fea3ef020c16c51f5893240ba8f9c863109d47c631b8654a3df1f2486751eda34621f28f5c287216547a63ef88a29f6b1d747da46fb8e061bec33e51cb8c62472a8f3c76b23cb12943e151e38bee17322d6c8b30b594786316918aa373125c8dc51df8c3a194a8eec25d0759476e08280c4a3b30d9c1d851d78d3a448a8eac8010f55474e3b2817b07ed474631a918aa39f3fac3d650a3a1461f0a8dcc61f23714736362828e9207221448151b98f9246e28e5c76b0f8547260b483b0a38f09741d751c58e960ec28e1c273079d47061ae876d04e60f3c434891d231532ce3b68cb2a37f46ec7f051bd8bd241b28ddc7511929)))) (q (q (ReplayFast.packedGroup 6 0x4c6416e8b8716524b2c9c3919ca693117c1b486df91de3f2a045d3b10e0e022c21684390c460cfc1fe844910fa205c43d8865122e3f1425293490dee15d406393a716aa2dbc8e593190eda2e1c59487c10dbe18fc05ec70f01794e9e10993938bf21f0c3b68cb88def302498493be81170d349d886f70e0e054417784a50116188c8c09393274e132443e8817084215d459e80c7041d4e4e77b865d1de215bc4768f75115614642c45349a69211dc5aa93bb16dd1bde9d8849327260d9c9e183ac8deb440498c465d8dee197437a5393867e0d349c943cf879e1f029c9d3b7276232e49a4844910fa205c43d8917277212945aa876d08ee4e4a9dcd349089221f440b887b10ca245c24984a527764efc9e183ad06b64ee29ddc4a527754f0e38393c186164caa9dfcb3d0eda4e4e9c98212a76f4edc9d853bd8e0e4caa9dbc707276d4eee2258477167a4ee63b691c2a76f031c99553b58c7a4012952c48f254a0eb29d9d30f1f254ec60458ce2a75f065c47753ad88921324205847518790b6e1d6846f04960b6c17d53ab8f7e49cc94dc2e90dcd47e694d91f8a75303e41e253a788ee108459e53a5809e03ba9d1c24b075d4e860a8820f019a313a98fc48f263d4e7663d827319714c7e18987b1076545fe98f917f1cd14e1e13880f106354cae31185749c6305ac1d64cb589864b9423b8b4882f31c140bc4545983e09cc641408b914e022a05ec0f10b05022e05e87a70fa2022c1fe8479094a131c43e881710f6245c216833f13a6472c8e8938726e1022e1fe842d087238c423c84a5098e21f440b890b1832220444f887b122e3f1463d932b263203c49d085830afe1c3c27f87c50f8217e43d5876d16de32d496487890f0e022c0928544a65711e425284c7273a21ea718c43908f20ff425284c710f6245c43e842d102e3f1463d9319274238c499553a18c5219048c58bc89c6330643848c7b17064b240638573273a03c409181250afe152c718539f824a3c9a9cec4a519721db436f539b97ee03e45cc5399891e42ac834930708dd4e5e037807703e54e560f387bca72717e43e140bd914e02f29c8c2e708dd4e2e2848580a6f74dec61e53858bde07ea99cc1a50a22173a05ed339017a11e4252938506ce4e2c264538fa5d64e367e18228a71712e443d887d1f8a245c40b934726ba18d49c4d2eb22ca08a29c2d339017a129423c84c910f621f448b881713a6465c9b893850c6a4e1e916935ca70b129423c84c910fa205c43d89172316274a9c1c24b07654e062108448a6e34dc45c3537f84924cca9bec40713e94ce619f80bca45b068408e517ba0224b22130c6030ae908de3a587ab1fc217e48c58b6e817b4ce405e8479094a132443e881726fa229c2528479099221ec7e2931910fa205c9ae8479094a132443d891706ce12ec965819f04e209141fa87650d921f0c3e086290c621c3c11b80f100f248b41488c530eee098205ed33906ce02f48e3874b08f21294264887d12161eac7bec6151fd102f623c8f7d16aa129405e84c89efb4ce4250848f06ce11e4264887b10fa3f1448b890b238a3df44df917a9efb0d9c25d92cb033e0fd43b286c90f8618a42fc82370f5604643a58f7d05210f160ff8fc510aa0f14436537d98524be44538b54a673229c99c537ba3a22e9a98cc63526314dde42a8b4905ba160c387936fa5b20c7299cd377263a11e4264887d102e274c3d387d1267145ee9538b2885bf06748bd40bd8c36123c177887d26de205c48592c91fc21eb405e868705bd4dde1a69376a6f301bc05853778f4e4dd63e893491dfd4dce076821a937f2ca407c8b5484c311e4250922d209a2d2443d887d0c36215440b890b238a0c6c10887ab0f5a11640a8874b0dd21b9c1d98261137d4d561b893551ced1f9e3f38852a6e34be4629535d974e4be459450b798524be45aa49d3a6ba30f2477c119216d1b7e432885504e6101c4e942df8dbe0b7c47786f2a6df21f443d81fd238a0d6c43643cf88a20c5c1e7536d895a08aa9b5d1c516f1452e08d914a822f186c24293610421044608b8110a4b305b492c536998e232b4606921d26cf10349b1530381f212b498153659cd6487476d536384e63b6a9b0d0111fc14d7e428881aa6bb4be45b7534988424d224e9d1c308a20c6a4dfc9bf0cfa0b744e947038eb20eba132c48f0e060994189535ba38a208a9acc07d052148b6250904d05ba48b443d5357841615f42c1850d023d4d5668982ef091e0c3c2378e37060e0c0c73a8e670dba1a2c01c825b10624d4e47586f2a6a31d641d8534f82ca05b4015534d8eb20eca9a5c42308162bea9a4c40b18113ff67fe84c8a68f067c08e53459f8e13229a1c4a308464a7c96b53418d461d6299fcfc704554cf6210842315a146563549194a67712842518bb0a673102c77f4111822200aa99bc7bd029a06f23a4c36b0e914cd61d783b11383014413549bf937e270433e48139026220a999c36900550f1618d83c5044d4cc6241861b25f240443d6532f90fa205c97c532d82ca00aa995cc4f25f22e0a304c609256615d207ad00301ea11ba994c4a3093e2f22993c04d1d3d4c76250931ca64b4be4991cffd08914c861398e68a63f399c73982a9053a37ac9878e68a63b127c634531b86d611ba98cc0f904554c5e0c68226a62b4a941da531391d6) (ReplayFast.packedGroup 6 0xc1c24e845f02422f4425f80f92632208c413834d0ffe3034a108b03010e4a4c1fb93691bee40fc3998e0aa843205c9f0937526d650740f881a7199e507e3b591aea83b05440b48b79283712147f7536b860e117c9f0937526d550662858580a82f31a45d8880915cd1bee37d94158dce19f2a09c2731dd94c8607c9320860f4dd41838ccaa71b12c431a938d242d0c1e19e8306a8231dac65e540f86ce0fc2a06cb9915a22024604540b8c8250263de80771f95501e247816d01ce086aa02c0ad278e011410d5403840e08cc11753c7808602b29ccc8ef045d4d4e604939b173238163b691ae940b14249f64331808602ba183ca05060e0aec7a683e526ea123c090834f18e230347028367085a0f8c581808726a638246fd8ce719d237b42d3846f199e49bc5e8833101f237aa9a9c12118e223dc5e893ff01f21f4473e4e0585763034638827102420a3490e807d045e2f4407c8d1519de4c448bf4557a78e387a183d375140a4e642158429181a10b4581808706ce123c17783710aae37d46738ce9061e4c442378de91be60c1c01c829d1c063804345872904b6381441886dd26a5155e9ba8a05273210a42158c0d024210b41b3848f016a1f446b98d751dda0c3c988846f1db20c1c14e8f390aae15ca9f6c63d0af94e661a693ed140a4dd41a78c71195a09cc69f8d3d26223b149cc8df505523b943998eeca73311146388cad04e634f469f812128062f4407c917f00de1c249cc5403995a499c667876f28031dfc77553ff80de047c00988cca7db4dd41a78c0c857f0d9c15f93eca7fb1b2403c8290857f081c1b3848f033e06bc9b482bf21960c0c2378ce91a8a0aac6ae53fb810e10346fb53f9878639ea0dbc121036e31a45e48afb1d5703e404384251cd637dc544c06f27ee02b20dbc121081e2a2476d827315ce021c0c28df71d5601c40db9368a7ef004c08f4a8995122ec29f1ceab1cd601dc0db93e289974b24265812aa7eb18cc2589197031a4e329d8d3b1054a0a7c76253b19bea0a646f9503fa07e0a8414f8e00a07f3b941558df49e9712bc8e54e8f854e3b92502c34f069a4f849ba848f18e228145e884ad05c63d2c7478367207e2de49ad9318a07f123c1028169075a0c2c181903e9d1f31c407c8c0d195a48a490e840f0eda3a3a7a5d375140a31c45e880f91e9632b41b3929307e54dae24780830256031c907936a9e974dd41a68c0d18e22a2613993da85c731c45e880f9181a123c0908b03010e0b8c1388cef1e960d9c5448ce927ca37aa7a5cc0d195a10349b242e39606123c7a5836707e24da46748deb19ce11bc03b82e3023d4da62478071276202b27a5cc0d18e232b49b49320940b0d347a58a0527e70d9c9f8c19f27da4b2a502c34d27ba28129f7cf931c3e0a947a94a05a6ea0d346388f4b26ea32b4606827314022814776873327de098c9d7c6410f7a4ebc7e553ef9db63b941538ec4a7d71f442078f929e974dd41a68c0d02422c0c04393eb27ba0d9c7a593ed87ea1b241488079045d3d2e1b38a89040e123c0d782bf19d23d2c8654a89891e2a249d8c26327614fae9ba834d181a2c0c043812118e228149f0848f095e4fac1b383f307e21d940d781a90366333c31893ed16f21f0c8e2891aa7db081c24793ed015a427c674846ea7db123c131816d07594fae9ba834d18e230349b3cb0326ce32b2677ccef1a254fa603c807d1cc94e4e9c988ee998b022466253e788222c0a3e3c7650f8d4f96198846ea7c7350c735846f20d301dc83453e1a6ea0d3c66953df80e6442a9eec28d243a01f411753db881e3b6a9d9d3b31c454dd62609374a7b34bf448a5375867e4dd29ebc82701f2216418d53d583660fd29e9c18507a14dd6671834d26ea31ec0458479094a132443d8fc526322f74588926f25ce337a9bac08b088a4dd29e4d1cd27914f4631a9066a79f03b49e6c6250ae94f2e8b485caa79340cc90e8580a78f385414e8e34a78b127c20484c6a787048420f8c13016a02246fb53bfa6322f929ddcae72632472c56293b9a4de2c521e6c31b08a20f329d8c0450759107e9d8841f081230229d8cafb080e2b429bbcab9167a4ddc0438df6a5ff2c646418be525fe32fa9c9c369028a0eb29bbcab908122dba2a2c545197d25b623c87aa92d71e0c6ba408b811605a491a93b0856f0c6c0d382b68def17fc3e145bb974e4c6461442db88ea0b6a15bc27107ed0a1643d844881174ec4045828507fa10b421c8623094a32d443e881710f6215448b8fc5276e1c1437b82b70b762d545a48b6f263209cc16e91cb16520c6c5c3863f01e24dda2ddc917094a4e4c9288c4e850b022c9d88285276e124c25286230e0a1efc3aa8757099221ec7e28917056e16ec4b6896b268e1c6459491cb254e2e1c9d0c0f11a6d16ee25c8367094a132443d89170b764ba4140819f07e62f749c3c76525d516ee2498367099221f440b93a1075a1c1431187bf0eae09ac0268574856f32e43b692eb206a2f72142c08b276e1294264887b10aa245c7e293b10926188c38287bf0eaa4ee49dd8367270e0d9c311887d102e21ec7e284930f424e8463d83ad26322f740cf92cb09760a1415b83f503ee1dec2da85bb040e184a9ddd3b717061294264887b122e4e4c63d8fbd189d4ee6045812106b14ede23b847516914e1e5aa8b492396)) (q (ReplayFast.packedGroup 6 0x16ea11bc7af0e9606dc25789d3137e1ff470e8237103a2ca211bc48305ba4ea498c89091052248411b4e1d9c0a2f92677d35f05f523b64118827100a216495e47fd8b7620a4490937a8f5f1d2c0db86f4878723b4243874b036e1ff41e184b725e2405437a87af033e3a323d7c0f10efe48743d78bef167a302460e80cd0eea394a3d7c4db0e66432c70e80830a8a09cc61e8b6f0997033426546f599062d549b090b6878723b424381b707860d9c25983ad0f5e03c46778e8d03be136c39990cb0de93a361b3940f27fa0fd2677cbb1096244023d7c3c309661ff447684870e9606dc3d78cef1d1a1bd62578c1f17de2cf45cc86f525f13a3626d8e671cd61ccc1538e7299df06dc3a589bf937e03e45f2881da6c24d723d7c1b719062d545d890b70c3612142588635102a207c7e2891504521ebc0bd86e9281e15d47a6881c878723b40db848707863a34078921d26ce274c2538cef04e6387242dc85b0635387626d93651d8a1ccc7474e1798ae03345c54e0d9c2e38341538e1c878723b40db84870242117c24e83ad02d63a34078921d26ce274c677827326ca3b149d882a700de077c0588ee51d521ca41e18a05280133be60f8bef167a2e6424182dd19de4be2746c7fd036e4d549b389d31d1a0a349148e6b27f24fa2746ce371cd209cc94947fd91da121c0db81210ffa12dc26d87331d1a0d9c935819f259601e4a014e8d818e405485c816b00860eb4865835b183e2fbc5fb8b3d18124b2424282dd094e07f419947fd824206dc476848722fe1ff41b383ad02d642e40778025004e082c060846f0c0e18343d187a51cff160c38d867d25021a842b747fd91da4d5409081b7018e4d9c4e984a70ffa04ac74680130022047c73f4e8d818e06dc9b389d3094e1ff40958121217203bc00d8e7f851a4d4c1398e8d054a39fa3fec7fb1f8a4efc3fe88170ff63f1498c935ca6cf31a42559100a2ff04840db88ed090e117c24e84b3075a05ac85c93552202274c9a9827322fd44066418bb1216e44049535355a6aa03e45ee5355836e320c6348bb127fe42da476c1b7090e1a8c1358e5f075600540088047009a23b426d87310ae54cf681f8ef526ca0a8c6fb529397de033459e49d3997e274c5e48815095e3aae7e2931899df0f1440a48ed896612dc14681fb03e207042f587590cda1a549a988aba07e37dc76d82a31de91bc61d192348c1f11dc263887b10fa245c40b93a6859718cc16541b7869a06da183c6e724e506de1838707067e0c1c8c08c19069e06dc1838121284a332c1fe848f2586112444087ff10f6245c7e2872b074211141b387a10de222ac18782070c1e4b02455d32b060d1bc6230849d0626031c9dd91cb010e04ac07885830c7a337a20fd39d18310afe313923507461efa131c19d123106de19f834f060e1e843d3848f05de0dc438388ab057e06dc103826306ce11bc187830326ea23b477b4263857e0c1c1a787070f4e0bbc1718ef704c630345fb8ad12786146477f872b0e663be477a86dd0e2619fc37886d511d62382131c34f060e048415f82e3036e22ac77f873304c63bc46fb90cb02520c2c72042e3883e4dac60641b7857e22ac183834f0e0e1e843d3848f05de0dc4171933d1a863bdc0db836708de0c3c18188ed9c823b1c01c868b04b620c641888eb0cb906de1838121069e0afc45582e3267a1e8424781b718122b449cd8b99030a4f8a0dbc2bf279206da15fc8ab02420d3c0458c0d18e223b415f8cad081e09cc9ee8eda91db0d3c0458307024231c4455848f17a203e494992c306ce2f443d0848f0e564d546f68cef27c922ae183834f0e0e509475584bb26ce4cf477b88ab18122b449e1876d25ce4c1477e8c1d0e561ccc9148ef91de23bd476d867f0a12422c77748ab860e0d3c38394251d564d9c99e8ef70f4e0bbc77f872b0e663be47788ef50dba19fc37888ed11561b4c2c453678976303463893eb26cd3aaea12849d069e3aaca138bf715a22e6496d942b9f8e4c62a14c29d1db5509ea13830702420d3ca128eab267a1c1c77b849d0f4e0bbc77f872b0e66112477c8ef510f61b7433f86a91f8a245c37888e7277641d447886d32396021c28087151bee3bbc98c80b50a122f82a13c34f097d3aae0908c0d160631c47558bd0a84b0d3ca11c08b19954a4e6388c0d252632b2145d27300560a2c0d7940ea83b03e470253fb981a2c0c9fd8caca7ff20549f0c91723a14e3e0d191eaa6eb4cf4606842516054da63b6879aa63f12dc26d426391ee4da40388467278e02b41318045263d4dae207842515f50afe1b382bf25954a4e139840f26c937b631a84b106ce0fcca0783218eca05ec9c74307a6ea0c1c19084b519950fae06b80c486430c1c1a7929306420f7425f82bb27c10c861a6929304e24dd41a78c71060e12740908c0d1e9a4fac5e884bf01f24c641f5882726d621645818321010e1c3c2c08079023e15f4009863d015a333c0c38deca7d712ec9f0d21d051a01f448c536ba5264dd41a78c71060e12749f08bd1097e03e498c83eb1046209c40b87ff283a4dac0f85293869a4a4c9ba834f18e20c1c60693eb097632b413987d11dd94fae638812117a212fc07c842d16061f440438e0b27fe39f2949c34d069e4dd41839293097632b46388c0d04e64faaa10c8ef12314a4e9ba834f18e2) (q (ReplayFast.packedGroup 6 0xa342488c1d114e501499e53c9896e4bc431f94091f960a34a0280f1267a30629e1d36b21da0eb29ddc16511de08c29d9c1ff01f24c648d78823104e201442c83c70635216e0ec885b0fa14eb699d8475099221ec48b8fc517622b9c96b92a7242e31fc9d3c0f126f71c3c69b4eaba67611d4264887b122e3f14090937b05ba3aac5e48625232e385c1108be10e1e18f4960537b97622b9c9e88c6890b74dec2598c7b095e48a416e885b17b94e2631a84b127114dee9bd823706a6002c063941727464efc5ee53899f8a245c9c447fd895e1ff29bdc2371fd2180c90781d902421cac960536b875a1a8c1d8534989760fca8bfc641269140c603f81bc83b307648188ccb22fe3bfa73fc5830e2e39fa9b3c84d26f6201220fc41f263148466218c5708f20b6c7e385baa38f50ac16d5031914e08da0ecc237092205e40ec4d7782a248d265ac67f2115107e4148452879b0bd440241d9883e07641e68353046e124498f8cb5158a2ec40db8b990496021c1b3936717910f361a9823709224c7c20f8cb5079a07640ff81b704960d6c1b3941705ba12bc98c93ad1046120c402424b875e1a7c99a41d9879a08dc20f8cb509224c7c6bb81d906a608dc248931f036e136c5cc8bb108be12cc99a8bc90cc209cc206828f1db507661a982370922136c0ec823709224c7c25783cd05ba107c65a845f09660ebc98c93ad0496208c241884d1be20bea0ecc23709224c7c20f8cb5079a35dc1a98635046e12445fb808709b6117c25983b118d205440c29067081a209440881d89aef08dc2488b1915ce2b1424182dd095e4c640ff8823109a20141ad83af0c4a092c9088574879b06dc11b841f196a2b6c6148491263e2e9c25680f90b76209c412885910d240c41a984ad17de0f3461e8367075e35dc1d85031836e08dc248931f083e32d456d8353036e30a45d384ad0b762094434882710b203e411b8491274e2fbc06383cd187a0d9c1d78e5f0ae532d68e3845f243d1a6e0438c1e883f08dc248931f17ba0d4c65a936b245203e416e84af0d36107c1b384b32632209c42c831b04e240c41f9441f81f20b742579319104e216420f831aa6d74dac11b80c727990f360c28273081a0f3248fc12b05f6216448f536b86a606dc11b936b196a124498f93bb27662e642128efea76706dc9dd93a705ba12bc9d993be90b703e442d53bf81f212bc75593530ff6021c09553bb895e06dc56d8ac527460b749d9d31901f212cc4138ded10b220729d6cbe525fe15149eb53a7895e2e9c5f780f90b76021c13c53a395f65074562536f81f246ba9b5c49102d2483c90f845f06a60eb435190ec9be3031c0054cb5846e189411b8491263e3fa465a84da84f337c40954237846e09e49b0c49326b7188c38287bea3d3248441492d6a16f245c975501584e20fca13cc2791705385e257885526dd0f0e0d9940e85ff0d4c72f4279846e06dc80a8e1704f20f0c26084a108ee06dc62b82dd26c23f140fe8371263221b45f2835b0c824dac22a8fcb01e20bfc9ad50158c3609e41e18fbd24510f0e0db8477190642dc1b1c81710fa0b6e25284c884f307f411b81b706e20b6c6698c711886121406682dd25f24d841b1936b08aa0bfc07880f9202a2f4213bc27904ee47a216dcc7b090e07f411b81b72746315c70b848105ba4dac1ad93610786315c16e82daa6c3120440a884b041e4d8417d536b89020ebc1d8824b02a24daa9d1cc7b090e07f411b84852452033416e92f9273b205440d885105f6092c1d7835b095e21b29cdc425010e07721e7c4a7122e21941e7886ca7070b7417d537b86b64e8c17d536b99de083a9b3c40d04e64eca9b0c15127054afe03780aca57b15d482bc56f009e42e265ac4b3282d0d8e1ad836710da129c65642db894e21b211bcb8306c6124c3d08237036e048463d9229019a508c82b8ccb09423a3c1b392bd196a350c7208e6b140621f485c84bb109a012c16d52bd999645fe2118b10a0af31ec07880f9199612845ee90571d1f03349a5860e998b33145814a039c8239ac37ad0ab002242e21b1c2371d1e1d2c0db917f0dea4af4066848103fa0dc417f92f91632334c3e8930485ff12bc16e88151036205c266885510da1ffc428887d063e0c6c120812b05fe0bec389871100be0a6c345803304b220b441c827d06c64afc50188d0a57b1d2c11b81b722fe1bd407c92bd01e23a3c3208fcb097612743e8936125f22c649828cd2a6c31d2c0db881710fa38749d68cd2a6b74be467152bd9c3a2f928bfcc4318ae30a423b84a109923fae7f58fe09d1f1d2c0db808b19a6387462142379d1e08da754c48722fd247e14d831a8f5f12dc7e543c386ce32fa11bc7af046e4af45c58ea9123e4d6c1a98237023219041e18ab902422cf404384250e561cc46fb857d278e45bc2b9535b896e482248fc74b036e2d2416e84af090619042c1870f063e215c42c890b123e1eac2fc87c49d5312dc75453558c82160a95ed2290e96387467152938d8e1df2914c1b7189d45fe3e584daa20319047ef4ea981e240521e1c3c31d1f121c746c7cb02f10f0e1a983c2937f1334490481d84e20c6a3ecc7d9012108de243874b036e1ebc25789bf046e0d9c259881d05ba3a3470e885b17c93a362578b2910b737b498c827110b538769b092f8903b06dc62b8b4926b6) (ReplayFast.packedGroup 6 0x40b447a87150dba3cf47938125024e395470583110ad602d476c8f0d0a3201021cdcd7312d606dc215842d03b212e41b381210c6a12c49ae93bb26ce3f1448b92a704524bac0bd876507f6408c1cd8e9d038a382c755939f1ca94d76258812118864bfc23c82db1c1621ec7558fc51caa4e7c9535195a75a07641a1931b03b24abc25c8367036e4d745ee81d906ce12e40db93b30906124410281d909720d9c0908ded27120a1c43d940505b646546749022a6bb4efc5d38bd126ba120c1b153bfa7664e249ddc483102a21ec97c82db16f14ece6218479094613249c4887aa75b4c6c957808b17a2022c0ec84b906ce06dc9d68b7909224ea41408deca75b022c0db8c4303b212e41b392f9271220529d4c1692786483a9d1cb110bca335a9b8d3e112114abe957931b284607641a18444a6cf120c5818ab9265f4cbc16d534ba6964f9a9a9d34b19594abe957933d8686076299dc4c71f8e4f42957d2af26360b8c995c7d11dfd4abe45381b7255e4c6e1a381d8a55f022c6218cad17a22de49ff92f8a4b31c7c2c14e1f8542387a914c68d0cf9484617380d9018946ce24f84c2a1ff1424726c63d279537d67ea87c493a70b9c06247fd875a4dac13547bb8f4a43fa11bc23721711bc60d781a900550f26255863525d60f24114468d8f464c6a11bc04b009a0eca0ecc1b70242076411b842908560d62307ce011bea0a746f9439d9c7e392c6f482a30c1d08de11b839d071e1cc4995460f9c7e392c6f48e3d1c8e3934019868504b214fc82488df21390e7611b849303b20e3c39882bf073a076406383fd18f62e0c257860f1995151631183e58e0a15d21cec1d909b208dc1c7c49302f10ade37887ba846f076411b8399090e0e6c1ce82b7052e1f4476c8e9d1e8a00f4347909b05760b4c168882d106a41247768f391c1620e43f788df00be1ab413e87b7255e1b5215bc1d9046e121c914423783b208dc15b838f0fa239541688e0b02523c9a1c7c1d924520ade11b81d9071e0adc09484d91e4d0ade11b82b7096e06dc0ec8437086a0f9430187bd071e048426c8e0b016a395c28c804700923b647868f270b1246cc58443e5871e08841f292ff019a2ae40438b3c87cb12dc09084d91c1623dc72b80490ae10e3e26c8e54856f076421b81b707ca1ff4a0b80cd2746002c4e98809165108de0ec8371018e08dc1c782b70a8a0a5c3e882bb05a60b441628eed1e72382c76c86ad0d0a00cc12c904911be1b5429f8f268a8b496415bc603056e06dc0ec8121086a12dc90894091f960a3426c8e0b1dda189497f8121217215a4016804b009a3c9c63d8f0d1d3a3b64299829b0d1a1514604438f83b20dc41c79259052e1f4415d82d305a20b147768f391c163b6402f86ad0d0a00cc12c882d209220e446f827d0daa1504957c52d0eda3ccc78c90f51e8d49660ec9229856e11128cacb03010e303234dc69b16313aae9e38043003603ba1c7c0c7046e081c0ec84b7071e1c740b6816509b235d480185ba871f04840638237056e076421a84b72422136470592af036e031c11b82b703b210d409084b72422136470592ff040e35d48018c7b24520e3c1c68e9d1db23aac392872f0ad63d0479c8f0d232a3c9a755c1d9071a3b641ad8c7b05ba35c46ba81b7095e3cf475582f70c7e21b43bf881524b23d1a914cd75036e048423780c101de0044025804d051a0ed49148eeca5ff2b6c0438beea55f2bec0438c08a32b14cc1549194a4b31dbc9b88ce4a4531d2c2a2521191ee47e603893c69d57081c7fb92af22fd08de0db81d907fa0f9411b91f926761124908887b10fa11d49d68eab1f8a205c16e89d325fe4ea49ae51f998e2310c6698cad17a212bc16e8483276508de0ec81b7024208da1f2c1d9086e10d4a0b935327464efc5e4876d04e613647a383e51dd940c68fc93dc90b7189424892588ffb1ff461445458a8a09cc70e8b3c89d71cfc80b8758856f07640db8121086e08de21c835883b30adc11b885b0c4e1e842488205036e48d480d927d02ca07641b384bb24de400c23784eb01821efc17687550cea19ac015877b035e0fd20ecd229046e216c80d80c7246a49f491c81d9267a0adc31387a1092231ec25782dd199611d49ee934b10fa35049b3872b0eaa059410293eb0c823fdc9ea88ef277640c42c053eb8ce227d43be876d1df94f5631f88ef0b0522ce45985a8998b165430946df86ce12ec9ea45bb8c823fdc36f42b798f616ec16e823710b64cf480d82b717ba12bc06380f905ba4c648d788271f8a1ffc42c887b02560c7c38793dd198a1dac5028ccea7c714242be53dd88ea132215bc4af01162f4407c9319235e209c3b2876d0ed6216465682b7199d16ee63d84af036e4cf462185bb01163f1456d93d790f64b6a113cfc510aa089c18d817b279309c41f8533d90b61f2c0ec532d904a20440ed48778922081431288a7115a430c996871c90b7216c0ec8237036e048443b87d10c8212dca0487330e560d4c60f933d197e151414693da90ef31ec42d81d924521f440ec87330e560d4c11b84b705ba120c0db812110ee4cf69378367092219047ef87bd281217c4a02857d1e9a48641f985630a161dec72f873f075d21de257849127921dfc65c8491279212dc32094091f960a34078933d0eea465c7758efd1ad6248c1dd8876a67b))))) (q (q (q (ReplayFast.packedGroup 6 0x2722a3ac61712d951ce4a68a86a8e312441029333a0064ccc237546f83f607c42e085eea8db21e4324546b81261424a34c5df1531519e33686610eb11c0e12182490e0551962f18ac0a8c71d2c9ecc47927b225b2a30c0e325891c0e33d86690e05517e24882050ce64c34346545d8bc62bfaa2dd29f04555166256928a901f2e4c2078bc28d671acc40753518bbe33028e1c4a72385495e31784a324ad1cfe1d8873f26a1515e1b488ee8a87178404485870a8551562eb85df18214d469b59350a8a704349345451821a49aa7eac4a51faa472aa27c4bb259d513672f92072897431c2b953d389564f4a966c641096e4b32a24c35d2801511e0d1828707ed5116863917504353d861268f6087d30fa481154438d461d6aa20c75d1e8a50fe6718751193d009e9fd80270cf94fde03793f7015d09ee13d8c0918020ffc606543d81ce059c10d543b88823bfaa1cc1e30f7950de02380ac9fef008c00e811e8e8b3fdc3a28612a08b0a647664027a08a009c08f5411a46a0584a08926aa86b0934606543383fa07fc59454238c4a059ca1152a783324a9aa18cfd5232d50be0c690a4a3f310d490451c1880212bc8e0437583fa47e41ba8214a6e712549b9542d896e23da98cc4af263150ae0ac8b82a85310049b154279c82431c763542588e60e22a11c0e90439505e23984751865504693e81108def1acc35b87c0879f245c37b83cea81b11e43d64191922e06442ff918aa80b164c309426391de098c015507d8d8e41f27dbc76b1f6d4f4e9e8882510d24f4aa00c2dd08f620129e9c76d06ba100c9e951e9896247a48e55353a46a49f40ba52e981e24d4a190c4b9050212c431a92e906420fca1bcc84d100a0de417e50159046209c402885906b6405418d53ff8c8208148018625115a05342dd52c3892e4b0a804c47d20114ff6350875ea7f7009400f811ea79311441ad93c906350f4620183d0a313129c8c452ffa5fe0e12145c47d02b20a2c8d453f987fe46ca9f5cfc123a14cbe9f5932f19214fae20b840519594cee258933aa7cf180c2c14df5894a37d29ddd3bb0f894f5e933877ea7ab186c9df53b388060e120cac473275906461ae93b2800f06540038190a79714242b053bb890a4eea9dfc415229246a29ddc91b12463f4e7558fd29fdf242440a847d1fde0dec7f053b38eda0f3a125c61b049540fe81f887aa75b129495753a98e0a1ee29cfc87b2723245c8e5534b9f8a245c41e921701e24d2a17ac2f510d94dde29586b912014d9e1c3885ca6bb0cb42c1535382f61d943879006a6971c3c19c533d81e246ba80fd01f041d471e25691c6a57b188c38292bca65f102c64544d588aa3f2a1bac37d06ea135417d51f988f647e297fc86310b90cce199820ea5f70ddc17d52b1890a4cba804d00910fa4abe20b84c69d57121475552a786da4ba28fcc815103621b4428837388a20dcc17d50a589561dd48529196a07f3f1441e424b84963ffa755c81712163fbc1c08fe09bdb01140b7494d89524bea3d8c7511c39143e30d91a523a10b8e40b821085172064431838484f709ec6458413195909ee20084071921092e48984cd235106de00a801d0159022e04584930a1e48d40db81d987464d6a0dbc1d9068604840db808b0926143c31381d905c612e41b387a1040a48e491a824b248e0a2c9ba8ec702f21ccc811827b056f50a477a428ba46a0d9c313824b248e124c25c87a1040a11bc17381650f76400c93e901b24720adc811940f051609ec7638edb053647e46fb428ba81e0d9c1f9894d24e600ac14586bb00e240fc6f68b988a1f022c2a281b703b2022c17184b906ce124c3d081210c461c14287820708de0b9c958450f8116124c09081b726b61ec40ec834726960b8c957842b1d56332c1fe844910fe1f943ab87550e961c1495384b906ce1e84399872b256611bc07a902305ce0c9407780150022013c97f83fb0d9a06e428785c127464c6e78d8dff024e39c297fc7650d8e1e6c2af93a2a55f022c9a581d905c606dc0908545068e12e41b384930f420d0c9ba8d43255d1ec61c7808a856f124c15b84da85c7076481a82e2864f1db4a0842e381160b8c2a2427b89261e843d38315072e491c3d8902308de3b1c77b8edb064a0c9c3458e6b1df2019436e86b304f620ec474c8e90ddd0b8e99e82e29d1f42dc43d42e3a6364d2c04584930f4207640db82e31d1e08143139235088a05e43998ef5281a1cc43df8397248e408ca148ec69d1f4d2c98d82e3036e0484755844527f637dc99493771d1e4bfa9a5d42303b212d490f87cb01154abe9c892aea5c711d417e52b5922e47924d6c76d233d092e249824b0f7d25364a6842513594abe95a93c2a54f009c00c80ee9c63097c71851a78c6a12c4114519589624b8a47ac043234d20f625892a68117076481a808a8d374d2c9a940f789224ea2045c0f72636334c0458b1917ca128c0db8c5708ea23d41fe84c310f63f1496b8ce5107a10ac34d81d902421f44953871f1c1603c49c580b491eb076441e84b906ce03dc98d8cd301162c645f2938927ad20f607b931b19a6022c58c8be5094606dc62b8475197e102499d439b8ffa011c1d640f7a6364abc8ca87d117ba35cc4b5842b085a076425c836707720c54090839b092211bc8118327064a3bb47a08e7d0d6603dc13f883b107a) (ReplayFast.packedGroup 6 0x24c32187310e6613649f387d1262a1d5c15f949b09fa15d215fd3e7262a124c2c084e72832158c15f84f7018315d4077802501820c1a172c67d05ca1bea9bfc47720c94d8681a8358a6af024c32093358e56160a98ac4930f7d4ace31691e4a4f7117c22a83ae852347349328290a48318b4252847520c948a602d80fea1ab18b42529064a147189c3df40938e56024a708c60d0af907662428c44818738440ec409381260d3c0614fe7a69e087a061c093091e030c32187d10e0e188c9ad949b0aea1d5c27e4cb588ee084a653c81710fa2cde25284c68deb49c46534435a4be2c8a192c47905b5076678d8dff1e5214fc3d940938186190c049832503b10da62ca8368873b11d416d41d986a61f42049c6430186076419287d1086e121c3818fe7196a522c07883710e621ccc1a384350dea15d42b986591efe51bc0a888ab073a428c0498bed019a2cda851c62d0c8e230c4628fc5102e428c41e821109022e327f3c43725e23f9c9c24093a8d64fb404950a3907a2c6a59bc5df166d2fc623b8bf0a0b3069ca074fe78c824a5470d4cb5886e3fa40b4946f0cb1076606186430e6207641a98cb50fa1076639880c303b232d62498623257a49849ad41d98e661cc40ec80c30c861f44243834709a210d465a88ab290d32d61b88cb51fcd10d686a84349fcf190c2fb930b217201347088a691e36161c3d94cb58c12190c2fb885b21861894930945f292e49d4a4c84351efe01ec7088cb49abf521ca40443580f20a4490e866106ce1d6499a43258926188c95e935b0e0a49820ecc643064a10d43e881d925790cbe3168648864b190c398873309b21f443c1844506b2124c1b3832f064a0cac23792b31abd08de24982be83b3124c0ec92348187030c1a6823687cb185c66643d78956428c1eb423781861b6411b864306a61f442af86591fce13dc85c83e49fcf030c11b90590c860d4c3e884930cb23f9a82cc643018608dc36c85790ac12fc631684a520c52cbe57f85d9199128de25293d887272c4c2ec8ce0846f030c39883530c861f44914864301860d4c3e8850906861cc436c82970a3228dc21c81fb046e0e4c1b3903305b128de32187d10f4e3d3c7948f2d1e561aa436e867f0daa23a446f47b39e5237fc7958ee31d9e19fc84e8033146d08de21c84931c624d843d983e5114e42e2061c237069e030a314c76d16d90c162eb8bda818708dc24780c30cb2190c3e887070f7e1d5c3aa87330ac20f949e085d5067e0c149e786e70afa281431486410be2458c013807700f21b343b2877f06ce10b41f890cb093a416430c8b38846f1cc40618659046e2cbc85c8574965f030c32c86430e6615847f48579940a17c227cc5d7142d08de061873309ee157a08fc49324e61efa061d2410e661cc427c84d9068e0d3c24387cb09a21c0c11b90b90ae6142c03d85791cbe2cbc08f935701861b9c34684f5004d2cbe2bc84e727261ef211bc7cb29163d3428485790c86523c93d85d521c2151c7ef8573046e01343a58e0d165e49c45314b2f8c5a191c46188c5122e242c597925f1fc22fc2597cb2f1e962cea27cc6430e621f4427c92298a8e526a844c62d20b113e6273807b0e621ccc92086430a121e0c3e8849309f2422408a832f067e0c9419590b91abe4cca844c6430fa2124c3c1873100f615e42738f4d06b24f048b1820702264dfc91483ad075e1ecc3a09088a453081c32187d109261e0c39987312452527c0ec81f2a4533d3c222930b0976515a27cc50b09ce526c00b8493009e13e402a931506b20cbc192832b2536357c91453158926013c98a831305ca49ca920c4910e621424285857909ce190ca5087cb0c4e49043df802924e64eac37382e506b1528624886430fa21364381807b09ce21daa4fc11305be08b4801549d8c322952a4dc6230add5266248937f07620ebc121934ea92f18942b75241840a1f44a4b862724821efaa4bc2050fa21e0c3138612a92b2d2c94349298486091416c49279252108c4934cb59e363cb47718f2b1e5232d47885493a00a08047888dff1e363cb43588e489d47037c0154bf3895a2fca1b4c3691d45524623b90c4856f0adc763548f8026004408f548d83f607e40b181c0a917185c30c8b84a913177c50454378bbe2df2985cf291bfe52041518ee29ac73b1c17c8ef69abf357c6b18d511ab634f46738d050cfe017c1518f84972316e42f7480f901e10842058b90969711dc23a8479169540e67358ef1024a39027c8cf9120724c2c7234f4f8bc63d3a985c1231bf940e609281271bd13e6603a804701613e467378e37025237aa7bcc62f207208a27add465089218bc7a8c4a3267d3d3e2eb8b0e9e93011c9bc4e3387324c2a710cc37150e497c5b34e139cbe50dc2b14e0d9c2638cc710829d05523832719ce1305560a847064e219c1e0a8c7a44e139c26388414c82a51c1938867c8829b1c41384e7ad8f51053e384a70dc16b02c623ba708ce331c220a741548e1a9c2338441518f4e9c673de4719829b1f31521e2f185df159952163508758a62b123c02780532629520e45f83aea90339247948f1b1e5a3b8c7958dff0cfe017c7c25457840e123c80180eb28ae0c3aa3fc4a127b151f62eb8cc8850b3f14142466d8a2e19b42cc547b82c605ac8a55479834217ac2e5547780ee01e4a0749c981f2)) (q (ReplayFast.packedGroup 6 0x1e8c002877d1a0500161df80051a110efe3d1877d1a6900161df81cb000a22e472c8dc0800b1e8c41f8841076e1fbc00280910b3600d43c28dba9a131e8ca2b46cd858e37bc164846b08ca0fc414b86a70d9a365c6788d2b1b2236742968d090fd641d488b85069a13072c2968eaf01223424018830b1a3a491ca0746cd858e37bc16482970d9a1b046ee8d031a6a37242968e59039621043f78d119d5e02443ca8d110062378c18592471a4d1b361638def059211ac23283f10d9a34bc1df8d310cc21e8c3d087950eb234ca697c6a705920b1c14b827d107e21041db87ef11361dfc2cd94811b8234bc67b81cb000a146429c8f7f1b61520616385070a3251bc2968f7f27d951be28c82c719fe147c7bf8cf4a8d71dac63353efa7de36b4a2fc7951bc54fbe3c793ee9b471e3c6d14de78f1e367a6d7cdaf0f1e379aa2cd4590a4a14c46d854599b7a147c6d954578efa3672a2ac6530f0524162a785c103ca2412a0ac7a50f46090c27286a50cf9503e3ca8d9a8f1b1e643c68daca7df1e1c6d553ed9b8236dc2908cfe9b731a0c3408db8a79f122c10d46f38dba0be43794e878d5a3a1a9e1c5311bf14f0630782a905463b12867c61d219d4b66252861725b14196251862f20c946ce20591b2a75718ec25b87bca24f01c40229126905f20bc7b74e15a7de0a7c14c8e14a74b038c2b9537d93564df4500539380de02ba9c2c2c927094aae01992aa9cbf0c2c72f538586164c9a904c4b52411425e35c9096a6db3b1c76d829b1bed4d5e17c8e02a62f3ff47dc5231894a18c49188324a61b178c325530b830a12a47bc5307891e119c98352d988f24b8484488c5119e242c44292af92da1e2c26352a78bbe192a94dc4c720c2192a746c48d1d191bf61268ecc8dcf1bf4373527f8962472a930c473255d495631585d70c8d492e23e82108b5f1dac2d74a4194821602900c4af2111430e10290c283b311dc0ec517d89524c5a8a4c433254d23d609b88f4a137122c98f505b807a426a7adc47d24fd38ee08a89d28e431c8494d47d3807a1f4a424c2a310911f5615187d4921b12ac96c46fb88f648022bcc62524c1080631e924a81bf18d492a40c380d638ea060c4dd1219024e0498351018208041fe80df0126190c39587310e660d541a4905b06ce1f443c18493018603c40868109026615e437d8f5b28b91bee9858d5707ba241c237866b261915e62bc85f68187190c3e8858127ce43847a6931507421bec1b880c2a0b7024c1aa80c10402037c2224c638956318a7c2c4772291383646292e08403024c1a8872b0401357e316905b0c8d19662e08f8484031cc4706809306920d5439980df0402357c2c08659026615d26afc3710c863d3487085090ac63d3c72f80c284030d241aa83710c8617dc100858127ce04e47a6931511561d5ca4390ed0185080632185f706920d5409982011156357a100c6430bee3d349f6820129263ca46ff82ab1de53836321809306ae1f423d9c4830f5513e6011817086d7120410940df8e56037a15fc9bf1f710a1622a83f483b312040ec40df81260dc432180c10fa2124c398873306aa0d241a8949b0c464d6c2ba80df09ca397c3ab87550266448c2c085831a6e1464a0c8f4d0a8e19043bd836b050a10b48be93c31c1a1b9c27c87b2850b16047a68371057e0ff41d181f302f6030ca3e8305050a19328a4d14904254a66142883c86d3058c1b44b91922e3d2a060c35701272e4439580930b021cc406086430fa2526c69b92198a8e17ba5c8c0930e560c1c9f385810e6203041a786430ade18242a38b90a13f18bc32388c3122e485a548c0f928b1172e3d6891310f24b821c8c4a325ad0c3e07c936c818303041a7830f0182024c1b8872b0e621ccc1a6833f0b024f9c2738f4d0b9607ec0fc816b02c601fc84f88ab07221b9c27cc4e70c861f4498a83ab09f252245488513023d13e6273850b0a1213e408f45cb81820cfc1a6872b012616047a687330e620c3c1b888ab0722521c2848f4e87234c2c18580c2861f03049ab80930c861cac3988733069e0d3419f858127ce3d3418385cb085a1f4425f931524320e44a358f9125320c3a90cc3711aae4c4406145cb81820d3c39580930b020cfc1a68f4d27ce1ccc39883710c861f4498a83a10df6030a183c60d0b050bae31e85ca81831cac06042bf8ac21424286948c81831ccc18382bf03f6058c0b581f926ae024c2c084e700fe030424387cb0e0600ac10585831a6e1834a46836709660d1c1a9846f24323d3417594190ac645f472f94829523401454840c18c86024c15f830703f603049f387d10e624c547ba856e8183160427393e703f605a40b594190e621f440609314a637182c2c24f8580fe145a709c01b002203ba1b5c24906d52a4616c9454860f1cac18349278c4e48d41d59314860f0c1c04986fb9a6e3d3a183c2bf01260dc42c087330df60c1c2c0834706a63d3498d8926948334dc28b49279e5237fc78d88ab0a7e299a183c731068e0d4c7a683068df71ccc15f80930c861f447948dff1ce23bcc78d853f024e0aac49386fb1522108c52046fb9ce237fc02d8f1b1e52160427393e7283214342b187051e5a124c98a8f2b24e619fc3738f8505d639247f393a486d7119c1b5941487df0fbc2e442bf8e560afa183c5090a1a384c7a780c2857f) (q (ReplayFast.packedGroup 6 0x3bb236dd3b126d914be27292428a5318748364523896e439228ec51d0db6148c2978d970a511b6e272852f09ce3c02294c4e709ca14a47d4853b1f4914a629485231f59147636d851d05aa369c7944da98c06087a6d3cda70a3e13947824da789ce3c4236dc4e71e22146433786670db61394794851f1e09147628e84e709ca369c7148e2d0a3638ba6d3c4e709ca369c29385331f4d369e27384e51f5614847d74da5897a3f2a6cfc639252914de31c86128a5f139c2978d9719f5006627285371e06006429b8d971b3e147c78e4d9f8a6e139c7874d978e663c9a297c52f0a363c4229bc0191b2e1ccc29b4d9789ce13946cb8f010a4a3c1a6cbc51b0a623c4a29bc4e709ca3c3428d8f188a3b14dc27384e50a3a38942918e268a3b14bc28e8e2a8a6f14dc6cb4a1b9b4a506a506c367091e4772010c23f0482201200cca0d0032186c2728a1b144600842ea92e08033286c00c8a22943718746cf401989ca18b400c8021918a205c48592c92542031c37485728033006430d86470bae286a00cc61b0c8e1394273855b0aba008400c867909d2369c36c90d1140a0bac05681a7201d369e27284e70aba029c4a3c5e3128d369680892a09b431d2c0a881169b3f139493a85710dd2031c6ced17b2541365e27384e50a7a14ac7d243dda2b6009a1ecc3dd07b1364e0399138811f016c093853f011d072e02e81ca9b231a1436a41cb8066072c15280909b1f02ec0918f589a6b46d49eb468980923f72277c68909dd33ee67d8f291e361494788459f8b3e3ab42d18f168b3f16842cf8eb09a6704f483d4cfda3423b3a67dccfb1e3a14a47874cfb8a76148c789488b8a36222c0204801890a2004950478d8c1a181ca2a400199fa0002183c32b060d1e1e68087870f26340c3c68cfa9a6301c495c4d2f8546017c7434d2da2323d32695cdd10f0e1e4c6e9878d1b990a4e03381250525349e033914e9a4741bc80e86ab232113be01d84ee9a3b018401881d10121345e0db81749a2301447b840018002181c2b883110add343e8418cf90a5a36f22c2c60d0b0934366e08db70a36373a685c1370ae933f6000860719fa397c2ba48378f461b1c41b4cffa2524a2480248b980ba072c45c4cf79ad21e546a246cd8d9a36ac3c98da491fb00d483745038a060242000c2b300011b262e187a30d921dea3c6c7a30f191f5e3d1929280030b14000478d8d8e16fc3bd473f8d0614e488146a38a7236ca0bfc17f0fad0b267b1914c812b1e8c3bd877d0b360ee4002400180020b246ae4005a1ce425a000cd45000a0b1c000873f19e233d4163878d19ee1e6467d85c10d461e8c04a478d8d5a0a5c28f8ec08e7f00046a28005052e1e8c3d087990f1e1e549a087a31b72375c6f18d9b0b86458402f877b1bc21b1c6e3897f1ba11b363cc87951bad00063528d450f461e8400087950eb2366a000c6cd000250543528d450f461e8439f86c10eb20a5c3c687951ba11e3629680a911ba1e546f086b1213a343c2b58dde8e7f00043668d450e7e517c35287a30f0b1e843ac473f8a5a0a5c89246cd8d4a35143d187a10eb20b1c3ca8d0088db015494740018d4a13941638d450f4a11b430686070486000467b907d0d471e3c681400180021a8c6e187311b951a8e0008d450d4a13943d2846d0c1a181c121907d0d461cc46d746a38f1e3cea000cd4500021a8c30686a50486139430387a508da41f43c7878d1bb1000614b8d45282a1a9c0028d9100be1e3c6e486c11b8a1b3446e88e310721fbc13e8f6d0772345c03b873f1b7e15040eb87b71d5e00046918d0d02420c2c05f88fc8e7f170c3bf46cd9a124272351c5471efd141e0178129011d0256363877a800b0b1c14b87a308ca11ac1f882c9000a33cc6c68da71a5a017c35680951b5a1a8c3668d9f2322238c28387ef1b4222e436381cd0f0a16fc6d245078d5a017c46e88e3107241d43f790f90a0e062445c46cd858e33cc1648da70d46017c3d2846d0c1a181c12184e50d4a41f46d0905d058e33cc1648da70d460a5c3d187a10e7e36ac366825d28851cfe35686810da91b3685d845d0f4211ac923873e8d4714e42968d9f1b421b1ca0a4095858e00146798d8d00be34b41648da7052e434c42087ef012a1a8c28c85391efe367a351c7871b56491c69080311eed025616480051b4e363414b8d2d21a620ec81682c719e60c341858da91a1602546cf8d090cfe363469690d3107223741dfc6ad0da90256017867f251900161648297000a0efc3518d971a62017c04a81cb10821fbc3668db7006a02442998dce8d9b0b243d187a10d4a1e2c3ac8dda8d471e3c00243bf85920b1c3c78cfe800b0b24235846507e20b1c14b87a3000a0efc9498d02877f139c3d287a308da18343038243077e365c6958d9d00ba072c363907d282a1e143518d8f0b7e366c45c8d930d9a1fb21dfc05f077e1b1c6ee8d351cb2072c42087ef117236ec6888d098a323dfa45cc53921250efe02f84e70f4a1e8c12194150cfa1a8c1df945f0f0a16fc3d1860d0c221df42e643bf877e1e8c6988ddd1b6e376c0e58785006a02442df87ed1baa1b3681690fc877f1e8c1df8ddd1b6e1e1429b85bf1ba90efe3d185410a7236ec41b8db4800b0b24235846507e20b1c14b86cd282a00149f683bf0a5a14e46d843bf858e51bc67b40059bde) (ReplayFast.packedGroup 6 0x160c48282d90d4643641d68e1107022fe41e08bff0a7e1dd46e943bf8696119423583f1106e0efc70886c91ba614c46dd46c98d9214c46d146c99c22379a1dfc34b08ca11ac1f8883727dd0d2e2358d0f0d9e343486f804908ca0efc1f893ef0f460d2a1dfc1e50fad0d2e809877c812b0404681878d0d9e01a4000834b05b233cc0008d531a7e34e46a286850f1e35bc7f88d4f21160efc04a434b869601a43c6810119e61834232846b1a7e35147e586c9172a24842588635105208a40bd88e08d9301a43c6810119e60d2c30684651a7e35147e58ac925d62e521a5c0690f1a04046798d030baa1b3c00087a106960b6460a86c91826185c69f8ce91a72351402f86851592480474346c980d21e340808cf30d9e00041a582d901e2340c30684651a7e351456491af1ade2e5469a91370f79172e30b85ca869701bc04180f100d21e340808cf31a06000422e86070f4211ac09a912b075a0d2c69c8d45043e34641be8c9b16ba323430d8795146d0d2e000846b08ba0eb430387a11a72351410f8d1906fa326c5fe8b5d14fe0d2c265c4cb185d1616035897e820334ac0348d031a4a119423586c900e60af486d81010b0a079482f46c980d233dc6b2878d1a06348c1c08aef0d924fba577c00108d611741d681f11a522bbc67481c51a31348e0008d250d9e38446914cf79aca01a43c68d031a4a1b3c000845d08d635e467b83af1eea348e86580011a9e34e46748d491aa600cc6914d7980e60af489d4cf780d21e343d0875d19ed359669580690f1a340c69286cf1a1e11942358073057a04048af8d0c9a5701a46818d25065a0cac2c24d2588d640142df84650d9619641fa9033068633fa080c10107ea0a32690c03300ba024268dc68519e933ce0008d1b19e635ea68dc001054e0a846bc4d038f1a01a46ac87991a8933ce153829d1b1933c63998d5c99db00046d58d890532366a1e0cd03000233b4679846508d633c41f98299078133e60eb9376980b102499d4381800230146bd8d890702346a602cd2506fe0e0c69048e187e230123ebc07101660d540574787857a3af2360c05f25550efe3608d64860f0cac95440699aea00043c680690d0a19fc6c1406980d235d418387870f1a33e44708d3f00be0ee40008d2b077e237c46e88e3209241d43f784d90fae36046c547d780be00043eb877f0b36425c6bf8d81806609646c080909a570c1c3c6806919f21db44704cf980020a8c1548d7891c301a43c687871aea0c1c395800119f236146cc86ad00be238267cc0690f1a1e1c6ba80010d5234ac02f827d19f220e446e909d1b071cc46c14d2b860e34fa67cc6a911c309f441c88dd1b2101a6034878d0f0e35d41838cf1000233b414e86ad1b2223844548cf909b21e0c321858880d31e343c38d75060e1cac30680690b0533d618c80651d0d01a6000845d0c1a11940378cf5026a13641688d290f7a34fc69c806922c61a1414e83151d0d33d609a91728f1b37946ae47879bca35746ba878709b21e323c3c72b1d6a1e1c70886a38d4614fc2988cf48d471a8c67c47879a1e1e1c29f8d2a9d6b18348b585829d4704dc8774e118f461e84a4243079aea1cac1834d0da8b23432183c2bb1c220c1c7a64e2f800234e26f2c7331ae9367e35d877a97f71d746f24acb808a01c40ef80ae95931194235876507e641ca511d2252376326a508c149029a115410f45b7840e18848c185b70f7927b625184770c3226a67fe8212931b10546ef49858aea4b1c2b8452fa09a3f1c98c40d58032035475144e98032037489644e789ce2b2c20b8ac889cf10742118bfa89cb15ac9fe87be8033139400c898c89cb1d94272876d13d91396272852f09ce13a40d38e2e8a3b10b475a44e589ca367c51189a90a3a26124d4c9a9003346bc078801909ce16024d4c76b1b3e139428e8a1089cb0064273858101e21394a0f898c9327175c84444e589ce00642c080f1140a14bc2728f611446264c4d4842125312636511898c9edb18b48f34a2988ee46ca511c01909ce456a4fec10b24d5251e1b393888a5f14bc6cf8a228a5f251c297466790f64a1a297c66713fa4b642978a289bc7185c6f14f6988463d8e30c92e120c23c127b0c66713f93a1674288c49eb311cc20a84c69e3711e48624da58c7e3692782c477166d397e2598e5e9d8310a48274ead8bc649c21f4c3e92165397e2148f689c5f18f42e94e2d8aae0a6c1548f9a9b2f365c76c4e2b8bae497a20fc1ff0962107a272c4e709ca1b64055855e9c5321e492a467987ba160233ac1310b0119be2f186468ccf0d5c27380190b0215f432086750cde199c33c8347004d367e00c8d9e9c4f042c8ce401989ca00643929496803314bc00c4da582163692712c4a327b937be25084c89bc711e48314ddf87223f1c9434ddd8c3211dc8324dd9a0c2131a28ec5ef0a39375e2f88f329bab468c4624dcf85363b326e6c42909b50a2e206824d06ba0a2a6e5c4bb033e3da26e4c49902f1329e65382108a5f188c2974dc588363b1a6e1c62501c6088a6dcc4a51b71370624c82229b5f121c6d74dbf8c4a48ba6dec49307610b2e3b582ca9b7311cc9cf93ac9b6f1dac80592ea9b6b106c7b04db388f247526d8c63f28f136be1b38429076136b623c93c492cb12bc6af4019945200644b24da7894a42226cbce0b0536)))) (q (q (ReplayFast.packedGroup 6 0xefe07c8e6a84ab09140658edb04863b1c6a18d450936266c334824907720fcc1f8900304aa20b4824883911be43e477791430a321b641df8ef484ab00e412b825520e23bdc1b8868f0cb63bea1fcc49b0686266a065c49b0196266c1a180cb07fa091412483f912e649bc25d85f587e619c433d877a87f3032c4d88121044a03e49fd83f9126617d44998d131a2a005c01484b32006122c243895502de26cc0ac8e6287f3032c4d880f9024208949fd86e30936266c1fe80c7106223ec1218e67048a39a4392872f1cde3e4473b8e7301560fe4342908b1cd920c6090822527f626c407c824507ee39ec0d3876b13791b8e06583fd09360484122824904861b8c965897312520fcc25984b9136e26c49fd852f01f239d4733883104ad24a606583fd0dc619c433d877b11f71d941228249259625cc0d390b326de26c2371c0cb0936266c49983fd018e19a400b80290cf6092412186e3096610744d9848723f20eb41d790fb044205c2371c9330beb108c4db40cb818e005c01482430dc6032c2fa88fb05f23b342b981291be60f740b88555125e283c74848fb818e005c0148f1f0ae604a470183dd02e215544978e9703aa3caa2fac121002e007c05785f505f2380c0948f1e8beb090c87343dd802e00a447d40cb89361b8c68d90d91252048400b801f015a02bc33b86710cd2091433d82430db20d0c39287310e0a3ce40658ec51cce1ab41ee85f50a963b22065c51901961a1487e88df209209647b7906b06e2439287ec6d50d523d02872c669002e00a433d81750ec23a62494c49b0dc60ff4063801700521cbc494907b11f7189447d50d98e623c9a68dc0c70242005c00f824301e2049486c86e91f2202bc0568d1b1d9943661218f1f05f23b32790c0c7258a41ea68dc2450a321b6478f87251dc23c7468d8f208dc71b8c06689608dc70ff437180c7241e0ff412190d921ca439e6f981291d99439612282490c4a3dac11081df08aa0fc286cc37f13b91b8e063920f0cd219ec80d8761048a09243128f6b04423c8c22a812907e2077c703449b8dc6126a83ec4b30916400a24dc9b9048a090c24d8ec7056e0be43978ef68937033414b80c7024241f4216843106b212e424d90d9025209141218dcf9b9e3b8224dc121048e092412181e91ed6126c4ad824d21ca34e423750e5a546182224dcf6b0a8a126a83ec2970242005c00f80ad20fa424c25984d321ca021c6748ce720054396063800b125d436612282430c1e37cc3979356a1a712cc868c4d32005424e14b8446a10f04841228247085a10c44d98359136e12e425184730986420e9a5887a8e4712ec9378671048a19ec1248723033e1dec1fd4723840e0a5c0908017003e02b4499808719d2400c26993608dc70a5c0908017003e090c12293b1018e1c8c14b8121002e007c12182452762031c14c82a70dc63b92391cec505423b44371c551119615cc39186e2a0fb420c14b8121002e007c056907d1c15420e06382450486020c04393b126da10b44978491258941f612282430e66183a83dc99b019a254a839c025003e005c1238ac9024203bc12282431c8238f471f8d05085610b480180ad092637a414d89af13364c944a9492f925e033449943d186ba0f42832c76d151941760458a9ca03b022c53550138c7a14242bf5011a53e08a2807c36723d51b9e2519345061d0ba617486e6a017061c2ec8f789ffb043448c4ff1897a042c1174fe7910a4f727e6c5872619363625e8d8c9f8f39342c08faf82f61c3c9c64fad894a4e42401c5f71e6504be401812e9f5717643234fa9891618847618e87043d3e9e2ca81ab0b993e962ec92dc9eef41843234f71894a108c7b0d1cb1d6b3f047824e87a75635949794e818c5e0c3a73fc479239e1322386c6270e1a03b42ba4e61896e4ffa175c50905d5386e2528f589bcf230c48b927e994f11dc6534de582a2205ca0d481383ba204c2634dd388f24a1a6ddcfc50c99368e2528d9988e64f526c6c63b224200643de4d8b8946361699682289b07108c23c8dde9b030f8c9874d7f8146026c0154d7b852e0a848c24d65817e012c00c4d539f96353e22a82209a934c8c9284d3582b21054991820e9a4307146904d2b9e4a39ec0938e089a5315cc85d8ecc9a4b506c0af92c899e718d46794d23902a24246814d0f8c363e1467b88009a1b13dc07485709a074b249508cf7818e1ba497a4cf389623f1448b883d0f8a03c438790e8991b1b1419683d9051d30be34186a91d75006600c8fcc982b00647f34bf980325262172c01905c9047e00c811e97af006470d4b95803251ea577c01926652b2600c9470920b00649a746f180321bc2131c01904c50b7e00c82de91df0064a1048e18032504243bc0191cfd210600c8876906f00648e447d780324e623eac019275d1e3e00c917e8f1b00648a54719803223ba088c019022103d600c80f48d93006438c46c3803249e2351c019250119f600c92728cb3006433e402b803200aa2c7c6ad00be0a94019858f04fa196420880908cb31a145eb87ec8b1f017c34282a5006620ec42090490fde096420e80908783017c3ea86c0877f1ab46c843818a4a163c693434b824e421a080c0511d0102561598e6080d301a43c68d030202025467986cf00021174306846508d60d2c1df91430cb217041f986610d86) (ReplayFast.packedGroup 6 0x4849fd8669002e19ec1248243004a0eb43ad923501de38f47208e371c720df43914341842e032c0908669002e091c33d8025068203bc6838d0522790d06122808504920fcc334867b0f0a08143348017048e007c1248025159211bc24c845a842f048400b80250196394407785c7004a005c042801f0242032c72880ef17f235a44aa8efb0682085c25c93fb1cf21c8c20b89c912f51c8e4bb80f91389085e1a08025002e007c5fc8d6912aa090c76a8efb1ace0914123824907e211bc0bd82171d320df44d989d913ca25dc25193dd27b221ec2fc91928683009400b801f17f235a44aa82431daa3bec6b38245048e092425d92cb08de085c74c837d13b2108c49b408583ca0a5c33482450cf60ee42158341010a1d6c77482d305a23cd470386ad00be09f441c88dd052e091477486ad04863b5434286d50a7e3c8a042c121002e00941dc80cb03ca10ac219808501de00a49a943418242005c01283b9019607942158433010a03bc3a583410b8f12649ad449b9eee11221a0c1e508561b8a15bc751144905be25d84b9132e471c4ea408582de406c042425593661d444e140858cd219ec3ad8e51056e0d0412a808505a237a21a0c2431c7a005c014838302ea38e215bc9370ea2253a0b7c2431c7a19a400b80290cf605bc71c803d04aa0e0c3af8e5084ab091471f82431c7a0a5c16982d11c9637a434286ad00be3f6a0f2c0cb0242091400b801f048600940f2899b04aa0ff415b80ef1c7a38fc14d87231bd225cc84380ac856f048406581e504aa0ff44cd8017048e007c01283410e460d644b984b9210e24cc0568087212633a456442559336091400b801f048600941ee80ef0c4a095415b883126d9095600b802501de18944cd8245003e090c9d888fb278e26dc4538413136507960658247049207942e38d071a0a09544d184b308de1234243849a84ab032c12a85c71c82341468381e5024219c4334867b049213041ac84b901ea256c4a9892909264ac44d7495b848638f46838669002e091c00f867b004a406c564899f06fe1d8472845c783ca095409086710cd2091400b8247003e19ec1248243004a03bc10285c71a8a3b1c4aa8359097203d41f98ac9042e12644cf8e930706116c77d4955840a41f22e3c12103ca095400b802501de189447d89a3003e0d642e38a9b1fd224a2497c87b0649171e124824509720fcc85982050b8e1244494c417133d171e3b284b920061e844d792311aea01a44d387330b86171c2b048fb840a091400b8249048612cc24584db231a0fc48018d311a7234fc0348ce90a32163c67841e584aa032c0908245002e0924121802507ba03bc102862503ca12cc245918d07e2400c69893b11a89079600b802501de1894122801f0492090c1ac84b921660fcc0f28ec7276235ec768883191961cbc2b741e5802e009407786250cd2091400f824310624ec414c82a7153634c40f28ee51fd248d4771873308b61e5c7a24831848a090c15b87331dfd0f7612282431c7a38fc14c8e4084ab032c0908245002e007c12183dd1c7a38fc12a829d0536392c6f4855111963914721888b1c8d095606583dd1a0a341c12a83fd0ce219a433d8249133a12e407a8831091a268c80d89531caa35243e48619135520c612a899d0972032c1ee8d0707fa20c42149073134520c606583dd0937267c4d786690cf61d6c3a88e5087bb09541fe80cb024219a41228017048e19ec121802501de0d041ee8455042e1264248849b134626744d7899f1062094c3ad87511dd24324224872b0e66220479183391e6a1ffc078812b0a7e34ba418c99f135e19a433d82430eb61d4476a449b8242005c01280ef07ba124424c86690cf6090c24d875b1daa1b8e51286678ea2277224dc121002e009407783dd092209344ee43dd8242005c01280ef0682189410286710cd2091400f867b0492090c10f83dd06b212e407a8d391a7e0a6c67481e911a90f760908341040a095406586710cd20914123867b0492090c4d1899d097203d43d08d391a7e26bc1928d7500d22204398872b0e6614643ff8d610672357434580f11a5e04aa1a0c2050cd2091400b8247003e19ec124824307b9095606581210cd2091400b8247003e19ec1248243004a0c5412a80ef040a0d041eec4b3091610c4214846f015a1e8469c8d3f19d21d6c14d8d69133e1d444d74341824244ca12acd071a0a434c1ac40cb8242126c1a080cb20f63c84245835881970d040908255044a4fec06580c720720d0412a8121044a4fec06382d11f21095612a80cd018e0f7422a84bb258a25421eec98924de19047ef835304aa0334065849b018e090c1ee901b0cce1c146b143dd84aa033406386e307ba257a371c255019a126c06383dd048a09244b789670cce0fcc3b292308683095406680cb0936031c25c90350dc60d044c4883112be0924190843307b920c623a84a3098621ec25c88308dc7031c122824720f625c400584b11346420c9724667a0f6259c217842b12be36e44ad465b9ea2112212ac0cb0936266c12a842b085e26cc4db84730cb61b8c81a89730cce20c6122824726951b8e065849b1336095421789b7085626cc23989b10942130c43d8fc50dc649bc6dc89bc8dc726c498c89728cb712ec25c897313620fe607c929884ab032c09083f91362095425d897327f6)) (q (ReplayFast.packedGroup 6 0x349a5f9c0011b110de623d837886eb12041ba4277847a09da476c4a711d90f1625383c49593502499b444d889a4f222ddc2070b7529062509030944b124460a42918d8a0a42172c83705c9283e195935c86e7112c1b94a0180024c424fbc0011ead27d60008e3293df10e4718478f84921e3a4e8c9d1139e18642fc8b39182e3a3460589ef0e1a2fb24f7c4a327ba11d443d86e71f8a2fd441e80f113c718f492c49d18962186459c89cf24fe248c442870d1d1a2fb49ee8c0a939f185c60d49ab9bb2191a4cac4a317e50f3e1228eed04863b6418c8e7d06a20d5409a81331c163954793829b00be4a744cd8f3905f21cbc79e4029938e25d400f80290382273c0c68eb282df24ac746816f13f109563b683ce82df05bc91a815104aa127474691ef1356022c4f18473099221f443085c70e9627644fa84bb097226544e849d987fe0d74a1249ab82de3efc00489e908163f648f0475f88ee128c3178ddd0992049499f416f82de0cfc0908017004a03bc2a2416f9d1a47bc09087a1048a005c1238249004a2764103854501de05bc4f784970e0e188c8c0846f0e5612ec3af89d1011627d44d5937d087e4d8a3afc6690cf615bc8ad85d101261d7a4ecc12113b215144f7c017004a0d3407749d982424fec00b802513de03bc0b784970c461cac4ec49ef82423a341ac82470486125c383831293cb09141218e3d1c7e38dc7258e4f06320a744ce49e188ee4c5a4cac9e31402265423991c693bb11d437349d98e0a15bc0bc91ef0cd219ec2c085d109ca2756049808a92bb257406689b4939318647de49c38bce41b24dec40b134126de25c83fa936711dc69a49b1899e39aa0f3c1e70889269e1a08a3092f7121430b931707064f62418c245048e092469e8eed1a7e43aa1f9c4d91dd90d061f9883112f60d0249dc423081624ea4bdc669002e00a433d824302e24d321e1c4bb07850d0651283f312c21b8c1a0483192c2289425283fd1a1d0fce1f9897b12c2269c216883107fa343c5124831893a499c41849a787fa1b8c23b8a2511f612742519267131125ee4bd8997932e25824cfc41713b9265e51284a50c361b8c9ec497b87e6258423b82450e06115482c92671062267c4bd8996933f09141f9870308aa4164933883112c2090c4b3c61b08ee13244b393d892f7132443d85f5216d25de10c887c86830d0408b496f8492090c89a49678e9621f46f283b292bf0ebc6d083ac92b7131c43d8917232e24ec6ef897887e725844ad84a50cf619c43bd82450492257c1fe841707ee0fcc0bd845509761c0c4bb89e123963f0c8d3495f942e12947b0495b92c212944ad8f0510f621f448b8817239628b44008cf72591256e20589f713de25563b59230926f18748504933848a090c13c4929a04a4952481c62f20cd23ee7f584c69063128c24f89788ff718bc2f187e18c2e191a0f2c5dd03c91e7631687c48f0b0334107475b8bf24ad2391c61727b10d064a1834113b91a463138dc08cf3131c481879c8c1f185c3d945f58eda27da2acc5311d750fc63e790ce868305644b042b7848a007c014824903724d240de4279a782183c772829b1da1089e0bd90a48433205c4858d02842f1dd41e841e58c66061c6c5416f802e009496180ee8197201485a408588fa4efa004c121002e007c01280cb03ca0214004874b02de085c5fc80ef1c820b543ca8e4a842f0914042824904320fc410b816f0106079406589b3044e49bc965893704f20adc4e2812b0ffe22041a989d9064311d4250842309850ade0f28085042e0864065816f010626cc81a822684f3007c01480f120fd089e1248977064225dc12489c50e460b74256812b044e1fea10cc21702de020c004874b010a032c12184bb097249ec4bb8723138a09e498c421782de002404281e50196048400b8029048600941b882170156086407782b708aa05d422d42b7856e095610287a10932400a10cce3d06fe390210bc121003e0214122824902de005c05792cb001208640d38217097217d210bc2430242085a10cc16f0242005c00f80af04860214004824504924b2c09090b3042f4fec10b89cb01f2262210bce6b06fe399a0b7c0090e9602140f28121048a0924121821707e242cc1fb84bb24f61d949fd8691043212cc12a875108f605bc503421992ee1c8c8d7421783ca021410c8243048a0b640908671003e09241a18729042e0fcc25d93fb1481085e09086770ce219a433d91430cf1002604281e501960ee410b8341097612e4004445b802e00943f080ee843309141218558801304849fd845508b600243348017003e19ec01287590ebe086434880af02d203bc7208e490f320b5472546918242091400b8243004a0b6439787331f2247d40774219848a090c10c85598db20b6210cc2d5024202ac9fd8455052e09140bc872b0f92022c10c86910ab23b6c77187991dc91a463488e708ab314642ac8f290d23404c7a745598d0a33d477c87991e5908661218cfc8013115414b81210cd2091400b801f0cf6090c01287590ebe0dc43ad80ef0432229c3c29081225614642ac854f02f21cac3e485f10b36002476280051d95002600480050d2239b2004cee51dba3b7c7708ee70d0a00244bf4691800a3c0478a8f130d2233d23c2c24504860b643828733205d1d6e00b8029203605c40f58f9088b7) (q (ReplayFast.packedGroup 6 0x146415d852d1e2e455c8949005222a3ac21efce9b20b620d43f7823b03923bac29e8e091a423abc7a38eb1038613648a941c98a82013c729823d03923b5c1168f37053a0f7c29e8e0900be1684344c22d1e6e1a1447245a18a0e3c922a0c23d03923b5c1168f37053a0f7c29e8e090d0a3a6c2a08f4320b6412446f86d48a8308b479b829d1d3600f406186a12246151c7928f1700da0d2c73d453d9d3600f406180490aaa437c168916b03de457c0598ea3134a3d0c73d8eb100b2394c82d80bb1a650f7e061822d1e6e0f44704804905a2074a1e8c22d1e6e09b629f8f24839334240e441d38a3207bc05980751e4a149478b41c98d4a030c1168f3703920a8c8408e088393015435282c504d635b41368a01099e396c7298f871e86030c1168f371d360724704855506a243ba0e4c6810392239475741c98386071422283df1d61030e1168f371e620f4477e81d3045a3cdc0e48f1707a23bf427e8f310186382474d80311ad61a14154853d1dd6017c3db87d30fda1fac0bd9049107207cc12c827d06e20ee422084d91e8d14f61168f3701863824154868503923c5c1e88efd09fa3a6c79885410062455c15d8eb11e9a0174195853b9a563e0227ec6ad0d523bac79f808107c70aec86e43d1845a35ec79b41c99d363cc40618e09045a3cdc2a0806103923bf4155825b912634720e4c22d1e6e3a6c79880c31c1207240e9ced700aa3e1c1e841c987fa018435584ff03a615040188d6b0d0a0aa404887ed0fd63d1c824907509b2096494886b506e2167c3e98eeb05760f8c21f40c39e6208b479b8e9b009214f476b86850a7613f478b86ab0f323bf47a382d10d66136444a8899113a201c82483b710861a240618eb103c6454c2228eeb07720a7487c40c3807a08ec09e806b039216848a280c3077202e4222843f014e0dc412d815d05de032410680ef1ca51a26798822d1e6e1e4c3448f428d6708b479b86ab00921ad47588e57026a15a67928c151cf513f6798822d09fa3cda29dc22d1e6e14ec792453d845a3cdc7988d69016e0f4227ed16f07a31e4c7a1417182e2394a1e0cebf1e7d0d2e293834a86fb3a2c89f408d80b602343f5907521323afc77590f11e7d0b5673d805b0106020478b859f1a5614ac89742c981063cc473d93851ca6048c0de85cf0b3e04e4522422d8e663d1a0dec5491efd05c62b58f3a81531ae412b8e09053602a42939104815301b479b82571c120a6c0b882d31dfa02a428c85270a7a3c5c7988fe50af643dc2e0859b1e7e3a6c3598eb0815301b479b82571c1205c41698efd037a0a6c019805f01221fb43f590491ede3d0c1168e9b1eea1524054422d80da3cdc0b882d31dfa095c704803300be0a6c0de80910fda41241be82590d161cbc79d40a981523c5a0dec1d703a23cc487b8e9a82e301b479b82571c120a6c019805f1ade0b541e085490aa63c5c79892971d620b2474d8053028a06f42cd8005212e45741dc889d038640ec3f8822d0a0e394c46093ff02e106f60368f3704ae382414d80330782152478b85531e624a5c75882d505923a6c0a2805f1ada35bc1e887eb0a0e024472981c31ac6230485881bd0976400a1e8c06d1e6e095c70483c10a923c5c16a80a8859301b479b82571c120a6c798805f05910f060368f3704ae382414d82d50d2e299c09484fd1ca50b5634b85270a7a3c5c7ae8f3084af01bc09a82d5119501b60368e53009e04cc12b8e0900de0f0428c853b01623cc416890df0d3a3bf21e0c06f0266013c14e86ad0d0a1b5446f88dd209220e40548f170a9602c405782d11dfa41ac75c8cfc84af01b472981330ad63cec14e86ad0d0a03c46b58d6d1ade017c019853f0b1e42746978efd11be23744718315209220e43f788b704b209f404882f705e60d74253885d100a21242b4886910fa422c1e884c31e2e05ec0e6818900f608cc79884cf0a8e16e4661406d81e235ac0368e0900be14fc094929d078101b612b829d1e2e01b4342897f1e7e1cac7a34d9385a23bf43cc8f311a5b437c34ec7951e85095e024813500de0a742bd854b1e7e02c412b82d11e763bf434e90811af533f674d81df1d6115662bd8e7a874f1aa414b85312322237c81686830ab2010401a8ed7058e38221cac29719fa34b47a1928322f20e9c1ca8efd073636261558e089a5b1aa434184dd0e9a228c11e8d2d1dd533f687191751e860e7c3ca8efc93271aa4298868309da1b74444888d20ea23c447588a90a021c543778589095e185c4c9403fa1b63cfc77e82bd054e3b5c02385671e7635ec2aa8f0b1e4a1e547a190e31d6e0e9c1ca8e9b073600fc177906f205233f26bdc7991e611ed6039804713ed156e7988d6d1ade1e643c98f471dfa3d0c05b8ed7053a3bac3da86cf0ab535a63cc8efc9acf359474d4d6383a6073474d8d651d61358624c90a29a9f10c43bf46f3846208bc3018d4e84af1a2c12b93130de535762ec8d5e9a7b3d6c8138fa49a73129431693ba9a6b1bc408e4d3188ee418a693c4171355346e23b887b10fa3f1440b864d03920842686c9cf13a2186459c923714d116be31885ae9a071894686498d88e6263204ac00101290406000810089e700fc27948b9855622e267ec67f07c10a4619b82908573000415c4cf7808a34c267ac63f1f4d33c62598ec085830b046c94c158a4a) (ReplayFast.packedGroup 6 0x3b5c0238059052e0a8477e80b71e86019c78b8075016607bc0bf4067800a3c2c01e8ed7045a3cdc02c85671e76019c72984ef111241d414b804705423bf47508eb10d5a1ad4798916b0ad1019e01e8ed7045a3cdc02c82a11dfa02dc7a18ea302fd016601e8ed700b201862b38f3a80b300f476b822d1e6e1ab40028f0b0d061b5446f902d09de394c02c8f17058e04dc7cc4059800a3c2c1168ed31e6d00f61168f370d5a0014785829d007a237c8c8404182763cfa01ed02d000a01047854039a1b63cfa017c1cb054a20ba002c0051e6e00bc704825706f9001602c8f17005e382401e80390a32018476b808d012a225c3fc806d1cf6019c05c807103be33dc54d81211ca602ec07f822522aa40ec2cd83b901523bac14e80048153016478b86ab007214640368e7b005e3824046803d017233dc0908f2500e2018476b81df1536394c05d911f062a019c34290db1b0202a205cc02f1c12016403680b91cba3baa05cc059005e382401c85551e62167c7588095113a210c04680611dae146478b803d053a396400287931dfa0ee47a181e90746110a054cf3f007e25fa036c0611dae016478b802f1c1200e4792808d0d0a00f4029806f00da04d477580ad19ee436c0f48eb11e7e00fc2c24095811a00bc70480391e4a1554798851900b23c5c355803d0d6a30547588e7b026a33da046c02f1b263822030c039005e382401e80611e86491c1d590e31f7e02ac0b94061807200bc704855502fd01660178e091d16152c01c8f36805f016479b80611dae00bc0de8f16805f00f402c8f3700c23b5c1668efd1ada014c0468eb105723bac14f805f047a43dc79881d7048605446b584df0a56025473d8d650032394c05c802f1d5e1f6467c915d0fda1fac2ce87f3107243e41de83bb02863c9409480cf01a2120416e8452812b018476b80591e6e35b401e8053011a3ac415c8eeb0d720b3477e829f270a394c792802f0695023601e80591e6e43dc79880611dae0b3477e81d7010635b40bd81f9011a3c5c46d8eeb020201e4164408d807a016479b90f700c23b5c1668f311dfa15247ba87971e85018601e80591e6e1a5c02980611ee63c5a030c033007a016479b90f71e62020c295806105360a947758efd2226415473d8eb11a56073416a808c80c300f402c8f3721ee3cc4295806109fe00cc04a8eb10b3e07342814095812a3bac01e80591e6e43dc798852b0066020c82a807d1dfa075c8898e7b1a56023204acf25006600f402c8f3721ee3cc494b86b91d620d2c73d8077015101660b88eeb00b23c5c01c8519010600f427a8f2503923b5c04a80c300f201f477e8e7b1a563ac460a9085255907260b88eeb00b23c5c35582a900660d2c73d8079012905c601c84f502e200f40e981c91dad074e0e987ef11c60a8c35680390a3236420e9c0390a32020c0e98ed70d823c940368d2a83a705c401e86a503930b146884171854600e428c803d1dfa163c76b81c902e2394c18592470d39072601e87eb107239643ca8eb11e8605149238fbf08d905c602f85190b410166040805881870ad46884095807a014c6b6809505560aa477e89f71dad025602c8f170d56091401c8519007a35b404a8f3f0d8a0cb486e82b31dae00cc792834b1cf6030c09081291ca6359411982952155030e0199284812b016478b80611e4a25fc358867f02e1016612280390a3200f46b685471e623c9402c8f3f0d52025476b82a90066364447187ef011e39ec1958f4d05763bf40eb81cb1d5e3ac46b28e5280b301641f18efc80b300e42a38d7a807300f47ba8f430f2a0c1c77e803900b20aec77540599dfa00e4168805900720b440e940398072382413680c3181d05fe3c98f3080b3382402f86ad0066030c01e8f751e861a04792806d0a7500e611d80c3007a014c1608ea1227207a47758eb100b201bc03a80b51cf63c5c26f81371e4a394c2928c15017600e4566889502fe43ca061c03d052e072477e80c31dae0aa414e8e0905823baa061c6a51a2100f61168f37007a3bf412d80c303930a9c18340c3807a3bf41168f370d3a096c0e48f17007a3bf4061822d1e6e3a6c86f8e091efe14b468e92b71dad096e0e48f17007a3bf4061822d1e6e3a6c28c85551c120aac030825a8393030c2a381c9060f3dfc76b41c9818600f477e822d1e6e07246968e08839300f477e822d1e6e072477583d10b1d072601e8efd1d3607441168f3720d620b440580c30a8e40ac8028eb10b36017409e8193077244a41a19032807b08b479b803d00ab1aac27e8f16807b030c1168f371d3635b46b781c91dd60aec1838e09007a00c476b80550d4a3d5404a89f71cb609ac78b807900fa394c181852d1cf63ac46468123038a0f0201ec0c303923bac15d83071c1208b479b868505520f7c86e8f3f0a7a00f42a38f171e4a01844bf453d845a3cdc06182bb060e074e1368e08807b072477582bb01860c1c70483df21ba3cfc1168f370552074c729856b1e761b743428e9b007a08ec4d28d9111be4124886905b04b21cdc7a1837127f90f7e1168f3705523a6c01e8079010239ec78b834b1e490c1e024855503de3af20e9c1c91dd60aec0618e9b03a63d0c86f8e0907a21a2469090471d6239ec9f4830683a7072477582bb018608b479b8e9b20b620b440583df0a7a382402481d28a7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e4039806b0c2e05bc23c805b069a0cfc7df8961011e267425093d9262e1d2c4cb815112dd023e02d834d012a090c76c82451dda005c00f8d97053a3c9c79c855111963c644458f0c80b701ac03984790c2e0254495800901520d64057805b093e132473f887b122e023a02dc2431db2091400b801f134226d41268d9713ae016c056408f8dd2002438f808e815f005c012896101de395406689b8815324ac0048095048601ac0398ed9048a3bb40b78017004a02a44b080ef1caa257424f897b132e02bc1fe896681530d0c4958009012a090c03580731db209147768d751ae235cc23c8617015226e405783fd016e27144eb84a105ba41341dd9078816f005c123801f0492090c012849115de0ebc24e9462815f0a5c2248eff11060b4416988791c163ce401986ad0d0a096482488df1b22161c95340a9868624ac0048095048601ac0398ed90c2e02a48f6844881530ffc1bf947f138d01ae0358a1e812b01ac0b787d081233f14740408f8cd2005ca4b9123140a285c8cb89e880e724ac0b7806b14621f440398f270b0e023c509871f2026025493793fa811f161c5028a1280d724ac0b78669002e007c321806b140e269c310808f01221ccc03991bd0bce253c0579123142602246fe93c31c010256338867b0efa17d400240738ce219ec039409182de01ac50386432406269a047c643134e1884338867b0ca618dc039ca2d0ef601b63b5800480d705bc4fc83410c4241b4036894300e618ec0b789f906821884334801700d6179c89186550e6215ba035c9f908f2108c035407380da250c036892b02de27e41a08669002e007c33d802500e602b41a682d100121d6449d8bf90cce3bea039c06d125617540b789f9068201cc4c484a30c4211e421188131bee054438e937300121102039c3410c4211e4043808900e625c44c08343069a108c4e189750012263c250895a80e711e49a18a170bce2822036c06d02de48ec039406d82de27e41a08621237a01b2046cfad12110206806927e80e70d044fc406d93f2267c23c806b93f23f5450b40679a0e43441ee40619a263454801405f8bda41b202dc49102d2116c9074059882e36ca02ac6171cfd01068e992ea807b09e43998d96807711e430b85e3218900e689483ee806b188c3df401380c602ec3ed4005800a3c2c1168f37002614c47924013800a3c2c1168f370072382479280130fda40b447e401380823bf41168005007200ec2af8f251e16382401a80131e6e023c45c8e7b1d62015402f8eeb0d960cac9ac803d074e3cfa02ac22d0076001401c855f0ac638240208efd1e163cdc45c8eb10b8200d40098f25011e39ec04885070386074472982b71acd0106116800500723c2c70480351e6e010446f902d09e10106116800500aa3c2c00991911e6d00fe6d487bc807b016c2ac403980260014785822d1e6e1a0c01c86d511be40b42764039845a3cdc35686a900723baa009c03d1e76004c0208e08802700fc7758297045a3cdc6b68d6f05560aa477e80131dad010601e8f3b007e3bac01d8297045a3cdc0028f0b00e6010476b82a71dfa156c2a781ef1e2e3c9446a8e5316120a4c4448e7b20ea0cac8a78d8100d63ac2020c03d00c100fe1168f3705460a7470485671dad00f614b803b000a3c2c1168f370d0600f477582a3053a0a847048ed71dfa156c02381ef0a9e233478b8f251cf6305414988951ca640b418590c709e60e7c74d403d80760014785822d1e6e00f476b82a91c12156c86d854f1e7e3c5c4c98f24807b00ec01f8297000a3c2c1168f370d0635b401e90dd1e7e1aa436e87b513ee38240268e5309de2224446888f20ea23c447583e10dde0bbc1ca8058807f08b479b8efd007e362201ec297045a3cdc0028f0b1ada35bc00d801100f201cc0408e7b1c123c5c1558efd1eaa00f418583031ca6323402084ee807b3d54133826b071a19843319023051e0bb41ec40138d3e0c349068269002600441cc838d120e408c33582ed07b20a3201dc03b1c1208b479b80051e1600f4816873e807b00ec704822d1e6e0014785889511e600f414b82ab05460aa43688efd1dd63b5c02c8d6d1ade3d347af8315065a0c241cc8f3f240e1c5436e8f3a80b3141478b4055845a015479b403d91be1fb40028f0b045a3cdc34186d50d561aa478b8f3f000a3c2c01d8e09006a08b479b857b1cf6023c792403b800a3c2c1168f37007a3bac86d8f3f00b223d4729803b185d016602c8f17007a3bac1168f37000a3c2c0368ed7054e3bf447a8e53011a3cc48b58066811b00f4775822d1e6e01b476b82a71dfa0b0474d90db1e7e016478b86ab000a3c2c29a888920ea1ad48878eb11cf6078c82f406d80b23c5c01e8eeb008e001478588f511ae394c033ce7b05263c9202cc03d1dd640142cd86cb276a01cc12280051e1608b479b8683057a23d48b891291e9a39ec1dc8e3b00b23cc40338e9b0a6a22443f1806d008e3b5c8358efd228e3ac403180c080db01cc12287870056069c1b6922280cf0114893802b0292173202cc8f5057a3d3471d8329062a44a41dc86cb22e239ec802859b00e609141168f371af2170474d8eb1027a018c02c8efd19fe071c1b6819300562034023904920d63b5a02cc8f51ca602ec0028f0b007613746b687b521de3b5c090823b0fb500f61168f37007a) (ReplayFast.packedGroup 6 0xe3417284a5077a25a429482cd044a18ec1cc865512961f242118d0f145d0b36172838d094a0ef44c883bb061a0b941c684a5077a0b344b442e586da129429485e913160f14679894508f20b921b6c2c700d218dc30e84dd09be081c2948613040216e42c985950182090c78084fb02010c361b6830d0846105c1e8893886db0db4853430d928a0f3c1c685e508f21e9c31084dd094a0c3450c86370caa194c1ca892d28c236fc248875d13be1d440a888131e123c8c87b853f1e690e562f284790f4e02241ca81510e3a277c3ae875104c6459c70343cf879e1f2451343cf8c420e3432a86371b920f3c51743d1914e25121e7c5db06f90f1616383c5144d0b3631a861b05990f1630e87050f921514a4d87b9009e3f721e0c5a325d50b3627084e303fe21c448984a512421f0c44182cc877b176c1a543bba3de28ba1d3c3b900b50e7e3bf8004873317542f483990c763f7c3bf800506fa1db44f8439986fa26421cac08910250db62ea85e906d90e361638a0a86ff05840a1430d8bba0df2163c2c7061a24da1bec4a506950c3618685d50bce0db6252834b1431016e3bf805a8697138c26f876b239618c4459434192ee0c1a186c30d13f6289c1a082c70c764eac0bd861b03fa137c30e91df1386175450c85af0c620a6c45742c7858e262a1a0c2c71316074e0e98962863318ec3108654861b482c4fd430b89c6137c3b585b0860f108c78242ed83fe138c2708601105608a2172c4231fad0b7e7e2882910f62484943879123c90b1e163852885ab1d9499e42d3814e04e2166c47909464aba14ac2cd05290b1e2ea85e70bda0b1c4a582d18c66138c26f876b059a16a2163c5e71432175431982c7059b408448e927e859333cc43d42c789c6137c0c385aa858b021c20c81dc83b7108c0ed91650f350b063a5879e8573022c55242b786ce47641da842b21d9032e25282dd08ea032a15acfa31c6a0a7c7cd42b386ce36f2150c4a724090a6e27084e310dd0a562fd85f90ed616a2149c40b08221014576428f80f63f92136c1d11d060312135c63b02921ef2134c617234a4782131c7a706e21d443ae8efa84b7129423c92d90c2e131c3c88797201a4aca12bc6410c4a0304124846508ba1ef400c821e849308145088612848f122c7304245a0ba3262121c6390af908ee64a8b0702b22df2004c0091a6908e60048d64845b00246bf41df801236320ebc0091d0d074e0048fa883a3002427440d58012035200cc0090031072e0048a2483930024172411f8012047a0dec0090e8905fe0048bd682e300245ca416f801224120a4c0090de1050e00482628283002416f413b801223ba09bc00911c104d60048876822300244204101801220da07fc0090fad034600487d4819f00242dd40c380121e32060c0090e3102e60048110816f002436440b180121b0a057c0090d4502b6004867c8153002445f409580121962015c009005501ce12686fa80d7180c3de40678c464ea2030c4af1fa1016e3b780048083178c831403d89225182014c0e30c4a19040868d52804f038c9e6401f9c2a3e4c7b2829b1c45002600483491396007c0138009048a090c7768ed9079e0a747a087291e71007e00f80090e561cc49f38d0b0e6624cc013c00906ae0d441aa8349133a266c4d184a108ea009c014887b098a513c4de4029804e19040048355069226741a8899b05ba0d5c4d18475003e00a44d08e170e1e160a014c027289e0022013c029004e21ea014c00906aa0d5c4d18351133611d41a48def1339009e00480270e660d544b881ff069226741a8899b05ba0d5c4d1847509423f1448b886d0c6a12843e2871125d61cf43578925048a08e41218029234e0f2407e831901f605047628ee50d0a228c45087df04a21f72013c00906aa25c41ab89a306922674250835113360f3c9ee887b122e485200fc02700120434078835706a20d541a4801f133625c44ca8029a07e4f72013c00906ae0d5400f89a2804b38b42ab8f5305463e2200fc009026a0914121803c802f245c7e28635008208a2004c16f0cd2091433d805b003e136439984d709a21cac0048205200601a428c87030ec21b8c6d58ddb1ba22fcc6cd8ced1bc2163c342908b1a02371c2a786cc8013016c1a78017004a03bc00f84d109ae13641a9892b1062002410390031c5e3514683829920f50026495805b069e002400b802501de007c395873309b20d4c1a3816f0cee19c4334867b004e02544f29039081e257200fc05b069e0d1c495816f0cee19c43348245002e19ec0128073004e0254004801f01de00a4030895d2642255a030cd0500ce133c1ee4029801209144b9897512a201ac4bc401f9256016c1a7800902de01cc33d86690cee0d1c3388027012a0d4c122848b00c2007c07c941312f1007e33d86690cee19c40138245002e007c12180291b2e404c0584061848a090c7348e6700c20a644d84095869e0d4c1a389af133a25c40ff899b05ba120c07c80091a2634544d083c5102a4be44a9848b2006133c98c88ed1cd501ce02d834f06a624ac338867b001201cc4d0877d011f1db400240739256016c1a78009096e081c1a98347048a005c012807301de019c4ae895704e634fc80184d327b501ce25b8207048a005c245909b200618347178d3f0f7a0a6c72b8ce880d703341398e3e80b7)) (q (ReplayFast.packedGroup 6 0xcfc629403b8a7a3384278852317b60c5401d89490a860cfc56c4543826e185c25183251cfe4f6443d86870dd6245c95992170e721abc469403b99c22f6c01d853d89e2332229dc137090612c430b8649207a230c462891712164bac3d987ad0e721abc34386eb11a5148e54f852317b614ec7df853d18de2d4c2a0c75f13d914f6258861701f214bc29e453b953e148c3168bdb0a7631e425884830c2e1b9c07c853d965e4a2a29dcc270a5e3102291c62d17c6334464086e708ee11d45c48fbf18a913c62788ce5068e148a29ac4d91d8d148e54f8c7f17c22c540458ca32632208c485852318a63efc7ff8b868a4704dc98c882710b21ffc411884d102e12b407c808b194611fc0ff8a2b05ba500497c831f06c22e1c38987110016031c096812b05f602241298589115221d2288cf4f24bd141e2f1925e8a0b40645b044f1868e2c3c54f8bdb09e2338226bc42909ad140e80c8bfe89e3140c2828fc509e1141698c93d118cd140e30b87fb118623147e2891712164c648d392eb203205ec3b28e5f18bd13f625881ff263203e416e91af0eca405227dc6171baa1fea279c5e30c2e0f4a278c8c30ff501663a8805889df1d747c644eda43a0a3403e8c7689d31884761821f009609ae25d826b017e4482035d4071fd2483c0b4860501ae0504035845f029e050a12ec48f04ba0d9c4af44e38c3a4b4a270c0d90281137e3838641040e4604311854529361d0435080eb02020724891850b22b5137643d88c31212131c3f0879728e90f2625881ff1f8a245c1e4886c89af121c1b391c50695134e49080f1105220f2268c47923163f048d94193a34e064c41e43df826e18d42588473099221ec48b87c50f861abc39180550e9e1d4c8a043cf8efe023a0c9c1370ea2018c1258fff022e244c09e815b099a064c96491ad10190d2e411891b25d6469c3b2817b1cbd0b963c48fe0826f0d2c26882e50c5a04dc30c84e309c249dc0fe83db1046246c1ef92f1089e262a1a5c4d3026e0b9430c84e309c249dc462891b24aa47844a5893d079e12c425789310696047449a43cf89a604dc172861909c613840fe862d07b6177c49f9277118a49541e7894a89a70b9431681370c32138c27081fd0bc60f6a268c9fb05ca18b409b861909c6138493b81fd07b621f448d8477094a4acc3c884c6893b031c374857488db1904086858288cb031c2a2445b8b261d221ecc7890f5504de09b82e487771894102863d2026340c30981050212165401542ed8c7e081480986131a061654060429b896e18fc1dd852283a73fe44ec413792c604dc1ec813707be04dc0e98a270536191417684df246a406c0b083ef0a223c3a176c4dd09be0ef491a901b1e02058428a83ee8537074c51382ed077a137426f9235203649f40b0829b24d202fc015807b1e010a6e316898b03fe0a6c229c91b1046113e90b83d1a74e20f2176c13703a6289c24c86270baa137426f901b24721424176898b1b62164c2728f0085db18b40ff84b105da0a6c0bd891b270e173a1dec49907a2496c1de869088870694221409b8136110e80d83ef81b203a401543e383a2406a0e9c13703a60f7e2eb8a18845f36fc07186252846058411743dd8f121f0a0e9c3dd0c5a185c3d381d309c613841ef89fb0fa2096c6b8923c87bf138c27092f1131607fc25882ed10e621bc0bd8909123640643e191d113be1d9472f89ea87bb04dc1ecc5e312890f3e48d83c58f8a095e3878a048347044c12b4137826e258c17283c514320f644a286170f4e18b40e984e309c2068c4c592f1079d0f6630b862d09c613841ec83db23f6185c32388c9113e137426f8d471aaa352c2a3892d0a86282a1ecd2d913f50f4e6ea8646878b04dc50c83c51d1a289a1e2ca2705ca258c24c89fb28c224b438683c487a3014c7ba91d71ac10f164dd847507890f3e1ed87d11ae10f16252862d099221ec441891710f21f14325870f0b0e281450543998c7e0e621dec56b1ac10eee11c87bc8733189c08682311aa649f406980b086fb1074131434b8366069c498426d8b2a06ac0b29090834718bc1a54137826e258a0ccc19903460742123c1070de508be1108455020e08bc0ce826d0281041e0838103005504de123813706f90d2e0ff834a86fb0b94315837d144e262c453942313be11fc1cc839513f50e6630b84e309c20f6c2279062872b12dc068437d85ca289c0ff862b06971384271861707b50b4625e80b9045d04de123834b05a212ac25789eb131604dc4e64247848e2512185c10724c9091e1238189030e0c2c1be817b12fa279c1c6c4bb11ed0db630b892920310c2e0c3817b285a262a123c2e512c60c2c26f84e30c5616ac81088c70c8e185c1b68a270f420e3412389fa871b3a344be436d85ca18ac26f84e30b56408446385ad0c8d0c2e26f84e30c5616ac45a882b234d0b960e98a20859b09cc1e942c78be6195a0e9c36d1432074c1638a0b131612c41de41d3859a074c17242cd859a27ec163839506160e3490583ba871b18c40fe84e309c2186c1c6886f0bb6246c1cc43bb872a07f416384df142a26642ed829507190c2e1ca81fd275605ec185861525a50e6693f89828617138c270863111620c2a1cac36d14310e3627184df09c218c43b588ba86db1874172863725a10c3638492f485cb27ec166c61d061a) (q (ReplayFast.packedGroup 6 0x440ba4147808a345a011c023028e42ba297cf4f19bd033e3208f67019d14ae1b38289136d027603d91ef0139143600e8516813b027466f45038e8204d204eccc90b5602742868a9f094a140c9ee887d102e498c5c0450d813a16ac664862d094a01ec38286230aea19042b7804f2172160c387871b0e2e1f1408f89230a5e4bf217bcf4f1bad02762d7807b199216ac29582f70e0a1c8438f87051ac2188c2b786a10aea129424c8579189a4f7443d8fc517b620f4326817b01e2160404e94190a1a02541f7874324890bde2d78cc9153e01ec2d584a50e0a35842d4923502a2491c2f88f4f0c963cac7678bdb189a2c3c17b84231026049c94c45afa06a14ae54f8cc90b5601ec31685570a562f6a2abc7051ac2372424c82050c4615d4320856f0e821a8408084e50aae456a2d5c07b19922a7c19f84a51f7e1c14311857509be031c2d58619170116ae2d58477135116ae3168b530b562c9a2d6d06125c116ae07c91af24ae1e4432d45a9894a233c44293dd0892108c56c459f8bc63da22b5d47d24bd14f6426847309420b7497d940081cf039c015452f88ee11cc5b042538512413a128c25104a60242295cc4d08ea1b9c63c400f876e003a282c4a50c323eea281cba50a822d1a1f5ce8f14510b963b68caa85c31a1c17240b9897a0b8424a8387007e0b4405c83eb028100fe0cb8161007d04de23e821280f7338403d83f1026d13f63bf859f000904de03d8cc908f2140c664813700f613f481a8505029a2c9a282c639206a48ec92c80f117b6327420b92988a0712941f944fd80f6332427e8977064913f6664813717022a7c2708bdb0a5e31e222ed2c10af50fce4bb84c880e7106c03943dd8ea2327203dccdf00f60d062528340870f1254a1e434188f2132443d891707ba1c8a172c34107c1099e1f7800a83d7035c30281430282053a03dc07b068e3322048c45d0ad501ee09b8cc900f6024463f8a9f00f62f8407c84ad03fe022c65181eb087610c460e8cbd06ba099c62982dd2802215c150426797c23efc2878b8683d72a7c0458ca308fe01ec5f08c7f03d6314c29e84b309f907ae0458ca31f7e2e1c7ff88212631024609b81eb086210dc54f8d4f000a02442cf41eb826e2a7c1a78c7905ca185c3168b8109161894a11918d114e1d740488e1906a61ccc13388d90baa07ac32390cb118a242c28142e597b608ce257861701f20b9474040918c2e08cc80c8269121202445e34233977a5074644407b80f6440429e407b953e0d3c03d82330862353c1f94233953e01ec1a784b706a608cc98f8eff08ae4fc43bf8005070e1e2c70e4233841a12dc1038a9f0e6214140cf8fdf24d6098470982328a0b1dfc1f9c0050c5a0e1c70e878924bd0e1e3b68c3a80f70d3c30b85a9086210dc21d83fd00f62d1c59d8b610a0a2db4241824d0ea2243c1ae838680f710dc21d848b0c4a002ca228d4f231a00140b081e103da07a41f78c7700f201ec26c83f31d663ccc7058d971e3214ac45e45a98b5244043bf8629000916a6312800b2136508c8c680d906a61ccc0b0814107de31dc03780791156305a270c641284618940d1891909c2354a184c2ab1c3d0c0e181830908dd0b968d788232516242c172459f8eda51aa18cc62f0fd23a0210cc16701ce4f3a0ebc5530e69052e07c8423253104de6708137153e00ec0a4814b15ca40d4561814d99e624ba0a5c52f209a2b0c43e821906322ada09bc03b029204dc0eb814d094a4f740a5887a829b0c940a6887a8acf13d42b742c98f46414209bc33f026d075e81a8137829200ec09b85670b3e2ebc0eb8479059213222cfc32510fa086418c8b528acf18e42b3861d209a21ec0a682dd153e413443d88550942167c960870f063e03e45ed459f894211e42ba86e90b3e39fa2b3c59d17020c6618c85671a06068c2d0c72b21d10d064758584826f00ec0a481371f7e0d045a9459f8bf21b9c5ed4137829200ec09b859d92ee413209bcfbf1701004e09b80128b1304dc6924277826e09da0afc13702bd003e09b800e8b0b04dc43a456b826e228a2b4c1370cbd122609b88a088d704dc468445d826e1f7a0ebc4a309422eba0a4cb0f0ad20524664414d99e62e920a4c03b17020524691814b99e62f6a0a4d3ab25e612dc31d861d0226052406381d72592367440f86e9122a15bc7f0804f0e96030485c814b029a12240008d19076a15aa0a4c5290c76187430d92f520821ba49508913099a46a4a0d815108ba2b240a484f70be51176235845d000238441da8c9c8af74bd48eb90408ad7056464e4569807646dc66445678be614a22b1c49109d1157e82590408ab3186c8d4403b8076337a288c90b281a41dc2fe83788077144401d8ce10ab22c042af903515c9157e30b84a1209a4f6443d891707bb18b41ee92d88ab3338401d8559206a31e430b8479094218b4020455b88f2185c86a45598a2233222abc5d10125154605c92108a931c3c6fa45438c5a1294020453d879e32f2288c51119bd141e31685068a2300ec54f8511091612dc7a785f11ab24ffa288c34f170218b42888c4c8a47502c08844f18c322e2201dca9f09e200ec58a8be1199e022c651841519ca11e42518635180a14bc6fa90111eb232f463f870f02f621ec4408fc5122e211c41e92eb01e21d941a19007183a09c404382ad049a) (ReplayFast.packedGroup 6 0x188402f45af80ee16ba33dc54b230d19de2d48a5684ab129c12a467188ee23ea2dbc4a32021085e31b85b68313062410b466b8bc6108c317849a8c8b129431686448cb3245c1e246118c2e1842322c4750081184623c80408c1b186423b89aa8ba7105423989aa845312c4284863d1f8a245c115822901e205ec9c591690e1e1f1c2e945cf8bc6357a2e4c649119e221435845618bc6108c94d426f881647847e0816c848f02c43de416d88ea23fa083c63f04da05b406e80d3020e02c4118416d8c7e09b40b682470162041c062416d892205b410d40c59f961184062405182de1a42026c26f00a2013434845558c7a46aa073cb4b01ce43320ecc1d9042501de1a7807689cb12cc6e644bf9b9e37f2092c5bb02490b2625982c886130a2418444978cca405a1fbc61913a22c6a1f6d0ad24690c263bc83f6856b40645ef42a79f2e41147cf429d856a0c2471182a31f250a66766829d054e0a647ca429d9f3a0a747c742eb8412410a132d033243a47349294233a3ae15c20f0cff7291e05d20e4ca0500d104962f582ea81cf11fc23e8b7a80ef0494549833f092e04947df92c32916078479385870c5a01dc32388c3122e039c502870f242e357c2578baa81cf331c6358b7304662f3203bc077092e35cc092848f0baa4d44a2e8bcf01ce404c0d29069034e42ac25f82650d1a07220f0cfbf092e4b0ca458709024a01dc93781e10b0e0fb450284e50e1e51743228d5e87db4d4437a41e1892e3c9a092c33f03c217547df8125293a01dc38483ed09ca18b4338864701e2230c69b89170e1e485c52e44e586d2123c933926908c23fd406043ed80ee078427292c30baa3efc092949d0c8617dc33b83ed20251396384864301261f448c090df29350fb693780f10ce10eb67a483ac83eb404c078925683c3125c79981f51f7e049403b81e10eca0fb224bc0770c861f448c087550eae072631e81c9088b0404289857c83eb049403b86430cd61f443348d5723021d5c3aa86230c7a137c04981010a0628149fb41e1a8d214240f0860d07fa0684934817f03e90fb6a3485090b9e068430643c3885a0f0a0f0ca551d6a4aca0dec6c70d761582092c33f03c206f42a08477024a37bc5d64125837a186443e8817196a031c2a281bd0c3221f440b8cb5110621e40f080770c86031c19781250252123c3e88d731c1639f431e834d211e523c9bc87090ae6099450285090aea155408086050d1a172417583ed097d07860de81e108ee0b6a189c9170f39078693784df037a21f440b8fb902a2186465a80c70c7e01dc24787090aea0d342b981e11efe4a941898445260e11840d083b5272a13ac33d41e1a02613dc08980c10f1e02c491141bd9f7e125c0de88cf110a230c48b80771f7e0cfc26f948b03c218b425283c5286d125e0de88c31f8a0cfc149cb251d022d420f0d2b30eca2d44826844907fa49c436f8b70837b01dc7df81bd03c2522c8c08a050eae1d5438d81c883c306f47df81e105250b0e311811e85272c94809862f01e2191c8d78791253107860de8fbf140a137c3878b8508f218b496c8df50f2e28da0decfbf16fa161ca1b864a82ef177c5ea40a98c322dd203bc63d1f7e1c240de82c30a122814809871f0e2e1c6c0bb84970a8a4604311949b2156139405480770cb105de80980f10c86522c3ae87d11e8a1a040bb925705264b820bbc75d0c861f447a286812026523c7fb81770a123c642cd85d50d6a4e5c34f860505d6069c0f042c3837a1c247df82c30d5a46047ee949a8587190ca4587d11e4e0b0c341946925c106f6384863d0c86081c26f867d0a12281438b871b0fa21acc0d085eb1b62173c30286110ace06f233ecfbf09be522c342867d28d23832342c4df0eba3efc32187d10d0a1a043608cc08d0b190c3e8875d0d0a1ae420b8f450ea23d8c5c246b9a9162fc435c46c18b0e3eca35cd2d916c91a162ef84a5192a522c02c8cd88c1b18f42ea8a5d0d0a3ebc30646b58baa1424a32862f0946134c7e346b3a4de11040da8efe8587161c6608b7d0a822f520f1cfc5122e02f641e80bd242d07860e187970f263bfc79c81e303c210fc1618e0b1d3a0a5c776803122b91ac625092608cfb242c549867d15451ab607593bc8d4b082466246a38092014c0f9469fa15615d234eca551486056454046838d062972344c4a324c11a169f194688d07197c46288cf1216221454984a30cfa4984542467da11a25b2176c62505d917960d2819b0cf906d60da86828527233c4428bad094241342f284c8836b0a4c34241ad836a06b401540ab8bd61b6405593ca8d0b108c20b8aea8d070a4c57b841d19091a0685f8c8e8cfb035c80d467b8c0a3a9a33bc6690c5a191c467888524e22a1c12d8a8e8ce318b432388c31f8a20f452e466b9e6619a62f18a4285770fec15d83f48ccf0d9c1fd465f8c2e2a8a184c309056919662c985d2825f04bc3254057816a015a322c4af18c518a623993f88b7706942dd40e7a6a2142430640d781ae039a269c4d3078918362e78765235e03c47264601a4e232ba2fac13b08be488a2f2c4731781176e2f593388b9b103c8e145bb833600aa2d8c5eb005608b491f4143a4ce117c93481a10226050c1bf92228b5f0d3c04e45ab80f61f2c04e436f86de367a2d4c07b013a1f2c6e445358836093429a401d803a)))) (q (q (ReplayFast.packedGroup 6 0x1ef400c8fca87773f7c1dd926a86c30d241aa8351002e04841b08c4313fe31c46698c0d049a0abc3788cd30fa21d4427742af85ba11ec37487250e62481c17e8f8b10a21c443898911055d0d861aa8c19002e0d440df834908262cdc43d887d1f8a245c426836118ae320c5f2824d05ba127430180bc86c30d441b08c4e855f1ba490387a91d9a1d3c3a982ae86c3104c252801706a206fc59b8881108e21f4426887b10aa0484126839905ba4e0c28880c70dd21bac3768d2904ea2f740ff802128020d84157c58d1152161213ac275063a1aa415746fb8dd23fb22e6c0170e69053e22b814e8aef1d8c5d3445b974e1d8c5df438986ba1d7a00bc351002d0c1e1ae85cc81cb03949de4017989e3a3466580171d1a0e240e183070d36124c9ad874b08ea129491b8b83098e32e443d887f0dfe1db448b87e50f824da43878a0527450c1e7468ccb0712005c249935b0e960c1c91b926f0dfe12945c383218ed617748e58423233d0c1e2bb832107120c1c43d844317b90c8619092370df50c862bb8389064221ec221801708b62ca22bbc3890aee1bfe7b88cde8aef0e2438284750846009c2bb43898712313a04fc09f02810e261c486ff16210e26746838919951d262a28101249e03521c4c3890e922f72184c49326b61d543ab8705016e0c2417482c2871312941c44749873a1ce6221887a8e2f21f41ce46ffa8a2514c3ac40a583e202941cd445b8e72358437f87170eee116a39cc7570eaa1c5a39bc70f1c2d1c5e3138101249e1c5a00bc017189d1bc685d944a802f0d5c00b45cd900a219c2e64017802e327a113ce8f1e09005e00b8cca81f70b744364017802e1cdc07d932f0de21ce41ae8c7b245a3fc41138cde8e7308943a48c688de31cdc23d80fb265e005c37887388e6f332c07d8bdd0de632e207dcc9f01f60e6237dc34916a903ee00b80fb24d63f7c38283bb8266098207dd237095e03ec665435f8c7a094635280d481f750cc5ee862305ba11ec264887b10fa3f1448b886d109a008441e921706c20d7c07e80fb0e261c44128849c87031d2c2e3401786ae005c1c083bb18862b6c5a48c3d093e30cc0ca876d10f61d6c04243bb993e0eec66546f188f61bec0b643bb8702005c2208b11082a05cca158d1f19721bd41ccc34918f50e06627801707020e646488af319162efc23a8c048733005c1c0839917ba4f4c65c439996062bec3798ac487030e643ac401786ae0d2400b838116f2310c6488355181a2c0c20c84470ec10e0600b8c4319220d54606824d18e20b7423d85c7246a406c3a58151018e48aa00bc35526ea48dc9db86f1246e0d542239375024212941dd93b7098621ec1c08017174d0e069db84c310f60e0400bd3050e663bd400b8ef087032e645948761177d005e94c801707021cda1ddcadb15e62b9c1dd816d1b722b1443d844316291bc625284c710f6245c8e5926f19bd0eee3788af285e330041ae8c08835f1ae448d411d8776370a085c49f08ea130c43e81fd05e10026085919d0c8204742c181af035215fc06a918f1c7615c427b800885e305641ae82f08ec3056412687611d251d8e1268b988aef2ca46ef8b868a7b42ec9038576893b4b8c24e82fa87134f7443d89172396337a1c2c8170a7a083a1bcc4a3273e4f72178c861102e083c1c2838905f20bc41bc4761a2ea3b1a0f2c42303c90eee07183bb13091c2e38582c28ebf10547fd8f58809b126431391fd00991d663bf832700091d2623a8bc9245a3f5465e47399faa1ce23a2c24d1811040e08180a50e5e07c23a1c42d01ed1cd6a2794530e6a32fc39f8ce48e83042401546318c62514c667444ba85e112c39fc4a528611ce6a298cbc8e6f3d347774735997e101c60f40f786ce03da397c16302d600aa120c23f048221b2040c75108fe0202394cfc322f9095612a887a848f18fc123428f851e160a390c76b162d1c667f389228e2f124438e816503a20882381c87b07391bee0c8887a8deb0ffc1ae80ca8de74fac0ca46f1960636e49dc46ef87fe2ac21f5c76d07d5162609e85888937178c211849a823f1b3c396811e87a7178c1e946e3890e373236fc2731d891b561ce8c5488cf18ac7d542f78c860bda144c2e705110ec62338459076112263ee84888da311cc2a146cd8976033e3d0862724fa033c91a46cb8e1e4f9a364c7250e5647d21f6d27d07d91b1e3bf806c88df12c480543d98ed6480216cc4ad2015096e43d93dc839f11e4252862d25b2096c26e887d122e242c1ec92b2838f11dc30c862f0946073c32389ab038e3de20c9cfff12123f140c942c188ea11cc53742b785020b62144c4b92129047e1608d6080a31e84102849909720d9c23782e70f76189c1448287023e02b4028816f0dfe0ada221c917242e1c3c7e293a11079073e23b86c708864a1c40a81cf1b751b1e7dc84770886075494346c588ea2c72273c4471dfe139c20c87628d874bbc5e046c1894e486a35dc9ad23c10b3620782cc882306142088d84881b103416646b9895e512235ac9210789196632c88148d6706cc72f46ad8bc62b5a34fc9170d0b0f14255467f913619fc88d46838a12037a33ec5e315c5037e31e80de8957178c2ef8b06838f071c742437f82ce0dfa221c6191a3505263d381488337066c22143a78b360e9a017c033005d0626255818880bf) (ReplayFast.packedGroup 6 0x47844df9262828712bc30c90891abe1dc43b9871105c101ae03584b7243e1cc41ca80930092010c2b9406b96ea01ac0b4871d0c063f7c0a186c70139050e24892670286117c4f783588277027c15f813b259a00f45ba413b857e027c09d855708c10fee40e83fa8277101c57f84070276126a1ecc0c126a904ee09d807b0bc60f941ec449b96f6185c2f18ead0b0a2d9c9378b76880f101c55a84b70a45101e25b849b0a46101a2b2c4b7085251dc9324407880e29542f184af0aca024ca4580831abe1c3c9aa80f1025d101e203807a8b0b1daca4592008937121c321849b21360a6c7a785f1085201ec3bf8fb68937190c203803b14aa178c257849b0acb12bc31685872916357c32392010e1e230c3b28a05122e1acc8c58b68893718fc321864b1186245c3ce870f0afa43847d84407895e126ca458466853718948c6829b04410afe15f809f080e4b3457f4407857e12bc30c846d0e1e173a170c62d24be18b430c8647118a242c6af81fd090a172c3d5802105c10afe1068461057e101a230c641040e137c318440780f60f6e2eb861907b10afe04f8077057e1ab430c920124e21d9461c86b3187d0afe16e84810b3618640fe862d095e09bc6af920124e2191c38887671186231443688170426084406485850fba0d942b2859107b509be31686690956196493141d58b0e497204fc26f01aa027c15f826f03aa00a45a641d588ee09bc04f82bf15be12940ea83e38e1e11b204fc2bf04de0f8c04f861908c10f8e15f826f0ea6128410383e3246e2abc211862d021a19042c183130e1e11c46fa43e38bc21d6a0cec5d707b1027e04f945328a23ff40cb819d06aa0f8c1a88b3116c22d645a08475080d027e260945328a23ff40cb819d013e0d541a881d1166243345b0840716b1118623b84a1013e031c4d4409fa59e11847fe92d523b6027a3adc029021a19042c18b65155e2d8438786171ab9178631f8029021a404c2c18b65155e2d7438786170bc2357a3a9c4a1057e09bc08686410b061c3c23b81d515e10afe13782bf01aa00f45a8859f15c51d3e37485ca8e472b8c2ec8c78857f0afc13746bb8bc62ad2185c40b0d75040e25d836724d610b40cf93f10616040a15fc2bf09261c8a15fc351007a2d2c250810d057e4d52391c62326b6081c08686410a050c4e311850326b50b4e387806081ab514c08686411ffa065c0ce857f01aa160c169918e857f1c3c18941d58c3218b46af8df50f3a075415f431389920c4c43d458583fa04fc436426f84de31741378a7904de1c8c2c2458d8bae163496e472389be1c8c91c8ae30e46130409d8735a5ce0272391c641040e18c22c2c26f0b0a16bc2eb92d918f9161639a874f114e1c8c39a85850e9d1c8e61586170e45161625284750b0a04ec30b807b25ce2ba23a7c34116ad1cd630c85050e47073c615426f8e4609bc540472384de1c8c2ab84df16be18647de8c308e4709bc39a8a8509424234391473f8c2e18645b2473584de1cd42d7873f09c21d3c4678885209a11242118af48e7f18ac25085d70362378c5b247358e6a1384137873e8e9f18ac2eb87e119411cfe26090cd0e7e150c3a0c61719411cfe1a08af48e6b09bc39a834116c91cd630c8fbd039e30d22c6c58d11851bfe260869e8de352740d8906308ea293a34fc5d7013913be250851084df09bc26f84ee84df13bc137820724721904318c623092605e42a2935b0126140c29ec043217109be13784ee8a23495424dd391118509be2ab86410926188c13782f70e561c149ad80930afa45bc2b7426fa4de126c30c8b4504de2daa24dc62d0a22126c23b84751555144631684a11bde418c34f887a89df1444277853d00d60d042d7862b1492197c24d453d8a22229c2778511068214f22c2c643099204ec4418e29007514f63218a75073a04ec441803b10f2197c92a451189de2a8ca4e81ce89df144445385110b0a16bc27784a10c2e18ac23c853c89df13bc1fe85cd889221ec2c6c9171ed916161a084a11696132443d89170b0a3db403d458589422d2c264888310f221ec48b862d0f8a1c3ca4586490b0e28145bf8fbd1895144628884c10c861f4409d82f68a231444260864309421f442c2807705ed16163218b4b099221ec48b8585239600ea2c2c62d1696132443d89170f8a1c3c502943704d914f62eb90628a2311dc30c84a10c5a141483184c910f6245c35691cb0b5d101e203873e89df2e1423b8def10f6245c95991970eca372c65d444da32e2a2a136cb4b2916418a0d8c6191a6104ee136885b022206c409d42f58c36096c40082f51f090eee1ae84a725fd0e66863853c80330d5c00c43619d9a481c6944139a3b61d0409c42af8c4a047200cc019193d02f69648fc5122e031c13080bc80330d84a278349003231c41aa8c0d195a09ec1a88c43049a04844ff801719a60abc3788361073210f43e88f64873318c48e0420381e2113200cc351189e005c1a881bf06c20d241aa8019183e320c209824d05ba2cdc43e884d0b9a2c64014849d17161854a158ca680330d841aa8c19002e0d440df82250242104c1268b3710f621f44408855109a211c1cc84a105ba4e0c17e80c70dd234a42c688a50fea080c65c83bb00322c446d18b8284070b7412682730d720c6c15682032451006625d80e3274a36fc13090c300a6)) (q (ReplayFast.packedGroup 6 0x7765a584ad0c5e3f1443d839d09ba31420d8c181012e02fc256863d0c5e0f9409a864726a205de2699012826b078c46140bf8c7a1e84249838f0e0a188c2a2949b26b6024c352804f0eaa04d403780bf0055025e0c0803b012e2f6a072c6170c322caa04bcbcf01ca067c0d881dd06d208840fb8ba3073a21ec7e2822914ba025c0bb42299f7a0a4a110c3510b5d025e2f5809683ef06c40728bcf0c5a128413641dd81ca067c5e784a10c8651943e8880304ae357a0d8c8a701ca51940c58105820a009c3d181c90e0204020c5c63d0c4a1244102864312d6088430992c10fa2164c38d8f33020202bc2b385f681cb2f3c072923906d2124c9ad87550eae1d2403b818b14b9047e83181b10d8903965e79465023e03940e8c619164903960e880e525c2233c442839d1576167c58e411f8e0a51945e78623071e48dc03b8199246a430c11b892710f621fc0a881cb1582297448b88110fca4784211939b178a047c0ee8b97050647da0e8c0770b5a06620dec61709e1067e30b8bde820b124415740a78c32524204bc509014e404c2ae8109020a025a0cdc63d2441066625093dd0892108c55d418b97462724592418180d63172069cde724a902961b3849102d2483c0cc80a4812f13dc015406b81a60d5c01d806b012e034c5d6818b0b5e185c92a88c31f8a25344628437090e066c0c08b50833747141b38c64830331947f4860702d2081421b848709660d9c1818180831700ec0358097175a30943178a79114e2d449318e1d24be20543c490b681bb026c11540d3812e185c0e78c6c8137018c2c48210812f067c035803b012e2eb463e82cd013631b204fc62f1f8a4654326822b1f0a329c0c5829881370da424985d50bbe31d404f814302d21a449ad819b07de026c0fb87550bb610b40de877c813f177c63a85d5013e48e40538b5107d6319421681a703ee05447dc8ca7102a1e4485b409f8c5e01dc04f822910f5025e035803b012e2eb415e8c731902128c28886150c323fa45ab409f9c4a309204bc06b00762eb4317809f18e6128c15384a30c5e0da40b482e1241e03840bc80d301ba074461585bb012e11d40f883fd13550b8603b8c2b08ea05e4862409f80d631b491c809f06a201ac31784a30362128c91c81430c5e191c467888527ba2cfa04fc14300ee128c3178647119e221404f42cd8bae31e215ec06b057a18bc91c84a303622d4215ec06b247231bc5a78de725b90a9e0d88b56813f06c404f42a18ff6230c7e2861709620f442e7406b80d6317208ec6250f42126408e4299806e004a137c6e9004d01ae01d826f00d50a4684f93a7251509be5718bad033e1fec461826f09660d9c214938884df067c2f18617261631920cfce8d18f905e630b8c7c828718645a8406b807601ac636814318da2b8c91b81791759050e0a18ae282f3071c5a841438cfa05e431784a3028505e696c8bb28287184463e409f9c4a2cfa035c06b013e01dc32187d105ed01ae04f87070b5e01ac32180770be23cac6eb87a705de197447388f10e661cac7948f2d0dba1aa438a409f8cfa0d6414b809f0c861f4417b8f330b3617dc87085190db2281478c8f390e4a1aac280867f1e79044630b8f1a813f19f41ac8297092605e4399935b0eae1c1431180930ade0af42e890df1dc63c4467d8d9480d7166c391403b80d6027c01d811118b24bc409dd10109f9044663684b725e210dc1a993f309f900ee01d92cd027500ee035813b18ba3a3463e86431d1a0a4401d862b02221c8c172834f028504463218e8d052200ec088834f0c2e119c462890b102e17643158b5128363f840a8874b1b5e067c92f826e822304442b284fc8523121c14d8ae300ee178c5a88a790c5a497c612426f9d5a30820cfcead14ed050e51d8aad24be2b4a09dc06b013e31b2035c06b259a0b82035c06b0b5e09bc03b91010d8d01ae09d806b150104ee1708e8d05c20d4c17084b704de01ac20392f100f604ec3208fcb01e244041ca85870286513414882a1033e1b6c26c8d96833f020c05184cb193504ee13782e1027610ec0cf413b85c212dc137806b080e4bc403d8641028604ec148944d287212fa0cfc13b06a60b8209dc26f05c24bc403d8407096e01ac0a1813b053213b47ef819f059a500c398826085331ccca268298827712dc98f845727e213b409d8d7d054d050e6018b310bae050a203c4e104dd0a865a08b3116b20b748cb8fcf05410b86035809f191d09be035809f04de3efc2d78461095e101c17044618a0e1182203c5d91d1a1612170c2bf16b509be035809f080e09bc28382e11d1a29f2283ce8d15d90b867468c2d0a0e2d6a137ca810c860b8456a8aaf08c218b4257803b04de497a170c5e3095e18b424d861712ca1c4c38882e089372d9492f8c3485c342243b382e116bd118657a84398bae1dac30b9200880f027c0358c8f05cb190424588ad03461eba148c6411e9a0a442be42cd80f2499209dc01f0d320a7207fce9f0db501ae04f813b00d64b3408194531ffa0d540bd80ff095e18b43e1891d10d232a41668c0a81ff1dac172406b8276027c03580ff096e487c97883db0b5503fe549806b095e03fc15f85ae81ff12bc03580ff013a0afe30c851081ff01ac257861906d206841ac8439057e12ec9358dcb01fe05fc3b280a123fe422215fcca9187e) (q (ReplayFast.packedGroup 6 0x1ff40d38755005a17bc28c80931ae6382c77f902301ea3bb43538900805f082c14440078c861f4477f8e0b12d601c407b85d5062a522c00381a70c5a17bc28c802f18160a7c11b82a51dda3ce476c832b065a435c9938e7d1e823c646c78e54805f129413640079dfe382c6b983b90baa0dc403881c30c8607c4759817708e20ea41d28f451db21a3c01982a5005e096428c882d106617bc405886b0b36001c8628426830f432c455807d0382442c00a8ea482ef0d9c1f4851c82df2ccc2058b3482cb2fac5f48a29165902b68f08a628083010403b8371020a190c153896b015a0cd432185f11e9e355a056c041033216ba038c04106e20cfc08240519abe422494592e91ef10106020818728ca05dc7a7404180820144110818706e20414560862f0c8e230c7e28917234e20f4975817b01e21d941538aff03ea1fdc908816f037208849388af880a301041b881050c86124c746935b071e0a4c3aa80b705d202b405f85f115fe01443fb923707460eac2d58ef31d9e072c0cc900f050e01c403f87331dc637fc7948cfb0b1d01460288b0f09460afc55a4051830e0dc40828aa703a249c46d38f63157a1d941fe84b904a501062f1804100a212c430b8d5f054e190c3d387d10c861c3c4018a0505ed0146020880923d212c43178371020a01440e38423035a124442d87f702a205946c5817b03b60a7423a85611026196c38f80c3024e34dc1a48676853b31449ad83a3061231320edc80923d232ec05f8cb6835b010433581c723d2522c05f8b8080a301041538371020a06b410284910fee076c1f28ca919921e849ad829300a212e41b3875507460a7407a41db8fee059442d84b106e204147bc928b211205ec0788765242200ac0dc82a3017e32ba0dcc4b9050e199a0d6c04109620a9c1b88105199a02a43828f791abe42240bd870f0eca0ba4654852b0585010602082a7030e4b645e74041830e0a9c02087f702a212441b88105035a067c5e78ba326b6108c23a874b07460e5c59b830b10fe2f1440887e50972076a0d6c62d00820a9c0c38371020a191c93888c7119e20443f28885035a2f4c3228ba8835b12449ad87f7072e0e8c3a5838f02ca054442d90c303960af425c91eb03b60d0c39981ad03722e4a15ecbc3073a2e72020c2a7030e07445e784a50c5a01042cf86c482ef12c40bb42afa3c22f12010c90b090a4a847f0802110da1a1c36e848885531c7c50242a786e20d1c08242a39952240c4148921232e332214ec779209d08de6b982ab05460aa477f8eed1db20ca411b4299821e404a149c6610cc61c2a0dcc1b9050e01c445541cb8c4a430c0e5428381fe22aa12bc2e3118908de19189f4846701f482941998b361b1a00fc29d1d3e007a0c3c371206a04160c38105012e060401d819908520d9c259823704ae4e24119425788722b1a11bc42909663aa20ccc03b012e061c0cc8ac08467230c315859b1e9e191c110c6171625084624384e4830f025c0828181007647a4088ce8d033e0672082c181012e04140c3803b1582166c7a78111162613bc30c8ab5246e1dac9b78a42830f2bfc082c097030200ec08281870942088416c92d71f8a21ec97b89cf069a0842110c105030e12842ec862b1bc62f7a0c3cbcf07ca0b62082c5d904ae12840828fbf0442061c16c85fb059508861a68220820b095c2508233020a095c2cd86430be21c142ec823708463bca12bcbcf095a08ce96b8229905224847a5422183a2119c4678885179e4bdc5cb4211895a4b5c7e2887b05b2185c1f2839d18a106669fa8af8820b18ac2cd8f4f03a2191c467888503322f3a04bc097020a3a341ab807a826b242c2294105812e0d5c09a8181020a025c4538e8d00ee10dc1088453102e242c110941b25924a847f08151018e1ba43a5857305fe0eca110cc5124c62a8a108d48b095a18bc52a830f152220a435a9436837b177c6234135820a06f404b91fb030212b40bb8e8d291618f4317813482ef18bc0bb84aa837b06f404b41f78c7a15f4960851303bb02bc2ba41bd9d1a0604256862f0c7a06f432f81dd026b04d432341bd80ee3a34256862f061e03e44138fc510b2230c0de8a910c96185c2c38c5119b2095c85e41dd8c5e05dca3441bd80ee18bc33484ab0d5a03e450282dd05a5041604b8181007604141ab88a700ee10dc24381b114ba2e8c5928e1d24c6033416e848303fa1d2c9ce41b19d1a2f7a082c09706ae00ec560803b0302041452e83530bc618f432181b10e1e34dc2be948f257e43844ea8f328363185c4b241058bc601dc746848714c22ea4316925f165608140cf8ead240225945e587650e1e12cc1b38cf11a6e07249f240dd88ee18bc250839d04b621f47e2881701ba1932080c47708ea2d1204bc105012e06c408081dd19c206f40e741dd8c5e190c453852f03ba191c46788851f7e073c36a41dd8c2e3382080c09d09260e3c382935b0eae1d542a280932936040433d867483630414664418b85ba48120afc625004e038c1194105812e060401d81b1017e04140c581c304422d2c256862f03fe522c0fa81dd0456193407880fd202650dc229836300420844109813d02bd07d6a458b4b2189062e05f86430fa218bca45818b044207da0c5c64303ea200a082c62f114e04147df80bf031607de25586ad2026281416e80f105a5) (ReplayFast.packedGroup 6 0x36e4529403fa84600fc0cb8551028100fe25e82d10f7a058401f860b029d026e270809a81473ffc666409b8146026c9789035007611f4052862d016e30fc636926324ba12bc40a8587122e0f1466040b78c5a18642528505184a37bc43d937f122e161c1e28c46814b40d404d92f101aa29e45388a93095e0e74316887b0de2245c1e294688137028c06a80a5013602dc05f8e8d00f502fe88080bf074e30e205fc62d1c5502de61f862d0ad5026e81a803b014607f406a8a79153e026c53840a581aa130404e858d014703545a28a55014618fc9788b75094a4f7443d8881122e1ffc3ce870f0b0628140788b7d0b0e490409684652915028e316800116be2e040518b75096e40d45a8864122021ef45b5817b06ba1dd41eb827306a62ce2051cb81000236e45af409fa32e3f04314409ba2022a2c0d7844c812f02945a2400186e2000401d80970c56027c04d819f0b360c1405186468137027c038809b1efa522a04fc371000200ec05b809f00e248e459240b7813e0dc4000809700d601c47469239013602a45a2839d172221ea056c0f9283d029605489dd14a9028e46189171e9601aa04fc61906e2000404b819d00d5026e1b88001012e01ac02ec4ad0a21011e7e281ff0456090404d4033885a0292018c61718a100be0e8801e80030d241a18000805b18642a084a3013e08fc1e4401f8c5a007a003c68326a100060388001005a001c91c802f28d2175c0238a9e805f00b40038001293a01c43d08493005e49c45454013a34e004c41e402d80e2000491c834700e200b434f8369000e00c40199350806301c4003802d00621a7c1b48541006650da01ccc3f0a822d12018d03503a20174056402d80e2000491c802d017e0002016c071000e00043d08493005e40d4016862f0072497c1a3809d006205bc210840f1c4100e60168071000e00043d08493005e40d401c8437096a028c2d584da8147379c0514039813a00c401c80a3a5ba2d1201cc62f1186233c7e28885129a05942108e20805f0d9c216802e805b40d40e88039068e0274315925f005a2c6c2108b22807340d45d28b8d24aa233c4429381068e2e7a000c0010072001c1a3807128fa4d44023c3690067028c0619012800300e400083471525000601c800700e20004072834707ca180405b862f0c2e191c462890b1186245c7e28071000e000407280390c861f4407a87b30e9600cc1b4804703de3cca023c0e502d212441cd92490762117c0239151018619849ef871f067100ce01985a881eb474461b40e582d212441b3842d0735000601c80b70c5e00041a380e4805f00bc1cd40e596f6497c6224001816e18bc01c80e50002522c317864727c2230a000c4b500e210dc243862f2916191c462890b118603d492f87b30e962dac1b38daf075e000401740f5928e30e2072cc3f24be2dd205bc039206a02b61a38bce81273f843d98b1c807300e403ec8a700e100e600380710072024c03e86ff06d2128c317949d16962954a34822d099221ec43e8fc5102e08ac65a80f1018e274a049c039169601f431784a30a82132443d8fc5045603c42eb807b202650da03ed03501ca01762608b970842017201cc1f50c5a40d4072801f894a047a003c01f017e01c4453807d0072007c0388007086e0ff404982a926a1024e31785d51696128ca4a85b710f621f40bd8fc5102e07cc115815101e23ee487f943680fb01c4003843707fa40d4072805d964a2f3c5d18d4914b900e603888a7007218bc0388007085a10dc1fe948b0c8e233c442949524e2388201cc071114e01c40038437206a0ff4316802c803f01c40038437206a027400f85d700e248e421b809d085a0ff4018c62b005a00c4054864711863f14019c94d195100c631584a3089618345b5402d83a2191c4678885089200ca00fc37100e2001c21b809d085a40d418a86430fa21dfc70580050bae0ff40e18f3303ce07b47598e9d027a01742d380311e3244a477683cb0d6e09fc41d883f100e0edc0ae818f0c3200b400f4033973e10d452d401f981618ac68684a31ef226ac0c6801e805b18ac01686471186233c7e28885129a4e04654402d833e191c467888527022f3a00fc47517d1001e81a80710c86001c0fc81fb02c605ac016801f015a1e84249802f00660694141910b0cc21afc4e090ca803f00b4038800703f605ac0fc8f331c163bfc00f80f7055603d2016c071000e07ec0b481f9206a01f43d08493005e00e40498e0b172e00b40bb8127025239f411c8e548073124c038816b206a12d40b88b9701fe16ec01c820b05ce1a3419c8293016d05de5318a4d07d6299203ed03500e2001c0fd81690c5a07e432180ad1e66382c07b802d241201c403e812702e239f207bc4b9034e1b8c34f40ad868e1f42016c0f70c5a0cbc4618917015a00b492e8b3881ff305c9fa8c0681ef0fdca4e4039865a18f4894832b263600e203eca6314ca1344536402f86ce4e3c017872e806707040c3807d01fd00b68f08be8800f40d42ea8347000e00b4049838e805b01c432187d11c163bfc407802d03e205ec019829f05563bb407ac2331e7100ce4e784b11ef100b6317807102d605a4a458647119e221401682ab054a3ce474f8ed8805b302c7128164800f190c1a3896b062a01c40e184b906ce4e3c0038493005e1cbc0f882b326d6))))) (q (q (q (ReplayFast.packedGroup 6 0x48d480d87cb06a6054406391f51c3229a437483011515039601780030136000405380e51d1a018e31780e724c6497c40a881700c6114c03d40e7a9162d7c5c28081203204d45c040e58002026c001802f014e2a04a4e8e8d1546030e80c836d026a01ea053ca5d03a22eec5929263103e245474682b4814b32841268c1a80731d94926402f86ae000a00fc62f04ae191a007c3431815003631783190a75001e0e993f88007000c0078c3e800700bc000809b001a003c3168003003e2f3c1f28647000e1a0466689090c1d00be000809b001a003c001801f013a0f9492a401f952618b446188c51f8a245c00f81ff061e20f48d392eb242e03c4079870f0d5e00e41f2886f0b4a00ba01cc6e10e2a217c47c401f918a242c5db922717a5000e0008003001a003c549801f0072024c04e92550ed6175c14a91af09fe03c407c915918d900e600f800d0071024e24c935b0e0a189410285550af213d4a4b40398962230c7e28917107a485c8e580f10e1e00be69b809c804310cc15b401f81362f3c007c0930072003404d800100422e8c317802f003e00c400782df0c8d007e01c809b001a2e8c251862f0006081424c801f10f63f1448b822b01e20c4c31e927f013900be2398c30803f128c00f400f8c5e00c43238001037e1b9c25181ff045603c4264887b122e00bc12083df001d00be615802f13c60272010c0390136230c4678885004202947e2862f094608ac0788039001a000c1028499062618f404e84a3122e000493080be814b128c4678885000206fc2644021919e22140104093807200345384039801a00e4049862f0946389443d8fc5045603c448b937b0f39024e1bc809c8073026c01c819f039e2f7a01cc00d0006026c0008bbb09321894102870526b615bc3508555013a105c2e6402d8c5a12944d5400d8006518422c8dbf02c2508c07191db027208b40af4003805a0034001809b01264af45e7800115261a046668e1d0071024e016800d000602940788001014e039c04940a782661512052c00d014d024e30c81fd000212c441e88231f8a205c48581d9191e30fc6668fef079a1eb2016cb75001b000c078802d08ee00343178fc8801b026c0068ba2804300040ca8b9a801b00340168619013612947dd8a5c801b000c006862f01e2128c1158fc510f60e7400fd261001d0036006809b17450036052809b005a000c07880210212026c0968305003e18f43d0800c803f007c38b4021894a11dc30c81fd0002060431682dd073a2784030887b10fa1c4c48b885510da205c959831b078e1cf409f8cb50042031c2a28bc0803f205c7dc890b08ee18640fe8bdf0186129400f809281873aac5ef40a5821e000a016c00301e2000407a862f094608ac7e2887b1c4a49845a0400d8c4609442a24003814a30fc04d80a50c5a000c30c800d005a030c928925f102e114c34f40c3801a0294549402d8c5a296c92f925d0b0e2f34809869e8007026c0528b230c5e00045ad8b4308f600345298003169e0b7418780f9083e208c73e87310e560d641ae884d0b062d9c1308433018e0dcc735400396862d6c529871f13c64f9c1a18b35073200b41268e670006049c6f940a5814a030c04d850501bb15045d140c38186029400684770c32128c86284c910f63f1448b81e30c9a4acc31e85a3153d030e00680c2814b039431780a5001a000407b8b4108e61b9c59f89e301b903de072862f014a003423a8e250dce21ec48b80f703c618f406e40f78302278c7b6809c81cb026c58e8001163e003431684a527ba21ec48b87c50e1e34dc06ecdb90139029604d800d149618bc00082c114a2029404e84170a9234da061c09b14b9007e1bd82f4802712c41208012801b003400f85d71992030c8098cc0818714649a8401f801a029c31780a9003e000432388c5102e242c6478b75187e11f409b80c706aa302ca26824d1f06030c37482612669030e3d68f7b0e0a3332053c09b179d018e7e28917005f0f048d3402d968603945ad400d805e030c30c8477001a003c862835517da104c59b806310f5003e0008c30801b030c06e80a70c32128c31781210386003c6dc92610bbe003443d400f805a11dc30c84a30c5e07fc1ce836310f627841098fc5122e09040ad81550192193411587c30b4603f40079144805b07fc37a802c801b220c006946c805b11dc314802d10f5037606184770c32070c00089db0692060406e836319421194109400d88ee3f14016800c8187128c0618141122e128c3178db90f8a4dec5c0400d894618bc326800d0455018e251862f1f8a245c32692b30f8a168c3878d3718990036031858b114a1fd4405800c81eb026c592402f813600040178b2503fa11dc5dd862d094a2e8c07a8bad073a0b7443d887d13c221b448b884d06ee1f14365849c81eb496431e8304803f175404d801f015218b432388c3118a245c40b80f5179e485c258870f01ee11f409b80c727ce15142ba874f199903de0548d3701ed03d60008c8e803f175400f812d0946190c07a948b027a050643d9260827b1c1448b92170e1e34dc2c09219293504b604d81d101ff11cc31684a51a4d03de2888b7681eb11cc862402f813600ba00fc5d50136030c30c8477218a007a072d44d0dfa2cd2061c00116bd02fe7b68c2c816f40d401d409f952e027c54740a594a2) (ReplayFast.packedGroup 6 0x12bc316805500760674042861708fe027c2d48aff1bde172443d8587122e030e1e28b06813f021402a836d0075021602a819d0aae2c4a02ec05d05ca015202ec05500ba185c014819d039e28fa02ec0550c8200a402e84b70f5e033c3de9409022629240cb802b0432000a02ec055005201742d7809b0aae292202ec055007604942ab809f2202292202ac055175a034c02a805d020a030c042807d17750216069805500ba041406180dd03a22c945dd84af010a06c45e740dd80aa017406e811d17bd03760968bda81a7015402e80a7820a2b0202ac05d00aa029c30b84b101a6402c0c0847f18f2114c40b890b23521eb41378b5081a70414571405580ba041406180a700aa034c30b846f01ba0a8464e40dd8c2e11bc7ad8159102e045c22983dc81a704140618af1025a04144a0808080ab029c02e8055020a030c27d8b5f0c2e11bc8fd80d308f2323a02ac12d01ba04140618aaf23f6015457640dd820a11fc55a80d38c2e47ec01386e90f5a242c97684531991029e02e80a7020a030c06981c7020a0374650861908fa3d6c0ac801f102e114c1c940dd825a3a3407a8cc881a704b40828b1301ea2c3a053c0a700ba2e1409680f51701029e02e81050186029c06980dd01ea3efc31e81e310f60e7470d8c3481bb017409680e30a8a3382069c105014e04b407180d301ea3efc31e8add03c61c0a069c545162d029e09680e323f6029c07a8ccc814f1514668406b832a000a02ec05d175a017403581110186037406985af014e2e8a06ec0dd0222030c035805d027a18b42578141087216bc08f4141946a29646d18a5a827b01ac02e8b2481bb0444061806b00ba18b406e813d1d1a1b0c563413d9d1a2caa06ec05d00d6044406184af028218b40a180dd013a04f408fd4650c32497c08f8b9e827b2cac5918aa7163e2c740318475082a152206ec141027a18640cd8fbb01b9066e55f8d3d176d050e2d783db027b2a9c09e8b1e828352745258a61146a2964746808514b5044600185af01a701ac02e84af03a2144204bc1a70b5d01f630b862d07a501ae02e819b00d616a4a32819b00ba01f431280c3040a067c24c935b246a07840dc407d8c4a12bc1028d5f00db1c3c0de406b80ba044402e819b01862b040a08bba80c74af469b405d80da025c02e807d00d6034c0318c2481a712c406985ae80fb01740368097291618bc2568e81152220a4490807d02861a1403d4143a9162a442cd8f4e80fb522c25681ae80bb29e4036809709620174001807c80bb522c02e85ae812f01b404b818103362b8c27d8c7c812f025c2588625040a18bc740882912421f1438781430b5206f631e81c9280a07da0b3ca05160d050e1148e8081a31a142d4409780da066c53c84b11f7e01f603e8a9f0962197c334829080fb000c000865f201603440b3406d80da01f40de80031d1a12c431780970286034c04e863d03c619f496f4097800618bc74080ad1052027449086851522186404b41bd896216bc05680d38286144203ec64300da12c4a4e807d0002000c34e81730cd24a2c6af8e9501e21c3c69b85f080fb5274069406d8c461c14102807d1ac249b4386800326a63fdc0de859b226201b20dec5a9037318f428140d381a616ba0d7c0030a2216ba0d6c8291242472a0d3d49d0a210696a398a5a82cf059c51e40e981d2068a0cec01b0005066e7df8002832b0db42d7419386da2a8a0c7c2210c9106362d7800282cf2964542861705b103461b68a48818b0db45304041808228f200dc0d102c20dfc062801b01ad03461c380d108be125410d81eb043d0316320816702c20dfc06080c48317188c3208187a57a140a0bbc2dd19dd05c68639175044505be709833082d7205c09b4169a18e45d410e40f58c461e842a280f506bd043e08789e282cb0d7416e824d08024d9a0b1c4570509057e57f8c8f027305645ba412d825a04e40af80e523d22eea0afc0b702730db409c415d8bb218ac32388cf110a34f42378e1b1645053e1f18df4827304b469e81391d1a47ec8f492cd165504e61b8812d0c8604e491b87d1020a0d5427341419b7247a45e74139825a34f409c413da3d236e459141399b722dd2096c357025a04140388af080ab038c252810500e2009c2a286e900aa2bd2096c125020a36e42eb8abf06da1dac2588b0521121c1430c80271565049e5568d3915d10496a278198821311f44628fd3119d040e31784a3020504161a880028207105ca2d40fd8b2a049207dc4a7031503de245829a81c312ac9d1403381c200ca07ac109033503ce4fe810281cf060463040e5838601c2061c371020901ae1b8806a814b18d429d40238412008a040c50f032500be3b5919a8007026c000800318622e8c317802f01ce00c4628901906da2424489807b10f21a0c0de8646801b375432440038002000c01780e50102039c079800d06a6122c0009445014a185c061400d89161894005821f02c20fbc650861713b612c400685110b0e01ec64a901305aa176a079c00101ce1d7400180e501362eec0cf8bdf056a1d444848917055e2eec245843106a651146da8b9681cf3a3400140a59836029429a8ed88103000c072802f0136000452e8a8101ce197c55190191212245c23d81ff0962020413492eb00f62a2c3b281a7086212cc1fa834706b603ec53c40e78916)) (q (ReplayFast.packedGroup 6 0x340ae80a9131a074204dc02d00e3041405c40518e3e018a017c00d013e2aca016c00d00a2522c018862d0c8e23144678817110a01c47ad924b005a2c4c34e8eab25f23c1456b833d15fd00b60068051291618b4323807108fa00c4001802f01361294016810908260cec60d409b801a0144a45862d0c8e2314038890b014501c6316800d00a201c455a84f3170901c6006948b0062000c04d8473005a104c19d80708137000c0068031067a2dd2028c00d0c5a01440cc803b0b5e030c04d84c108e6027406e8df50e1e018a06ec4150ddd026e006809b001a01440cc862d018649c45b5407d801a2dd2028c62d001a01f401d80c300a2130423980ff013a49bc55a81d1082a196c068d3a71be9030e2d7803b001a186432388c5102e3d6c925869d24be2b5a028c00d00a2026e74680a880a301f404d8e8d00a102e60068ab480a318b432388c7102200ec0068031013a2acc9378139179e0b14258805105022cd204dc00d14a901f66dc862d019601f469e8a4315fe497c04d8ad680fb032c746800d006202a4559903502b901c60068b38805f02e4018400d8186003403891fb005e039403e87411f7e43342a140c380e247ec017800d01ca323a03ed23700e303d4006802f01ca2eec006803123d201c2017c031206a00bc03e80311b72024e02e8bda80fb00c41a4802f001a00c44c6807180ba16a2017c111005d0176102871f01b901560438e0e805f00bc03e800c805f3334018800d067e039424c935b009a0154090802f0b5200340728092805f070c072926d0062190c2cd91310be230fc017824d001d0156018834915250036065807115e203140068341094a017431680cb00aa048456e93dd10f6220c48b887923ca1f1438780d10b0e2c3450280c30b51034602e80cb0c5a063a061c05d0196166c390400d80ba18b406580550242030c30b80d100f6003407b9227122621e4323946500aa048402e80d100f6030c09a9226801b032c02a812100ba034403d8031001a161c1548afc801b030c30b862d001903461b680c380ba032c01883471609017602a80cb00e204740188121067e0174068858710f6245c25280c31eda16a2061c62d01850176252805c81a3032c0388af1019601c4018805502420cfc08e84a5098218b402e887b1106245c43c80e301a2192a02ed3dd00ba132208ec0cb1d1a2bfa088c347006103d681a8030818b0cfc01840b9867a000a02ec47315a9015602e805523f604141108aff039e2c4a02aca4300ba00c400180c5067a00c400180b9040a190c3e8803b0c56000c2eb865f0c8e230c6ba8054818b01740188003017200ec06284b10cbe144202ed23700ba032c020405580623f1448b8055066a49fc52c40e39b722bfa02ed2370062038c1a3805c81c700c438f8205153e037631e8d370236038a02ec05d019700c419f800281370cf4018405d9b7228fa02acf6d034900ee00181050b5d00c602a803b006218b4977805d023d01ae07a80ce806300c402a811d00d64b342d7809b15c501ae02e803100aa01ac09085af022101ae02e803100aa01ac06580dc80bb015402e82e50aae00c401d81790da231b208fc03116a1047601880550b3604ec0188ae28223026c5698aad0a0a2b8206ec03b020a11b4570870f024d032e018806b020a03d4572406b8062063451d405d806201540ce8ae2806301742f1803100ba3a3402a82e5291619040358121095e18b401d86471abe231438788170b063d6c07880cb00f628145be8587011204ba065ce8d29161442018c05d00d60484018862d00aa00ec067948b0cde027e462809f119d00c602e862d01ba01ac09081c3095e015401d80310c8e119c2d480cb0e1e1e7449188851c365172065c641040e456c28a80e28063017402a85571f7e18b406e806b1f9a1904257803b0bfa185c01883e519b20b7423d839d0dea1054681887b197637d4065891710aa12ec387835b0f86160c1ec876501e206a41fd40dd8c5a12bc46189170f8a1c3c02a864100d6048410385570b06046407180dd0139038e2be862503921a94289861307de164c0ee40dd895e017402a803b119e221470d83e50a2102162b4884304f901ae02e84af0c5a015401d806b05ca4b34a4e8085153e29547ad8815102e245c46287c50c8e1c3c5029468810b015403592cd1d1a064c01d406b80ba12bc02a803b010a01ac236870f0f3a246c491809f902e22147ad8e1b16e901ae042805d095e18b402a803b019e178c035408580ba070c257862d00aa00ec01485570cd201ae549865f0ba5017604f808500d6017425780550076048455a82bf0b5e3a3458980d38ea2387456b409f80aa01ac0019101010a04842d792f10d8d02160358055259a027a035c4af0c5a015401d808500d6034c358887b122e1f1438780dd0ab6161c09081670872027206ec055024201740678b1281a701ac57f40cf8c82081c26f8097a57a1354189406b810a025c02a803b024201aa04bc121000616bc02a803b1b72000c02a84df1999021602e80550076021404b809f08da1c3c57f8d391569027e02e80851485025e02e80850c5a015401d809708e6027c236870f082e37d204fc055007601742578a33293a292426f85451472031c16e83751f09025e51f8b05025a03d45804085895e041404b800280bb0154172805d0242) (q (ReplayFast.packedGroup 6 0x45df416780022f420b0c00114bd05760008b0282b70004669415580022bca0a4c0011921050e0008ca48283000457d413d80022ae209dc001163104e60008b0a826f00045394135800230f2097c00118ad04b60008ba6824f0004621412580022b4208fc001180104760008bf6822300045f7410f80022e62084c001181104160008c0c8207000460f40ff80022de207bc00116c503d60008b8281cb000459e40e3800229aa06fc001182503760008a4681af00045aa40d3800231fa068c00118e1032e0008be4818b000466e40c380022a7205fc001193102e60008c48816f12043c240ad8c423fa401040a98bce18dc8ef407fa30613842f984e10c42340c0d191b1046a1e0403f916d043d029e124820108aa22b406040958f461e9404a40a580ea145a04fc001187a1dd462940998002335a046c00119462efc9fa8c8a80fb02347ff401980020062010c02100bf01f402f809880fb372402fc73300fa017c04cc001288101f63e8805f9b92017c24c87310af2171a02fc00f0b5217ac91a805f203648d40b0927d001e16a406c85b080bf07a49e5404d8002310ca1a8c90807f000422d40398002505a009c34f00260086310800f237a16a2009c33f0026006e000875d287e1f447a240138002000c00f923502c2406c06b800f0b52179400d8c7b00022f7428a80f90042037c94c887b07fa004a003c473000d0086000932f07f2000407386f318d1004e00093810d12039c60080f9007246ba007c001001e48ec02f400f80260d1c0078013007e02640108bbb1f7e01f2010c0991f7e004c01f800f2036013404f8b9b08ea3f542058421176a00845c7409f9f7e0264026901b001e166c3b5927f000a248c3bf8885004238949c08be68133003c647407d8ed648c42518c350e3249fa007c09f033236e403e91b5179e0264009807d0ea21884836927f123a1f943b585d50f36106c007409980fa003466640218026166c8a4843307de02649c7944706de008203ec00100fa327a051c0010eb101f603e809f868e004a04dc0011831022e0008c4e80fb36e4001403b894a48ca009c013007648ec62e807180e2166c01d91b50d8d01c6038803b2476004c0568bba80e300ec91d80131501014600082b880770004009803b01ce01dc53d403b80760004028403b800212bc01d8aa117ba32e48e580f90e5100ee000801300760d3c1a98743193d00ee000801300e2017c01d4071800201c40008a83015a2efa038c07100ef00040454071a4722a9202fc08b003d00ee0008c91000211e4541803b177d00c60008c9e8027004c018805e80c310140c8405f8002004c028c59b22021d62018d1b50331004e6dc8013236e00c2009cbcf00623efc549863318da30fc07c82dd2846004a018c003000200c41a7859b00a21d62016c0010059014600083710f4e1d74a1f848b08620d4ca228c4f1b6a3062020c001064d00ee31986e6806336e40048e8d236e00be0008ce2805b1d1461e401f80022a82009c0610e1e017c31c845c801b1f246e44009999a47bc001cccb0003000c0628000800700c4004810f000600240968c9c801300c481a801f002618b401781d5001a002426080cb005a0524001803100760aa45dc403b803e004c0179263102e003400484c1019600b42298148805f03140018c30805b004c316802f003e1864062800308de176492f802c805f032c0018af0803f000c540400d8c5a031400480cb0006003400f802f1d1a178c24d402f9d1a2bd200fc00900063a345424013818a00c40048003001a0c544ac8b411d1a2d9400f80a50025007e001800d003e2d8452880310b0e1c7c5028b5c803f000c006800901962abc746873f006211bc009d035163d002600480130c32073c0018c8e8027002400180c50026007c2a08505005b02dc5cd401f8012031400980030196007c016809d001a00c40288c92805b18b400185d91f4a497c4618917017d007e576850515a9004e00480cb000601042cf8a7c8013000c0068b5e800701f4001800900e200b42f185d70b5e2c4c0698a428007044400984a50006188c082801f001206d4382802f0c324c247c2401380060024082945c80070034004801f0006004c239862d036a37d438781990b5e018c04e4003803e0024a2e8003007601dc363401f803e01f600481050062190c7a7829901c1007e038801f001251743348f4f0a8249bca32407180260022017c1050059007e00f803b001200b600686ba803f175c00440138bae00ea004c02d00620d1400986190c5a191c46288171eb600240169271020a2bdc0da8f62802700b40048013001a00c403e802f003e36940e8401f879e007a017c031001a3ab400fcb211b4a1b1c5b64013805a0484017862f03fe00c418a861908fa007c323815b02aa230c462801302d500be016800900e220240068b6a801300b40188315024218b400481fd0c3211f432388c3118a205c09b924b02b605540098f5b020a029c0968da5161d004e7e28012801300b4017800880fb04140068031154e04b46d28ab6805f0d140184009801218b40168105001a522c07f802f0c8d00260048031068a00b2004c009005a00c403e8e27013d01f6004809b00fa00340e880ff164501f604f862d083a01f423980d10205027e0068b80801300b40188345005a026c31180310012) (ReplayFast.packedGroup 6 0x59c003817881fb070c03b844100ee005c1a6833f023a056c051802502f203f40874157805e044c08381c302ae01dc0ec844102e63a4c000c0010061056e08f816a82af171c3a5813f029f03c403b8041802e03740e18441029e0274020877f0be217747d0414f8c7e0fb4118413f825a059c0bc81d308ea48d403b8151071205aa08fc0250145044e0838e8d0226032a08cc1fd019a0b741994113832e044c0a182e5034e07f41a7812f068e06a435c8867031200940c6411386ae0142086c025039d041e0838357068e04341a981910c6a419c4128869030a4f4c3b6825101cd04361a3863500ee07040df818520ce209443481eb081a0d4c0f64107821a005c083410d901204340cc81c3038201dc0cd841528750436112810d022620240cc81c103a601dc0cd80a30e723d62089c0170fa204363e581079012065a071c0250139036e241824f0dda0bf205fc1fd08e602fa060c087045102fe066838481634bac171891a8143028420e841b0249028608f842502a901ae30e853680b3129425780d080af02fc3a880c4804b015c17280a1004a0bb43d0878303ce2fea012c05705ca028401285f701c2016438283bd293501663e881e71f69015e9378057069e016202bc059096e18fc3de805700b201ac012863f0356041c06d857f0182013c058856e81b7038c090805900d6009406d82070b8a42a4058c6150161041e02b85750c2a0164012806b01630d4c0c980f501160644145809a80af038c090805901b618fc10381070b2642a41ea856d021a015c3928d3680af1424050802500b212dc071863f02261ef40b9812101620d4c9038056821b1c942be40db8c7e1e8c06d81078e02111405740db8c0e12dc31f85750ade013c85c8fca80d702840184059814200c4012926f206a01ac06d813d02ba186c0e8805881b701ac12580f480d703d403580a1020e009407580db048e02c40b985f4820f01ac9de802e80d7038c03580cd011501ae0458025020e01ac09d4107814201ac0a19035090207f40ac820f102a206c40b885510a221f408384b71d1a06a416e84af10da0bec8c4824d032e040c8ce81b3085e080a083d26f00d6065c314815a81fb0994a1440e38142006400f40c9802e007a050c23306a2076c1198107002e4b340018b4b021a46742528371004a03f40a780a1023203240e3814108da096c387890c8193005c5a592cd01c621ec43e891710da205c48586f7019206741f1890c819308f4a0d92c925423f8409f81570d0e1cec064813506ca1bac2b440c9847a2434388846b04ee239c06483e0814308cc9668003004a04348ce814f08a20b7409a81c7081202820a7c017005d04661198107002e4b340018b4b021a467425280250232071c0a0846d0e6e096a08cc233259a000c2528017259a000c086919d01c621ec42a846d0e1e0c7207ec017169607f42ff8257033a10240a740e3873a0872050cdad08f20952041d2390041009697880830bd2499c22a802501424d6c00d40a18142020c2f480768143514c04185e9003d0096933845508be49a408c80830bd617a4a2981a125e218fc05087d10eba519c1b4817f257603044f7869501c607bc1d0802503d9038e1d681f08143020c2f4945325e2028491c805e8143514c103818a810714a49788003245a063c05092f128a6020c02f80dd245a03dc25280d708e6131c43d806124de0672050c08325e2514c06e80fd003e128423b84c710fa205c05080c71f0a4b2430a856f0e0a00ba050c4a108ee131c43e80a10a8a038a050c5730e12022a041c083034249a40bf81f2810749a4041836928a648b408980c1045a0284978837101ba01dc0fa81ed034a06fc9c086d31102211c158827104e60f0c0e040fd83421a8c9348113018203f4937821319e9062e26f818a84b30ffc23986291a823b6c77c887b062e462212bc03d0279094e2158a0c84a3103408f42498c0a3a22122c9c3224509062dc866c806b475c7ee8034835b06b41c841758b2a05d211fc4231fa908e61a3818e846f0394172810e846701dc00f422b89165114746875d03ce3b520eac159203e075208ec0d7037e04740d7808700ee039c0ac841904533a4c6fb81b71bd9088e30e905725e906ee33981bb0591088630e856e83b740d40c741d586ba05649d9416180ee05aa09bc343035d038e40b847703fa033497c83850285037600180dd03b6102c03b81c081bb000c0ea80e301ba105c03b815481c7000c07184170061038e00180770842038c252910102c20d3409b839d10f6245c0f191cb0c7a2a7a0eac423083a05240ea8077034907560e1835503a9087609781271b5a04d210dc1d303b6131a10cc61b01e9084e24b912280030004a1541fb80020bc20fcc0010aed005e000801683eb000412241ed800240720f5c00120c907a6000827a83cf0004a1f41dd800250ca0edc001265d0766000869a83ab00049ba41d380024ca20e8c0012639073e0008cbc839700044f941c980022b120e3c00115b507060008a8c837f000453d41b5800230a20d8c001176106be0008ae68353000464141a780022e2a0d2c0011529068e0008a1c833f000466f419d80022dba0cdc001191506660008cac832f000465f419580022f720c9c001162106460008cb8831f000463d418d800233920c0c001165105e60008bc882d7)))) (q (q (ReplayFast.packedGroup 6 0x21ec43e888110aa205c426890b108e00f406d80f5043207f47f092a110da1d3437580f7077203cc0c98f8528360be40a98275091103de81a818f06a2022c04d8357000610840b6887b10aa06441f186c081e3000c0ca8ddf033d034e0d88ddf01a5037e2d0865681af3f540a440d58f620442009c5390025033e2998012819314c400940c58a5a004a061c5270025030629280128177148400940b98a3e004a056c51b002502ae29f8012814f1b4c0094067801a019a04cc1310a7901c618a8070812f0484056409182420082047d0c1002d02260b580cb039236640c040838112004a040d101019501de30e824480e7005c119403180ee00c2037c701015e0254a0240578f4e1b34003404780ee00c420d809a8027011c04c80831d1a01cc037801316fa015c2ac8cd880af023c0378057002602045be408f811e2f540098b7d19b2024426b8cb08123015c4048b06811f482c04c406f811e01cc037881717aa024464a408f8132020e04b865701324eac02b85f324de170c0478cb080e7015c583406f81320dc402b8013010605cc746875d14463a6202bc057069e311a02bc353181e0d5c0098b7d00ae033454c405780e6106c126809700ae02e41b8835305de509c218806e80e70d1c1a9835700ae025c03980b9014e02ac5fe40b98c6e17a432840a7812e029c055c21100dd029e0098b7d090229fc62d8bb9192e033498184ad05ba03e44118827109a1ffc48f407389c6015e04b801316fa029c1ab80c3046607d406680ab018a4be440d881910a2218c02b807306a6037a055c7a7091a386400340a7869e02e204bc7cf0131004e312804723f6004c04b80a7001e1f348de807a814f025c023801300d214a42f986370966122c45691990c4a081403586a5040205d4133842928ed025e02382e517aa32c42548047002601bc31b91df0bd217548cc81510c6a10445834013808e0d4c02391fb03ea037c0618077014e004c04b822a814f011c8fd80c301be04e404380b500ee07d43128fbf02d237cc04bc24d0171011e0238cc0812320241a58cb0808f029c5ea804716fa01fc04c4047808e024404b84a50132186c7dd80ab0b3a308a055c0a7012e024402384a50c363eec81a8ba0814f02640a68090812f025c66c80a71f7e2df2053c0a7196202644bb8a28814f11e4053848f06ce0b6c43e881712164b24a0d92a11fc2031c0a886e90e960ed47bf8572814f11e425284c910fa242c8df40a388560972048c09719b1019e8dc87050c121f24033861f0c72061a023c047153101fe034807e808f026405180470f920b1c023808d0131011e053804701321874034863723be02445ea40a781462c1c66c8099008e18dc21180fd1ba5011e0518047014e02ac05180bb19aa11e411f8b068177026466d8bd9161a08fc8c18ff28157028c2f940a786aa30448f48acc81470264051861d2379028e0238355181d025e8f7809880ff460c31c8621040a025c053807e812f085c03f4091840e3ff406a85bd0be5023631b90c0810705448cc823a808f020c66a403788f21294263887b122e485c31a8fc5260216dc43e890b102e506c30d92a11fc2402496486870e9a00dc1138047030605f405d87690dba0242041c4a52396248c4429380800300040c94081841a08eca0d8c9a80df0e7c3b58cb280c3047c00f807700c206040ce80f7012e1bcc8d780ff01f208e2030c195003e01dc03781cb03360184003406f9c0a007c00380f901e201dc9b88fff01ce278c04640619b6e0202020c621223a087c198806f046900e631a85b6806b067413980d6800f00e4020802f006a01dc746815d02aa05043828061027a35843a58d77000d0186746815d028205541ff835d08e6127c382812103fa0834261887b10fa110477b880500c2071c06686f505e604dca1340619d1a0574239834d067e018408e406380c6052423b80f680c711cc23e80fe80a30bec8c4884a806b00bc02081211d1a020c01a802f1d1a0104028807703d204843118063258610fc0518d43067e1cac0de4063808200bc09080a301561cac03140ab82420322028c1211d1a014401080ce80a3081c3828623024248e40c59314806b00bc02080510069025e3b6819c80a30144103812109be190404b4035805e01042a286230e0a15bc02781211d1a01dc01081dd014618f400180ab1fba00d480084710686086c06080fd83c621ea064c7050c464b0c03392bd0c1206e405140c182f204b40b3816b0dea06c2028c12106a6020a026c05102850106064802e807300bc064802f0226041c020804d0c4e03f400180c100720e0409f4039807212947ac88810ffe21ec432849926b61d2c00381510d22031c09581c50eda221a01cc41500ee00e47ea810c818301dc0ad404d808200bc00b8113020e01dc060804d019e05aa026c04d020a067409a80cd1365041600b8105019e0602082c04d082a042c045404d80ee066409380ff02920d7423d80cd02b20754026834301a2129c08c40c1838601dc00b814f033203fc0a4840302b20d3421e80c10209053e03b8031038601dc00b8415069a0cfc21e9365023a09c4961872b01460964012817881fb40043a5811f02ce05e40e9923500ee05440b589d91ff23d62020c02f0226041c0ab80fd0082053c0b040418e0e03f46b080f106e21d2c91a804102a2) (ReplayFast.packedGroup 6 0x4bd4001401988f200e2007c2090055000e00080170005003600b85e70bda007404e800d15fe2554589400d801a1f241c785ed23de007457f8b1315e201f455a4003801e08cc001801902aa052401287348007000c0078db901c50066119801f01220184001800f0466007c0488063003600a406e805901ea130c43e818f017e006426f808a8053037406b80e2803303d40178003031e08647de801880374d1c007c2330036018c007809d01ba000c25284c310f6110c019401b8006006c00f809101ba1c14016802902d6052c0aa4029894a11cc263887b1f8a4c64019400f8052003c001801b246a05446dc816b03ca0552014c00300c603746dc80d6803300640454021804200a401e8232805300a41728021008e037422380572655011e172822f00bd00861728017008e229c0104047802e3efc31282e5008e22b4761821f01b2077c1ac4047846a03a431d84550f7a12447b581450abd00fe7818dfd01763c3a018cdf901863c02003c031000e37e40648e00800f02ac78380cf000d005e00b8639219e1cc439592f50266160a01bc42b076500d60628dfc8063001c6fe4023804600c478380ad1e2500c606480c11e01006600c8031289e08ca018c02f01ea186c0f38a36803300c400c84a50e1200bc07a8477099221ec43e8817017900662528019011100c61a88232805b007c8fa802d00621f2c06e901b018e01cc8fa87cb01221e9c39986c90686111ca138ef71dea3be434586a90dba1c5447488f2806300b48fa807301ce06d423d81b1003e1f2c06e809101a206bc71280d30c6a49f491a887b02ea00ec2db86830c7a1d940bd91e2805b0cfc0c740239e1e3c0c05c8f1c803b0fc40c940138d8e01ea005c00f0b51001e78e80131e0500061ab800107e2007a000c3f104720d3c00082dd011500061a9834f00620dc40118001000e5134218801d1b89001e011801d000e00c41b88e8d069e0d4c016800b289a0d4c1a78e8d0472001c018801d006a008c1a3835706e200dc14680791c2645dc1b04037807e1d4401b403f8dbe04d201bc47f007e00dc0ce403f894e0592005c239006a11fc312918d00160544063803f08360eec1c591f3026900fe1b881e6806b0dc40ee8625091605c43ae81e71b0d00b6011834706a60b94276802d03fa00d469d402d80024bc40118007006211fc11c834f005a04d404f84a7060d00b61728023003a001c018847f04720d1c0168035033a129c1ae840123125004422884b10ae0ab49c1812301f500b6018800708fe08e400e80cd05f6212c8c48190804700740008007006211fc11c834f06a6044416e8023044a440411b810903fa0334028402386a6001c000834f0222043c11c80f9095a07fc16e801d006211fc1a383570ea200b42188023040a18942458071001616a470c81bb0e5607da016c371021207ec2029366803b0004018837104720d3c1a9804d022200740fc81ff095a00fc218802d03f6500448d91d0807f0d4c0038031008e098a011c11101ca186c06683751405007611c8353069e013408882dd0002001c018847f044a440411b802d03fa186c0669189102a242410a83830f6500060008625231a0d3c000803106a6001c0a8801d024a071c126823908fe002c0639383109e1d44909401d80623a3400e837101c2079c3ae85f71e5d00761ab800105ca00c41b8834703c200741a98147069e122c31281710472015401f84d9099e002c4568267215a065407c8deb1a2a399401182eb039a1be43728e7103ae15ba02ac03106e20d4c050403f877e043c01f80548003001c018834f06a6000406a80e480030004026c031049a0d3c0454001800e00c423f837104720d3c1a98357289a3b340268df3036e37b40008e90806f033401b404d8252013407280370221013604381c7027a00de9c1935f25f1001e7468357009a0d3c746812f08f60d4c081824d04720d5c01b80652706214c266884b1f8a001c03781a706d617e4187808080df0d4c081834f025e09341b8822a80cb031c066800b034d00de0978103047204ec043803705ca032c07c82330286093423d8df102561f9c9c140378276069c0668481006205641268177016d00ce013809b179d009e00c8ac1032a4b9c5ed8027164a023401940278126129400c8ac125b621ec48b8037174606540068bdf08f2081442a92e717b618740478297004e261c5d6806f05ba031c52081bd0dda1bac387831d063e1f0470b86f700ca1d9c042409380322b04973809280df065410286370c3a009c2ba81bd0e3601ba01bc0ed006d00660ca801917be1f241c7808d177636e45ed40198982009c52e8195012e0064592408f804e29745cb809b179e065406d80971582021c04792e717b618dc8ef80a78bce02d405387331c01023e04d8bcf032a18740478bdf094a0c9443d8917239647c45ed40db811e026c5e780331649026e1f88194811f47bc0ca4027804e0d5c5e74027832a18e40478bdf094a00cc592803d004e1bec5dd4037861a0652019cbdf003311e425283f30329005e1aa80db032a0d440458017005e120c04d801906ae0d24001818f084205b443d8fc5122e00cc8e881908067000c0ca81a3002e00bc0788193006600dc07a40f1832a113c07840db86a2022c00b802f0906026c0d1801906e240d40c782dd06ae000c210816d0942)) (q (ReplayFast.packedGroup 6 0xbc0088001001e001c57b800d002617ca001c01100022dd4001800100220022001c05500f2186c038800f002200040058ca90006001c00a842b06ce00640a88253187e387492893310e96205437491d9006e115412f938900a600ca00cc00f002200046548019002e001c038801100020054001842b0016045c50d80a30dd2010c61f80cd1c821e542b990f71c950066038800f002200040058ca9000e0054001842b0c3612141298e93022e1d2c01b825f0f1630fc05880cd0066022471c401582e6057c3ae86811d31004602a8011002a00340128079002600fa00ac015004a0044009c05500e6004c0174015802e01c403d8015002247a4013823f08e211e40438b84802b005c02a807108ee0054006801f00ae00aa00ac05500f2004400c8013a4de004c02a8017000e005403e857d0e3e4fda009c02500d2000c2d985bf0b8242a423484630575004600b801100e2024c00940118042004400cc03f003d0046007800715f2015403c8019003a015401280390016020c0308085003601243968010803b005c005808300d2001c0b7802519ce42a42d980148033003c0038af9001e01c465d8017084601c423c802300aa002c014802f0baa003c00380570106129423c84230982204c0a887f70882098c643400b802e003c545801700060d4c5498017000e290c038802d0006007401880270846005c31a8479250e00ec00c800b10fa1d940bd842b06ce058c8e28a548063005c00183531526005c0038071005a0074018807b002e29746c18a428063005c0038a430846005c014802d000600742528479040a131c43d8027122e0d0c0369216803b005c00183531526005c038800306a649bc03d8007003a015400b84a500e249bc03d8063011a00fc8468321001900b600b8071154500ae21180239faa01ea007c001002e0ee4038800f00b601ea007c055002e00ac01a840b093e0ee40388003000e00f4014802f00e617543b68809000a16fc24b84eb00461b3c36b800f0cf21df4016847108f211cc3a38031059e0b5c1d78bc0807b1db401e401180ae01a467385b9002100f602a8079005600141dc84970816127c2ea805721ea008c367867900420402011c0112102008a01ac0550056102c24f83b9000e0034012807900d217543b68035007a2ad423b80050cf216d487a86cf008242a201ec055002e001c3b68025001a102c24f82051f7e2b5c23a84c510f6245c3e0807f00ba01b201ac05500f2003401f402b800e2bfc3b68055077200143bf8809006600ac02b80788057081c034802b011601aa015c2070b6a01aa010c34d0005007600b8a93008e290a007c04f00ed000e00780550e3e007c92c857d003a045408d8035040a017401f8d030a8e142c0158021000500d600b80910e62019a010c045015d007619f800f8002007401e800e803b007401a8c0a803b00840258423006a005c5fa84a100de007460d404b800e00d45674021801e0084003804b006a2aa2025c017001e012c026809d00ae008400380670106026c59c404da5ce003c01080071569012e00b803514d1011e7b88a54807b013403c400f803e005c02c8709004a15bc02a8575258200f438d805101d6012c023803f002214542d9800e808f005c02a8067006a011c038800d00ae017c03d403d8e361c9c88385530079017e60584a5035a023a02cc001002e0d62025c017000e2a2405a804b0a9e01f2025c017000e2a2404b40458f46165c0354043809613e407740419a9a356c0608d50807f001c2f94035852e015404c80352212009401f8547005d00fe0038069013200d401f8055004a00bc14b80410be63dfc67585b8808301d402240358132015401282970ae200d403a80430082153c017403580b200fc14b803504f1016614b80250006026402a86bd0d261534017403f852e00fa028c09509ea01a2022c54b0092010600380b2807f00fc7a68055141d00fe03e8337010100d6001831100c100c6020804515964e4c48c400d801a01e2003c007003d002e258908d154619c452a4007801601640288007002b017c008c07d0102005478e8035206d001e0348055000e00440338d5119ce02ac0188d5a800f001c03380318e4e029a016c031007d002e02c8017001601440348067005a026405280750cf601942b8804322210266033872b0101019603a918f0cf6027c2b880650e12026202fc0670e4e020200ac0a1018602ac7894011804a017c1ea91d7002a004412040a780aa0a3c04040538112006a027c04f00a63daa050ce01018237ea018c031015a033c6fd409f800600942dc805f803601ac02791230cca19842868598801f017c04f800f215101de34b8076813f0094105861280070884001400d801a000a04dc0a70005025e06f800280ff01fc00140938152000a035c06b0005010602080028123088c001408d8ac6000a03bc0770005022e1248002811309ac001408789d2000a042c57b00050206121800280fb3f8c0014079a3be000a039c9c3000501c68f7800280df343c0014067a19e000a032d0e90005018e8c1800280c34104001405f8c6e000a02cc5e90005015e2f3800280ab18e400140518bda000a026c63b0005011e3e78002807b195c00140398caa000a017c653000500b632780028053188400140258c3a000a00fc5290005007603380028037) (q (ReplayFast.packedGroup 1 0x40078ca9002200040388ccd002e001c0018011000201c4004807b23d21dac0028033011a0e3464783e706f9002600180290025001e02a80030052) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35135 : (runProg 6 (evenMask 217) (s35135,get4 s35135 0) p35135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h63 h64 h80 h88 h102 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s35135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4534,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1415,Z5347,Z1415,Z1415⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6787 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u65 Z130 65),Z3617,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z967,(R (R Z4831 u42 42) u106 106),Z967,Z967⟩,⟨(R u29 Z1508 29),Z5575,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),Z7084,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3861,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1121 u24 24),Z5006,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1786 u39 39),Z6020,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u120 (R u102 Z2772 102) 120),(R (R Z7444 u16 16) u80 80),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨Z516,Z4214,Z516,Z516⟩,⟨Z1323,(R (R Z5172 u42 42) u106 106),Z1323,Z1323⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z6378,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R Z3049 u124 124),Z7550,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z721 u80 80),(R (R Z4655 u42 42) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1431 60),Z5419,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2359 109),Z6833,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z181,Z3666,Z181,Z181⟩,⟨Z998,(R (R Z4884 u42 42) u106 106),Z998,Z998⟩,⟨(R u29 Z1555 29),(R (R Z5636 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z7205,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨(R Z1173 u24 24),Z5061,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1822,Z6192,Z1822,Z1822⟩,⟨(R u103 Z2829 103),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z545,Z4266,Z545,Z545⟩,⟨Z1348,Z5212,Z1348,Z1348⟩,⟨Z2198,Z6500,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7716,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4741,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1462 u124 124),Z5458,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,(R (R Z4930 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1606,(R (R Z5710 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z7318,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4093 u42 42) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u88 Z1232 88),Z5089,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1838,(R (R Z6305 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2927 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,Z4352,Z564,Z564⟩,⟨Z1369,Z5245,Z1369,Z1369⟩,⟨Z2224,Z6580,Z2224,Z2224⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z924,Z4782,Z924,Z924⟩,⟨(R u93 Z1490 93),Z5516,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6953,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3795,Z287,Z287⟩,⟨(R u93 Z1070 93),Z4968,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5841 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2693 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z486,(R (R Z4162 u42 42) u106 106),Z486,Z486⟩,⟨(R u29 Z1261 29),Z5121,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1869 u104 104),(R (R Z6332 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2997 u106 106),Z7519,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z594,Z4446,Z594,Z594⟩,⟨Z1393,Z5298,Z1393,Z1393⟩,⟨Z2260,Z6692,Z2260,Z2260⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4562 u42 42) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1419,Z5358,Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z159,Z3632,Z159,Z159⟩,⟨Z980,Z4839,Z980,Z980⟩,⟨(R u93 Z1528 93),Z5592,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z7089,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3873,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1132 88),Z5015,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z1796 103),Z6052,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R Z7450 u16 16) u80 80),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z522,(R (R Z4226 u42 42) u106 106),Z522,Z522⟩,⟨Z1330,Z5181,Z1330,Z1330⟩,⟨(R (R (R Z2051 u38 38) u39 39) u56 56),Z6392,(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z2051 u38 38) u39 39) u56 56)⟩,⟨(R u60 Z3055 60),(R Z7556 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),(R (R Z4668 u42 42) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1440,Z5426,Z1440,Z1440⟩,⟨Z2382,Z6841,Z2382,Z2382⟩⟩,⟨⟨Z186,Z3691,Z186,Z186⟩,⟨Z1005,Z4905,Z1005,Z1005⟩,⟨(R u29 Z1565 29),(R (R Z5656 u42 42) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z4006,Z366,Z366⟩,⟨(R u88 Z1179 88),Z5068,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1826,(R (R Z6236 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7468 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z550,Z4292,Z550,Z550⟩,⟨Z1352,Z5220,Z1352,Z1352⟩,⟨Z2210,Z6516,Z2210,Z2210⟩,⟨(R (R Z3180 u61 61) u64 64),Z7735,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4749,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1468 29),Z5468,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6939 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z255,Z3761,Z255,Z255⟩,⟨(R u88 Z1028 88),Z4939,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5732 u42 42) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4097,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z5097,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1847,(R (R Z6312 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2942,Z7490,Z2942,Z2942⟩⟩,⟨⟨Z569,Z4378,Z569,Z569⟩,⟨Z1376,Z5253,Z1376,Z1376⟩,⟨Z2236,Z6596,Z2236,Z2236⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z931,(R (R Z4792 u42 42) u106 106),Z931,Z931⟩,⟨(R u93 Z1494 93),Z5527,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3811,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1083 93),Z4977,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5972 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,(R (R Z7420 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,⟨(R u93 Z1286 93),Z5128,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z1968 102),(R (R Z6340 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7524,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z605,(R (R Z4486 u42 42) u106 106),Z605,Z605⟩,⟨Z1401,Z5315,Z1401,Z1401⟩,⟨Z2275,(R (R Z6716 u16 16) u80 80),Z2275,Z2275⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),Z4568,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1423 60),Z5376,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),Z6799,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z165,Z3641,Z165,Z165⟩,⟨Z985,Z4849,Z985,Z985⟩,⟨(R u93 Z1532 93),Z5603,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z340,Z3877,Z340,Z340⟩,⟨Z1140,(R (R Z5037 u42 42) u106 106),Z1140,Z1140⟩,⟨Z1800,Z6096,Z1800,Z1800⟩,⟨(R u63 Z2802 63),(R (R Z7454 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z535,Z4231,Z535,Z535⟩,⟨Z1337,Z5196,Z1337,Z1337⟩,⟨(R Z2107 u42 42),Z6416,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3062 60),Z7582,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z772 u80 80),Z4702,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1445,(R (R Z5436 u42 42) u106 106),Z1445,Z1445⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6862 u64 64) u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z190,Z3719,Z190,Z190⟩,⟨(R Z1014 u24 24),Z4909,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5665 u42 42) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2587 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z380,Z4055,Z380,Z380⟩,⟨Z1186,Z5075,Z1186,Z1186⟩,⟨Z1830,Z6272,Z1830,Z1830⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7472 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z556,Z4314,Z556,Z556⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨Z2215,Z6536,Z2215,Z2215⟩,⟨Z3195,(R (R Z7802 u64 64) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z900,Z4755,Z900,Z900⟩,⟨(R u29 Z1477 29),(R (R Z5492 u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2482 u104 104),(R (R Z6943 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R Z270 u38 38),Z3765,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1032 88),Z4947,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u88 Z1641 88),Z5741,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u60 Z2637 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z5108 u42 42) u106 106),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1854,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1854,Z1854⟩,⟨(R u60 Z2959 60),Z7495,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z579,Z4402,Z579,Z579⟩,⟨Z1383,Z5263,Z1383,Z1383⟩,⟨Z2240,(R Z6620 u104 104),Z2240,Z2240⟩,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R (R Z4806 u42 42) u106 106),Z936,Z936⟩,⟨Z1500,Z5537,Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨Z1101,(R (R Z4984 u42 42) u106 106),Z1101,Z1101⟩,⟨(R Z1736 u42 42),Z5980,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2756 u56 56),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z507 u106 106),Z4190,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1307,Z5136,Z1307,Z1307⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u63 Z3011 63),Z7533,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4491,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1407,Z5325,Z1407,Z1407⟩,⟨(R (R Z2291 u106 106) u124 124),Z6770,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z715,(R (R Z4651 u42 42) u106 106),Z715,Z715⟩,⟨Z1427,(R (R Z5398 u42 42) u106 106),Z1427,Z1427⟩,⟨(R u45 Z2333 45),Z6809,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z175,Z3647,Z175,Z175⟩,⟨Z991,(R (R Z4861 u42 42) u106 106),Z991,Z991⟩,⟨(R u93 Z1536 93),Z5612,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3881,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1167,Z5049,Z1167,Z1167⟩,⟨Z1818,(R (R Z6176 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u120 Z2817 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z541,Z4247,Z541,Z541⟩,⟨Z1344,Z5203,Z1344,Z1344⟩,⟨(R Z2133 u106 106),Z6436,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3072 60),Z7612,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z830,Z4736,Z830,Z830⟩,⟨Z1453,(R (R Z5447 u42 42) u106 106),Z1453,Z1453⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6902 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z1019,Z4916,Z1019,Z1019⟩,⟨(R u93 Z1590 93),(R (R Z5688 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),Z7310,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4071,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1200,(R (R Z5081 u42 42) u106 106),Z1200,Z1200⟩,⟨Z1834,(R (R Z6296 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u49 Z2895 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z560,(R (R Z4342 u42 42) u106 106),Z560,Z560⟩,⟨Z1360,Z5237,Z1360,Z1360⟩,⟨Z2220,Z6560,Z2220,Z2220⟩,Z3205⟩⟩,⟨⟨⟨Z88,Z3540,Z88,Z88⟩,⟨Z907,Z4771,Z907,Z907⟩,⟨(R u93 Z1486 93),Z5510,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6948,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u102 Z282 102),Z3773,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1039,Z4960,Z1039,Z1039⟩,⟨(R u88 Z1650 88),(R (R Z5772 u42 42) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u120 Z2673 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z471,Z4137,Z471,Z471⟩,⟨(R u88 Z1248 88),Z5115,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1864,(R (R Z6324 u16 16) u80 80),Z1864,Z1864⟩,⟨(R (R Z2993 u106 106) u124 124),Z7515,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4426,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1388,Z5275,Z1388,Z1388⟩,⟨Z2249,Z6648,Z2249,Z2249⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z954,(R (R Z4819 u42 42) u106 106),Z954,Z954⟩,⟨(R u29 Z1504 29),(R (R Z5566 u42 42) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3824,Z308,Z308⟩,⟨Z1114,(R (R Z4995 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1754,(R Z6000 u104 104),Z1754,Z1754⟩,⟨(R u120 (R u102 Z2763 102) 120),(R (R Z7440 u16 16) u80 80),(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R Z511 u106 106),Z4206,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1316,Z5143,Z1316,Z1316⟩,⟨(R u103 Z2021 103),Z6352,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3045,Z7546,Z3045,Z3045⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4526 u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1411,Z5340,Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4535,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1416,Z5350,Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z141,Z3618,Z141,Z141⟩,⟨Z970,Z4833,Z970,Z970⟩,⟨(R u29 Z1509 29),Z5579,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),Z7085,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z328,Z3864,Z328,Z328⟩,⟨(R u88 Z1122 88),Z5007,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1787 u39 39),Z6024,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2773 120),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z517,Z4215,Z517,Z517⟩,⟨Z1327,(R (R Z5173 u42 42) u106 106),Z1327,Z1327⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6384,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7551 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z722,(R (R Z4656 u42 42) u106 106),Z722,Z722⟩,⟨(R u60 Z1432 60),Z5421,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6838 u64 64),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨Z182,Z3668,Z182,Z182⟩,⟨Z999,(R (R Z4887 u42 42) u106 106),Z999,Z999⟩,⟨(R u29 Z1556 29),Z5638,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),Z7208,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3886,Z354,Z354⟩,⟨(R u88 Z1175 88),Z5062,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1823,Z6200,Z1823,Z1823⟩,⟨(R u120 Z2867 120),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z546,Z4270,Z546,Z546⟩,⟨Z1349,(R (R Z5215 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2199,(R Z6504 u104 104),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7722 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4744 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1463 u124 124),Z5459,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2435,(R (R Z6936 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1024,Z4931,Z1024,Z1024⟩,⟨(R (R Z1627 u16 16) u24 24),Z5711,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2613 113),Z7323,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z429,(R (R Z4094 u42 42) u106 106),Z429,Z429⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5091,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1840,(R (R Z6306 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2928 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,Z4362,Z565,Z565⟩,⟨Z1370,Z5247,Z1370,Z1370⟩,⟨Z2225,Z6584,Z2225,Z2225⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z926,Z4787,Z926,Z926⟩,⟨(R u93 Z1491 93),Z5521,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3799,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1076 93),(R (R Z4972 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5845 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2714 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,(R (R Z4163 u42 42) u106 106),Z488,Z488⟩,⟨(R u29 Z1267 29),Z5122,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1870 u104 104),(R (R Z6334 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7520,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z599,Z4450,Z599,Z599⟩,⟨Z1394,Z5301,Z1394,Z1394⟩,⟨(R u60 Z2261 60),Z6704,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4563 u42 42) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1420 60),(R (R Z5366 u42 42) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z160,Z3633,Z160,Z160⟩,⟨Z982,(R (R Z4842 u42 42) u106 106),Z982,Z982⟩,⟨(R u93 Z1529 93),Z5593,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2529 49),Z7092,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨(R u88 Z1133 88),Z5016,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z1797 103),Z6060,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u102 Z2777 102),(R (R Z7451 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z524,(R (R Z4227 u42 42) u106 106),Z524,Z524⟩,⟨Z1333,Z5185,Z1333,Z1333⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z6396,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u60 Z3056 60),(R Z7563 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z748 u16 16),Z4673,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1441,Z5429,Z1441,Z1441⟩,⟨(R u45 Z2383 45),(R Z6848 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z187,Z3694,Z187,Z187⟩,⟨Z1009,Z4906,Z1009,Z1009⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5657,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2578 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4022 u42 42) u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1180 88),Z5071,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1827,Z6244,Z1827,Z1827⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7469 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z551,Z4294,Z551,Z551⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨Z2211,Z6524,Z2211,Z2211⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7741 u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z4751,Z883,Z883⟩,⟨(R u29 Z1469 29),Z5471,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6940 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z259,Z3762,Z259,Z259⟩,⟨Z1029,Z4941,Z1029,Z1029⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5733 u42 42) u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1238 88),Z5100,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1848,(R (R Z6313 u16 16) u80 80),Z1848,Z1848⟩,⟨Z2946,Z7491,Z2946,Z2946⟩⟩,⟨⟨Z573,(R (R Z4394 u42 42) u106 106),Z573,Z573⟩,⟨Z1380,Z5256,Z1380,Z1380⟩,⟨Z2237,(R Z6600 u64 64),Z2237,Z2237⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3585,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z932,Z4794,Z932,Z932⟩,⟨(R u93 Z1495 93),Z5532,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3813,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1088 93),Z4979,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨Z2743,(R (R Z7421 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z499,Z4170,Z499,Z499⟩,⟨(R u93 Z1287 93),(R (R Z5131 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z1969 102),(R (R Z6341 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7525,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z606,(R (R Z4487 u42 42) u106 106),Z606,Z606⟩,⟨Z1403,Z5316,Z1403,Z1403⟩,⟨Z2277,(R (R Z6733 u16 16) u80 80),Z2277,Z2277⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z695 u16 16),Z4582,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1424,Z5377,Z1424,Z1424⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6800,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩⟩,⟨⟨Z166,Z3642,Z166,Z166⟩,⟨Z986,(R (R Z4852 u42 42) u106 106),Z986,Z986⟩,⟨(R u93 Z1533 93),Z5606,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3878,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1146,(R (R Z5040 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u103 Z1808 103),(R (R Z6110 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u63 Z2805 63),(R (R Z7455 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z536,Z4232,Z536,Z536⟩,⟨Z1341,Z5197,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6424,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3066 60),(R Z7587 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z773 u80 80),Z4733,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1447,Z5438,Z1447,Z1447⟩,⟨(R u45 Z2395 45),Z6863,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z191,Z3722,Z191,Z191⟩,⟨(R u88 Z1016 88),Z4910,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u93 Z1580 93),Z5666,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 Z382 88),Z4062,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1187,Z5076,Z1187,Z1187⟩,⟨Z1831,Z6284,Z1831,Z1831⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z557,Z4318,Z557,Z557⟩,⟨Z1357,Z5233,Z1357,Z1357⟩,⟨Z2217,(R Z6540 u104 104),Z2217,Z2217⟩,⟨Z3196,(R (R Z7816 u64 64) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3533,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z901,Z4757,Z901,Z901⟩,⟨(R (R u29 Z1483 29) u61 61),Z5494,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6944 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z275,Z3767,Z275,Z275⟩,⟨(R u88 Z1033 88),Z4952,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u88 Z1643 88),Z5745,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u60 Z2648 60),(R (R Z7407 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5109,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1858,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1858,Z1858⟩,⟨Z2964,(R Z7500 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z580,Z4404,Z580,Z580⟩,⟨Z1384,Z5266,Z1384,Z1384⟩,⟨Z2241,(R Z6624 u104 104),Z2241,Z2241⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,Z4808,Z941,Z941⟩,⟨(R u29 Z1501 29),Z5540,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z302,Z3820,Z302,Z302⟩,⟨Z1102,Z4986,Z1102,Z1102⟩,⟨(R (R Z1737 u38 38) u42 42),Z5988,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7437 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z508 u106 106),Z4194,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1309,Z5138,Z1309,Z1309⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u63 Z3016 63),Z7536,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z613 u80 80),Z4493,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1408,Z5329,Z1408,Z1408⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6779 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z718 u80 80),(R (R Z4652 u42 42) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1428 60),(R (R Z5401 u42 42) u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2339 45),Z6811,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z176,Z3649,Z176,Z176⟩,⟨Z992,Z4862,Z992,Z992⟩,⟨Z1552,Z5615,Z1552,Z1552⟩,⟨(R u113 Z2553 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3882,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1169 u24 24),Z5057,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1819,Z6180,Z1819,Z1819⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z542,Z4254,Z542,Z542⟩,⟨Z1345,Z5209,Z1345,Z1345⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7622 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4737,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1456,Z5448,Z1456,Z1456⟩,⟨(R u109 Z2412 109),Z6903,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1020 88),Z4922,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u93 Z1591 93),(R (R Z5691 u42 42) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),Z7311,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,⟨(R u88 Z1228 88),Z5082,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1835,(R (R Z6297 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u49 Z2902 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z561,(R (R Z4343 u42 42) u106 106),Z561,Z561⟩,⟨Z1362,(R (R Z5240 u42 42) u106 106),Z1362,Z1362⟩,⟨Z2221,Z6564,Z2221,Z2221⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,Z4773,Z908,Z908⟩,⟨(R u93 Z1487 93),Z5511,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z6949,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3774,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1042,Z4961,Z1042,Z1042⟩,⟨(R Z1655 u80 80),Z5777,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2678 u124 124),(R (R Z7412 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z476,Z4138,Z476,Z476⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨(R Z1865 u104 104),(R (R Z6326 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2994 u124 124),Z7516,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4441 u42 42) u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1390,(R (R Z5292 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u60 Z2250 60),Z6664,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z959,Z4821,Z959,Z959⟩,⟨(R u29 Z1505 29),(R (R Z5567 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z314,Z3830,Z314,Z314⟩,⟨(R Z1116 u24 24),Z4997,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1757 102),Z6004,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2764 120),(R (R Z7441 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z512,Z4210,Z512,Z512⟩,⟨Z1317,Z5146,Z1317,Z1317⟩,⟨(R u103 Z2022 103),Z6360,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7547,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4527 u42 42) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1412,Z5341,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3408,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1417 60),Z5353,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z152,Z3619,Z152,Z152⟩,⟨Z971,Z4836,Z971,Z971⟩,⟨(R u29 Z1510 29),Z5587,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2526 49),Z7086,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3866,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1124 88),Z5010,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1788 u39 39),(R (R Z6042 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 (R u102 Z2774 102) 120),(R (R Z7446 u16 16) u80 80),(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨Z518,Z4216,Z518,Z518⟩,⟨Z1328,(R (R Z5176 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6388,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z3051 u127 127),Z7554,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z724,(R (R Z4666 u42 42) u106 106),Z724,Z724⟩,⟨(R u60 Z1433 60),(R (R Z5424 u42 42) u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6839,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z184,Z3689,Z184,Z184⟩,⟨Z1003,Z4896,Z1003,Z1003⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5645,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2558 113),Z7209,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3911,Z357,Z357⟩,⟨(R u88 Z1177 88),(R (R Z5066 u42 42) u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1824,Z6224,Z1824,Z1824⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z547,Z4275,Z547,Z547⟩,⟨Z1350,Z5216,Z1350,Z1350⟩,⟨Z2205,Z6508,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7733 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4745,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1464 u124 124),Z5462,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2446,(R (R Z6937 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R Z244 u101 101),Z3759,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u88 Z1026 88),Z4932,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5712,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4095 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1235 88),(R (R Z5095 u42 42) u106 106),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1843,(R (R Z6308 u16 16) u80 80),Z1843,Z1843⟩,⟨(R u113 Z2933 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z4370,Z567,Z567⟩,⟨Z1374,(R (R Z5251 u42 42) u106 106),Z1374,Z1374⟩,⟨Z2230,Z6588,Z2230,Z2230⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z927,Z4788,Z927,Z927⟩,⟨(R u93 Z1492 93),(R (R Z5525 u42 42) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3800,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1077 93),Z4973,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5855,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2720 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,(R (R Z4164 u42 42) u106 106),Z491,Z491⟩,⟨Z1278,Z5125,Z1278,Z1278⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6336 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2999,(R Z7521 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z600,Z4462,Z600,Z600⟩,⟨Z1395,Z5305,Z1395,Z1395⟩,⟨(R u60 Z2262 60),(R Z6708 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z671,(R (R Z4564 u42 42) u106 106),Z671,Z671⟩,⟨Z1421,Z5368,Z1421,Z1421⟩,⟨(R u109 Z2320 109),Z6793,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z163,Z3635,Z163,Z163⟩,⟨Z983,Z4844,Z983,Z983⟩,⟨(R u93 Z1530 93),Z5598,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),Z7096,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3875,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1134 88),Z5019,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z1798 103),Z6068,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u102 Z2780 102),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z531,(R (R Z4228 u42 42) u106 106),Z531,Z531⟩,⟨Z1335,Z5193,Z1335,Z1335⟩,⟨(R (R (R Z2054 u38 38) u39 39) u56 56),Z6408,(R (R (R Z2054 u38 38) u39 39) u56 56),(R (R (R Z2054 u38 38) u39 39) u56 56)⟩,⟨(R u60 Z3060 60),(R Z7565 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z767,Z4686,Z767,Z767⟩,⟨Z1442,Z5432,Z1442,Z1442⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6849,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z188,Z3706,Z188,Z188⟩,⟨(R Z1010 u24 24),Z4907,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u29 Z1567 29),Z5658,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4023 u42 42) u106 106),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1181 88),Z5073,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1828,Z6252,Z1828,Z1828⟩,⟨(R u120 Z2877 120),(R (R Z7470 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z554,Z4296,Z554,Z554⟩,⟨Z1354,(R (R Z5228 u42 42) u106 106),Z1354,Z1354⟩,⟨Z2212,Z6528,Z2212,Z2212⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7742 u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z4752,Z894,Z894⟩,⟨(R u29 Z1473 29),(R (R Z5488 u42 42) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6941 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3763,Z261,Z261⟩,⟨Z1030,Z4942,Z1030,Z1030⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5736 u42 42) u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2626,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5102,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1852,(R (R Z6314 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u60 Z2947 60),Z7492,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z574,(R (R Z4395 u42 42) u106 106),Z574,Z574⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨Z2238,(R Z6604 u104 104),Z2238,Z2238⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z933,Z4797,Z933,Z933⟩,⟨(R u93 Z1498 93),(R (R Z5535 u42 42) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3816,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1091,Z4980,Z1091,Z1091⟩,⟨(R (R Z1733 u38 38) u42 42),Z5976,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2752,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z502,Z4172,Z502,Z502⟩,⟨(R u93 Z1292 93),Z5132,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z1970 102),(R (R Z6342 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7529,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z607,(R (R Z4488 u42 42) u106 106),Z607,Z607⟩,⟨Z1405,(R (R Z5320 u42 42) u106 106),Z1405,Z1405⟩,⟨Z2286,(R (R Z6764 u16 16) u80 80),Z2286,Z2286⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z696,Z4583,Z696,Z696⟩,⟨Z1425,Z5380,Z1425,Z1425⟩,⟨Z2329,(R Z6805 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z167,Z3644,Z167,Z167⟩,⟨Z988,Z4854,Z988,Z988⟩,⟨(R u93 Z1534 93),(R (R Z5610 u42 42) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3879,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1148,Z5042,Z1148,Z1148⟩,⟨(R u103 Z1809 103),(R (R Z6112 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7457 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z537,Z4234,Z537,Z537⟩,⟨Z1342,Z5198,Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z6426,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3067 60),(R Z7606 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z774 u80 80),Z4734,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1450,Z5441,Z1450,Z1450⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6873 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z192,Z3724,Z192,Z192⟩,⟨Z1017,(R (R Z4914 u42 42) u106 106),Z1017,Z1017⟩,⟨(R u93 Z1581 93),Z5667,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z7307,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u88 Z385 88),Z4067,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1192,Z5077,Z1192,Z1192⟩,⟨Z1832,Z6288,Z1832,Z1832⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z7476 u16 16) u80 80),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z558,Z4322,Z558,Z558⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨Z2218,Z6544,Z2218,Z2218⟩,⟨Z3197,(R Z7831 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z904,(R (R Z4761 u42 42) u106 106),Z904,Z904⟩,⟨(R u93 Z1484 93),Z5497,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u102 Z277 102),Z3769,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 Z1034 88),Z4953,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1645,(R (R Z5768 u42 42) u106 106),Z1645,Z1645⟩,⟨(R Z2651 u56 56),(R (R Z7408 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z465,Z4130,Z465,Z465⟩,⟨(R u120 (R u88 Z1246 88) 120),Z5110,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1859,(R (R Z6321 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2979,Z7512,Z2979,Z2979⟩⟩,⟨⟨Z581,Z4414,Z581,Z581⟩,⟨Z1385,(R (R Z5270 u42 42) u106 106),Z1385,Z1385⟩,⟨Z2242,Z6632,Z2242,Z2242⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z943,Z4811,Z943,Z943⟩,⟨(R u29 Z1502 29),(R (R Z5544 u42 42) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z303,Z3821,Z303,Z303⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨(R u102 Z1750 102),Z5992,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2758 u38 38) u56 56),(R (R Z7438 u16 16) u80 80),(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩⟩,⟨⟨(R Z509 u106 106),Z4198,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1310,(R (R Z5141 u42 42) u106 106),Z1310,Z1310⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R u63 Z3018 63),Z7537,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z614 u80 80),Z4494,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1409,(R (R Z5333 u42 42) u106 106),Z1409,Z1409⟩,⟨(R Z2293 u124 124),(R (R Z6780 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z719 u80 80),(R (R Z4653 u42 42) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1429 60),Z5403,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6812,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z177,Z3651,Z177,Z177⟩,⟨Z993,Z4863,Z993,Z993⟩,⟨Z1553,(R (R Z5632 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2554 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3883,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1170 u24 24),Z5058,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1820,Z6184,Z1820,Z1820⟩,⟨(R u120 Z2820 120),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z543,Z4258,Z543,Z543⟩,⟨Z1346,Z5210,Z1346,Z1346⟩,⟨Z2191,Z6444,Z2191,Z2191⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7706 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4738,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1460,Z5449,Z1460,Z1460⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1021 88),Z4925,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u93 Z1593 93),Z5693,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),Z7313,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4075,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1229 88),Z5083,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1836,(R (R Z6298 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u49 Z2908 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z562,Z4346,Z562,Z562⟩,⟨Z1365,Z5241,Z1365,Z1365⟩,⟨Z2222,(R Z6572 u104 104),Z2222,Z2222⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,(R (R Z4777 u42 42) u106 106),Z920,Z920⟩,⟨(R u93 Z1488 93),(R (R Z5514 u42 42) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),Z6950,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z284,Z3793,Z284,Z284⟩,⟨(R u29 Z1044 29),Z4964,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5781,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z480,Z4142,Z480,Z480⟩,⟨(R u29 Z1255 29),Z5117,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1866 u104 104),(R (R Z6328 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7517,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4442 u42 42) u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1391,(R (R Z5293 u42 42) u106 106),Z1391,Z1391⟩,⟨(R u60 Z2252 60),Z6668,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,Z4827,Z960,Z960⟩,⟨(R u29 Z1506 29),(R (R Z5570 u42 42) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z317,Z3854,Z317,Z317⟩,⟨(R Z1117 u24 24),Z5002,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1762 u106 106),Z6006,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u102 Z2768 102),(R (R Z7442 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z513,Z4211,Z513,Z513⟩,⟨Z1321,(R (R Z5150 u42 42) u106 106),Z1321,Z1321⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6366,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7548,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4528 u42 42) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,Z5342,Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4546,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1418,(R (R Z5356 u42 42) u106 106),Z1418,Z1418⟩,⟨(R u109 Z2316 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z158,Z3620,Z158,Z158⟩,⟨Z979,Z4838,Z979,Z979⟩,⟨(R u93 Z1527 93),(R (R Z5591 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),Z7088,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z331,Z3868,Z331,Z331⟩,⟨(R u88 Z1125 88),(R (R Z5014 u42 42) u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1789,(R (R Z6044 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u120 Z2775 120),(R (R Z7447 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z519,(R (R Z4225 u42 42) u106 106),Z519,Z519⟩,⟨Z1329,Z5178,Z1329,Z1329⟩,⟨Z2048,Z6389,Z2048,Z2048⟩,⟨(R u60 Z3054 60),Z7555,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z745 u16 16),(R (R Z4667 u42 42) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1434,Z5425,Z1434,Z1434⟩,⟨(R u109 Z2365 109),(R Z6840 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z185,Z3690,Z185,Z185⟩,⟨Z1004,Z4904,Z1004,Z1004⟩,⟨(R u29 Z1564 29),Z5653,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R (R Z7293 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z360,Z3974,Z360,Z360⟩,⟨(R u88 Z1178 88),Z5067,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1825,Z6228,Z1825,Z1825⟩,⟨(R u120 Z2871 120),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z548,Z4290,Z548,Z548⟩,⟨Z1351,Z5217,Z1351,Z1351⟩,⟨Z2209,Z6512,Z2209,Z2209⟩,⟨Z3158,Z7734,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4746,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1465 u124 124),(R (R Z5466 u42 42) u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R u88 Z1027 88),Z4935,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5715,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4096 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5096,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1846,(R (R Z6309 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u113 Z2934 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z568,Z4374,Z568,Z568⟩,⟨Z1375,Z5252,Z1375,Z1375⟩,⟨Z2235,Z6592,Z2235,Z2235⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z930,Z4789,Z930,Z930⟩,⟨(R u93 Z1493 93),Z5526,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3810,Z290,Z290⟩,⟨(R u93 Z1082 93),Z4974,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2731 u101 101),(R (R Z7419 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z496,Z4166,Z496,Z496⟩,⟨(R u93 Z1281 93),Z5127,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z1967 102),(R (R Z6338 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7522,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z601,Z4471,Z601,Z601⟩,⟨Z1396,Z5314,Z1396,Z1396⟩,⟨Z2273,(R Z6712 u64 64),Z2273,Z2273⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z692 u16 16),Z4567,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1422 60),(R (R Z5375 u42 42) u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2321 109),Z6795,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z164,Z3639,Z164,Z164⟩,⟨Z984,Z4847,Z984,Z984⟩,⟨(R u93 Z1531 93),(R (R Z5601 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),Z7126,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3876,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1135 88),(R (R Z5036 u42 42) u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1799,Z6092,Z1799,Z1799⟩,⟨Z2787,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z533,Z4230,Z533,Z533⟩,⟨Z1336,Z5195,Z1336,Z1336⟩,⟨(R (R Z2055 u39 39) u56 56),Z6412,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u60 Z3061 60),(R Z7580 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z771 u80 80),Z4687,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1444,Z5433,Z1444,Z1444⟩,⟨(R u45 Z2386 45),(R Z6856 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z189,Z3718,Z189,Z189⟩,⟨(R Z1011 u24 24),Z4908,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5661,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2586 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4050,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1182 88),Z5074,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1829,Z6260,Z1829,Z1829⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7471 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z555,Z4306,Z555,Z555⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨Z2214,(R Z6532 u64 64),Z2214,Z2214⟩,⟨(R Z3183 u61 61),(R Z7769 u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3530,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z896,Z4753,Z896,Z896⟩,⟨(R u29 Z1475 29),(R (R Z5489 u42 42) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2473,(R (R Z6942 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R Z269 u38 38),Z3764,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1031,(R (R Z4945 u42 42) u106 106),Z1031,Z1031⟩,⟨(R u88 Z1637 88),Z5738,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2628,(R (R Z7404 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5104,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1853,(R (R Z6316 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2953,Z7494,Z2953,Z2953⟩⟩,⟨⟨Z575,Z4398,Z575,Z575⟩,⟨Z1382,(R (R Z5261 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2239,(R Z6608 u104 104),Z2239,Z2239⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,Z4800,Z934,Z934⟩,⟨(R u93 Z1499 93),Z5536,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z294,Z3817,Z294,Z294⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨(R Z1735 u38 38),Z5978,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2755 u38 38) u56 56),(R (R Z7435 u16 16) u80 80),(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩⟩,⟨⟨Z506,Z4182,Z506,Z506⟩,⟨(R u93 Z1293 93),Z5133,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R Z6344 u16 16) u80 80),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R u60 Z3009 60),Z7532,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z611,Z4490,Z611,Z611⟩,⟨Z1406,Z5322,Z1406,Z1406⟩,⟨(R (R Z2289 u106 106) u124 124),Z6766,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z714,(R (R Z4650 u42 42) u106 106),Z714,Z714⟩,⟨(R u60 Z1426 60),(R (R Z5397 u42 42) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6807,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z172,Z3645,Z172,Z172⟩,⟨Z989,Z4857,Z989,Z989⟩,⟨(R u93 Z1535 93),Z5611,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨Z1161,Z5045,Z1161,Z1161⟩,⟨Z1815,Z6136,Z1815,Z1815⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7459 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z539,Z4246,Z539,Z539⟩,⟨Z1343,(R (R Z5201 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z6428,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3068 60),(R (R Z7611 u64 64) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,Z4735,Z776,Z776⟩,⟨Z1451,Z5443,Z1451,Z1451⟩,⟨(R u109 Z2409 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z193,Z3733,Z193,Z193⟩,⟨Z1018,Z4915,Z1018,Z1018⟩,⟨(R u93 Z1582 93),(R (R Z5687 u42 42) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2590 49),Z7309,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4070,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1193,Z5078,Z1193,Z1193⟩,⟨Z1833,(R (R Z6294 u16 16) u80 80),Z1833,Z1833⟩,⟨Z2893,(R (R Z7477 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z559,Z4326,Z559,Z559⟩,⟨Z1359,Z5236,Z1359,Z1359⟩,⟨Z2219,Z6548,Z2219,Z2219⟩,⟨Z3202,(R Z7832 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z87,Z3538,Z87,Z87⟩,⟨Z906,Z4762,Z906,Z906⟩,⟨(R u93 Z1485 93),Z5501,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6946,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z281,Z3771,Z281,Z281⟩,⟨Z1035,(R (R Z4959 u42 42) u106 106),Z1035,Z1035⟩,⟨(R u88 Z1647 88),(R (R Z5769 u42 42) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u120 Z2661 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z470,Z4134,Z470,Z470⟩,⟨(R u120 (R u88 Z1247 88) 120),Z5113,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1860,(R (R Z6322 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2990,Z7513,Z2990,Z2990⟩⟩,⟨⟨Z585,Z4422,Z585,Z585⟩,⟨Z1386,Z5271,Z1386,Z1386⟩,⟨(R u60 Z2248 60),Z6644,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z953,Z4814,Z953,Z953⟩,⟨(R u29 Z1503 29),Z5545,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2517 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z305,Z3823,Z305,Z305⟩,⟨Z1113,Z4991,Z1113,Z1113⟩,⟨(R u102 Z1751 102),Z5996,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2760 u38 38) u56 56),(R (R Z7439 u16 16) u80 80),(R (R Z2760 u38 38) u56 56),(R (R Z2760 u38 38) u56 56)⟩⟩,⟨⟨(R Z510 u106 106),Z4202,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1315,Z5142,Z1315,Z1315⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6350,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z3041,(R Z7538 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z615,Z4506,Z615,Z615⟩,⟨Z1410,Z5335,Z1410,Z1410⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6782 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z720 u80 80),(R (R Z4654 u42 42) u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1430,Z5410,Z1430,Z1430⟩,⟨(R u109 Z2358 109),(R Z6817 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z178,Z3656,Z178,Z178⟩,⟨Z997,(R (R Z4883 u42 42) u106 106),Z997,Z997⟩,⟨(R u29 Z1554 29),(R (R Z5633 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),Z7204,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z347,Z3884,Z347,Z347⟩,⟨(R Z1172 u24 24),Z5060,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1821,Z6189,Z1821,Z1821⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z544,Z4262,Z544,Z544⟩,⟨Z1347,Z5211,Z1347,Z1347⟩,⟨Z2197,Z6496,Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7711 u64 64) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4740,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1461 u124 124),(R (R Z5457 u42 42) u106 106),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1022 88),Z4926,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1604 u127 127),Z5700,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2605 113),Z7314,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4083,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5088,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1837,(R (R Z6300 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2921 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,Z4350,Z563,Z563⟩,⟨Z1368,Z5242,Z1368,Z1368⟩,⟨Z2223,Z6576,Z2223,Z2223⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z923,Z4779,Z923,Z923⟩,⟨(R u93 Z1489 93),Z5515,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z6952,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3794,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1065,Z4966,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5838 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2688 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z483 u42 42),Z4146,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u29 Z1260 29),(R (R Z5120 u42 42) u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1867 u104 104),(R (R Z6330 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7518,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z593,(R (R Z4443 u42 42) u106 106),Z593,Z593⟩,⟨Z1392,(R (R Z5296 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u60 Z2259 60),Z6680,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z962,Z4828,Z962,Z962⟩,⟨(R u29 Z1507 29),Z5572,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),Z7082,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3860,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1119 u24 24),(R (R Z5005 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u120 Z2771 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z515,Z4213,Z515,Z515⟩,⟨Z1322,Z5155,Z1322,Z1322⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z6368,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7549,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4533,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1414,Z5346,Z1414,Z1414⟩,⟨(R u45 Z2305 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3395⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35135 ok35135)
